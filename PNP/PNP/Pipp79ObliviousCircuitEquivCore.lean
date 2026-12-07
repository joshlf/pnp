/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Pipp79SimultaneousBoundsCore
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-!
# Bidirectional Simultaneous Resource Simulations (Pippenger 1979, Part II)

This module proves the core bidirectional simultaneous-resource simulations of Nicholas Pippenger,
*On simultaneous resource bounds*, 20th Annual Symposium on Foundations of Computer Science
(FOCS 1979), pp. 307–311, `doi:10.1109/sfcs.1979.29`:

1. **Section 1 (Direction 1B — `TISP_oblivious(T, S) ⊆ SIZE_WIDTH(O(T · S), O(S))`):**
   `obliviousTM_to_layeredCircuit_sizeWidth` compiles any `k`-work-tape oblivious `SimTM` running
   in time `T` and work space `S` into a well-formed layered circuit of simultaneous width `O(S)`,
   depth `O(T)`, and size `O(T · S)`.
2. **Section 2 (Direction 2A — `REV_TIME_oblivious(R, T) ⊆ SIZE_DEPTH(poly(T), O(R · log T))`):**
   `obliviousRevTM_to_layeredCircuit_sizeDepth` segments any `R`-reversal oblivious `SimTM` into
   `≤ R + 1` monotone phases, reduces each phase to parallel finite-monoid prefix composition via
   Kogge–Stone doubling (`O(log T)` depth per phase), and reconstructs all tape cells via last
   visit times.
3. **Section 3 (Direction 1A — `SIZE_WIDTH(S, W) ⊆ TISP_oblivious(O(S · (n + W)), O(W))`):**
   `layeredCircuit_to_oblivious_tisp` compiles any well-formed layered circuit `C` into a program
   on the universal 3-work-tape `microTM` from `PNP.Pipp79SimultaneousBoundsCore`, running in work
   space `≤ C.width + 1` and time `≤ 6 * ((4 * (n + C.width) + 12) * C.size + C.width + 1)`.

The converse reversal–depth simulation (`SIZE_DEPTH(S, D) ⊆ REV_TIME_oblivious(...)`) and the
resulting flagship `NC = REV_TIME(polylog, poly)` and `SC = SIZE_WIDTH(poly, polylog)` theorems
live in `PNP.Pipp79NCSCSimultaneousTheorem`.
-/

namespace PNP.Pipp79

open PNP.OracleCircuit
open PNP.PippengerFischerObliviousTMCore
open LayeredCircuit

private lemma card_fin_fun (k : ℕ) (α : Type) [Fintype α] :
    Fintype.card (Fin k → α) = Fintype.card α ^ k := by
  simp

private lemma list_sum_le_mul {α : Type*} (l : List α) (f : α → ℕ) (M : ℕ)
    (h : ∀ a ∈ l, f a ≤ M) : (l.map f).sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have ha : f a ≤ M := h a (List.mem_cons_self ..)
      have hr : (rest.map f).sum ≤ rest.length * M := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
      calc f a + (rest.map f).sum ≤ M + rest.length * M := Nat.add_le_add ha hr
        _ = (rest.length + 1) * M := by ring

private lemma or_and_assoc_bool (a b d1 d2 d3 : Bool) (h : (d1 || d2) = d3) :
    ((a || (d1 && b)) || (d2 && b)) = (a || (d3 && b)) := by
  subst h; cases a <;> cases b <;> cases d1 <;> cases d2 <;> rfl

/-! ## Section 1: Direction 1B — Oblivious `TISP(T, S)` → `SIZE_WIDTH(O(T · S), O(S))` -/

section ObliviousToWidth

variable {k : ℕ} {Q Γ : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]

/-- Wire index for one-hot symbol `g` of work tape `j`, cell `c` (out of `S` cells). -/
private def cfgTapeWire (qCard gCard S : ℕ) (j c g : ℕ) : ℕ :=
  qCard + (j * S + c) * gCard + g

private theorem cfgTapeWire_lt (qCard gCard k S j c g : ℕ)
    (hj : j < k) (hc : c < S) (hg : g < gCard) :
    cfgTapeWire qCard gCard S j c g < qCard + k * S * gCard := by
  unfold cfgTapeWire
  have h1 : j * S + c + 1 ≤ k * S := by
    have : (j + 1) * S ≤ k * S := Nat.mul_le_mul_right S (by omega)
    nlinarith
  have h2 : (j * S + c) * gCard + gCard ≤ k * S * gCard := by
    have : (j * S + c + 1) * gCard ≤ k * S * gCard := Nat.mul_le_mul_right gCard h1
    nlinarith
  omega

/-- One-hot configuration invariant on wires `[0, qCard + k * S * gCard)`. -/
private def WidthCfgRel (eQ : Q ≃ Fin (Fintype.card Q)) (eG : Γ ≃ Fin (Fintype.card Γ))
    (S : ℕ) (v : List Bool) (c : SimCfg k Q Γ) : Prop :=
  (∀ q : Q, lookup v (eQ q).val = decide (c.state = q)) ∧
  (∀ (j : Fin k) (p : ℕ) (g : Γ), p < S →
    lookup v (cfgTapeWire (Fintype.card Q) (Fintype.card Γ) S j.val p (eG g).val) =
      decide (c.workTape j (p : ℤ) = g))

/-- Total layer width for the oblivious `TISP(T, S)` circuit compiler. -/
def widthSimW (k : ℕ) (Q Γ : Type) [Fintype Q] [Fintype Γ] (S : ℕ) : ℕ :=
  Fintype.card Q + k * S * Fintype.card Γ + 3 + Fintype.card Q + k * Fintype.card Γ + 1

/-- Width constant for `obliviousTM_to_layeredCircuit_sizeWidth`. -/
def tmWidthConst (k : ℕ) (Q Γ : Type) [Fintype Q] [Fintype Γ] : ℕ :=
  2 * Fintype.card Q + 2 * k * Fintype.card Γ + 4

/-- Depth-per-step constant for `obliviousTM_to_layeredCircuit_sizeWidth`. -/
def tmStepDepthConst (k : ℕ) (Q Γ : Type) [Fintype Q] [Fintype Γ] : ℕ :=
  2 * Fintype.card Q * Fintype.card Γ ^ k * (k + 4) + 5

private def stepEntryLayers (M : SimTM k Q Γ) (eQ : Q ≃ Fin (Fintype.card Q))
    (eG : Γ ≃ Fin (Fintype.card Γ)) (S : ℕ) (inPos : ℤ) (n : ℕ) (advSym : Option Bool)
    (wPos : Fin k → ℕ) (entry : Q × Bool × (Fin k → Γ)) : List (List LayerGate) :=
  let qC := Fintype.card Q
  let gC := Fintype.card Γ
  let cfgW := qC + k * S * gC
  let matchW := cfgW + 2
  let accBase := cfgW + 3
  let W := widthSimW k Q Γ S
  let inWire := if entry.2.1 then cfgW else cfgW + 1
  let condWires : List ℕ :=
    (eQ entry.1).val :: inWire ::
      (List.finRange k).map (fun j => cfgTapeWire qC gC S j.val (wPos j) (eG (entry.2.2 j)).val)
  let inOpt : Option Bool := if 0 ≤ inPos ∧ inPos.toNat < n then some entry.2.1 else none
  let tr := M.δ entry.1 inOpt advSym entry.2.2
  let lOr := mkLayer W fun i =>
    if i = accBase + (eQ tr.1).val then .gate BinOp.or i matchW
    else if accBase + qC ≤ i ∧ i < accBase + qC + k * gC then
      let off := i - (accBase + qC)
      if hj : off / gC < k then
        if (eG (tr.2.2.2.1 ⟨off / gC, hj⟩)).val = off % gC then .gate BinOp.or i matchW
        else LayerGate.copy i
      else LayerGate.copy i
    else LayerGate.copy i
  andAllLayers W matchW condWires ++ [lOr]

private def stepTableLayers (M : SimTM k Q Γ) (eQ : Q ≃ Fin (Fintype.card Q))
    (eG : Γ ≃ Fin (Fintype.card Γ)) (S : ℕ) (inPos : ℤ) (n : ℕ) (advSym : Option Bool)
    (wPos : Fin k → ℕ) : List (Q × Bool × (Fin k → Γ)) → List (List LayerGate)
  | [] => []
  | e :: es =>
      stepEntryLayers M eQ eG S inPos n advSym wPos e ++
        stepTableLayers M eQ eG S inPos n advSym wPos es

private def widthStepLayers (M : SimTM k Q Γ) (eQ : Q ≃ Fin (Fintype.card Q))
    (eG : Γ ≃ Fin (Fintype.card Γ)) (n S : ℕ) (inPos : ℤ) (advSym : Option Bool)
    (wPos : Fin k → ℕ) (entries : List (Q × Bool × (Fin k → Γ))) : List (List LayerGate) :=
  let qC := Fintype.card Q
  let gC := Fintype.card Γ
  let cfgW := qC + k * S * gC
  let accBase := cfgW + 3
  let W := widthSimW k Q Γ S
  let lPrep1 := mkLayer W fun i =>
    if i = cfgW then
      if 0 ≤ inPos ∧ inPos.toNat < n then .input inPos.toNat else .const false
    else if accBase ≤ i ∧ i < accBase + qC + k * gC then .const false
    else LayerGate.copy i
  let lPrep2 := mkLayer W fun i =>
    if i = cfgW + 1 then
      if 0 ≤ inPos ∧ inPos.toNat < n then .gate BinOp.notFst cfgW cfgW else .const true
    else LayerGate.copy i
  let lCommit := mkLayer W fun i =>
    if i < qC then LayerGate.copy (accBase + i)
    else if qC ≤ i ∧ i < cfgW then
      let off := i - qC
      let g := off % gC
      let q := off / gC
      if hj : q / S < k then
        if q % S = wPos ⟨q / S, hj⟩ then LayerGate.copy (accBase + qC + (q / S) * gC + g)
        else LayerGate.copy i
      else LayerGate.copy i
    else LayerGate.copy i
  [lPrep1, lPrep2] ++ stepTableLayers M eQ eG S inPos n advSym wPos entries ++ [lCommit]

private def widthBuildSteps (M : SimTM k Q Γ) (eQ : Q ≃ Fin (Fintype.card Q))
    (eG : Γ ≃ Fin (Fintype.card Γ)) (n S' : ℕ) (α : Word) (sched : ObliviousSchedule k)
    (entries : List (Q × Bool × (Fin k → Γ))) : ℕ → List (List LayerGate)
  | 0 => []
  | t + 1 =>
      widthBuildSteps M eQ eG n S' α sched entries t ++
        widthStepLayers M eQ eG n S' (sched.inPos t) (readROTape α (sched.advPos t))
          (fun j => (sched.workPos t j).toNat) entries

omit [DecidableEq Q] [DecidableEq Γ] in
private theorem stepEntryLayers_length (M : SimTM k Q Γ) (eQ : Q ≃ Fin (Fintype.card Q))
    (eG : Γ ≃ Fin (Fintype.card Γ)) (S : ℕ) (inPos : ℤ) (n : ℕ) (advSym : Option Bool)
    (wPos : Fin k → ℕ) (entry : Q × Bool × (Fin k → Γ)) :
    (stepEntryLayers M eQ eG S inPos n advSym wPos entry).length = k + 4 := by
  simp [stepEntryLayers]

omit [DecidableEq Q] [DecidableEq Γ] in
private theorem stepTableLayers_length (M : SimTM k Q Γ) (eQ : Q ≃ Fin (Fintype.card Q))
    (eG : Γ ≃ Fin (Fintype.card Γ)) (S : ℕ) (inPos : ℤ) (n : ℕ) (advSym : Option Bool)
    (wPos : Fin k → ℕ) (entries : List (Q × Bool × (Fin k → Γ))) :
    (stepTableLayers M eQ eG S inPos n advSym wPos entries).length =
      entries.length * (k + 4) := by
  induction entries with
  | nil => simp [stepTableLayers]
  | cons e es ih => simp [stepTableLayers, stepEntryLayers_length, ih]; ring

omit [DecidableEq Q] [DecidableEq Γ] in
private theorem widthBuildSteps_length (M : SimTM k Q Γ) (eQ : Q ≃ Fin (Fintype.card Q))
    (eG : Γ ≃ Fin (Fintype.card Γ)) (n S' : ℕ) (α : Word) (sched : ObliviousSchedule k)
    (entries : List (Q × Bool × (Fin k → Γ))) (t : ℕ) :
    (widthBuildSteps M eQ eG n S' α sched entries t).length =
      t * (entries.length * (k + 4) + 3) := by
  induction t with
  | zero => simp [widthBuildSteps]
  | succ t ih => simp [widthBuildSteps, widthStepLayers, stepTableLayers_length, ih]; ring

omit [DecidableEq Q] [DecidableEq Γ] in
private theorem layerValid_stepEntryLayers (M : SimTM k Q Γ) (eQ : Q ≃ Fin (Fintype.card Q))
    (eG : Γ ≃ Fin (Fintype.card Γ)) (n S : ℕ) (inPos : ℤ) (advSym : Option Bool)
    (wPos : Fin k → ℕ) (hw : ∀ j, wPos j < S) (entry : Q × Bool × (Fin k → Γ)) :
    LayerValid n (widthSimW k Q Γ S) (stepEntryLayers M eQ eG S inPos n advSym wPos entry) := by
  unfold stepEntryLayers
  have hWdef : widthSimW k Q Γ S =
      Fintype.card Q + k * S * Fintype.card Γ + 3 + Fintype.card Q + k * Fintype.card Γ + 1 := rfl
  have hmatchW : Fintype.card Q + k * S * Fintype.card Γ + 2 < widthSimW k Q Γ S := by omega
  refine layerValid_append
    (layerValid_andAllLayers n (widthSimW k Q Γ S) (Fintype.card Q + k * S * Fintype.card Γ + 2)
      hmatchW _ fun u hu => ?_)
    (layerValid_mkLayer n (widthSimW k Q Γ S) _ fun i hi => ?_)
  · simp only [List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hu
    rcases hu with rfl | rfl | ⟨j, rfl⟩
    · have := (eQ entry.1).isLt; omega
    · split_ifs <;> omega
    · have := cfgTapeWire_lt (Fintype.card Q) (Fintype.card Γ) k S j.val (wPos j)
        (eG (entry.2.2 j)).val j.isLt (hw j) (eG _).isLt
      omega
  · dsimp only
    split_ifs <;> simp [LayerGate.copy, LayerGate.Valid, hi]
    all_goals exact hmatchW

omit [DecidableEq Q] [DecidableEq Γ] in
private theorem layerValid_widthStepLayers (M : SimTM k Q Γ) (eQ : Q ≃ Fin (Fintype.card Q))
    (eG : Γ ≃ Fin (Fintype.card Γ)) (n S : ℕ) (inPos : ℤ) (advSym : Option Bool)
    (wPos : Fin k → ℕ) (hw : ∀ j, wPos j < S) (entries : List (Q × Bool × (Fin k → Γ))) :
    LayerValid n (widthSimW k Q Γ S)
      (widthStepLayers M eQ eG n S inPos advSym wPos entries) := by
  have hWdef : widthSimW k Q Γ S =
      Fintype.card Q + k * S * Fintype.card Γ + 3 + Fintype.card Q + k * Fintype.card Γ + 1 := rfl
  have htbl : ∀ es : List (Q × Bool × (Fin k → Γ)),
      LayerValid n (widthSimW k Q Γ S) (stepTableLayers M eQ eG S inPos n advSym wPos es) := by
    intro es; induction es with
    | nil => exact layerValid_nil n _
    | cons e es ih =>
        exact layerValid_append (layerValid_stepEntryLayers M eQ eG n S inPos advSym wPos hw e) ih
  unfold widthStepLayers
  dsimp only
  refine layerValid_append (layerValid_append (layerValid_append
    (layerValid_mkLayer n _ _ fun i hi => ?_)
    (layerValid_mkLayer n _ _ fun i hi => ?_))
    (htbl entries))
    (layerValid_mkLayer n _ _ fun i hi => ?_)
  · split_ifs with h1 h2
    · exact h2.2
    · simp [LayerGate.Valid]
    · simp [LayerGate.Valid]
    · simp [LayerGate.copy, LayerGate.Valid, hi]
  · split_ifs
    · simp [LayerGate.Valid]; omega
    · simp [LayerGate.Valid]
    · simp [LayerGate.copy, LayerGate.Valid, hi]
  · split_ifs with h1 h2 hj h3
    · simp [LayerGate.copy, LayerGate.Valid]; omega
    · have hgPos : 0 < Fintype.card Γ :=
        Nat.pos_of_ne_zero (by have := (eG M.blank).isLt; omega)
      have hlt : ((i - Fintype.card Q) / Fintype.card Γ / S) * Fintype.card Γ +
          (i - Fintype.card Q) % Fintype.card Γ < k * Fintype.card Γ := by
        have hA : ((i - Fintype.card Q) / Fintype.card Γ / S + 1) * Fintype.card Γ ≤
            k * Fintype.card Γ := Nat.mul_le_mul_right (Fintype.card Γ) hj
        have hB : (i - Fintype.card Q) % Fintype.card Γ < Fintype.card Γ := Nat.mod_lt _ hgPos
        nlinarith
      simp [LayerGate.copy, LayerGate.Valid]; omega
    · simp [LayerGate.copy, LayerGate.Valid, hi]
    · simp [LayerGate.copy, LayerGate.Valid, hi]
    · simp [LayerGate.copy, LayerGate.Valid, hi]

private theorem evalLayers_stepEntryLayers (M : SimTM k Q Γ) (eQ : Q ≃ Fin (Fintype.card Q))
    (eG : Γ ≃ Fin (Fintype.card Γ)) (n S : ℕ) (inPos : ℤ) (advSym : Option Bool)
    (wPos : Fin k → ℕ) (hw : ∀ j, wPos j < S) (x : Word)
    (c : SimCfg k Q Γ) (entry : Q × Bool × (Fin k → Γ)) (prev : List Bool)
    (hrel : WidthCfgRel eQ eG S prev c)
    (hinT : lookup prev (Fintype.card Q + k * S * Fintype.card Γ) =
      if 0 ≤ inPos ∧ inPos.toNat < n then lookup x inPos.toNat else false)
    (hinF : lookup prev (Fintype.card Q + k * S * Fintype.card Γ + 1) =
      if 0 ≤ inPos ∧ inPos.toNat < n then !lookup x inPos.toNat else true) :
    let qC := Fintype.card Q
    let gC := Fintype.card Γ
    let cfgW := qC + k * S * gC
    let accBase := cfgW + 3
    let out := evalLayers x (stepEntryLayers M eQ eG S inPos n advSym wPos entry) prev
    let inBitActual : Bool := if 0 ≤ inPos ∧ inPos.toNat < n then lookup x inPos.toNat else false
    let matchesEntry : Bool :=
      decide (c.state = entry.1 ∧ inBitActual = entry.2.1 ∧
        ∀ j : Fin k, c.workTape j (wPos j : ℤ) = entry.2.2 j)
    let tr := M.δ entry.1 (if 0 ≤ inPos ∧ inPos.toNat < n then some entry.2.1 else none)
      advSym entry.2.2
    (∀ i < cfgW + 2, lookup out i = lookup prev i) ∧
    (∀ q : Q, lookup out (accBase + (eQ q).val) =
      (lookup prev (accBase + (eQ q).val) || (matchesEntry && decide (tr.1 = q)))) ∧
    (∀ (j : Fin k) (g : Γ), lookup out (accBase + qC + j.val * gC + (eG g).val) =
      (lookup prev (accBase + qC + j.val * gC + (eG g).val) ||
        (matchesEntry && decide (tr.2.2.2.1 j = g)))) := by
  have hWdef : widthSimW k Q Γ S =
      Fintype.card Q + k * S * Fintype.card Γ + 3 + Fintype.card Q + k * Fintype.card Γ + 1 := rfl
  have hmatchW : Fintype.card Q + k * S * Fintype.card Γ + 2 < widthSimW k Q Γ S := by omega
  let inWire := if entry.2.1 then Fintype.card Q + k * S * Fintype.card Γ
    else Fintype.card Q + k * S * Fintype.card Γ + 1
  let condWires : List ℕ :=
    (eQ entry.1).val :: inWire ::
      (List.finRange k).map (fun j =>
        cfgTapeWire (Fintype.card Q) (Fintype.card Γ) S j.val (wPos j) (eG (entry.2.2 j)).val)
  have hnot : Fintype.card Q + k * S * Fintype.card Γ + 2 ∉ condWires := by
    simp only [condWires, List.mem_cons, List.mem_map, List.mem_finRange, true_and, not_or, not_exists]
    refine ⟨by have := (eQ entry.1).isLt; omega, ?_, fun j => ?_⟩
    · dsimp only [inWire]; split_ifs <;> omega
    · have := cfgTapeWire_lt (Fintype.card Q) (Fintype.card Γ) k S j.val (wPos j)
        (eG (entry.2.2 j)).val j.isLt (hw j) (eG _).isLt
      omega
  have hws : ∀ u ∈ condWires, u < widthSimW k Q Γ S := by
    intro u hu
    simp only [condWires, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hu
    rcases hu with rfl | rfl | ⟨j, rfl⟩
    · have := (eQ entry.1).isLt; omega
    · dsimp only [inWire]; split_ifs <;> omega
    · have := cfgTapeWire_lt (Fintype.card Q) (Fintype.card Γ) k S j.val (wPos j)
        (eG (entry.2.2 j)).val j.isLt (hw j) (eG _).isLt
      omega
  obtain ⟨hm_eq, hoth⟩ := evalLayers_andAllLayers x (widthSimW k Q Γ S)
    (Fintype.card Q + k * S * Fintype.card Γ + 2) hmatchW condWires prev hnot hws
  set mid := evalLayers x (andAllLayers (widthSimW k Q Γ S)
    (Fintype.card Q + k * S * Fintype.card Γ + 2) condWires) prev
  have hmatch_val : lookup mid (Fintype.card Q + k * S * Fintype.card Γ + 2) =
      decide (c.state = entry.1 ∧
        (if 0 ≤ inPos ∧ inPos.toNat < n then lookup x inPos.toNat else false) = entry.2.1 ∧
        ∀ j : Fin k, c.workTape j (wPos j : ℤ) = entry.2.2 j) := by
    rw [hm_eq]
    apply Bool.eq_iff_iff.mpr
    simp only [condWires, List.all_cons, List.all_map, Bool.and_eq_true, List.all_eq_true,
      List.mem_finRange, Function.comp, forall_const, decide_eq_true_eq]
    have hq_iff : lookup prev (eQ entry.1).val = true ↔ c.state = entry.1 := by
      rw [hrel.1 entry.1]; simp
    have hin_iff : lookup prev inWire = true ↔
        (if 0 ≤ inPos ∧ inPos.toNat < n then lookup x inPos.toNat else false) = entry.2.1 := by
      dsimp only [inWire]
      cases hb : entry.2.1 with
      | true => simp [hinT]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, hinF]
          split_ifs <;> simp
    have hwk_iff : (∀ j : Fin k,
        lookup prev (cfgTapeWire (Fintype.card Q) (Fintype.card Γ) S j.val (wPos j)
          (eG (entry.2.2 j)).val) = true) ↔
        (∀ j : Fin k, c.workTape j (wPos j : ℤ) = entry.2.2 j) := by
      constructor <;> intro h j
      · have hj := h j
        rw [hrel.2 j (wPos j) (entry.2.2 j) (hw j)] at hj
        exact of_decide_eq_true hj
      · rw [hrel.2 j (wPos j) (entry.2.2 j) (hw j)]
        exact decide_eq_true (h j)
    rw [hq_iff, hin_iff, hwk_iff]
  let tr := M.δ entry.1 (if 0 ≤ inPos ∧ inPos.toNat < n then some entry.2.1 else none)
    advSym entry.2.2
  have hEval : evalLayers x (stepEntryLayers M eQ eG S inPos n advSym wPos entry) prev =
      evalLayer x mid (mkLayer (widthSimW k Q Γ S) fun i =>
        if i = Fintype.card Q + k * S * Fintype.card Γ + 3 + (eQ tr.1).val then
          .gate BinOp.or i (Fintype.card Q + k * S * Fintype.card Γ + 2)
        else if Fintype.card Q + k * S * Fintype.card Γ + 3 + Fintype.card Q ≤ i ∧
            i < Fintype.card Q + k * S * Fintype.card Γ + 3 + Fintype.card Q + k * Fintype.card Γ then
          let off := i - (Fintype.card Q + k * S * Fintype.card Γ + 3 + Fintype.card Q)
          if hj : off / Fintype.card Γ < k then
            if (eG (tr.2.2.2.1 ⟨off / Fintype.card Γ, hj⟩)).val = off % Fintype.card Γ then
              .gate BinOp.or i (Fintype.card Q + k * S * Fintype.card Γ + 2)
            else LayerGate.copy i
          else LayerGate.copy i
        else LayerGate.copy i) := by
    simp [stepEntryLayers, evalLayers_append, mid, evalLayers, tr, condWires, inWire]
  dsimp only
  rw [hEval]
  refine ⟨fun i hi => ?_, fun q => ?_, fun j g => ?_⟩
  · have hiW : i < widthSimW k Q Γ S := by omega
    rw [lookup_evalLayer_mkLayer x mid (widthSimW k Q Γ S) _ i hiW]
    have h1 : i ≠ Fintype.card Q + k * S * Fintype.card Γ + 3 + (eQ tr.1).val := by omega
    have h2 : ¬ (Fintype.card Q + k * S * Fintype.card Γ + 3 + Fintype.card Q ≤ i ∧
        i < Fintype.card Q + k * S * Fintype.card Γ + 3 + Fintype.card Q + k * Fintype.card Γ) :=
      by omega
    simp [h1, h2, hoth i hiW (by omega)]
  · have hiW : Fintype.card Q + k * S * Fintype.card Γ + 3 + (eQ q).val < widthSimW k Q Γ S := by
      have := (eQ q).isLt; omega
    rw [lookup_evalLayer_mkLayer x mid (widthSimW k Q Γ S) _ _ hiW]
    have hprev_eq : lookup mid (Fintype.card Q + k * S * Fintype.card Γ + 3 + (eQ q).val) =
        lookup prev (Fintype.card Q + k * S * Fintype.card Γ + 3 + (eQ q).val) :=
      hoth _ hiW (by omega)
    have hnot2 : ¬ (Fintype.card Q + k * S * Fintype.card Γ + 3 + Fintype.card Q ≤
        Fintype.card Q + k * S * Fintype.card Γ + 3 + (eQ q).val ∧
        Fintype.card Q + k * S * Fintype.card Γ + 3 + (eQ q).val <
        Fintype.card Q + k * S * Fintype.card Γ + 3 + Fintype.card Q + k * Fintype.card Γ) := by
      have := (eQ q).isLt; omega
    by_cases hq : tr.1 = q
    · subst hq
      simp only [↓reduceIte, LayerGate.eval, BinOp.eval_or, hprev_eq, hmatch_val]
      simp [tr]
    · have hne : Fintype.card Q + k * S * Fintype.card Γ + 3 + (eQ q).val ≠
          Fintype.card Q + k * S * Fintype.card Γ + 3 + (eQ tr.1).val := by
        intro heq; exact hq (eQ.injective (Fin.ext (by omega))).symm
      simp only [hne, ↓reduceIte, hnot2, LayerGate.eval_copy, hprev_eq]
      simp [tr, hq]
  · have hjg_lt : j.val * Fintype.card Γ + (eG g).val < k * Fintype.card Γ := by
      have h1 : (j.val + 1) * Fintype.card Γ ≤ k * Fintype.card Γ :=
        Nat.mul_le_mul_right (Fintype.card Γ) j.isLt
      have h2 := (eG g).isLt; nlinarith
    have hiW : Fintype.card Q + k * S * Fintype.card Γ + 3 + Fintype.card Q +
        j.val * Fintype.card Γ + (eG g).val < widthSimW k Q Γ S := by omega
    rw [lookup_evalLayer_mkLayer x mid (widthSimW k Q Γ S) _ _ hiW]
    have hprev_eq : lookup mid (Fintype.card Q + k * S * Fintype.card Γ + 3 + Fintype.card Q +
        j.val * Fintype.card Γ + (eG g).val) =
        lookup prev (Fintype.card Q + k * S * Fintype.card Γ + 3 + Fintype.card Q +
        j.val * Fintype.card Γ + (eG g).val) := hoth _ hiW (by omega)
    have hne1 : Fintype.card Q + k * S * Fintype.card Γ + 3 + Fintype.card Q +
        j.val * Fintype.card Γ + (eG g).val ≠
        Fintype.card Q + k * S * Fintype.card Γ + 3 + (eQ tr.1).val := by
      have := (eQ tr.1).isLt; omega
    have hin2 : Fintype.card Q + k * S * Fintype.card Γ + 3 + Fintype.card Q ≤
        Fintype.card Q + k * S * Fintype.card Γ + 3 + Fintype.card Q +
        j.val * Fintype.card Γ + (eG g).val ∧
        Fintype.card Q + k * S * Fintype.card Γ + 3 + Fintype.card Q +
        j.val * Fintype.card Γ + (eG g).val <
        Fintype.card Q + k * S * Fintype.card Γ + 3 + Fintype.card Q + k * Fintype.card Γ := by
      omega
    have hoff : Fintype.card Q + k * S * Fintype.card Γ + 3 + Fintype.card Q +
        j.val * Fintype.card Γ + (eG g).val -
        (Fintype.card Q + k * S * Fintype.card Γ + 3 + Fintype.card Q) =
        j.val * Fintype.card Γ + (eG g).val := by omega
    simp only [hne1, ↓reduceIte, hin2, and_self, hoff, mul_add_div_eq (eG g).isLt,
      mul_add_mod_eq (eG g).isLt, j.isLt, ↓reduceDIte, Fin.eta]
    by_cases hteq : tr.2.2.2.1 j = g
    · rw [hteq]
      simp only [↓reduceIte, LayerGate.eval, BinOp.eval_or, hprev_eq, hmatch_val]
      simp
    · have hneG : (eG (tr.2.2.2.1 j)).val ≠ (eG g).val := fun h => hteq (eG.injective (Fin.ext h))
      simp only [hneG, ↓reduceIte, LayerGate.eval_copy, hprev_eq]
      simp [tr, hteq]

private theorem evalLayers_stepTableLayers (M : SimTM k Q Γ) (eQ : Q ≃ Fin (Fintype.card Q))
    (eG : Γ ≃ Fin (Fintype.card Γ)) (n S : ℕ) (inPos : ℤ) (advSym : Option Bool)
    (wPos : Fin k → ℕ) (hw : ∀ j, wPos j < S) (x : Word) (hx : x.length = n)
    (c : SimCfg k Q Γ) (entries : List (Q × Bool × (Fin k → Γ))) :
    ∀ (prev : List Bool),
      WidthCfgRel eQ eG S prev c →
      lookup prev (Fintype.card Q + k * S * Fintype.card Γ) =
        (if 0 ≤ inPos ∧ inPos.toNat < n then lookup x inPos.toNat else false) →
      lookup prev (Fintype.card Q + k * S * Fintype.card Γ + 1) =
        (if 0 ≤ inPos ∧ inPos.toNat < n then !lookup x inPos.toNat else true) →
      let qC := Fintype.card Q
      let gC := Fintype.card Γ
      let cfgW := qC + k * S * gC
      let accBase := cfgW + 3
      let inBitActual : Bool := if 0 ≤ inPos ∧ inPos.toNat < n then lookup x inPos.toNat else false
      let eStar : Q × Bool × (Fin k → Γ) :=
        (c.state, inBitActual, fun j => c.workTape j (wPos j : ℤ))
      let trStar := M.δ c.state (readROTape x inPos) advSym (fun j => c.workTape j (wPos j : ℤ))
      let out := evalLayers x (stepTableLayers M eQ eG S inPos n advSym wPos entries) prev
      (∀ i < cfgW + 2, lookup out i = lookup prev i) ∧
      (∀ q : Q, lookup out (accBase + (eQ q).val) =
        (lookup prev (accBase + (eQ q).val) || (decide (eStar ∈ entries) && decide (trStar.1 = q)))) ∧
      (∀ (j : Fin k) (g : Γ), lookup out (accBase + qC + j.val * gC + (eG g).val) =
        (lookup prev (accBase + qC + j.val * gC + (eG g).val) ||
          (decide (eStar ∈ entries) && decide (trStar.2.2.2.1 j = g)))) := by
  induction entries with
  | nil => intro prev _ _ _; simp [stepTableLayers, evalLayers]
  | cons e es ih =>
      rcases e with ⟨qE, bE, sE⟩
      intro prev hrel hinT hinF
      obtain ⟨hp1, hq1, hg1⟩ := evalLayers_stepEntryLayers M eQ eG n S inPos advSym wPos hw x
        c (qE, bE, sE) prev hrel hinT hinF
      set mid := evalLayers x (stepEntryLayers M eQ eG S inPos n advSym wPos (qE, bE, sE)) prev
      have hrel' : WidthCfgRel eQ eG S mid c := by
        refine ⟨fun q => ?_, fun j p g hp => ?_⟩
        · rw [hp1 _ (by have := (eQ q).isLt; omega)]; exact hrel.1 q
        · have hcw := cfgTapeWire_lt (Fintype.card Q) (Fintype.card Γ) k S j.val p (eG g).val
            j.isLt hp (eG g).isLt
          rw [hp1 _ (by omega)]; exact hrel.2 j p g hp
      have hinT' : lookup mid (Fintype.card Q + k * S * Fintype.card Γ) =
          if 0 ≤ inPos ∧ inPos.toNat < n then lookup x inPos.toNat else false := by
        rw [hp1 _ (by omega)]; exact hinT
      have hinF' : lookup mid (Fintype.card Q + k * S * Fintype.card Γ + 1) =
          if 0 ≤ inPos ∧ inPos.toNat < n then !lookup x inPos.toNat else true := by
        rw [hp1 _ (by omega)]; exact hinF
      obtain ⟨hp2, hq2, hg2⟩ := ih mid hrel' hinT' hinF'
      set inBitActual : Bool := if 0 ≤ inPos ∧ inPos.toNat < n then lookup x inPos.toNat else false
      set eStar : Q × Bool × (Fin k → Γ) :=
        (c.state, inBitActual, fun j => c.workTape j (wPos j : ℤ))
      have hinOpt_eq : (if 0 ≤ inPos ∧ inPos.toNat < n then some inBitActual else none) =
          readROTape x inPos := by
        unfold readROTape
        by_cases h : 0 ≤ inPos ∧ inPos.toNat < n
        · have h' : 0 ≤ inPos ∧ inPos.toNat < x.length := by rw [hx]; exact h
          simp [inBitActual, h, h', lookup]
        · have h' : ¬ (0 ≤ inPos ∧ inPos.toNat < x.length) := by rw [hx]; exact h
          simp [h, h']
      have hmatch_eq :
          decide (c.state = qE ∧ inBitActual = bE ∧
            ∀ j : Fin k, c.workTape j (wPos j : ℤ) = sE j) = decide (eStar = (qE, bE, sE)) := by
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, eStar, Prod.mk.injEq, funext_iff]
      simp only [stepTableLayers, evalLayers_append]
      refine ⟨fun i hi => (hp2 i hi).trans (hp1 i hi), fun q => ?_, fun j g => ?_⟩
      · rw [hq2 q, hq1 q, hmatch_eq]
        by_cases he : eStar = (qE, bE, sE)
        · obtain ⟨hqe, hbe, hse⟩ : c.state = qE ∧ inBitActual = bE ∧
              (fun j => c.workTape j (wPos j : ℤ)) = sE := by
            simpa [eStar, Prod.mk.injEq] using he
          subst hqe; subst hbe; subst hse
          simp only [List.mem_cons, he, true_or, decide_true, Bool.true_and, hinOpt_eq]
          cases lookup prev _ <;> cases decide (_ = q) <;> simp
        · rw [decide_eq_false he, Bool.false_and, Bool.or_false]
          have hdec : decide (eStar ∈ (qE, bE, sE) :: es) = decide (eStar ∈ es) :=
            Bool.eq_iff_iff.mpr (by simp [List.mem_cons, he])
          exact congrArg (fun b => lookup prev _ || b && _) hdec.symm
      · rw [hg2 j g, hg1 j g, hmatch_eq]
        by_cases he : eStar = (qE, bE, sE)
        · obtain ⟨hqe, hbe, hse⟩ : c.state = qE ∧ inBitActual = bE ∧
              (fun j => c.workTape j (wPos j : ℤ)) = sE := by
            simpa [eStar, Prod.mk.injEq] using he
          subst hqe; subst hbe; subst hse
          simp only [List.mem_cons, he, true_or, decide_true, Bool.true_and, hinOpt_eq]
          cases lookup prev _ <;> cases decide (_ = g) <;> simp
        · rw [decide_eq_false he, Bool.false_and, Bool.or_false]
          have hdec : decide (eStar ∈ (qE, bE, sE) :: es) = decide (eStar ∈ es) :=
            Bool.eq_iff_iff.mpr (by simp [List.mem_cons, he])
          exact congrArg (fun b => lookup prev _ || b && _) hdec.symm

private theorem evalLayers_widthStepLayers (M : SimTM k Q Γ) (eQ : Q ≃ Fin (Fintype.card Q))
    (eG : Γ ≃ Fin (Fintype.card Γ)) (n S : ℕ) (inPos : ℤ) (advSym : Option Bool)
    (wPos : Fin k → ℕ) (hw : ∀ j, wPos j < S) (x α : Word) (hx : x.length = n)
    (c : SimCfg k Q Γ) (hIn : c.inHead = inPos) (hAdv : readROTape α c.advHead = advSym)
    (hhead : ∀ j, c.workHead j = (wPos j : ℤ))
    (entries : List (Q × Bool × (Fin k → Γ))) (hall : ∀ e, e ∈ entries)
    (prev : List Bool) (hrel : WidthCfgRel eQ eG S prev c) :
    WidthCfgRel eQ eG S
      (evalLayers x (widthStepLayers M eQ eG n S inPos advSym wPos entries) prev)
      (M.step x α c) := by
  have hWdef : widthSimW k Q Γ S =
      Fintype.card Q + k * S * Fintype.card Γ + 3 + Fintype.card Q + k * Fintype.card Γ + 1 := rfl
  let lPrep1 := mkLayer (widthSimW k Q Γ S) fun i =>
    if i = Fintype.card Q + k * S * Fintype.card Γ then
      if 0 ≤ inPos ∧ inPos.toNat < n then .input inPos.toNat else .const false
    else if Fintype.card Q + k * S * Fintype.card Γ + 3 ≤ i ∧
        i < Fintype.card Q + k * S * Fintype.card Γ + 3 + Fintype.card Q + k * Fintype.card Γ then
      .const false
    else LayerGate.copy i
  let lPrep2 := mkLayer (widthSimW k Q Γ S) fun i =>
    if i = Fintype.card Q + k * S * Fintype.card Γ + 1 then
      if 0 ≤ inPos ∧ inPos.toNat < n then
        .gate BinOp.notFst (Fintype.card Q + k * S * Fintype.card Γ)
          (Fintype.card Q + k * S * Fintype.card Γ)
      else .const true
    else LayerGate.copy i
  let lCommit := mkLayer (widthSimW k Q Γ S) fun i =>
    if i < Fintype.card Q then LayerGate.copy (Fintype.card Q + k * S * Fintype.card Γ + 3 + i)
    else if Fintype.card Q ≤ i ∧ i < Fintype.card Q + k * S * Fintype.card Γ then
      let off := i - Fintype.card Q
      let g := off % Fintype.card Γ
      let q := off / Fintype.card Γ
      if hj : q / S < k then
        if q % S = wPos ⟨q / S, hj⟩ then
          LayerGate.copy (Fintype.card Q + k * S * Fintype.card Γ + 3 + Fintype.card Q +
            (q / S) * Fintype.card Γ + g)
        else LayerGate.copy i
      else LayerGate.copy i
    else LayerGate.copy i
  set v1 := evalLayer x prev lPrep1
  set v2 := evalLayer x v1 lPrep2
  have hv1_cfg : ∀ i < Fintype.card Q + k * S * Fintype.card Γ, lookup v1 i = lookup prev i := by
    intro i hi
    rw [lookup_evalLayer_mkLayer x prev (widthSimW k Q Γ S) _ i (by omega)]
    have h1 : i ≠ Fintype.card Q + k * S * Fintype.card Γ := by omega
    have h2 : ¬ (Fintype.card Q + k * S * Fintype.card Γ + 3 ≤ i ∧
        i < Fintype.card Q + k * S * Fintype.card Γ + 3 + Fintype.card Q + k * Fintype.card Γ) :=
      by omega
    simp [h1, h2]
  have hv1_inT : lookup v1 (Fintype.card Q + k * S * Fintype.card Γ) =
      if 0 ≤ inPos ∧ inPos.toNat < n then lookup x inPos.toNat else false := by
    rw [lookup_evalLayer_mkLayer x prev (widthSimW k Q Γ S) _ _ (by omega)]
    simp only [↓reduceIte]
    split_ifs <;> simp [LayerGate.eval]
  have hv1_acc : ∀ i, Fintype.card Q + k * S * Fintype.card Γ + 3 ≤ i →
      i < Fintype.card Q + k * S * Fintype.card Γ + 3 + Fintype.card Q + k * Fintype.card Γ →
      lookup v1 i = false := by
    intro i h1 h2
    rw [lookup_evalLayer_mkLayer x prev (widthSimW k Q Γ S) _ i (by omega)]
    have hne : i ≠ Fintype.card Q + k * S * Fintype.card Γ := by omega
    simp [hne, h1, h2, LayerGate.eval]
  have hv2_cfg : ∀ i < Fintype.card Q + k * S * Fintype.card Γ, lookup v2 i = lookup prev i := by
    intro i hi
    rw [lookup_evalLayer_mkLayer x v1 (widthSimW k Q Γ S) _ i (by omega)]
    have hne : i ≠ Fintype.card Q + k * S * Fintype.card Γ + 1 := by omega
    simp [hne, hv1_cfg i hi]
  have hv2_inT : lookup v2 (Fintype.card Q + k * S * Fintype.card Γ) =
      if 0 ≤ inPos ∧ inPos.toNat < n then lookup x inPos.toNat else false := by
    rw [lookup_evalLayer_mkLayer x v1 (widthSimW k Q Γ S) _ _ (by omega)]
    simp [hv1_inT]
  have hv2_inF : lookup v2 (Fintype.card Q + k * S * Fintype.card Γ + 1) =
      if 0 ≤ inPos ∧ inPos.toNat < n then !lookup x inPos.toNat else true := by
    rw [lookup_evalLayer_mkLayer x v1 (widthSimW k Q Γ S) _ _ (by omega)]
    simp only [↓reduceIte]
    split_ifs with h <;> simp [LayerGate.eval, hv1_inT, h]
  have hv2_acc : ∀ i, Fintype.card Q + k * S * Fintype.card Γ + 3 ≤ i →
      i < Fintype.card Q + k * S * Fintype.card Γ + 3 + Fintype.card Q + k * Fintype.card Γ →
      lookup v2 i = false := by
    intro i h1 h2
    rw [lookup_evalLayer_mkLayer x v1 (widthSimW k Q Γ S) _ i (by omega)]
    have hne : i ≠ Fintype.card Q + k * S * Fintype.card Γ + 1 := by omega
    simp [hne, hv1_acc i h1 h2]
  have hrel2 : WidthCfgRel eQ eG S v2 c :=
    ⟨fun q => by rw [hv2_cfg _ (by have := (eQ q).isLt; omega)]; exact hrel.1 q,
     fun j p g hp => by
       rw [hv2_cfg _ (cfgTapeWire_lt (Fintype.card Q) (Fintype.card Γ) k S j.val p (eG g).val
         j.isLt hp (eG g).isLt)]
       exact hrel.2 j p g hp⟩
  obtain ⟨ht_pref, ht_q, ht_g⟩ :=
    evalLayers_stepTableLayers M eQ eG n S inPos advSym wPos hw x hx c entries v2
      hrel2 hv2_inT hv2_inF
  set mid := evalLayers x (stepTableLayers M eQ eG S inPos n advSym wPos entries) v2
  have hEq : evalLayers x (widthStepLayers M eQ eG n S inPos advSym wPos entries) prev =
      evalLayer x mid lCommit := by
    simp [widthStepLayers, evalLayers_append, evalLayers, lPrep1, lPrep2, lCommit, v1, v2, mid]
  rw [hEq]
  have hscan : SimTM.scannedWork c = fun j => c.workTape j (wPos j : ℤ) := by
    funext j; simp [SimTM.scannedWork, hhead j]
  refine ⟨fun q => ?_, fun j p g hp => ?_⟩
  · have hiW : (eQ q).val < widthSimW k Q Γ S := by have := (eQ q).isLt; omega
    dsimp only [lCommit]
    rw [lookup_evalLayer_mkLayer x mid (widthSimW k Q Γ S) _ _ hiW]
    simp only [(eQ q).isLt, ↓reduceIte, LayerGate.eval_copy]
    rw [ht_q q, hv2_acc _ (by omega) (by have := (eQ q).isLt; omega)]
    simp only [hall _, decide_true, Bool.true_and, Bool.false_or]
    simp [SimTM.step, hIn, hAdv, hscan]
  · have hlt := cfgTapeWire_lt (Fintype.card Q) (Fintype.card Γ) k S j.val p (eG g).val
      j.isLt hp (eG g).isLt
    dsimp only [lCommit]
    rw [lookup_evalLayer_mkLayer x mid (widthSimW k Q Γ S) _ _ (by omega)]
    have hge : Fintype.card Q ≤ cfgTapeWire (Fintype.card Q) (Fintype.card Γ) S j.val p (eG g).val :=
      by unfold cfgTapeWire; omega
    have hnot1 : ¬ cfgTapeWire (Fintype.card Q) (Fintype.card Γ) S j.val p (eG g).val <
        Fintype.card Q := by omega
    have hoff : cfgTapeWire (Fintype.card Q) (Fintype.card Γ) S j.val p (eG g).val -
        Fintype.card Q = (j.val * S + p) * Fintype.card Γ + (eG g).val := by
      unfold cfgTapeWire; omega
    simp only [hnot1, ↓reduceIte, hge, hlt, and_self, hoff, mul_add_mod_eq (eG g).isLt,
      mul_add_div_eq (eG g).isLt, mul_add_mod_eq hp, mul_add_div_eq hp, j.isLt, ↓reduceDIte, Fin.eta]
    by_cases hpw : p = wPos j
    · subst hpw
      simp only [↓reduceIte, LayerGate.eval_copy]
      rw [ht_g j g]
      have hacc_lt : Fintype.card Q + k * S * Fintype.card Γ + 3 + Fintype.card Q +
          j.val * Fintype.card Γ + (eG g).val <
          Fintype.card Q + k * S * Fintype.card Γ + 3 + Fintype.card Q + k * Fintype.card Γ := by
        have h1 : (j.val + 1) * Fintype.card Γ ≤ k * Fintype.card Γ :=
          Nat.mul_le_mul_right (Fintype.card Γ) j.isLt
        have h2 := (eG g).isLt; nlinarith
      rw [hv2_acc _ (by omega) hacc_lt]
      simp only [hall _, decide_true, Bool.true_and, Bool.false_or]
      simp [SimTM.step, hIn, hAdv, hscan, hhead j]
    · simp only [hpw, ↓reduceIte, LayerGate.eval_copy]
      rw [ht_pref _ (by omega), hv2_cfg _ hlt, hrel.2 j p g hp]
      have hneZ : (p : ℤ) ≠ c.workHead j := by rw [hhead j]; omega
      simp [SimTM.step, Function.update_of_ne hneZ]

/-- **Direction 1B (`TISP_oblivious(T, S) ⊆ SIZE_WIDTH(O(T · S), O(S))`):**
Every oblivious `k`-work-tape `SimTM` running in time `T` and work space `S` compiles into a
well-formed layered Boolean circuit of simultaneous width `≤ tmWidthConst k Q Γ · (S + 1)`,
depth `≤ tmStepDepthConst k Q Γ · (T + 1)`, and size
`≤ tmWidthConst k Q Γ · tmStepDepthConst k Q Γ · (T + 1) · (S + 1)`. -/
theorem obliviousTM_to_layeredCircuit_sizeWidth (M : SimTM k Q Γ) (n T S : ℕ) (α : Word)
    (sched : ObliviousSchedule k)
    (hfol : M.FollowsSchedule n α T sched) (hsp : sched.SpaceBounded T S) :
    ∃ C : LayeredCircuit,
      C.WellFormed ∧ C.varCount = n ∧
      C.width ≤ tmWidthConst k Q Γ * (S + 1) ∧
      C.depth ≤ tmStepDepthConst k Q Γ * (T + 1) ∧
      C.size ≤ tmWidthConst k Q Γ * tmStepDepthConst k Q Γ * (T + 1) * (S + 1) ∧
      ∀ x : Word, x.length = n → C.eval x = M.accepts x α T := by
  let S' := max S 1
  have hS'le : S' ≤ S + 1 := by dsimp [S']; omega
  let eQ : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let eG : Γ ≃ Fin (Fintype.card Γ) := Fintype.equivFin Γ
  let qC := Fintype.card Q
  let gC := Fintype.card Γ
  let cfgW := qC + k * S' * gC
  let W := widthSimW k Q Γ S'
  let outW := W - 1
  have hWdef : W = cfgW + 3 + qC + k * gC + 1 := rfl
  have hWpos : 0 < W := by omega
  have houtW : outW < W := by omega
  let entries : List (Q × Bool × (Fin k → Γ)) := (Finset.univ : Finset _).toList
  have hall : ∀ e, e ∈ entries := fun e => Finset.mem_toList.mpr (Finset.mem_univ e)
  have hentries_len : entries.length = 2 * qC * gC ^ k := by
    dsimp only [entries]
    rw [Finset.length_toList, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
        Fintype.card_bool, card_fin_fun]
    dsimp only [qC, gC]
    ring
  let qList : List Q := (Finset.univ : Finset Q).toList
  have hqList_len : qList.length = qC := by
    dsimp [qList, qC]; rw [Finset.length_toList, Finset.card_univ]
  let lInit : List LayerGate := mkLayer W fun i =>
    if i < qC then .const (decide ((eQ M.start).val = i))
    else if qC ≤ i ∧ i < cfgW then .const (decide ((eG M.blank).val = (i - qC) % gC))
    else .const false
  let lClearOut := mkLayer W fun i => if i = outW then .const false else LayerGate.copy i
  let allLayers := [lInit] ++ widthBuildSteps M eQ eG n S' α sched entries T ++
    [lClearOut] ++ accAcceptLayers eQ M.accept W outW qList
  let C : LayeredCircuit := ⟨n, W, allLayers, outW⟩
  have hval_init : LayerValid n W [lInit] := layerValid_mkLayer n W _ fun i _ => by
    split_ifs <;> simp [LayerGate.Valid]
  have hval_steps : ∀ t ≤ T, LayerValid n W (widthBuildSteps M eQ eG n S' α sched entries t) := by
    intro t; induction t with
    | zero => intro _; exact layerValid_nil n W
    | succ t ih =>
        intro ht
        have hwPos : ∀ j, (sched.workPos t j).toNat < S' := by
          intro j; obtain ⟨h0, h1⟩ := hsp t (by omega) j; dsimp [S']; omega
        exact layerValid_append (ih (by omega))
          (layerValid_widthStepLayers M eQ eG n S' _ _ _ hwPos entries)
  have hval_clear : LayerValid n W [lClearOut] := layerValid_mkLayer n W _ fun i hi => by
    split_ifs <;> simp [LayerGate.copy, LayerGate.Valid, hi]
  have hval_acc : LayerValid n W (accAcceptLayers eQ M.accept W outW qList) :=
    layerValid_accAcceptLayers eQ M.accept n W outW houtW (by omega) qList
  have hwf : C.WellFormed :=
    ⟨hWpos, houtW, layerValid_append (layerValid_append (layerValid_append hval_init
      (hval_steps T le_rfl)) hval_clear) hval_acc⟩
  have hW_le : C.width ≤ tmWidthConst k Q Γ * (S + 1) := by
    change qC + k * S' * gC + 3 + qC + k * gC + 1 ≤ (2 * qC + 2 * k * gC + 4) * (S + 1)
    have h1 : k * S' * gC ≤ k * gC * (S + 1) := by
      calc k * S' * gC = k * gC * S' := by ring
        _ ≤ k * gC * (S + 1) := Nat.mul_le_mul_left _ hS'le
    have h2 : k * gC ≤ k * gC * (S + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos S)
    have h3 : 2 * qC + 4 ≤ (2 * qC + 4) * (S + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos S)
    have h4 : (2 * qC + 2 * k * gC + 4) * (S + 1) =
        (2 * qC + 4) * (S + 1) + k * gC * (S + 1) + k * gC * (S + 1) := by ring
    omega
  have hD_le : C.depth ≤ tmStepDepthConst k Q Γ * (T + 1) := by
    change allLayers.length ≤ tmStepDepthConst k Q Γ * (T + 1)
    simp only [allLayers, List.length_append, List.length_singleton, widthBuildSteps_length,
      accAcceptLayers_length, hqList_len, hentries_len]
    unfold tmStepDepthConst
    have hg1 : 1 ≤ gC ^ k := Nat.one_le_pow k gC
      (Nat.pos_of_ne_zero (by have := (eG M.blank).isLt; omega))
    have hqle : qC ≤ 2 * qC * gC ^ k * (k + 4) := by nlinarith
    nlinarith
  have hSz_le : C.size ≤ tmWidthConst k Q Γ * tmStepDepthConst k Q Γ * (T + 1) * (S + 1) := by
    unfold LayeredCircuit.size
    calc C.depth * C.width
        ≤ (tmStepDepthConst k Q Γ * (T + 1)) * (tmWidthConst k Q Γ * (S + 1)) :=
          Nat.mul_le_mul hD_le hW_le
      _ = tmWidthConst k Q Γ * tmStepDepthConst k Q Γ * (T + 1) * (S + 1) := by ring
  refine ⟨C, hwf, rfl, hW_le, hD_le, hSz_le, fun x hx => ?_⟩
  have hinit_rel : WidthCfgRel eQ eG S' (evalLayer x (List.replicate W false) lInit) M.initCfg := by
    refine ⟨fun q => ?_, fun j p g hp => ?_⟩
    · dsimp only [lInit, qC, gC, cfgW]
      rw [lookup_evalLayer_mkLayer x _ W _ (eQ q).val (by have := (eQ q).isLt; omega)]
      simp only [(eQ q).isLt, ↓reduceIte, LayerGate.eval, SimTM.initCfg]
      by_cases h : M.start = q
      · subst h; simp
      · have hne : (eQ M.start).val ≠ (eQ q).val := fun hval => h (eQ.injective (Fin.ext hval))
        simp [h, hne]
    · have hlt := cfgTapeWire_lt (Fintype.card Q) (Fintype.card Γ) k S' j.val p (eG g).val
        j.isLt hp (eG g).isLt
      dsimp only [lInit, qC, gC, cfgW]
      rw [lookup_evalLayer_mkLayer x _ W _ _ (by dsimp only [W, widthSimW]; omega)]
      have hnot : ¬ cfgTapeWire (Fintype.card Q) (Fintype.card Γ) S' j.val p (eG g).val <
          Fintype.card Q := by unfold cfgTapeWire; omega
      have hge : Fintype.card Q ≤
          cfgTapeWire (Fintype.card Q) (Fintype.card Γ) S' j.val p (eG g).val := by
        unfold cfgTapeWire; omega
      have hoff : cfgTapeWire (Fintype.card Q) (Fintype.card Γ) S' j.val p (eG g).val -
          Fintype.card Q = (j.val * S' + p) * Fintype.card Γ + (eG g).val := by
        unfold cfgTapeWire; omega
      simp only [hnot, ↓reduceIte, hge, hlt, and_self, hoff, mul_add_mod_eq (eG g).isLt,
        LayerGate.eval, SimTM.initCfg]
      by_cases h : M.blank = g
      · subst h; simp
      · have hne : (eG M.blank).val ≠ (eG g).val := fun hval => h (eG.injective (Fin.ext hval))
        simp [h, hne]
  have hrun_rel : ∀ t ≤ T, WidthCfgRel eQ eG S'
      (evalLayers x ([lInit] ++ widthBuildSteps M eQ eG n S' α sched entries t)
        (List.replicate W false)) (M.run x α t) := by
    intro t; induction t with
    | zero =>
        intro _
        simp only [widthBuildSteps, List.append_nil, evalLayers]
        exact hinit_rel
    | succ t ih =>
        intro ht
        have hpos := M.followsSchedule_positions n α T sched hfol x hx t (by omega)
        have hwPos : ∀ j, (sched.workPos t j).toNat < S' := by
          intro j; obtain ⟨h0, h1⟩ := hsp t (by omega) j; dsimp [S']; omega
        have hhead : ∀ j, (M.run x α t).workHead j = ((sched.workPos t j).toNat : ℤ) := by
          intro j; rw [hpos.2.2 j]; obtain ⟨h0, _⟩ := hsp t (by omega) j; omega
        simp only [widthBuildSteps, ← List.append_assoc, evalLayers_append]
        exact evalLayers_widthStepLayers M eQ eG n S' (sched.inPos t)
          (readROTape α (sched.advPos t)) (fun j => (sched.workPos t j).toNat) hwPos x α hx
          (M.run x α t) hpos.1 (by rw [hpos.2.1]) hhead entries hall _ (ih (by omega))
  have hT_rel := hrun_rel T le_rfl
  set vT := evalLayers x ([lInit] ++ widthBuildSteps M eQ eG n S' α sched entries T)
    (List.replicate W false)
  set vC := evalLayer x vT lClearOut
  have hvC_q : ∀ q : Q, lookup vC (eQ q).val = decide ((M.run x α T).state = q) := by
    intro q
    have hq_lt : (eQ q).val < outW := by have := (eQ q).isLt; omega
    rw [lookup_evalLayer_mkLayer x vT W _ _ (by omega)]
    have hne : (eQ q).val ≠ outW := by omega
    simp [hne, hT_rel.1 q]
  have hvC_out : lookup vC outW = false := by
    rw [lookup_evalLayer_mkLayer x vT W _ outW houtW]; simp [LayerGate.eval]
  unfold LayeredCircuit.eval SimTM.accepts
  simp only [C, allLayers, evalLayers_append, evalLayers]
  change lookup (evalLayers x (accAcceptLayers eQ M.accept W outW qList) vC) outW =
    M.accept (M.run x α T).state
  rw [evalLayers_accAcceptLayers eQ M.accept W outW houtW (by omega) x (M.run x α T).state
    qList vC hvC_q, hvC_out]
  have hmem : (M.run x α T).state ∈ qList := Finset.mem_toList.mpr (Finset.mem_univ _)
  simp [hmem]

end ObliviousToWidth

/-! ## Section 2: Direction 2A — Pippenger Monotone-Phase Parallel Prefix (`REV_TIME → SIZE_DEPTH`) -/

section ReversalToDepth

variable {k : ℕ} {Q Γ : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]

private abbrev PhaseSt (k : ℕ) (Q Γ : Type) := Q × (Fin k → Γ)

private def isFreshInPhase (sched : ObliviousSchedule k) (ph : MonotonePhase k)
    (ℓ : ℕ) (j : Fin k) : Bool :=
  match ℓ with
  | 0 => true
  | ℓ' + 1 => decide (sched.workPos (ph.start + (ℓ' + 1)) j ≠ sched.workPos (ph.start + ℓ') j)

private theorem monotone_phase_fresh_no_earlier_visit (sched : ObliviousSchedule k)
    (ph : MonotonePhase k) (hph : ph.ValidFor sched) (ℓ : ℕ) (hℓ : ℓ < ph.len) (j : Fin k)
    (hfresh : isFreshInPhase sched ph ℓ j = true) :
    ∀ u < ℓ, sched.workPos (ph.start + u) j ≠ sched.workPos (ph.start + ℓ) j := by
  intro u hu heq
  cases ℓ with
  | zero => omega
  | succ ℓ' =>
      have hneq : sched.workPos (ph.start + (ℓ' + 1)) j ≠ sched.workPos (ph.start + ℓ') j := by
        simpa [isFreshInPhase] using hfresh
      have hmid := monotone_phase_no_revisit sched ph hph j
        (t₁ := ph.start + u) (t₂ := ph.start + (ℓ' + 1)) (u := ph.start + ℓ')
        (by omega) (by omega) (by omega) (by omega) heq
      exact hneq (heq.symm.trans hmid.symm)

private def phaseStepMap (M : SimTM k Q Γ) (sched : ObliviousSchedule k) (ph : MonotonePhase k)
    (ℓ : ℕ) (initSyms : Fin k → Γ) (inSym advSym : Option Bool) :
    PhaseSt k Q Γ → PhaseSt k Q Γ :=
  fun ⟨q, prevW⟩ =>
    let scanned : Fin k → Γ := fun j => if isFreshInPhase sched ph ℓ j then initSyms j else prevW j
    let tr := M.δ q inSym advSym scanned
    ⟨tr.1, tr.2.2.2.1⟩

private def lastVisitBefore (sched : ObliviousSchedule k) (ph : MonotonePhase k)
    (j : Fin k) (p : ℤ) : ℕ → Option ℕ
  | 0 => none
  | lim + 1 =>
      if sched.workPos (ph.start + lim) j = p then some lim
      else lastVisitBefore sched ph j p lim

private theorem lastVisitBefore_some_lt (sched : ObliviousSchedule k) (ph : MonotonePhase k)
    (j : Fin k) (p : ℤ) :
    ∀ k₀ u, lastVisitBefore sched ph j p k₀ = some u → u < k₀
  | 0, _, h => by cases h
  | k₀ + 1, u, h => by
      simp only [lastVisitBefore] at h
      split_ifs at h with hEq
      · injection h with hu; omega
      · have := lastVisitBefore_some_lt sched ph j p k₀ u h; omega

omit [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ] in
private theorem monotone_phase_prefix_sim (M : SimTM k Q Γ) (n T : ℕ) (x α : Word)
    (hx : x.length = n) (sched : ObliviousSchedule k) (hfol : M.FollowsSchedule n α T sched)
    (ph : MonotonePhase k) (hph : ph.ValidFor sched) (hbound : ph.start + ph.len ≤ T) :
    let c0 := M.run x α ph.start
    let F : ℕ → PhaseSt k Q Γ → PhaseSt k Q Γ := fun ℓ =>
      phaseStepMap M sched ph ℓ
        (fun j => c0.workTape j (sched.workPos (ph.start + ℓ) j))
        (readROTape x (sched.inPos (ph.start + ℓ)))
        (readROTape α (sched.advPos (ph.start + ℓ)))
    let σ0 : PhaseSt k Q Γ := ⟨c0.state, fun _ => M.blank⟩
    ∀ ℓ ≤ ph.len,
      (M.run x α (ph.start + ℓ)).state = (compInterval F 0 ℓ σ0).1 ∧
      (∀ (j : Fin k) (p : ℤ),
        (M.run x α (ph.start + ℓ)).workTape j p =
          match lastVisitBefore sched ph j p ℓ with
          | none => c0.workTape j p
          | some u => (compInterval F 0 (u + 1) σ0).2 j) := by
  intro c0 F σ0 ℓ
  induction ℓ with
  | zero => intro _; exact ⟨rfl, fun _ _ => rfl⟩
  | succ ℓ ih =>
      intro hle
      obtain ⟨hst, htp⟩ := ih (by omega)
      have hpos := M.followsSchedule_positions n α T sched hfol x hx (ph.start + ℓ) (by omega)
      have hscan : SimTM.scannedWork (M.run x α (ph.start + ℓ)) =
          fun j => if isFreshInPhase sched ph ℓ j then
            c0.workTape j (sched.workPos (ph.start + ℓ) j)
          else (compInterval F 0 ℓ σ0).2 j := by
        funext j
        simp only [SimTM.scannedWork, hpos.2.2 j, htp j _]
        cases hfr : isFreshInPhase sched ph ℓ j with
        | true =>
            have hno := monotone_phase_fresh_no_earlier_visit sched ph hph ℓ (by omega) j hfr
            have hlv : lastVisitBefore sched ph j (sched.workPos (ph.start + ℓ) j) ℓ = none := by
              suffices h : ∀ (m : ℕ) (p : ℤ), (∀ u < m, sched.workPos (ph.start + u) j ≠ p) →
                  lastVisitBefore sched ph j p m = none from h ℓ _ hno
              intro m; induction m with
              | zero => intro _ _; rfl
              | succ m ih' =>
                  intro p hp
                  simp only [lastVisitBefore, hp m (by omega), ↓reduceIte]
                  exact ih' p (fun u hu => hp u (by omega))
            simp [hlv]
        | false =>
            cases ℓ with
            | zero => simp [isFreshInPhase] at hfr
            | succ ℓ' =>
                have heq : sched.workPos (ph.start + (ℓ' + 1)) j =
                    sched.workPos (ph.start + ℓ') j := by simpa [isFreshInPhase] using hfr
                simp [lastVisitBefore, heq.symm]
      have hstep_eq : M.run x α (ph.start + (ℓ + 1)) = M.step x α (M.run x α (ph.start + ℓ)) := by
        rw [← Nat.add_assoc]; rfl
      rw [hstep_eq]
      refine ⟨?_, fun j p => ?_⟩
      · simp only [SimTM.step, hst, hpos.1, hpos.2.1, hscan, compInterval, Nat.zero_add, F,
          phaseStepMap]
      · simp only [SimTM.step, hst, hpos.1, hpos.2.1, hpos.2.2 j, hscan, lastVisitBefore]
        by_cases hp : sched.workPos (ph.start + ℓ) j = p
        · subst hp; simp [Function.update_self, compInterval, F, phaseStepMap]
        · simp only [hp, ↓reduceIte, Function.update_of_ne (Ne.symm hp)]
          exact htp j p

private theorem posOf_abs_le (f : ℕ → Dir) :
    ∀ t : ℕ, -(t : ℤ) ≤ ObliviousSchedule.posOf f t ∧ ObliviousSchedule.posOf f t ≤ (t : ℤ)
  | 0 => by simp [ObliviousSchedule.posOf]
  | t + 1 => by
      obtain ⟨h1, h2⟩ := posOf_abs_le f t
      simp only [ObliviousSchedule.posOf]
      cases f t <;> simp [Dir.toInt] <;> omega

/-- Finite phase-state cardinality `|Q| · |Γ|^k`. -/
private def revM (k : ℕ) (Q Γ : Type) [Fintype Q] [Fintype Γ] : ℕ :=
  Fintype.card Q * Fintype.card Γ ^ k

/-- Active slot count `max T 1` for a `T`-step computation. -/
private def revL (T : ℕ) : ℕ := max T 1

/-- Configuration wire width `|Q| + k · (2 T + 1) · |Γ|` for shifted tape window `[-T, T]`. -/
private def revCfgW (k : ℕ) (Q Γ : Type) [Fintype Q] [Fintype Γ] (T : ℕ) : ℕ :=
  Fintype.card Q + k * (2 * T + 1) * Fintype.card Γ

/-- Matrix-block wire count `revL T * revM * revM`. -/
private def revMatSz (k : ℕ) (Q Γ : Type) [Fintype Q] [Fintype Γ] (T : ℕ) : ℕ :=
  revL T * revM k Q Γ * revM k Q Γ

/-- State-vector-block wire count `revL T * revM`. -/
private def revStSz (k : ℕ) (Q Γ : Type) [Fintype Q] [Fintype Γ] (T : ℕ) : ℕ :=
  revL T * revM k Q Γ

/-- Uniform layer width for the `R`-reversal parallel-prefix compiler. -/
def revSimW (k : ℕ) (Q Γ : Type) [Fintype Q] [Fintype Γ] (T : ℕ) : ℕ :=
  revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T + revCfgW k Q Γ T + 1

/-- Depth constant for `obliviousRevTM_to_layeredCircuit_sizeDepth`. -/
def revDepthConst (k : ℕ) (Q Γ : Type) [Fintype Q] [Fintype Γ] : ℕ :=
  2 * Fintype.card Γ ^ k * (k + 4) + (2 * revM k Q Γ + 2) + 3 * Fintype.card Q +
    2 * revM k Q Γ + 12

/-- Size constant for `obliviousRevTM_to_layeredCircuit_sizeDepth`. -/
def revSizeConst (k : ℕ) (Q Γ : Type) [Fintype Q] [Fintype Γ] : ℕ :=
  revDepthConst k Q Γ *
    (2 * Fintype.card Q + 6 * k * Fintype.card Γ + 3 * revM k Q Γ * revM k Q Γ + revM k Q Γ + 5)

private def shiftedCell (T : ℕ) (p : ℤ) : ℕ := (p + (T : ℤ)).toNat

private theorem shiftedCell_lt (sched : ObliviousSchedule k) (T t : ℕ) (ht : t ≤ T) (j : Fin k) :
    shiftedCell T (sched.workPos t j) < 2 * T + 1 := by
  obtain ⟨h1, h2⟩ := posOf_abs_le (fun u => sched.workDir u j) t
  change ((ObliviousSchedule.posOf (fun u => sched.workDir u j) t) + (T : ℤ)).toNat < 2 * T + 1
  omega

private def RevCfgRel (eQ : Q ≃ Fin (Fintype.card Q)) (eG : Γ ≃ Fin (Fintype.card Γ))
    (T : ℕ) (v : List Bool) (c : SimCfg k Q Γ) : Prop :=
  (∀ q : Q, lookup v (eQ q).val = decide (c.state = q)) ∧
  (∀ (j : Fin k) (idx : ℕ) (g : Γ), idx < 2 * T + 1 →
    lookup v (cfgTapeWire (Fintype.card Q) (Fintype.card Γ) (2 * T + 1) j.val idx (eG g).val) =
      decide (c.workTape j ((idx : ℤ) - (T : ℤ)) = g))

omit [DecidableEq Q] [DecidableEq Γ] in
private theorem revCfgWire_lt (T : ℕ) (j : Fin k) (idx : ℕ) (hidx : idx < 2 * T + 1)
    (eG : Γ ≃ Fin (Fintype.card Γ)) (g : Γ) :
    cfgTapeWire (Fintype.card Q) (Fintype.card Γ) (2 * T + 1) j.val idx (eG g).val <
      revCfgW k Q Γ T :=
  cfgTapeWire_lt (Fintype.card Q) (Fintype.card Γ) k (2 * T + 1) j.val idx (eG g).val
    j.isLt hidx (eG g).isLt

private def revInitEntry (M : SimTM k Q Γ) (eG : Γ ≃ Fin (Fintype.card Γ))
    (eS : PhaseSt k Q Γ ≃ Fin (revM k Q Γ))
    (n T : ℕ) (α : Word) (sched : ObliviousSchedule k) (ph : MonotonePhase k)
    (tup : Bool × (Fin k → Γ)) : List (List LayerGate) :=
  let cfgW := revCfgW k Q Γ T
  let L := revL T
  let m := revM k Q Γ
  let sz := revMatSz k Q Γ T
  let W := revSimW k Q Γ T
  let conds : ℕ → Fin (k + 1) → ℕ := fun ℓ r =>
    if ℓ < ph.len then
      if hr : r.val < k then
        cfgTapeWire (Fintype.card Q) (Fintype.card Γ) (2 * T + 1) r.val
          (shiftedCell T (sched.workPos (ph.start + ℓ) ⟨r.val, hr⟩)) (eG (tup.2 ⟨r.val, hr⟩)).val
      else if tup.1 then cfgW + ℓ else cfgW + L + ℓ
    else 0
  let lOrMat := mkLayer W fun i =>
    if cfgW + 3 * L ≤ i ∧ i < cfgW + 3 * L + sz then
      let off := i - (cfgW + 3 * L)
      let b := off % m
      let q := off / m
      let a := q % m
      let ℓ := q / m
      if hm : a < m ∧ b < m then
        if ℓ < ph.len then
          let p := sched.inPos (ph.start + ℓ)
          let inOpt : Option Bool := if 0 ≤ p ∧ p.toNat < n then some tup.1 else none
          let advSym := readROTape α (sched.advPos (ph.start + ℓ))
          let fn := phaseStepMap M sched ph ℓ tup.2 inOpt advSym
          if (eS (fn (eS.symm ⟨a, hm.1⟩))).val = b then .gate BinOp.or i (cfgW + 2 * L + ℓ)
          else LayerGate.copy i
        else LayerGate.copy i
      else LayerGate.copy i
    else LayerGate.copy i
  parAndAll W (cfgW + 2 * L) L (k + 1) conds ++ [lOrMat]

private def revApplyQ (M : SimTM k Q Γ) (eQ : Q ≃ Fin (Fintype.card Q))
    (eS : PhaseSt k Q Γ ≃ Fin (revM k Q Γ)) (T : ℕ) (q : Q) : List (List LayerGate) :=
  let cfgW := revCfgW k Q Γ T
  let L := revL T
  let m := revM k Q Γ
  let sz := revMatSz k Q Γ T
  let stSz := revStSz k Q Γ T
  let W := revSimW k Q Γ T
  let a0 := (eS ⟨q, fun _ => M.blank⟩).val
  let lAnd := mkLayer W fun i =>
    if cfgW + 3 * L + sz ≤ i ∧ i < cfgW + 3 * L + sz + stSz then
      let off := i - (cfgW + 3 * L + sz)
      .gate BinOp.and (eQ q).val (matWire (cfgW + 3 * L) m (off / m) a0 (off % m))
    else LayerGate.copy i
  let lOr := mkLayer W fun i =>
    if cfgW + 3 * L + 3 * sz ≤ i ∧ i < cfgW + 3 * L + 3 * sz + stSz then
      .gate BinOp.or i (cfgW + 3 * L + sz + (i - (cfgW + 3 * L + 3 * sz)))
    else LayerGate.copy i
  [lAnd, lOr]

private def revReconLoop (eQ : Q ≃ Fin (Fintype.card Q)) (eG : Γ ≃ Fin (Fintype.card Γ))
    (eS : PhaseSt k Q Γ ≃ Fin (revM k Q Γ))
    (T : ℕ) (sched : ObliviousSchedule k) (ph : MonotonePhase k) : ℕ → List (List LayerGate)
  | 0 => []
  | lim + 1 =>
      let cfgW := revCfgW k Q Γ T
      let L := revL T
      let m := revM k Q Γ
      let sz := revMatSz k Q Γ T
      let stSz := revStSz k Q Γ T
      let stBase := cfgW + 3 * L + 3 * sz
      let newCfgBase := stBase + stSz
      let W := revSimW k Q Γ T
      revReconLoop eQ eG eS T sched ph lim ++
        [mkLayer W fun i =>
          if newCfgBase ≤ i ∧ i < newCfgBase + cfgW then
            let dst := i - newCfgBase
            if hlim : lim < m then
              let stVal := eS.symm ⟨lim, hlim⟩
              if dst < Fintype.card Q then
                if (eQ stVal.1).val = dst then
                  .gate BinOp.or i (stBase + (ph.len - 1) * m + lim)
                else LayerGate.copy i
              else
                let off := dst - Fintype.card Q
                let g := off % Fintype.card Γ
                let q := off / Fintype.card Γ
                if hj : q / (2 * T + 1) < k then
                  match lastVisitBefore sched ph ⟨q / (2 * T + 1), hj⟩
                      (((q % (2 * T + 1) : ℕ) : ℤ) - (T : ℤ)) ph.len with
                  | none => if lim = 0 then LayerGate.copy dst else LayerGate.copy i
                  | some u =>
                      if (eG (stVal.2 ⟨q / (2 * T + 1), hj⟩)).val = g then
                        .gate BinOp.or i (stBase + u * m + lim)
                      else LayerGate.copy i
                else LayerGate.copy i
            else LayerGate.copy i
          else LayerGate.copy i]

private def compilePhaseLayers (M : SimTM k Q Γ) (eQ : Q ≃ Fin (Fintype.card Q))
    (eG : Γ ≃ Fin (Fintype.card Γ)) (eS : PhaseSt k Q Γ ≃ Fin (revM k Q Γ))
    (n T : ℕ) (α : Word) (sched : ObliviousSchedule k) (ph : MonotonePhase k)
    (tupList : List (Bool × (Fin k → Γ))) (qList : List Q) : List (List LayerGate) :=
  if ph.len = 0 then []
  else
    let cfgW := revCfgW k Q Γ T
    let L := revL T
    let m := revM k Q Γ
    let sz := revMatSz k Q Γ T
    let stSz := revStSz k Q Γ T
    let matBase := cfgW + 3 * L
    let prodBase := matBase + sz
    let accBase := prodBase + sz
    let stBase := cfgW + 3 * L + 3 * sz
    let newCfgBase := stBase + stSz
    let W := revSimW k Q Γ T
    let lPrep1 := mkLayer W fun i =>
      if cfgW ≤ i ∧ i < cfgW + L then
        let ℓ := i - cfgW
        if ℓ < ph.len then
          let p := sched.inPos (ph.start + ℓ)
          if 0 ≤ p ∧ p.toNat < n then .input p.toNat else .const false
        else .const false
      else if matBase ≤ i ∧ i < matBase + sz then .const false
      else if stBase ≤ i ∧ i < stBase + stSz then .const false
      else LayerGate.copy i
    let lPrep2 := mkLayer W fun i =>
      if cfgW + L ≤ i ∧ i < cfgW + 2 * L then
        let ℓ := i - (cfgW + L)
        if ℓ < ph.len then
          let p := sched.inPos (ph.start + ℓ)
          if 0 ≤ p ∧ p.toNat < n then .gate BinOp.notFst (cfgW + ℓ) (cfgW + ℓ)
          else .const true
        else .const true
      else LayerGate.copy i
    let lClearNew := mkLayer W fun i =>
      if newCfgBase ≤ i ∧ i < newCfgBase + cfgW then .const false else LayerGate.copy i
    let lCommitCfg := mkLayer W fun i =>
      if i < cfgW then LayerGate.copy (newCfgBase + i) else LayerGate.copy i
    [lPrep1, lPrep2] ++
      tupList.flatMap (revInitEntry M eG eS n T α sched ph) ++
      ksFullLayers W matBase prodBase accBase L m (Nat.log 2 ph.len + 1) ++
      qList.flatMap (revApplyQ M eQ eS T) ++
      [lClearNew] ++
      revReconLoop eQ eG eS T sched ph m ++
      [lCommitCfg]

omit [DecidableEq Q] [DecidableEq Γ] in
private theorem revInitEntry_length (M : SimTM k Q Γ) (eG : Γ ≃ Fin (Fintype.card Γ))
    (eS : PhaseSt k Q Γ ≃ Fin (revM k Q Γ))
    (n T : ℕ) (α : Word) (sched : ObliviousSchedule k) (ph : MonotonePhase k)
    (tup : Bool × (Fin k → Γ)) :
    (revInitEntry M eG eS n T α sched ph tup).length = k + 3 := by
  simp [revInitEntry, parAndAll_length]

omit [DecidableEq Q] [DecidableEq Γ] in
private theorem revApplyQ_length (M : SimTM k Q Γ) (eQ : Q ≃ Fin (Fintype.card Q))
    (eS : PhaseSt k Q Γ ≃ Fin (revM k Q Γ)) (T : ℕ) (q : Q) :
    (revApplyQ M eQ eS T q).length = 2 := rfl

omit [DecidableEq Q] [DecidableEq Γ] in
private theorem revReconLoop_length (eQ : Q ≃ Fin (Fintype.card Q)) (eG : Γ ≃ Fin (Fintype.card Γ))
    (eS : PhaseSt k Q Γ ≃ Fin (revM k Q Γ))
    (T : ℕ) (sched : ObliviousSchedule k) (ph : MonotonePhase k) :
    ∀ lim, (revReconLoop eQ eG eS T sched ph lim).length = lim
  | 0 => rfl
  | lim + 1 => by simp [revReconLoop, revReconLoop_length _ _ _ _ _ _ lim]

omit [DecidableEq Q] [DecidableEq Γ] in
private theorem layerValid_compilePhaseLayers (M : SimTM k Q Γ) (eQ : Q ≃ Fin (Fintype.card Q))
    (eG : Γ ≃ Fin (Fintype.card Γ)) (eS : PhaseSt k Q Γ ≃ Fin (revM k Q Γ))
    (n T : ℕ) (α : Word) (sched : ObliviousSchedule k) (ph : MonotonePhase k)
    (hbound : ph.start + ph.len ≤ T)
    (tupList : List (Bool × (Fin k → Γ))) (qList : List Q) :
    LayerValid n (revSimW k Q Γ T)
      (compilePhaseLayers M eQ eG eS n T α sched ph tupList qList) := by
  unfold compilePhaseLayers
  split_ifs with h0
  · exact layerValid_nil n _
  · have hqPos : 0 < Fintype.card Q := Nat.pos_of_ne_zero (by have := (eQ M.start).isLt; omega)
    have hgPos : 0 < Fintype.card Γ := Nat.pos_of_ne_zero (by have := (eG M.blank).isLt; omega)
    have hmPos : 0 < revM k Q Γ := Nat.mul_pos hqPos (Nat.pow_pos hgPos)
    have hphL : ph.len ≤ revL T := by unfold revL; omega
    have hWdef : revSimW k Q Γ T =
        revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T +
          revCfgW k Q Γ T + 1 := rfl
    have hSzDef : revMatSz k Q Γ T = revL T * revM k Q Γ * revM k Q Γ := rfl
    have hStDef : revStSz k Q Γ T = revL T * revM k Q Γ := rfl
    have hqLeCfg : Fintype.card Q ≤ revCfgW k Q Γ T := by unfold revCfgW; omega
    have hinit : LayerValid n (revSimW k Q Γ T)
        (tupList.flatMap (revInitEntry M eG eS n T α sched ph)) := by
      intro l hl
      simp only [List.mem_flatMap] at hl
      obtain ⟨tup, _, hl'⟩ := hl
      unfold revInitEntry at hl'
      refine (layerValid_append
        (layerValid_parAndAll n (revSimW k Q Γ T) (revCfgW k Q Γ T + 2 * revL T) (revL T) (k + 1) _
          fun ℓ hℓ r => ?_)
        (layerValid_mkLayer n (revSimW k Q Γ T) _ fun i hi => ?_)) l hl'
      · split_ifs with hℓp hr hb
        · have hsc := shiftedCell_lt sched T (ph.start + ℓ) (by omega) ⟨r.val, hr⟩
          have hcw := revCfgWire_lt (k := k) (Q := Q) (Γ := Γ) T ⟨r.val, hr⟩ _ hsc eG
            (tup.2 ⟨r.val, hr⟩)
          dsimp only at hcw; omega
        · omega
        · omega
        · omega
      · dsimp only
        split_ifs
        all_goals (simp only [LayerGate.copy, LayerGate.Valid]; omega)
    have hks := layerValid_ksFullLayers n (revSimW k Q Γ T)
      (revCfgW k Q Γ T + 3 * revL T)
      (revCfgW k Q Γ T + 3 * revL T + revMatSz k Q Γ T)
      (revCfgW k Q Γ T + 3 * revL T + revMatSz k Q Γ T + revMatSz k Q Γ T)
      (revL T) (revM k Q Γ) (Nat.log 2 ph.len + 1) hmPos
      (by rw [← hSzDef]; omega) (by rw [← hSzDef]; omega) (by rw [← hSzDef]; omega)
    have happ : LayerValid n (revSimW k Q Γ T) (qList.flatMap (revApplyQ M eQ eS T)) := by
      intro l hl
      simp only [List.mem_flatMap] at hl
      obtain ⟨q, _, hl'⟩ := hl
      unfold revApplyQ at hl'
      refine (layerValid_append (layerValid_mkLayer n (revSimW k Q Γ T) _ fun i hi => ?_)
        (layerValid_mkLayer n (revSimW k Q Γ T) _ fun i hi => ?_)) l hl'
      · dsimp only
        split_ifs with hreg
        · have hℓ : (i - (revCfgW k Q Γ T + 3 * revL T + revMatSz k Q Γ T)) / revM k Q Γ <
              revL T := (Nat.div_lt_iff_lt_mul hmPos).mpr (by rw [← hStDef]; omega)
          have hb : (i - (revCfgW k Q Γ T + 3 * revL T + revMatSz k Q Γ T)) % revM k Q Γ <
              revM k Q Γ := Nat.mod_lt _ hmPos
          have hmw := matWire_lt (revCfgW k Q Γ T + 3 * revL T) (revL T) (revM k Q Γ) _ _ _ hℓ
            (eS ⟨q, fun _ => M.blank⟩).isLt hb
          have hqlt := (eQ q).isLt
          simp only [LayerGate.Valid]; rw [← hSzDef] at hmw; omega
        · simp [LayerGate.copy, LayerGate.Valid, hi]
      · split_ifs with hreg
        · simp only [LayerGate.Valid]; omega
        · simp [LayerGate.copy, LayerGate.Valid, hi]
    have hrec : ∀ lim ≤ revM k Q Γ,
        LayerValid n (revSimW k Q Γ T) (revReconLoop eQ eG eS T sched ph lim) := by
      intro lim; induction lim with
      | zero => intro _; exact layerValid_nil n _
      | succ lim ih =>
          intro hle
          unfold revReconLoop
          refine layerValid_append (ih (by omega)) (layerValid_mkLayer n (revSimW k Q Γ T) _
            fun i hi => ?_)
          dsimp only
          split_ifs with hreg hlim hdst hqeq hj
          · have hstlt : (ph.len - 1) * revM k Q Γ + lim < revStSz k Q Γ T := by
              rw [hStDef]
              have : (ph.len - 1 + 1) * revM k Q Γ ≤ revL T * revM k Q Γ :=
                Nat.mul_le_mul_right (revM k Q Γ) (by omega)
              nlinarith
            simp only [LayerGate.Valid]; omega
          · simp only [LayerGate.copy, LayerGate.Valid]; omega
          · cases hlv : lastVisitBefore sched ph
              ⟨(i - (revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T) -
                Fintype.card Q) / Fintype.card Γ / (2 * T + 1), hj⟩
              ((((i - (revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T) -
                Fintype.card Q) / Fintype.card Γ % (2 * T + 1) : ℕ) : ℤ) - (T : ℤ)) ph.len with
            | none => dsimp only; simp only [LayerGate.copy, LayerGate.Valid]; omega
            | some u =>
                have hu := lastVisitBefore_some_lt sched ph _ _ ph.len u hlv
                dsimp only
                have hstlt : u * revM k Q Γ + lim < revStSz k Q Γ T := by
                  rw [hStDef]
                  have : (u + 1) * revM k Q Γ ≤ revL T * revM k Q Γ :=
                    Nat.mul_le_mul_right (revM k Q Γ) (by omega)
                  nlinarith
                simp only [LayerGate.Valid]; omega
          · cases hlv : lastVisitBefore sched ph
              ⟨(i - (revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T) -
                Fintype.card Q) / Fintype.card Γ / (2 * T + 1), hj⟩
              ((((i - (revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T) -
                Fintype.card Q) / Fintype.card Γ % (2 * T + 1) : ℕ) : ℤ) - (T : ℤ)) ph.len with
            | none => dsimp only; simp only [LayerGate.copy, LayerGate.Valid]; omega
            | some _ => dsimp only; simp only [LayerGate.copy, LayerGate.Valid]; omega
          · cases hlv : lastVisitBefore sched ph
              ⟨(i - (revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T) -
                Fintype.card Q) / Fintype.card Γ / (2 * T + 1), hj⟩
              ((((i - (revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T) -
                Fintype.card Q) / Fintype.card Γ % (2 * T + 1) : ℕ) : ℤ) - (T : ℤ)) ph.len with
            | none => dsimp only; simp only [LayerGate.copy, LayerGate.Valid]; omega
            | some u =>
                have hu := lastVisitBefore_some_lt sched ph _ _ ph.len u hlv
                dsimp only
                have hstlt : u * revM k Q Γ + lim < revStSz k Q Γ T := by
                  rw [hStDef]
                  have : (u + 1) * revM k Q Γ ≤ revL T * revM k Q Γ :=
                    Nat.mul_le_mul_right (revM k Q Γ) (by omega)
                  nlinarith
                simp only [LayerGate.Valid]; omega
          · cases hlv : lastVisitBefore sched ph
              ⟨(i - (revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T) -
                Fintype.card Q) / Fintype.card Γ / (2 * T + 1), hj⟩
              ((((i - (revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T) -
                Fintype.card Q) / Fintype.card Γ % (2 * T + 1) : ℕ) : ℤ) - (T : ℤ)) ph.len with
            | none => dsimp only; simp only [LayerGate.copy, LayerGate.Valid]; omega
            | some _ => dsimp only; simp only [LayerGate.copy, LayerGate.Valid]; omega
          · simp only [LayerGate.copy, LayerGate.Valid]; omega
          · simp only [LayerGate.copy, LayerGate.Valid]; omega
          · simp only [LayerGate.copy, LayerGate.Valid]; omega
    dsimp only
    refine layerValid_append (layerValid_append (layerValid_append (layerValid_append
      (layerValid_append (layerValid_append (layerValid_append
        (layerValid_mkLayer n _ _ fun i hi => ?_)
        (layerValid_mkLayer n _ _ fun i hi => ?_))
        hinit) hks) happ)
      (layerValid_mkLayer n _ _ fun i hi => ?_))
      (hrec (revM k Q Γ) le_rfl))
      (layerValid_mkLayer n _ _ fun i hi => ?_)
    · split_ifs with h1 h2 h3
      · exact h3.2
      · simp [LayerGate.Valid]
      · simp [LayerGate.Valid]
      · simp [LayerGate.Valid]
      · simp [LayerGate.Valid]
      · simp [LayerGate.copy, LayerGate.Valid, hi]
    · split_ifs with h1 h2 h3
      · simp only [LayerGate.Valid]; omega
      · simp [LayerGate.Valid]
      · simp [LayerGate.Valid]
      · simp [LayerGate.copy, LayerGate.Valid, hi]
    · split_ifs <;> simp [LayerGate.copy, LayerGate.Valid, hi]
    · split_ifs
      · simp only [LayerGate.copy, LayerGate.Valid]; omega
      · simp [LayerGate.copy, LayerGate.Valid, hi]

private theorem evalLayers_revInitList (M : SimTM k Q Γ) (eQ : Q ≃ Fin (Fintype.card Q))
    (eG : Γ ≃ Fin (Fintype.card Γ)) (eS : PhaseSt k Q Γ ≃ Fin (revM k Q Γ))
    (n T : ℕ) (x α : Word) (hx : x.length = n) (sched : ObliviousSchedule k)
    (ph : MonotonePhase k) (hbound : ph.start + ph.len ≤ T)
    (prev : List Bool) (hrel : RevCfgRel eQ eG T prev (M.run x α ph.start))
    (ts : List (Bool × (Fin k → Γ))) (v : List Bool)
    (hvc : ∀ i < revCfgW k Q Γ T, lookup v i = lookup prev i)
    (hvT : ∀ ℓ < ph.len, lookup v (revCfgW k Q Γ T + ℓ) =
      if 0 ≤ sched.inPos (ph.start + ℓ) ∧ (sched.inPos (ph.start + ℓ)).toNat < n
      then lookup x (sched.inPos (ph.start + ℓ)).toNat else false)
    (hvF : ∀ ℓ < ph.len, lookup v (revCfgW k Q Γ T + revL T + ℓ) =
      if 0 ≤ sched.inPos (ph.start + ℓ) ∧ (sched.inPos (ph.start + ℓ)).toNat < n
      then !lookup x (sched.inPos (ph.start + ℓ)).toNat else true) :
    let c0 := M.run x α ph.start
    let F_fin : ℕ → Fin (revM k Q Γ) → Fin (revM k Q Γ) := fun ℓ a =>
      eS (phaseStepMap M sched ph ℓ (fun j => c0.workTape j (sched.workPos (ph.start + ℓ) j))
        (readROTape x (sched.inPos (ph.start + ℓ)))
        (readROTape α (sched.advPos (ph.start + ℓ))) (eS.symm a))
    let out := evalLayers x (ts.flatMap (revInitEntry M eG eS n T α sched ph)) v
    (∀ i < revCfgW k Q Γ T, lookup out i = lookup prev i) ∧
    (∀ i, revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T ≤ i →
      i < revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T →
      lookup out i = lookup v i) ∧
    ∀ (ℓ : ℕ) (a b : Fin (revM k Q Γ)), ℓ < ph.len →
      let tupActual : Bool × (Fin k → Γ) :=
        (if 0 ≤ sched.inPos (ph.start + ℓ) ∧ (sched.inPos (ph.start + ℓ)).toNat < n
          then lookup x (sched.inPos (ph.start + ℓ)).toNat else false,
         fun j => c0.workTape j (sched.workPos (ph.start + ℓ) j))
      lookup out (matWire (revCfgW k Q Γ T + 3 * revL T) (revM k Q Γ) ℓ a.val b.val) =
        (lookup v (matWire (revCfgW k Q Γ T + 3 * revL T) (revM k Q Γ) ℓ a.val b.val) ||
          (decide (tupActual ∈ ts) && decide (F_fin ℓ a = b))) := by
  have hqPos : 0 < Fintype.card Q := Nat.pos_of_ne_zero (by have := (eQ M.start).isLt; omega)
  have hgPos : 0 < Fintype.card Γ := Nat.pos_of_ne_zero (by have := (eG M.blank).isLt; omega)
  have hmPos : 0 < revM k Q Γ := Nat.mul_pos hqPos (Nat.pow_pos hgPos)
  have hphL : ph.len ≤ revL T := by unfold revL; omega
  have hWdef : revSimW k Q Γ T =
      revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T +
        revCfgW k Q Γ T + 1 := rfl
  have hSzDef : revMatSz k Q Γ T = revL T * revM k Q Γ * revM k Q Γ := rfl
  set c0 := M.run x α ph.start
  let F_fin : ℕ → Fin (revM k Q Γ) → Fin (revM k Q Γ) := fun ℓ a =>
    eS (phaseStepMap M sched ph ℓ (fun j => c0.workTape j (sched.workPos (ph.start + ℓ) j))
      (readROTape x (sched.inPos (ph.start + ℓ)))
      (readROTape α (sched.advPos (ph.start + ℓ))) (eS.symm a))
  induction ts generalizing v with
  | nil => exact ⟨hvc, fun _ _ _ => rfl, fun _ _ _ _ => by simp [evalLayers]⟩
  | cons tup ts ih =>
      rcases tup with ⟨bIn, syms⟩
      simp only [List.flatMap_cons, evalLayers_append]
      let conds : ℕ → Fin (k + 1) → ℕ := fun ℓ r =>
        if ℓ < ph.len then
          if hr : r.val < k then
            cfgTapeWire (Fintype.card Q) (Fintype.card Γ) (2 * T + 1) r.val
              (shiftedCell T (sched.workPos (ph.start + ℓ) ⟨r.val, hr⟩))
              (eG (syms ⟨r.val, hr⟩)).val
          else if bIn then revCfgW k Q Γ T + ℓ else revCfgW k Q Γ T + revL T + ℓ
        else 0
      have hdisj : ∀ ℓ < revL T, ∀ r : Fin (k + 1),
          conds ℓ r < revCfgW k Q Γ T + 2 * revL T := by
        intro ℓ hℓ r; dsimp only [conds]
        split_ifs with hℓp hr hb
        · have hsc := shiftedCell_lt sched T (ph.start + ℓ) (by omega) ⟨r.val, hr⟩
          have hcw := revCfgWire_lt (k := k) (Q := Q) (Γ := Γ) T ⟨r.val, hr⟩ _ hsc eG
            (syms ⟨r.val, hr⟩)
          dsimp only at hcw; omega
        · omega
        · omega
        · omega
      obtain ⟨hp_out, hp_in⟩ := evalLayers_parAndAll x (revSimW k Q Γ T)
        (revCfgW k Q Γ T + 2 * revL T) (revL T) (k + 1) conds (by omega) hdisj v
      set mid := evalLayers x
        (parAndAll (revSimW k Q Γ T) (revCfgW k Q Γ T + 2 * revL T) (revL T) (k + 1) conds) v
      have hmatch_eq : ∀ ℓ < ph.len, lookup mid (revCfgW k Q Γ T + 2 * revL T + ℓ) =
          decide ((if 0 ≤ sched.inPos (ph.start + ℓ) ∧ (sched.inPos (ph.start + ℓ)).toNat < n
              then lookup x (sched.inPos (ph.start + ℓ)).toNat else false,
            fun j => c0.workTape j (sched.workPos (ph.start + ℓ) j)) = (bIn, syms)) := by
        intro ℓ hℓ
        rw [hp_in ℓ (by omega)]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, conds, hℓ, ↓reduceIte, Prod.mk.injEq, funext_iff]
        constructor
        · intro hall
          refine ⟨?_, fun j => ?_⟩
          · have hk := hall ⟨k, Nat.lt_succ_self k⟩
            simp only [lt_irrefl, ↓reduceDIte] at hk
            cases bIn with
            | true => simp only [↓reduceIte, hvT ℓ hℓ] at hk; exact hk
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, hvF ℓ hℓ] at hk
                split_ifs at hk <;> simp_all
          · have hj := hall ⟨j.val, by omega⟩
            simp only [j.isLt, ↓reduceDIte, Fin.eta] at hj
            have hsc := shiftedCell_lt sched T (ph.start + ℓ) (by omega) j
            have hcw := revCfgWire_lt (k := k) (Q := Q) (Γ := Γ) T j _ hsc eG (syms j)
            rw [hvc _ hcw, hrel.2 j _ (syms j) hsc] at hj
            have hsh : ((shiftedCell T (sched.workPos (ph.start + ℓ) j) : ℤ) - (T : ℤ)) =
                sched.workPos (ph.start + ℓ) j := by
              obtain ⟨h1, _⟩ := posOf_abs_le (fun u => sched.workDir u j) (ph.start + ℓ)
              unfold shiftedCell ObliviousSchedule.workPos; omega
            rw [hsh] at hj; exact of_decide_eq_true hj
        · rintro ⟨hb_eq, hsy_eq⟩ r
          by_cases hr : r.val < k
          · simp only [hr, ↓reduceDIte]
            have hsc := shiftedCell_lt sched T (ph.start + ℓ) (by omega) ⟨r.val, hr⟩
            have hcw := revCfgWire_lt (k := k) (Q := Q) (Γ := Γ) T ⟨r.val, hr⟩ _ hsc eG
              (syms ⟨r.val, hr⟩)
            dsimp only at hcw
            rw [hvc _ hcw, hrel.2 ⟨r.val, hr⟩ _ (syms ⟨r.val, hr⟩) hsc]
            have hsh : ((shiftedCell T (sched.workPos (ph.start + ℓ) ⟨r.val, hr⟩) : ℤ) -
                (T : ℤ)) = sched.workPos (ph.start + ℓ) ⟨r.val, hr⟩ := by
              obtain ⟨h1, _⟩ := posOf_abs_le (fun u => sched.workDir u ⟨r.val, hr⟩) (ph.start + ℓ)
              unfold shiftedCell ObliviousSchedule.workPos; omega
            rw [hsh, hsy_eq ⟨r.val, hr⟩]; simp
          · simp only [hr, ↓reduceDIte]
            cases bIn with
            | true => simp only [↓reduceIte, hvT ℓ hℓ]; exact hb_eq
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, hvF ℓ hℓ]
                split_ifs at hb_eq ⊢ <;> simp_all
      set lOrMat := mkLayer (revSimW k Q Γ T) fun i =>
        if revCfgW k Q Γ T + 3 * revL T ≤ i ∧
            i < revCfgW k Q Γ T + 3 * revL T + revMatSz k Q Γ T then
          let off := i - (revCfgW k Q Γ T + 3 * revL T)
          let b := off % revM k Q Γ
          let q := off / revM k Q Γ
          let a := q % revM k Q Γ
          let ℓ := q / revM k Q Γ
          if hm : a < revM k Q Γ ∧ b < revM k Q Γ then
            if ℓ < ph.len then
              let p := sched.inPos (ph.start + ℓ)
              let inOpt : Option Bool := if 0 ≤ p ∧ p.toNat < n then some bIn else none
              let advSym := readROTape α (sched.advPos (ph.start + ℓ))
              let fn := phaseStepMap M sched ph ℓ syms inOpt advSym
              if (eS (fn (eS.symm ⟨a, hm.1⟩))).val = b then
                .gate BinOp.or i (revCfgW k Q Γ T + 2 * revL T + ℓ)
              else LayerGate.copy i
            else LayerGate.copy i
          else LayerGate.copy i
        else LayerGate.copy i
      have hv'_eq : evalLayers x (revInitEntry M eG eS n T α sched ph (bIn, syms)) v =
          evalLayer x mid lOrMat := by
        simp [revInitEntry, evalLayers_append, evalLayers, mid, lOrMat, conds]
      set v' := evalLayer x mid lOrMat
      rw [hv'_eq]
      have hv'_cfg : ∀ i < revCfgW k Q Γ T, lookup v' i = lookup prev i := by
        intro i hi; rw [lookup_evalLayer_mkLayer x mid (revSimW k Q Γ T) _ i (by omega)]
        have hnot : ¬ (revCfgW k Q Γ T + 3 * revL T ≤ i ∧
            i < revCfgW k Q Γ T + 3 * revL T + revMatSz k Q Γ T) := by omega
        simp only [hnot, ↓reduceIte, LayerGate.eval_copy, hp_out i (by omega) (by omega), hvc i hi]
      have hv'_inT : ∀ ℓ < ph.len, lookup v' (revCfgW k Q Γ T + ℓ) =
          if 0 ≤ sched.inPos (ph.start + ℓ) ∧ (sched.inPos (ph.start + ℓ)).toNat < n
          then lookup x (sched.inPos (ph.start + ℓ)).toNat else false := by
        intro ℓ hℓ; rw [lookup_evalLayer_mkLayer x mid (revSimW k Q Γ T) _ _ (by omega)]
        have hnot : ¬ (revCfgW k Q Γ T + 3 * revL T ≤ revCfgW k Q Γ T + ℓ ∧
            revCfgW k Q Γ T + ℓ < revCfgW k Q Γ T + 3 * revL T + revMatSz k Q Γ T) := by omega
        simp only [hnot, ↓reduceIte, LayerGate.eval_copy,
          hp_out (revCfgW k Q Γ T + ℓ) (by omega) (by omega), hvT ℓ hℓ]
      have hv'_inF : ∀ ℓ < ph.len, lookup v' (revCfgW k Q Γ T + revL T + ℓ) =
          if 0 ≤ sched.inPos (ph.start + ℓ) ∧ (sched.inPos (ph.start + ℓ)).toNat < n
          then !lookup x (sched.inPos (ph.start + ℓ)).toNat else true := by
        intro ℓ hℓ; rw [lookup_evalLayer_mkLayer x mid (revSimW k Q Γ T) _ _ (by omega)]
        have hnot : ¬ (revCfgW k Q Γ T + 3 * revL T ≤ revCfgW k Q Γ T + revL T + ℓ ∧
            revCfgW k Q Γ T + revL T + ℓ <
            revCfgW k Q Γ T + 3 * revL T + revMatSz k Q Γ T) := by omega
        simp only [hnot, ↓reduceIte, LayerGate.eval_copy,
          hp_out (revCfgW k Q Γ T + revL T + ℓ) (by omega) (by omega), hvF ℓ hℓ]
      have hv'_st : ∀ i, revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T ≤ i →
          i < revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T →
          lookup v' i = lookup v i := by
        intro i hi1 hi2; rw [lookup_evalLayer_mkLayer x mid (revSimW k Q Γ T) _ i (by omega)]
        have hnot : ¬ (revCfgW k Q Γ T + 3 * revL T ≤ i ∧
            i < revCfgW k Q Γ T + 3 * revL T + revMatSz k Q Γ T) := by omega
        simp only [hnot, ↓reduceIte, LayerGate.eval_copy, hp_out i (by omega) (by omega)]
      have hv'_mat : ∀ (ℓ : ℕ) (a b : Fin (revM k Q Γ)), ℓ < ph.len →
          lookup v' (matWire (revCfgW k Q Γ T + 3 * revL T) (revM k Q Γ) ℓ a.val b.val) =
            (lookup v (matWire (revCfgW k Q Γ T + 3 * revL T) (revM k Q Γ) ℓ a.val b.val) ||
              (decide ((if 0 ≤ sched.inPos (ph.start + ℓ) ∧
                  (sched.inPos (ph.start + ℓ)).toNat < n
                  then lookup x (sched.inPos (ph.start + ℓ)).toNat else false,
                fun j => c0.workTape j (sched.workPos (ph.start + ℓ) j)) = (bIn, syms)) &&
               decide (F_fin ℓ a = b))) := by
        intro ℓ a b hℓ
        have hlt : matWire (revCfgW k Q Γ T + 3 * revL T) (revM k Q Γ) ℓ a.val b.val <
            revCfgW k Q Γ T + 3 * revL T + revMatSz k Q Γ T := by
          rw [hSzDef]; exact matWire_lt _ (revL T) (revM k Q Γ) ℓ a.val b.val (by omega) a.isLt b.isLt
        have hge : revCfgW k Q Γ T + 3 * revL T ≤
            matWire (revCfgW k Q Γ T + 3 * revL T) (revM k Q Γ) ℓ a.val b.val := by
          unfold matWire; omega
        rw [lookup_evalLayer_mkLayer x mid (revSimW k Q Γ T) _ _ (by omega)]
        have hoff : matWire (revCfgW k Q Γ T + 3 * revL T) (revM k Q Γ) ℓ a.val b.val -
            (revCfgW k Q Γ T + 3 * revL T) = (ℓ * revM k Q Γ + a.val) * revM k Q Γ + b.val := by
          unfold matWire; omega
        obtain ⟨hb', ha', hℓ'⟩ := mat_offset_decode (revM k Q Γ) ℓ a.val b.val a.isLt b.isLt
        simp only [hge, hlt, and_self, ↓reduceIte, hoff, hb', ha', hℓ', a.isLt, b.isLt,
          ↓reduceDIte, hℓ, Fin.eta]
        have hmid_eq : lookup mid
            (matWire (revCfgW k Q Γ T + 3 * revL T) (revM k Q Γ) ℓ a.val b.val) =
            lookup v (matWire (revCfgW k Q Γ T + 3 * revL T) (revM k Q Γ) ℓ a.val b.val) :=
          hp_out _ (by omega) (by omega)
        by_cases htupeq :
            (if 0 ≤ sched.inPos (ph.start + ℓ) ∧ (sched.inPos (ph.start + ℓ)).toNat < n
              then lookup x (sched.inPos (ph.start + ℓ)).toNat else false,
             fun j => c0.workTape j (sched.workPos (ph.start + ℓ) j)) = (bIn, syms)
        · have hinOpt : (if 0 ≤ sched.inPos (ph.start + ℓ) ∧
              (sched.inPos (ph.start + ℓ)).toNat < n then some bIn else none) =
              readROTape x (sched.inPos (ph.start + ℓ)) := by
            have hb1 : bIn = _ := (Prod.mk.inj htupeq).1.symm
            unfold readROTape
            by_cases hr : 0 ≤ sched.inPos (ph.start + ℓ) ∧
                (sched.inPos (ph.start + ℓ)).toNat < n
            · have hr' : 0 ≤ sched.inPos (ph.start + ℓ) ∧
                  (sched.inPos (ph.start + ℓ)).toNat < x.length := by rw [hx]; exact hr
              simp [hb1, hr, hr', lookup]
            · have hr' : ¬ (0 ≤ sched.inPos (ph.start + ℓ) ∧
                  (sched.inPos (ph.start + ℓ)).toNat < x.length) := by rw [hx]; exact hr
              simp [hr, hr']
          have hsy1 : syms = fun j => c0.workTape j (sched.workPos (ph.start + ℓ) j) :=
            (Prod.mk.inj htupeq).2.symm
          have hfn_eq : (eS (phaseStepMap M sched ph ℓ syms
              (if 0 ≤ sched.inPos (ph.start + ℓ) ∧ (sched.inPos (ph.start + ℓ)).toNat < n
                then some bIn else none)
              (readROTape α (sched.advPos (ph.start + ℓ))) (eS.symm a))) = F_fin ℓ a := by
            simp only [F_fin, hinOpt, hsy1]
          rw [hfn_eq]
          by_cases hFb : (F_fin ℓ a).val = b.val
          · have hFbeq : F_fin ℓ a = b := Fin.ext hFb
            simp only [hFb, ↓reduceIte, LayerGate.eval, BinOp.eval_or, hmid_eq, hmatch_eq ℓ hℓ,
              decide_eq_true htupeq, decide_eq_true hFbeq, Bool.and_true]
          · have hFbne : F_fin ℓ a ≠ b := fun h => hFb (congrArg Fin.val h)
            simp only [hFb, ↓reduceIte, LayerGate.eval_copy, hmid_eq, decide_eq_false hFbne,
              Bool.and_false, Bool.or_false]
        · have hdecF : decide ((if 0 ≤ sched.inPos (ph.start + ℓ) ∧
              (sched.inPos (ph.start + ℓ)).toNat < n
              then lookup x (sched.inPos (ph.start + ℓ)).toNat else false,
              fun j => c0.workTape j (sched.workPos (ph.start + ℓ) j)) = (bIn, syms)) = false :=
            decide_eq_false htupeq
          rw [hdecF, Bool.false_and, Bool.or_false]
          by_cases hfeq : (eS (phaseStepMap M sched ph ℓ syms
              (if 0 ≤ sched.inPos (ph.start + ℓ) ∧ (sched.inPos (ph.start + ℓ)).toNat < n
                then some bIn else none)
              (readROTape α (sched.advPos (ph.start + ℓ))) (eS.symm a))).val = b.val
          · simp only [hfeq, ↓reduceIte, LayerGate.eval, BinOp.eval_or, hmid_eq, hmatch_eq ℓ hℓ,
              hdecF, Bool.or_false]
          · simp only [hfeq, ↓reduceIte, LayerGate.eval_copy, hmid_eq]
      obtain ⟨ih_cfg, ih_st, ih_mat⟩ := ih v' hv'_cfg hv'_inT hv'_inF
      refine ⟨ih_cfg, fun i h1 h2 => (ih_st i h1 h2).trans (hv'_st i h1 h2), fun ℓ a b hℓ => ?_⟩
      rw [ih_mat ℓ a b hℓ, hv'_mat ℓ a b hℓ]
      exact or_and_assoc_bool _ _ _ _ _ (Bool.eq_iff_iff.mpr (by simp [List.mem_cons]))

private theorem evalLayers_revApplyQList (M : SimTM k Q Γ) (eQ : Q ≃ Fin (Fintype.card Q))
    (eG : Γ ≃ Fin (Fintype.card Γ)) (eS : PhaseSt k Q Γ ≃ Fin (revM k Q Γ))
    (T : ℕ) (x : Word) (ph : MonotonePhase k) (hbound : ph.start + ph.len ≤ T)
    (c0 : SimCfg k Q Γ) (prev : List Bool) (hrel : RevCfgRel eQ eG T prev c0)
    (F_st : ℕ → PhaseSt k Q Γ → PhaseSt k Q Γ)
    (qs : List Q) (v : List Bool)
    (hvc : ∀ i < revCfgW k Q Γ T, lookup v i = lookup prev i)
    (hvm : ∀ (ℓ : ℕ) (a b : Fin (revM k Q Γ)), ℓ < ph.len →
      lookup v (matWire (revCfgW k Q Γ T + 3 * revL T) (revM k Q Γ) ℓ a.val b.val) =
        decide (compInterval (fun j x => eS (F_st j (eS.symm x))) 0 (ℓ + 1) a = b)) :
    let σ0 : PhaseSt k Q Γ := ⟨c0.state, fun _ => M.blank⟩
    let out := evalLayers x (qs.flatMap (revApplyQ M eQ eS T)) v
    (∀ i < revCfgW k Q Γ T, lookup out i = lookup prev i) ∧
    (∀ (ℓ : ℕ) (b : Fin (revM k Q Γ)), ℓ < ph.len →
      lookup out (revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T +
          ℓ * revM k Q Γ + b.val) =
        (lookup v (revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T +
          ℓ * revM k Q Γ + b.val) ||
          (decide (c0.state ∈ qs) && decide (eS (compInterval F_st 0 (ℓ + 1) σ0) = b)))) := by
  have hqPos : 0 < Fintype.card Q := Nat.pos_of_ne_zero (by have := (eQ M.start).isLt; omega)
  have hgPos : 0 < Fintype.card Γ := Nat.pos_of_ne_zero (by have := (eG M.blank).isLt; omega)
  have hmPos : 0 < revM k Q Γ := Nat.mul_pos hqPos (Nat.pow_pos hgPos)
  have hphL : ph.len ≤ revL T := by unfold revL; omega
  have hWdef : revSimW k Q Γ T =
      revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T +
        revCfgW k Q Γ T + 1 := rfl
  have hSzDef : revMatSz k Q Γ T = revL T * revM k Q Γ * revM k Q Γ := rfl
  have hStDef : revStSz k Q Γ T = revL T * revM k Q Γ := rfl
  have hqLeCfg : Fintype.card Q ≤ revCfgW k Q Γ T := by unfold revCfgW; omega
  let F_fin : ℕ → Fin (revM k Q Γ) → Fin (revM k Q Γ) := fun j a => eS (F_st j (eS.symm a))
  have hcomp_fin_st : ∀ (len : ℕ) (a : Fin (revM k Q Γ)),
      compInterval F_fin 0 len a = eS (compInterval F_st 0 len (eS.symm a)) := by
    intro len; induction len with
    | zero => intro a; simp [compInterval]
    | succ len ih =>
        intro a; simp only [compInterval, Nat.zero_add, ih, F_fin, Equiv.symm_apply_apply]
  set σ0 : PhaseSt k Q Γ := ⟨c0.state, fun _ => M.blank⟩
  induction qs generalizing v with
  | nil => exact ⟨hvc, fun _ _ _ => by simp [evalLayers]⟩
  | cons q qs ih =>
      simp only [List.flatMap_cons, evalLayers_append]
      set a0 := (eS ⟨q, fun _ => M.blank⟩).val
      let lAnd := mkLayer (revSimW k Q Γ T) fun i =>
        if revCfgW k Q Γ T + 3 * revL T + revMatSz k Q Γ T ≤ i ∧
            i < revCfgW k Q Γ T + 3 * revL T + revMatSz k Q Γ T + revStSz k Q Γ T then
          let off := i - (revCfgW k Q Γ T + 3 * revL T + revMatSz k Q Γ T)
          .gate BinOp.and (eQ q).val
            (matWire (revCfgW k Q Γ T + 3 * revL T) (revM k Q Γ)
              (off / revM k Q Γ) a0 (off % revM k Q Γ))
        else LayerGate.copy i
      let lOr := mkLayer (revSimW k Q Γ T) fun i =>
        if revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T ≤ i ∧
            i < revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T then
          .gate BinOp.or i (revCfgW k Q Γ T + 3 * revL T + revMatSz k Q Γ T +
            (i - (revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T)))
        else LayerGate.copy i
      set va := evalLayer x v lAnd
      set vb := evalLayer x va lOr
      have hst_le_mat : revStSz k Q Γ T ≤ revMatSz k Q Γ T := by
        rw [hStDef, hSzDef]; exact Nat.le_mul_of_pos_right _ hmPos
      have hva_lt : ∀ i < revCfgW k Q Γ T + 3 * revL T + revMatSz k Q Γ T,
          lookup va i = lookup v i := by
        intro i hi; rw [lookup_evalLayer_mkLayer x v (revSimW k Q Γ T) _ i (by omega)]
        have hnot : ¬ (revCfgW k Q Γ T + 3 * revL T + revMatSz k Q Γ T ≤ i ∧
            i < revCfgW k Q Γ T + 3 * revL T + revMatSz k Q Γ T + revStSz k Q Γ T) := by omega
        simp only [hnot, ↓reduceIte, LayerGate.eval_copy]
      have hva_st : ∀ i, revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T ≤ i →
          i < revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T →
          lookup va i = lookup v i := by
        intro i hi1 hi2; rw [lookup_evalLayer_mkLayer x v (revSimW k Q Γ T) _ i (by omega)]
        have hnot : ¬ (revCfgW k Q Γ T + 3 * revL T + revMatSz k Q Γ T ≤ i ∧
            i < revCfgW k Q Γ T + 3 * revL T + revMatSz k Q Γ T + revStSz k Q Γ T) := by omega
        simp only [hnot, ↓reduceIte, LayerGate.eval_copy]
      have hva_prod : ∀ (ℓ : ℕ) (b : Fin (revM k Q Γ)), ℓ < ph.len →
          lookup va (revCfgW k Q Γ T + 3 * revL T + revMatSz k Q Γ T +
              ℓ * revM k Q Γ + b.val) =
            (decide (c0.state = q) &&
              decide (compInterval F_fin 0 (ℓ + 1) (eS ⟨q, fun _ => M.blank⟩) = b)) := by
        intro ℓ b hℓ
        have hlt : ℓ * revM k Q Γ + b.val < revStSz k Q Γ T := by
          rw [hStDef]
          have : (ℓ + 1) * revM k Q Γ ≤ revL T * revM k Q Γ := Nat.mul_le_mul_right _ (by omega)
          have := b.isLt; nlinarith
        rw [lookup_evalLayer_mkLayer x v (revSimW k Q Γ T) _ _ (by omega)]
        have hin : revCfgW k Q Γ T + 3 * revL T + revMatSz k Q Γ T ≤
            revCfgW k Q Γ T + 3 * revL T + revMatSz k Q Γ T + ℓ * revM k Q Γ + b.val ∧
            revCfgW k Q Γ T + 3 * revL T + revMatSz k Q Γ T + ℓ * revM k Q Γ + b.val <
            revCfgW k Q Γ T + 3 * revL T + revMatSz k Q Γ T + revStSz k Q Γ T := by omega
        have hoff : revCfgW k Q Γ T + 3 * revL T + revMatSz k Q Γ T + ℓ * revM k Q Γ + b.val -
            (revCfgW k Q Γ T + 3 * revL T + revMatSz k Q Γ T) = ℓ * revM k Q Γ + b.val := by omega
        simp only [hin, and_self, ↓reduceIte, hoff, mul_add_div_eq b.isLt, mul_add_mod_eq b.isLt,
          LayerGate.eval, BinOp.eval_and]
        rw [hvc _ (by have := (eQ q).isLt; omega), hrel.1 q,
            hvm ℓ (eS ⟨q, fun _ => M.blank⟩) b hℓ]
      have hvb_cfg : ∀ i < revCfgW k Q Γ T, lookup vb i = lookup prev i := by
        intro i hi; rw [lookup_evalLayer_mkLayer x va (revSimW k Q Γ T) _ i (by omega)]
        have hnot : ¬ (revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T ≤ i ∧
            i < revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T) := by omega
        simp only [hnot, ↓reduceIte, LayerGate.eval_copy, hva_lt i (by omega), hvc i hi]
      have hvb_mat : ∀ (ℓ : ℕ) (a b : Fin (revM k Q Γ)), ℓ < ph.len →
          lookup vb (matWire (revCfgW k Q Γ T + 3 * revL T) (revM k Q Γ) ℓ a.val b.val) =
            decide (compInterval F_fin 0 (ℓ + 1) a = b) := by
        intro ℓ a b hℓ
        have hlt : matWire (revCfgW k Q Γ T + 3 * revL T) (revM k Q Γ) ℓ a.val b.val <
            revCfgW k Q Γ T + 3 * revL T + revMatSz k Q Γ T := by
          rw [hSzDef]; exact matWire_lt _ (revL T) (revM k Q Γ) ℓ a.val b.val (by omega) a.isLt b.isLt
        rw [lookup_evalLayer_mkLayer x va (revSimW k Q Γ T) _ _ (by omega)]
        have hnot : ¬ (revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T ≤
            matWire (revCfgW k Q Γ T + 3 * revL T) (revM k Q Γ) ℓ a.val b.val ∧
            matWire (revCfgW k Q Γ T + 3 * revL T) (revM k Q Γ) ℓ a.val b.val <
            revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T) := by omega
        simp only [hnot, ↓reduceIte, LayerGate.eval_copy, hva_lt _ (by omega), hvm ℓ a b hℓ]
        rfl
      have hvb_st : ∀ (ℓ : ℕ) (b : Fin (revM k Q Γ)), ℓ < ph.len →
          lookup vb (revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T +
              ℓ * revM k Q Γ + b.val) =
            (lookup v (revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T +
              ℓ * revM k Q Γ + b.val) ||
              (decide (c0.state = q) && decide (eS (compInterval F_st 0 (ℓ + 1) σ0) = b))) := by
        intro ℓ b hℓ
        have hlt : ℓ * revM k Q Γ + b.val < revStSz k Q Γ T := by
          rw [hStDef]
          have : (ℓ + 1) * revM k Q Γ ≤ revL T * revM k Q Γ := Nat.mul_le_mul_right _ (by omega)
          have := b.isLt; nlinarith
        rw [lookup_evalLayer_mkLayer x va (revSimW k Q Γ T) _ _ (by omega)]
        have hin : revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T ≤
            revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + ℓ * revM k Q Γ + b.val ∧
            revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + ℓ * revM k Q Γ + b.val <
            revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T := by omega
        have hoff : revCfgW k Q Γ T + 3 * revL T + revMatSz k Q Γ T +
            (revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + ℓ * revM k Q Γ + b.val -
            (revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T)) =
            revCfgW k Q Γ T + 3 * revL T + revMatSz k Q Γ T + ℓ * revM k Q Γ + b.val := by omega
        simp only [hin, and_self, ↓reduceIte, hoff, LayerGate.eval, BinOp.eval_or]
        rw [hva_st _ (by omega) (by omega), hva_prod ℓ b hℓ]
        by_cases hcq : c0.state = q
        · rw [hcq]
          have hsig : σ0 = ⟨q, fun _ => M.blank⟩ := by simp [σ0, hcq]
          rw [hsig, hcomp_fin_st (ℓ + 1) (eS ⟨q, fun _ => M.blank⟩), Equiv.symm_apply_apply]
        · simp [hcq]
      have hstep_vb : evalLayers x (revApplyQ M eQ eS T q) v = vb := by
        simp [revApplyQ, evalLayers, vb, va, lAnd, lOr, a0]
      rw [hstep_vb]
      obtain ⟨ih_c, ih_s⟩ := ih vb hvb_cfg hvb_mat
      refine ⟨ih_c, fun ℓ b hℓ => ?_⟩
      rw [ih_s ℓ b hℓ, hvb_st ℓ b hℓ]
      by_cases hcq : c0.state = q
      · have hmem1 : c0.state ∈ q :: qs := List.mem_cons.mpr (Or.inl hcq)
        rw [decide_eq_true hcq, decide_eq_true hmem1]
        cases lookup v _ <;> cases decide (c0.state ∈ qs) <;>
          cases decide (eS (compInterval F_st 0 (ℓ + 1) σ0) = b) <;> rfl
      · rw [decide_eq_false hcq, Bool.false_and, Bool.or_false]
        have hdec : decide (c0.state ∈ q :: qs) = decide (c0.state ∈ qs) :=
          Bool.eq_iff_iff.mpr (by simp [List.mem_cons, hcq])
        exact congrArg (fun b' => lookup v _ || b' && _) hdec.symm

private theorem evalLayers_revReconLoop (eQ : Q ≃ Fin (Fintype.card Q))
    (eG : Γ ≃ Fin (Fintype.card Γ)) (eS : PhaseSt k Q Γ ≃ Fin (revM k Q Γ))
    (T : ℕ) (x : Word) (sched : ObliviousSchedule k) (ph : MonotonePhase k)
    (hbound : ph.start + ph.len ≤ T) (h0 : ph.len ≠ 0)
    (c0 : SimCfg k Q Γ) (prev v6 : List Bool) (hrel : RevCfgRel eQ eG T prev c0)
    (F_st : ℕ → PhaseSt k Q Γ → PhaseSt k Q Γ) (σ0 : PhaseSt k Q Γ)
    (hv6_cfg : ∀ i < revCfgW k Q Γ T, lookup v6 i = lookup prev i)
    (hv6_st : ∀ (ℓ : ℕ) (b : Fin (revM k Q Γ)), ℓ < ph.len →
      lookup v6 (revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T +
        ℓ * revM k Q Γ + b.val) = decide (eS (compInterval F_st 0 (ℓ + 1) σ0) = b))
    (hv6_new : ∀ i < revCfgW k Q Γ T,
      lookup v6 (revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T + i) =
        false) :
    ∀ lim ≤ revM k Q Γ,
      let out := evalLayers x (revReconLoop eQ eG eS T sched ph lim) v6
      (∀ i < revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T,
        lookup out i = lookup v6 i) ∧
      (∀ q : Q, lookup out (revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T +
          revStSz k Q Γ T + (eQ q).val) =
        decide ((eS (compInterval F_st 0 ph.len σ0)).val < lim ∧
          (compInterval F_st 0 ph.len σ0).1 = q)) ∧
      (∀ (j : Fin k) (idx : ℕ) (g : Γ), idx < 2 * T + 1 →
        lookup out (revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T +
            cfgTapeWire (Fintype.card Q) (Fintype.card Γ) (2 * T + 1) j.val idx (eG g).val) =
          match lastVisitBefore sched ph j ((idx : ℤ) - (T : ℤ)) ph.len with
          | none => if lim = 0 then false else decide (c0.workTape j ((idx : ℤ) - (T : ℤ)) = g)
          | some u =>
              decide ((eS (compInterval F_st 0 (u + 1) σ0)).val < lim ∧
                (compInterval F_st 0 (u + 1) σ0).2 j = g)) := by
  have hphL : ph.len ≤ revL T := by unfold revL; omega
  have hWdef : revSimW k Q Γ T =
      revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T +
        revCfgW k Q Γ T + 1 := rfl
  have hStDef : revStSz k Q Γ T = revL T * revM k Q Γ := rfl
  have hqLeCfg : Fintype.card Q ≤ revCfgW k Q Γ T := by unfold revCfgW; omega
  intro lim; induction lim with
  | zero =>
      intro _
      refine ⟨fun _ _ => rfl, fun q => ?_, fun j idx g hidx => ?_⟩
      · simp [revReconLoop, evalLayers, hv6_new (eQ q).val (by have := (eQ q).isLt; omega)]
      · have hlt := revCfgWire_lt (k := k) (Q := Q) (Γ := Γ) T j idx hidx eG g
        cases lastVisitBefore sched ph j ((idx : ℤ) - (T : ℤ)) ph.len <;>
          simp [revReconLoop, evalLayers, hv6_new _ hlt]
  | succ lim ih =>
      intro hle
      obtain ⟨hp, hq, htp⟩ := ih (by omega)
      set u := evalLayers x (revReconLoop eQ eG eS T sched ph lim) v6
      have hlim_lt : lim < revM k Q Γ := by omega
      simp only [revReconLoop, evalLayers_append, evalLayers]
      refine ⟨fun i hi => ?_, fun q => ?_, fun j idx g hidx => ?_⟩
      · rw [lookup_evalLayer_mkLayer x u (revSimW k Q Γ T) _ i (by omega)]
        have hnot : ¬ (revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T ≤ i ∧
            i < revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T +
              revCfgW k Q Γ T) := by omega
        simp only [hnot, ↓reduceIte, LayerGate.eval_copy, hp i hi]
      · have hqlt : (eQ q).val < revCfgW k Q Γ T := by have := (eQ q).isLt; omega
        rw [lookup_evalLayer_mkLayer x u (revSimW k Q Γ T) _ _ (by omega)]
        have hin : revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T ≤
            revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T + (eQ q).val ∧
            revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T + (eQ q).val <
            revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T +
              revCfgW k Q Γ T := by omega
        have hoff : revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T +
            (eQ q).val -
            (revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T) =
            (eQ q).val := by omega
        simp only [hin, and_self, ↓reduceIte, hoff, hlim_lt, ↓reduceDIte, (eQ q).isLt]
        have hst_read : lookup u (revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T +
            (ph.len - 1) * revM k Q Γ + lim) =
            decide (eS (compInterval F_st 0 ph.len σ0) = ⟨lim, hlim_lt⟩) := by
          have hlt : (ph.len - 1) * revM k Q Γ + lim < revStSz k Q Γ T := by
            rw [hStDef]
            have : (ph.len - 1 + 1) * revM k Q Γ ≤ revL T * revM k Q Γ :=
              Nat.mul_le_mul_right _ (by omega)
            nlinarith
          rw [hp _ (by omega), hv6_st (ph.len - 1) ⟨lim, hlim_lt⟩ (by omega)]
          have hph1 : ph.len - 1 + 1 = ph.len := by omega
          rw [hph1]
        by_cases hst1 : (eQ (eS.symm ⟨lim, hlim_lt⟩).1).val = (eQ q).val
        · simp only [hst1, ↓reduceIte, LayerGate.eval, BinOp.eval_or, hq q, hst_read]
          have hqeq : (eS.symm ⟨lim, hlim_lt⟩).1 = q := eQ.injective (Fin.ext hst1)
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff]
          constructor
          · rintro (⟨h1, h2⟩ | h2)
            · exact ⟨by omega, h2⟩
            · refine ⟨by omega, ?_⟩
              have : compInterval F_st 0 ph.len σ0 = eS.symm ⟨lim, hlim_lt⟩ := by
                apply eS.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext h2
              rw [this, hqeq]
          · rintro ⟨h1, h2⟩
            by_cases he : (eS (compInterval F_st 0 ph.len σ0)).val = lim
            · exact Or.inr he
            · exact Or.inl ⟨by omega, h2⟩
        · simp only [hst1, ↓reduceIte, LayerGate.eval_copy, hq q]
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
          · rintro ⟨h1, h2⟩
            refine ⟨?_, h2⟩
            by_contra hge
            have heq : (eS (compInterval F_st 0 ph.len σ0)).val = lim := by omega
            have hstEq : compInterval F_st 0 ph.len σ0 = eS.symm ⟨lim, hlim_lt⟩ := by
              apply eS.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext heq
            rw [hstEq] at h2; exact hst1 (congrArg (fun x => (eQ x).val) h2)
      · have hcw := revCfgWire_lt (k := k) (Q := Q) (Γ := Γ) T j idx hidx eG g
        rw [lookup_evalLayer_mkLayer x u (revSimW k Q Γ T) _ _ (by omega)]
        have hin : revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T ≤
            revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T +
              cfgTapeWire (Fintype.card Q) (Fintype.card Γ) (2 * T + 1) j.val idx (eG g).val ∧
            revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T +
              cfgTapeWire (Fintype.card Q) (Fintype.card Γ) (2 * T + 1) j.val idx (eG g).val <
            revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T +
              revCfgW k Q Γ T := by omega
        have hoff : revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T +
            cfgTapeWire (Fintype.card Q) (Fintype.card Γ) (2 * T + 1) j.val idx (eG g).val -
            (revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T) =
            cfgTapeWire (Fintype.card Q) (Fintype.card Γ) (2 * T + 1) j.val idx (eG g).val := by omega
        have hnotq : ¬ cfgTapeWire (Fintype.card Q) (Fintype.card Γ) (2 * T + 1) j.val idx
            (eG g).val < Fintype.card Q := by unfold cfgTapeWire; omega
        have hoff2 : cfgTapeWire (Fintype.card Q) (Fintype.card Γ) (2 * T + 1) j.val idx
            (eG g).val - Fintype.card Q =
            (j.val * (2 * T + 1) + idx) * Fintype.card Γ + (eG g).val := by unfold cfgTapeWire; omega
        simp only [hin, and_self, ↓reduceIte, hoff, hlim_lt, ↓reduceDIte, hnotq, hoff2,
          mul_add_mod_eq (eG g).isLt, mul_add_div_eq (eG g).isLt, mul_add_mod_eq hidx,
          mul_add_div_eq hidx, j.isLt, Fin.eta]
        cases hlv : lastVisitBefore sched ph j ((idx : ℤ) - (T : ℤ)) ph.len with
        | none =>
            by_cases hlim0 : lim = 0
            · simp only [hlim0, ↓reduceIte, LayerGate.eval_copy]
              rw [hp _ (by omega), hv6_cfg _ hcw, hrel.2 j idx g hidx]; simp
            · simp only [hlim0, ↓reduceIte, LayerGate.eval_copy]
              have := htp j idx g hidx; rw [hlv] at this; simp [hlim0] at this ⊢; exact this
        | some uIdx =>
            have huLt := lastVisitBefore_some_lt sched ph j _ ph.len uIdx hlv
            have hst_read : lookup u (revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T +
                uIdx * revM k Q Γ + lim) =
                decide (eS (compInterval F_st 0 (uIdx + 1) σ0) = ⟨lim, hlim_lt⟩) := by
              have hlt : uIdx * revM k Q Γ + lim < revStSz k Q Γ T := by
                rw [hStDef]
                have : (uIdx + 1) * revM k Q Γ ≤ revL T * revM k Q Γ :=
                  Nat.mul_le_mul_right _ (by omega)
                nlinarith
              rw [hp _ (by omega), hv6_st uIdx ⟨lim, hlim_lt⟩ huLt]
            have hprev_tp := htp j idx g hidx; rw [hlv] at hprev_tp
            by_cases hgeq : (eG ((eS.symm ⟨lim, hlim_lt⟩).2 j)).val = (eG g).val
            · simp only [hgeq, ↓reduceIte, LayerGate.eval, BinOp.eval_or, hprev_tp, hst_read]
              have hge : (eS.symm ⟨lim, hlim_lt⟩).2 j = g := eG.injective (Fin.ext hgeq)
              apply Bool.eq_iff_iff.mpr
              simp only [Bool.or_eq_true, decide_eq_true_eq, Fin.ext_iff]
              constructor
              · rintro (⟨h1, h2⟩ | h2)
                · exact ⟨by omega, h2⟩
                · refine ⟨by omega, ?_⟩
                  have : compInterval F_st 0 (uIdx + 1) σ0 = eS.symm ⟨lim, hlim_lt⟩ := by
                    apply eS.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext h2
                  rw [this, hge]
              · rintro ⟨h1, h2⟩
                by_cases he : (eS (compInterval F_st 0 (uIdx + 1) σ0)).val = lim
                · exact Or.inr he
                · exact Or.inl ⟨by omega, h2⟩
            · simp only [hgeq, ↓reduceIte, LayerGate.eval_copy, hprev_tp]
              apply Bool.eq_iff_iff.mpr
              simp only [decide_eq_true_eq]
              constructor
              · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
              · rintro ⟨h1, h2⟩
                refine ⟨?_, h2⟩
                by_contra hge
                have heq : (eS (compInterval F_st 0 (uIdx + 1) σ0)).val = lim := by omega
                have hstEq : compInterval F_st 0 (uIdx + 1) σ0 = eS.symm ⟨lim, hlim_lt⟩ := by
                  apply eS.injective; rw [Equiv.apply_symm_apply]; exact Fin.ext heq
                rw [hstEq] at h2; exact hgeq (congrArg (fun x => (eG x).val) h2)

private theorem evalLayers_compilePhaseLayers (M : SimTM k Q Γ) (eQ : Q ≃ Fin (Fintype.card Q))
    (eG : Γ ≃ Fin (Fintype.card Γ)) (eS : PhaseSt k Q Γ ≃ Fin (revM k Q Γ))
    (n T : ℕ) (x α : Word) (hx : x.length = n) (sched : ObliviousSchedule k)
    (hfol : M.FollowsSchedule n α T sched) (ph : MonotonePhase k) (hph : ph.ValidFor sched)
    (hbound : ph.start + ph.len ≤ T)
    (tupList : List (Bool × (Fin k → Γ))) (htupAll : ∀ t, t ∈ tupList)
    (qList : List Q) (hqAll : ∀ q, q ∈ qList)
    (prev : List Bool) (hrel : RevCfgRel eQ eG T prev (M.run x α ph.start)) :
    RevCfgRel eQ eG T
      (evalLayers x (compilePhaseLayers M eQ eG eS n T α sched ph tupList qList) prev)
      (M.run x α (ph.start + ph.len)) := by
  unfold compilePhaseLayers
  split_ifs with h0
  · simpa [h0, evalLayers] using hrel
  · have hqPos : 0 < Fintype.card Q := Nat.pos_of_ne_zero (by have := (eQ M.start).isLt; omega)
    have hgPos : 0 < Fintype.card Γ := Nat.pos_of_ne_zero (by have := (eG M.blank).isLt; omega)
    have hmPos : 0 < revM k Q Γ := Nat.mul_pos hqPos (Nat.pow_pos hgPos)
    have hphL : ph.len ≤ revL T := by unfold revL; omega
    have hWdef : revSimW k Q Γ T =
        revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T +
          revCfgW k Q Γ T + 1 := rfl
    have hSzDef : revMatSz k Q Γ T = revL T * revM k Q Γ * revM k Q Γ := rfl
    have hStDef : revStSz k Q Γ T = revL T * revM k Q Γ := rfl
    have hqLeCfg : Fintype.card Q ≤ revCfgW k Q Γ T := by unfold revCfgW; omega
    let c0 := M.run x α ph.start
    let F_st : ℕ → PhaseSt k Q Γ → PhaseSt k Q Γ := fun ℓ =>
      phaseStepMap M sched ph ℓ
        (fun j => c0.workTape j (sched.workPos (ph.start + ℓ) j))
        (readROTape x (sched.inPos (ph.start + ℓ)))
        (readROTape α (sched.advPos (ph.start + ℓ)))
    let F_fin : ℕ → Fin (revM k Q Γ) → Fin (revM k Q Γ) := fun ℓ a => eS (F_st ℓ (eS.symm a))
    let lPrep1 := mkLayer (revSimW k Q Γ T) fun i =>
      if revCfgW k Q Γ T ≤ i ∧ i < revCfgW k Q Γ T + revL T then
        let ℓ := i - revCfgW k Q Γ T
        if ℓ < ph.len then
          let p := sched.inPos (ph.start + ℓ)
          if 0 ≤ p ∧ p.toNat < n then .input p.toNat else .const false
        else .const false
      else if revCfgW k Q Γ T + 3 * revL T ≤ i ∧
          i < revCfgW k Q Γ T + 3 * revL T + revMatSz k Q Γ T then .const false
      else if revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T ≤ i ∧
          i < revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T then
        .const false
      else LayerGate.copy i
    let lPrep2 := mkLayer (revSimW k Q Γ T) fun i =>
      if revCfgW k Q Γ T + revL T ≤ i ∧ i < revCfgW k Q Γ T + 2 * revL T then
        let ℓ := i - (revCfgW k Q Γ T + revL T)
        if ℓ < ph.len then
          let p := sched.inPos (ph.start + ℓ)
          if 0 ≤ p ∧ p.toNat < n then
            .gate BinOp.notFst (revCfgW k Q Γ T + ℓ) (revCfgW k Q Γ T + ℓ)
          else .const true
        else .const true
      else LayerGate.copy i
    let v1 := evalLayer x prev lPrep1
    let v2 := evalLayer x v1 lPrep2
    have hv2_cfg : ∀ i < revCfgW k Q Γ T, lookup v2 i = lookup prev i := by
      intro i hi
      have h1 : lookup v1 i = lookup prev i := by
        rw [lookup_evalLayer_mkLayer x prev (revSimW k Q Γ T) _ i (by omega)]
        have ha : ¬ (revCfgW k Q Γ T ≤ i ∧ i < revCfgW k Q Γ T + revL T) := by omega
        have hb : ¬ (revCfgW k Q Γ T + 3 * revL T ≤ i ∧
            i < revCfgW k Q Γ T + 3 * revL T + revMatSz k Q Γ T) := by omega
        have hc : ¬ (revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T ≤ i ∧
            i < revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T) := by omega
        simp only [ha, hb, hc, ↓reduceIte, LayerGate.eval_copy]
      rw [lookup_evalLayer_mkLayer x v1 (revSimW k Q Γ T) _ i (by omega)]
      have hd : ¬ (revCfgW k Q Γ T + revL T ≤ i ∧ i < revCfgW k Q Γ T + 2 * revL T) := by omega
      simp only [hd, ↓reduceIte, LayerGate.eval_copy, h1]
    have hv1_inT : ∀ ℓ < ph.len, lookup v1 (revCfgW k Q Γ T + ℓ) =
        if 0 ≤ sched.inPos (ph.start + ℓ) ∧ (sched.inPos (ph.start + ℓ)).toNat < n
        then lookup x (sched.inPos (ph.start + ℓ)).toNat else false := by
      intro ℓ hℓ
      rw [lookup_evalLayer_mkLayer x prev (revSimW k Q Γ T) _ _ (by omega)]
      have hin : revCfgW k Q Γ T ≤ revCfgW k Q Γ T + ℓ ∧
          revCfgW k Q Γ T + ℓ < revCfgW k Q Γ T + revL T := by omega
      have hoff : revCfgW k Q Γ T + ℓ - revCfgW k Q Γ T = ℓ := by omega
      simp only [hin, and_self, ↓reduceIte, hoff, hℓ]
      split_ifs <;> simp [LayerGate.eval]
    have hv2_inT : ∀ ℓ < ph.len, lookup v2 (revCfgW k Q Γ T + ℓ) =
        if 0 ≤ sched.inPos (ph.start + ℓ) ∧ (sched.inPos (ph.start + ℓ)).toNat < n
        then lookup x (sched.inPos (ph.start + ℓ)).toNat else false := by
      intro ℓ hℓ
      rw [lookup_evalLayer_mkLayer x v1 (revSimW k Q Γ T) _ _ (by omega)]
      have hnot : ¬ (revCfgW k Q Γ T + revL T ≤ revCfgW k Q Γ T + ℓ ∧
          revCfgW k Q Γ T + ℓ < revCfgW k Q Γ T + 2 * revL T) := by omega
      simp only [hnot, ↓reduceIte, LayerGate.eval_copy, hv1_inT ℓ hℓ]
    have hv2_inF : ∀ ℓ < ph.len, lookup v2 (revCfgW k Q Γ T + revL T + ℓ) =
        if 0 ≤ sched.inPos (ph.start + ℓ) ∧ (sched.inPos (ph.start + ℓ)).toNat < n
        then !lookup x (sched.inPos (ph.start + ℓ)).toNat else true := by
      intro ℓ hℓ
      rw [lookup_evalLayer_mkLayer x v1 (revSimW k Q Γ T) _ _ (by omega)]
      have hin : revCfgW k Q Γ T + revL T ≤ revCfgW k Q Γ T + revL T + ℓ ∧
          revCfgW k Q Γ T + revL T + ℓ < revCfgW k Q Γ T + 2 * revL T := by omega
      have hoff : revCfgW k Q Γ T + revL T + ℓ - (revCfgW k Q Γ T + revL T) = ℓ := by omega
      simp only [hin, and_self, ↓reduceIte, hoff, hℓ]
      split_ifs with h <;> simp [LayerGate.eval, hv1_inT ℓ hℓ, h]
    have hv2_mat : ∀ ℓ a b, ℓ < revL T → a < revM k Q Γ → b < revM k Q Γ →
        lookup v2 (matWire (revCfgW k Q Γ T + 3 * revL T) (revM k Q Γ) ℓ a b) = false := by
      intro ℓ a b hℓ ha hb
      have hlt : matWire (revCfgW k Q Γ T + 3 * revL T) (revM k Q Γ) ℓ a b <
          revCfgW k Q Γ T + 3 * revL T + revMatSz k Q Γ T := by
        rw [hSzDef]; exact matWire_lt _ (revL T) (revM k Q Γ) ℓ a b hℓ ha hb
      have hge : revCfgW k Q Γ T + 3 * revL T ≤
          matWire (revCfgW k Q Γ T + 3 * revL T) (revM k Q Γ) ℓ a b := by unfold matWire; omega
      have h1 : lookup v1 (matWire (revCfgW k Q Γ T + 3 * revL T) (revM k Q Γ) ℓ a b) = false := by
        rw [lookup_evalLayer_mkLayer x prev (revSimW k Q Γ T) _ _ (by omega)]
        have ha' : ¬ (revCfgW k Q Γ T ≤ matWire (revCfgW k Q Γ T + 3 * revL T) (revM k Q Γ) ℓ a b ∧
            matWire (revCfgW k Q Γ T + 3 * revL T) (revM k Q Γ) ℓ a b <
            revCfgW k Q Γ T + revL T) := by omega
        simp only [ha', ↓reduceIte, hge, hlt, and_self, LayerGate.eval]
      rw [lookup_evalLayer_mkLayer x v1 (revSimW k Q Γ T) _ _ (by omega)]
      have hd : ¬ (revCfgW k Q Γ T + revL T ≤
          matWire (revCfgW k Q Γ T + 3 * revL T) (revM k Q Γ) ℓ a b ∧
          matWire (revCfgW k Q Γ T + 3 * revL T) (revM k Q Γ) ℓ a b <
          revCfgW k Q Γ T + 2 * revL T) := by omega
      simp only [hd, ↓reduceIte, LayerGate.eval_copy, h1]
    have hv2_st : ∀ ℓ b, ℓ < revL T → b < revM k Q Γ →
        lookup v2 (revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + ℓ * revM k Q Γ + b) =
          false := by
      intro ℓ b hℓ hb
      have hlt : ℓ * revM k Q Γ + b < revStSz k Q Γ T := by
        rw [hStDef]
        have : (ℓ + 1) * revM k Q Γ ≤ revL T * revM k Q Γ := Nat.mul_le_mul_right _ (by omega)
        nlinarith
      have h1 : lookup v1 (revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T +
          ℓ * revM k Q Γ + b) = false := by
        rw [lookup_evalLayer_mkLayer x prev (revSimW k Q Γ T) _ _ (by omega)]
        have hA : ¬ (revCfgW k Q Γ T ≤ revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T +
            ℓ * revM k Q Γ + b ∧
            revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + ℓ * revM k Q Γ + b <
            revCfgW k Q Γ T + revL T) := by omega
        have hB : ¬ (revCfgW k Q Γ T + 3 * revL T ≤
            revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + ℓ * revM k Q Γ + b ∧
            revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + ℓ * revM k Q Γ + b <
            revCfgW k Q Γ T + 3 * revL T + revMatSz k Q Γ T) := by omega
        have hC : revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T ≤
            revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + ℓ * revM k Q Γ + b ∧
            revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + ℓ * revM k Q Γ + b <
            revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T := by omega
        simp only [hA, hB, hC, and_self, ↓reduceIte, LayerGate.eval]
      rw [lookup_evalLayer_mkLayer x v1 (revSimW k Q Γ T) _ _ (by omega)]
      have hd : ¬ (revCfgW k Q Γ T + revL T ≤
          revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + ℓ * revM k Q Γ + b ∧
          revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + ℓ * revM k Q Γ + b <
          revCfgW k Q Γ T + 2 * revL T) := by omega
      simp only [hd, ↓reduceIte, LayerGate.eval_copy, h1]
    obtain ⟨h3_cfg, h3_st, h3_mat⟩ := evalLayers_revInitList M eQ eG eS n T x α hx sched ph hbound
      prev hrel tupList v2 hv2_cfg hv2_inT hv2_inF
    let v3 := evalLayers x (tupList.flatMap (revInitEntry M eG eS n T α sched ph)) v2
    have hv3_mat : ∀ (ℓ : ℕ) (a b : Fin (revM k Q Γ)), ℓ < ph.len →
        lookup v3 (matWire (revCfgW k Q Γ T + 3 * revL T) (revM k Q Γ) ℓ a.val b.val) =
          decide (F_fin ℓ a = b) := by
      intro ℓ a b hℓ
      change lookup (evalLayers x (tupList.flatMap (revInitEntry M eG eS n T α sched ph)) v2) _ = _
      rw [h3_mat ℓ a b hℓ, hv2_mat ℓ a.val b.val (by omega) a.isLt b.isLt]
      simp [htupAll, F_fin, F_st, c0]
    have hks1 : revCfgW k Q Γ T + 3 * revL T + revL T * revM k Q Γ * revM k Q Γ ≤
        revCfgW k Q Γ T + 3 * revL T + revMatSz k Q Γ T := by rw [← hSzDef]
    have hks2 : revCfgW k Q Γ T + 3 * revL T + revMatSz k Q Γ T +
        revL T * revM k Q Γ * revM k Q Γ ≤
        revCfgW k Q Γ T + 3 * revL T + revMatSz k Q Γ T + revMatSz k Q Γ T := by rw [← hSzDef]
    have hks3 : revCfgW k Q Γ T + 3 * revL T + revMatSz k Q Γ T + revMatSz k Q Γ T +
        revL T * revM k Q Γ * revM k Q Γ ≤ revSimW k Q Γ T := by rw [← hSzDef]; omega
    obtain ⟨h4_out, h4_mat⟩ := evalLayers_ksFullLayers x (revSimW k Q Γ T)
      (revCfgW k Q Γ T + 3 * revL T)
      (revCfgW k Q Γ T + 3 * revL T + revMatSz k Q Γ T)
      (revCfgW k Q Γ T + 3 * revL T + revMatSz k Q Γ T + revMatSz k Q Γ T)
      (revL T) ph.len (revM k Q Γ) hmPos hphL hks1 hks2 hks3
      v3 F_fin hv3_mat (Nat.log 2 ph.len + 1)
    let v4 := evalLayers x (ksFullLayers (revSimW k Q Γ T)
      (revCfgW k Q Γ T + 3 * revL T)
      (revCfgW k Q Γ T + 3 * revL T + revMatSz k Q Γ T)
      (revCfgW k Q Γ T + 3 * revL T + revMatSz k Q Γ T + revMatSz k Q Γ T)
      (revL T) (revM k Q Γ) (Nat.log 2 ph.len + 1)) v3
    let σ0 : PhaseSt k Q Γ := ⟨c0.state, fun _ => M.blank⟩
    have hv4_mat_comp : ∀ (ℓ : ℕ) (a b : Fin (revM k Q Γ)), ℓ < ph.len →
        lookup v4 (matWire (revCfgW k Q Γ T + 3 * revL T) (revM k Q Γ) ℓ a.val b.val) =
          decide (compInterval F_fin 0 (ℓ + 1) a = b) := by
      intro ℓ a b hℓ; exact (h4_mat ℓ a b hℓ).trans (by rw [ksStep_complete F_fin ph.len ℓ hℓ a])
    have hv4_cfg : ∀ i < revCfgW k Q Γ T, lookup v4 i = lookup prev i :=
      fun i hi => (h4_out i (by omega) (Or.inl (by omega))).trans (h3_cfg i hi)
    obtain ⟨h5_cfg, h5_st⟩ := evalLayers_revApplyQList M eQ eG eS T x ph hbound c0 prev hrel F_st
      qList v4 hv4_cfg hv4_mat_comp
    let v5 := evalLayers x (qList.flatMap (revApplyQ M eQ eS T)) v4
    have hv5_st_exact : ∀ (ℓ : ℕ) (b : Fin (revM k Q Γ)), ℓ < ph.len →
        lookup v5 (revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T +
          ℓ * revM k Q Γ + b.val) = decide (eS (compInterval F_st 0 (ℓ + 1) σ0) = b) := by
      intro ℓ b hℓ
      change lookup (evalLayers x (qList.flatMap (revApplyQ M eQ eS T)) v4) _ = _
      rw [h5_st ℓ b hℓ]
      have hst_lt : ℓ * revM k Q Γ + b.val < revStSz k Q Γ T := by
        rw [hStDef]
        have : (ℓ + 1) * revM k Q Γ ≤ revL T * revM k Q Γ := Nat.mul_le_mul_right _ (by omega)
        have := b.isLt; nlinarith
      rw [h4_out _ (by omega) (Or.inr (by rw [← hSzDef]; omega)),
          h3_st _ (by omega) (by omega),
          hv2_st ℓ b.val (by omega) b.isLt]
      simp [hqAll c0.state, σ0]
    let lClearNew := mkLayer (revSimW k Q Γ T) fun i =>
      if revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T ≤ i ∧
          i < revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T +
            revCfgW k Q Γ T then .const false
      else LayerGate.copy i
    let lCommitCfg := mkLayer (revSimW k Q Γ T) fun i =>
      if i < revCfgW k Q Γ T then
        LayerGate.copy (revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T + i)
      else LayerGate.copy i
    let v6 := evalLayer x v5 lClearNew
    have hv6_cfg : ∀ i < revCfgW k Q Γ T, lookup v6 i = lookup prev i := by
      intro i hi; rw [lookup_evalLayer_mkLayer x v5 (revSimW k Q Γ T) _ i (by omega)]
      have hnot : ¬ (revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T ≤ i ∧
          i < revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T +
            revCfgW k Q Γ T) := by omega
      simp only [hnot, ↓reduceIte, LayerGate.eval_copy]
      exact h5_cfg i hi
    have hv6_st : ∀ (ℓ : ℕ) (b : Fin (revM k Q Γ)), ℓ < ph.len →
        lookup v6 (revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T +
          ℓ * revM k Q Γ + b.val) = decide (eS (compInterval F_st 0 (ℓ + 1) σ0) = b) := by
      intro ℓ b hℓ
      have hlt : ℓ * revM k Q Γ + b.val < revStSz k Q Γ T := by
        rw [hStDef]
        have : (ℓ + 1) * revM k Q Γ ≤ revL T * revM k Q Γ := Nat.mul_le_mul_right _ (by omega)
        have := b.isLt; nlinarith
      rw [lookup_evalLayer_mkLayer x v5 (revSimW k Q Γ T) _ _ (by omega)]
      have hnot : ¬ (revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T ≤
          revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + ℓ * revM k Q Γ + b.val ∧
          revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + ℓ * revM k Q Γ + b.val <
          revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T +
            revCfgW k Q Γ T) := by omega
      simp only [hnot, ↓reduceIte, LayerGate.eval_copy, hv5_st_exact ℓ b hℓ]
    have hv6_new : ∀ i < revCfgW k Q Γ T,
        lookup v6 (revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T + i) =
          false := by
      intro i hi; rw [lookup_evalLayer_mkLayer x v5 (revSimW k Q Γ T) _ _ (by omega)]
      have hin : revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T ≤
          revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T + i ∧
          revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T + i <
          revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T +
            revCfgW k Q Γ T := by omega
      simp only [hin, and_self, ↓reduceIte, LayerGate.eval]
    obtain ⟨_, hrec_q, hrec_tp⟩ := evalLayers_revReconLoop eQ eG eS T x sched ph hbound h0 c0 prev
      v6 hrel F_st σ0 hv6_cfg hv6_st hv6_new (revM k Q Γ) le_rfl
    let v7 := evalLayers x (revReconLoop eQ eG eS T sched ph (revM k Q Γ)) v6
    have hsim := monotone_phase_prefix_sim M n T x α hx sched hfol ph hph hbound ph.len le_rfl
    have heval_end : evalLayers x ([lPrep1, lPrep2] ++
        tupList.flatMap (revInitEntry M eG eS n T α sched ph) ++
        ksFullLayers (revSimW k Q Γ T)
          (revCfgW k Q Γ T + 3 * revL T)
          (revCfgW k Q Γ T + 3 * revL T + revMatSz k Q Γ T)
          (revCfgW k Q Γ T + 3 * revL T + revMatSz k Q Γ T + revMatSz k Q Γ T)
          (revL T) (revM k Q Γ) (Nat.log 2 ph.len + 1) ++
        qList.flatMap (revApplyQ M eQ eS T) ++ [lClearNew] ++
        revReconLoop eQ eG eS T sched ph (revM k Q Γ) ++ [lCommitCfg]) prev =
        evalLayer x v7 lCommitCfg := by
      simp [evalLayers_append, evalLayers, v7, v6, v5, v4, v3, v2, v1, lPrep1, lPrep2,
        lClearNew, lCommitCfg]
    rw [heval_end]
    refine ⟨fun q => ?_, fun j idx g hidx => ?_⟩
    · have hqlt : (eQ q).val < revCfgW k Q Γ T := by have := (eQ q).isLt; omega
      rw [lookup_evalLayer_mkLayer x v7 (revSimW k Q Γ T) _ _ (by omega)]
      simp only [hqlt, ↓reduceIte, LayerGate.eval_copy]
      refine (hrec_q q).trans ?_
      rw [hsim.1]
      exact Bool.eq_iff_iff.mpr
        (by simp [(eS (compInterval F_st 0 ph.len σ0)).isLt, F_st, σ0, c0])
    · have hcw := revCfgWire_lt (k := k) (Q := Q) (Γ := Γ) T j idx hidx eG g
      rw [lookup_evalLayer_mkLayer x v7 (revSimW k Q Γ T) _ _ (by omega)]
      simp only [hcw, ↓reduceIte, LayerGate.eval_copy]
      refine (hrec_tp j idx g hidx).trans ?_
      rw [hsim.2 j _]
      cases lastVisitBefore sched ph j ((idx : ℤ) - (T : ℤ)) ph.len with
      | none =>
          have hm0 : revM k Q Γ ≠ 0 := by omega
          simp [hm0, c0]
      | some uIdx =>
          exact Bool.eq_iff_iff.mpr
            (by simp [(eS (compInterval F_st 0 (uIdx + 1) σ0)).isLt, F_st, σ0, c0])

/-- **Direction 2A (`REV_TIME_oblivious(R, T) ⊆ SIZE_DEPTH(poly(T), O(R · log T))`):**
Every oblivious `k`-work-tape `SimTM` running in time `T` and at most `R` total head reversals
compiles into a well-formed layered Boolean circuit of simultaneous depth
`≤ revDepthConst k Q Γ · (R + 1) · (Nat.log 2 (T + 1) + 2)` and size
`≤ revSizeConst k Q Γ · (R + 1) · (T + 1) · (Nat.log 2 (T + 1) + 2)`. -/
theorem obliviousRevTM_to_layeredCircuit_sizeDepth (M : SimTM k Q Γ) (n T R : ℕ) (α : Word)
    (sched : ObliviousSchedule k)
    (hfol : M.FollowsSchedule n α T sched) (hrev : sched.totalReversals T ≤ R) :
    ∃ C : LayeredCircuit,
      C.WellFormed ∧ C.varCount = n ∧
      C.depth ≤ revDepthConst k Q Γ * (R + 1) * (Nat.log 2 (T + 1) + 2) ∧
      C.size ≤ revSizeConst k Q Γ * (R + 1) * (T + 1) * (Nat.log 2 (T + 1) + 2) ∧
      ∀ x : Word, x.length = n → C.eval x = M.accepts x α T := by
  obtain ⟨phases, hcov, hph_len⟩ := schedule_phase_decomp sched T
  let eQ : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let eG : Γ ≃ Fin (Fintype.card Γ) := Fintype.equivFin Γ
  have hcardS : Fintype.card (PhaseSt k Q Γ) = revM k Q Γ := by
    simp [PhaseSt, revM, Fintype.card_prod]
  let eS : PhaseSt k Q Γ ≃ Fin (revM k Q Γ) :=
    (Fintype.equivFin (PhaseSt k Q Γ)).trans (finCongr hcardS)
  have hWdef : revSimW k Q Γ T =
      revCfgW k Q Γ T + 3 * revL T + 3 * revMatSz k Q Γ T + revStSz k Q Γ T +
        revCfgW k Q Γ T + 1 := rfl
  have hqLeCfg : Fintype.card Q ≤ revCfgW k Q Γ T := by unfold revCfgW; omega
  let outW := revSimW k Q Γ T - 1
  have hWpos : 0 < revSimW k Q Γ T := by omega
  have houtW : outW < revSimW k Q Γ T := by omega
  let tupList : List (Bool × (Fin k → Γ)) := (Finset.univ : Finset _).toList
  have htupAll : ∀ t, t ∈ tupList := fun t => Finset.mem_toList.mpr (Finset.mem_univ t)
  have htupLen : tupList.length = 2 * Fintype.card Γ ^ k := by
    dsimp [tupList]
    rw [Finset.length_toList, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
        card_fin_fun]
  let qList : List Q := (Finset.univ : Finset Q).toList
  have hqAll : ∀ q, q ∈ qList := fun q => Finset.mem_toList.mpr (Finset.mem_univ q)
  have hqLen : qList.length = Fintype.card Q := by
    dsimp [qList]; rw [Finset.length_toList, Finset.card_univ]
  let lInit : List LayerGate := mkLayer (revSimW k Q Γ T) fun i =>
    if i < Fintype.card Q then .const (decide ((eQ M.start).val = i))
    else if Fintype.card Q ≤ i ∧ i < revCfgW k Q Γ T then
      .const (decide ((eG M.blank).val = (i - Fintype.card Q) % Fintype.card Γ))
    else .const false
  let phaseLayers : List (List LayerGate) :=
    phases.flatMap (fun ph => compilePhaseLayers M eQ eG eS n T α sched ph tupList qList)
  let lClearOut := mkLayer (revSimW k Q Γ T) fun i =>
    if i = outW then .const false else LayerGate.copy i
  let allLayers := [lInit] ++ phaseLayers ++ [lClearOut] ++
    accAcceptLayers eQ M.accept (revSimW k Q Γ T) outW qList
  let C : LayeredCircuit := ⟨n, revSimW k Q Γ T, allLayers, outW⟩
  have hbounds := (isPhaseCover_bounds sched hcov).2
  have hval_init : LayerValid n (revSimW k Q Γ T) [lInit] := layerValid_mkLayer n _ _ fun i _ => by
    split_ifs <;> simp [LayerGate.Valid]
  have hval_phases : LayerValid n (revSimW k Q Γ T) phaseLayers := by
    intro l hl
    simp only [phaseLayers, List.mem_flatMap] at hl
    obtain ⟨ph, hph_mem, hl'⟩ := hl
    exact layerValid_compilePhaseLayers M eQ eG eS n T α sched ph (hbounds ph hph_mem).2
      tupList qList l hl'
  have hval_clear : LayerValid n (revSimW k Q Γ T) [lClearOut] :=
    layerValid_mkLayer n _ _ fun i hi => by split_ifs <;> simp [LayerGate.copy, LayerGate.Valid, hi]
  have hval_acc : LayerValid n (revSimW k Q Γ T)
      (accAcceptLayers eQ M.accept (revSimW k Q Γ T) outW qList) :=
    layerValid_accAcceptLayers eQ M.accept n (revSimW k Q Γ T) outW houtW (by omega) qList
  have hwf : C.WellFormed :=
    ⟨hWpos, houtW, layerValid_append (layerValid_append (layerValid_append hval_init hval_phases)
      hval_clear) hval_acc⟩
  have hph_depth_tight : phaseLayers.length + (Fintype.card Q + 2) ≤
      revDepthConst k Q Γ * (R + 1) * (Nat.log 2 (T + 1) + 2) := by
    have h1 : ∀ ph ∈ phases,
        (compilePhaseLayers M eQ eG eS n T α sched ph tupList qList).length ≤
          (revDepthConst k Q Γ - (Fintype.card Q + 2)) * (Nat.log 2 (T + 1) + 2) := by
      intro ph hph_mem
      have hbd := (hbounds ph hph_mem).2
      unfold compilePhaseLayers
      split_ifs with h0
      · simp
      · simp only [List.length_append, List.length_cons, List.length_nil, ksFullLayers_length,
          revReconLoop_length,
          list_flatMap_length_const tupList _ (k + 3) (fun t _ => revInitEntry_length ..),
          list_flatMap_length_const qList _ 2 (fun q _ => revApplyQ_length ..), htupLen, hqLen]
        have hlog : Nat.log 2 ph.len + 1 ≤ Nat.log 2 (T + 1) + 2 := by
          have := Nat.log_mono_right (b := 2) (by omega : ph.len ≤ T + 1); omega
        have hfac : 1 ≤ Nat.log 2 (T + 1) + 2 := by omega
        unfold revDepthConst
        have hsub : 2 * Fintype.card Γ ^ k * (k + 4) + (2 * revM k Q Γ + 2) +
            3 * Fintype.card Q + 2 * revM k Q Γ + 12 - (Fintype.card Q + 2) =
            2 * Fintype.card Γ ^ k * (k + 4) + (2 * revM k Q Γ + 2) +
            2 * Fintype.card Q + 2 * revM k Q Γ + 10 := by omega
        rw [hsub]
        have hA : 2 * Fintype.card Γ ^ k * (k + 3) + 2 * Fintype.card Q + revM k Q Γ + 4 ≤
            (2 * Fintype.card Γ ^ k * (k + 4) + 2 * Fintype.card Q + 2 * revM k Q Γ + 10) *
              (Nat.log 2 (T + 1) + 2) := by
          have hle1 : 2 * Fintype.card Γ ^ k * (k + 3) ≤ 2 * Fintype.card Γ ^ k * (k + 4) :=
            Nat.mul_le_mul_left _ (by omega)
          calc 2 * Fintype.card Γ ^ k * (k + 3) + 2 * Fintype.card Q + revM k Q Γ + 4
              ≤ 2 * Fintype.card Γ ^ k * (k + 4) + 2 * Fintype.card Q + 2 * revM k Q Γ + 10 := by
                omega
            _ ≤ _ := Nat.le_mul_of_pos_right _ hfac
        have hB : (2 * revM k Q Γ + 2) * (Nat.log 2 ph.len + 1) ≤
            (2 * revM k Q Γ + 2) * (Nat.log 2 (T + 1) + 2) :=
          Nat.mul_le_mul_left _ hlog
        have hdist : (2 * Fintype.card Γ ^ k * (k + 4) + (2 * revM k Q Γ + 2) +
            2 * Fintype.card Q + 2 * revM k Q Γ + 10) * (Nat.log 2 (T + 1) + 2) =
            (2 * Fintype.card Γ ^ k * (k + 4) + 2 * Fintype.card Q + 2 * revM k Q Γ + 10) *
              (Nat.log 2 (T + 1) + 2) +
            (2 * revM k Q Γ + 2) * (Nat.log 2 (T + 1) + 2) := by ring
        omega
    have hsum : phaseLayers.length ≤
        phases.length * ((revDepthConst k Q Γ - (Fintype.card Q + 2)) * (Nat.log 2 (T + 1) + 2)) := by
      dsimp only [phaseLayers]
      rw [List.length_flatMap]
      exact list_sum_le_mul phases
        (fun ph => (compilePhaseLayers M eQ eG eS n T α sched ph tupList qList).length) _ h1
    have hpl : phases.length ≤ R + 1 := by omega
    have h2 : phases.length * ((revDepthConst k Q Γ - (Fintype.card Q + 2)) *
        (Nat.log 2 (T + 1) + 2)) ≤
        (R + 1) * ((revDepthConst k Q Γ - (Fintype.card Q + 2)) * (Nat.log 2 (T + 1) + 2)) :=
      Nat.mul_le_mul_right _ hpl
    have hge : Fintype.card Q + 2 ≤ revDepthConst k Q Γ := by unfold revDepthConst; omega
    have hfac : 1 ≤ (R + 1) * (Nat.log 2 (T + 1) + 2) :=
      Nat.mul_pos (Nat.succ_pos R) (by omega)
    have hmul : (revDepthConst k Q Γ - (Fintype.card Q + 2)) * ((R + 1) * (Nat.log 2 (T + 1) + 2)) +
        (Fintype.card Q + 2) * ((R + 1) * (Nat.log 2 (T + 1) + 2)) =
        revDepthConst k Q Γ * ((R + 1) * (Nat.log 2 (T + 1) + 2)) := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hge]
    have hq_le : Fintype.card Q + 2 ≤ (Fintype.card Q + 2) * ((R + 1) * (Nat.log 2 (T + 1) + 2)) :=
      Nat.le_mul_of_pos_right _ hfac
    nlinarith
  have hD_le : C.depth ≤ revDepthConst k Q Γ * (R + 1) * (Nat.log 2 (T + 1) + 2) := by
    change allLayers.length ≤ _
    simp only [allLayers, List.length_append, List.length_singleton, accAcceptLayers_length, hqLen]
    omega
  have hW_le : C.width ≤ (2 * Fintype.card Q + 6 * k * Fintype.card Γ +
      3 * revM k Q Γ * revM k Q Γ + revM k Q Γ + 5) * (T + 1) := by
    change revSimW k Q Γ T ≤ _
    have hL : revL T ≤ T + 1 := by unfold revL; omega
    have hwin : 2 * T + 1 ≤ 3 * (T + 1) := by omega
    have h1 : k * (2 * T + 1) * Fintype.card Γ ≤ 3 * k * Fintype.card Γ * (T + 1) := by
      calc k * (2 * T + 1) * Fintype.card Γ = k * Fintype.card Γ * (2 * T + 1) := by ring
        _ ≤ k * Fintype.card Γ * (3 * (T + 1)) := Nat.mul_le_mul_left _ hwin
        _ = 3 * k * Fintype.card Γ * (T + 1) := by ring
    have h2 : 3 * revMatSz k Q Γ T ≤ 3 * revM k Q Γ * revM k Q Γ * (T + 1) := by
      unfold revMatSz
      calc 3 * (revL T * revM k Q Γ * revM k Q Γ) =
          3 * revM k Q Γ * revM k Q Γ * revL T := by ring
        _ ≤ 3 * revM k Q Γ * revM k Q Γ * (T + 1) := Nat.mul_le_mul_left _ hL
    have h3 : revStSz k Q Γ T ≤ revM k Q Γ * (T + 1) := by
      unfold revStSz
      calc revL T * revM k Q Γ = revM k Q Γ * revL T := by ring
        _ ≤ revM k Q Γ * (T + 1) := Nat.mul_le_mul_left _ hL
    have h4 : 2 * Fintype.card Q + 1 ≤ (2 * Fintype.card Q + 2) * (T + 1) := by
      calc 2 * Fintype.card Q + 1 ≤ 2 * Fintype.card Q + 2 := by omega
        _ ≤ (2 * Fintype.card Q + 2) * (T + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos T)
    have h5 : 3 * revL T ≤ 3 * (T + 1) := by omega
    have h6 : (2 * Fintype.card Q + 6 * k * Fintype.card Γ +
        3 * revM k Q Γ * revM k Q Γ + revM k Q Γ + 5) * (T + 1) =
        (2 * Fintype.card Q + 2) * (T + 1) + 3 * k * Fintype.card Γ * (T + 1) +
        3 * k * Fintype.card Γ * (T + 1) + 3 * (T + 1) +
        3 * revM k Q Γ * revM k Q Γ * (T + 1) + revM k Q Γ * (T + 1) := by ring
    have hcfg : revCfgW k Q Γ T = Fintype.card Q + k * (2 * T + 1) * Fintype.card Γ := rfl
    omega
  have hSz_le : C.size ≤ revSizeConst k Q Γ * (R + 1) * (T + 1) * (Nat.log 2 (T + 1) + 2) := by
    unfold LayeredCircuit.size revSizeConst
    calc C.depth * C.width
        ≤ (revDepthConst k Q Γ * (R + 1) * (Nat.log 2 (T + 1) + 2)) *
          ((2 * Fintype.card Q + 6 * k * Fintype.card Γ +
            3 * revM k Q Γ * revM k Q Γ + revM k Q Γ + 5) * (T + 1)) := Nat.mul_le_mul hD_le hW_le
      _ = revDepthConst k Q Γ * (2 * Fintype.card Q + 6 * k * Fintype.card Γ +
            3 * revM k Q Γ * revM k Q Γ + revM k Q Γ + 5) *
          (R + 1) * (T + 1) * (Nat.log 2 (T + 1) + 2) := by ring
  refine ⟨C, hwf, rfl, hD_le, hSz_le, fun x hx => ?_⟩
  have hinit_rel : RevCfgRel eQ eG T (evalLayer x (List.replicate (revSimW k Q Γ T) false) lInit)
      (M.run x α 0) := by
    refine ⟨fun q => ?_, fun j idx g hidx => ?_⟩
    · dsimp only [lInit]
      rw [lookup_evalLayer_mkLayer x _ (revSimW k Q Γ T) _ (eQ q).val (by have := (eQ q).isLt; omega)]
      simp only [(eQ q).isLt, ↓reduceIte, LayerGate.eval, SimTM.run, SimTM.initCfg]
      by_cases h : M.start = q
      · subst h; simp
      · have hne : (eQ M.start).val ≠ (eQ q).val := fun hval => h (eQ.injective (Fin.ext hval))
        simp [h, hne]
    · have hcw := revCfgWire_lt (k := k) (Q := Q) (Γ := Γ) T j idx hidx eG g
      dsimp only [lInit]
      rw [lookup_evalLayer_mkLayer x _ (revSimW k Q Γ T) _ _ (by omega)]
      have hnot : ¬ cfgTapeWire (Fintype.card Q) (Fintype.card Γ) (2 * T + 1) j.val idx (eG g).val <
          Fintype.card Q := by unfold cfgTapeWire; omega
      have hge : Fintype.card Q ≤
          cfgTapeWire (Fintype.card Q) (Fintype.card Γ) (2 * T + 1) j.val idx (eG g).val := by
        unfold cfgTapeWire; omega
      have hoff : cfgTapeWire (Fintype.card Q) (Fintype.card Γ) (2 * T + 1) j.val idx (eG g).val -
          Fintype.card Q = (j.val * (2 * T + 1) + idx) * Fintype.card Γ + (eG g).val := by
        unfold cfgTapeWire; omega
      simp only [hnot, ↓reduceIte, hge, hcw, and_self, hoff, mul_add_mod_eq (eG g).isLt,
        LayerGate.eval, SimTM.run, SimTM.initCfg]
      by_cases h : M.blank = g
      · subst h; simp
      · have hne : (eG M.blank).val ≠ (eG g).val := fun hval => h (eG.injective (Fin.ext hval))
        simp [h, hne]
  have hcover_eval : ∀ (a : ℕ) (ps : List (MonotonePhase k)),
      IsPhaseCover sched a T ps →
      ∀ (v : List Bool), RevCfgRel eQ eG T v (M.run x α a) →
        RevCfgRel eQ eG T
          (evalLayers x (ps.flatMap (fun ph =>
            compilePhaseLayers M eQ eG eS n T α sched ph tupList qList)) v)
          (M.run x α T) := by
    intro a ps; induction ps generalizing a with
    | nil => intro hcov' v hv; have ha : a = T := hcov'; subst ha; simpa [evalLayers] using hv
    | cons ph rest ih =>
        intro ⟨hst, hval, hrest⟩ v hv
        have hbd : ph.start + ph.len ≤ T := by
          have := (isPhaseCover_bounds sched hrest).1; omega
        simp only [List.flatMap_cons, evalLayers_append]
        apply ih (a + ph.len) hrest
        rw [← hst]
        exact evalLayers_compilePhaseLayers M eQ eG eS n T x α hx sched hfol ph hval hbd
          tupList htupAll qList hqAll v (by rwa [hst])
  have hT_rel := hcover_eval 0 phases hcov _ hinit_rel
  set vT := evalLayers x ([lInit] ++ phaseLayers) (List.replicate (revSimW k Q Γ T) false)
  set vC := evalLayer x vT lClearOut
  have hvC_q : ∀ q : Q, lookup vC (eQ q).val = decide ((M.run x α T).state = q) := by
    intro q
    have hq_lt : (eQ q).val < outW := by have := (eQ q).isLt; omega
    rw [lookup_evalLayer_mkLayer x vT (revSimW k Q Γ T) _ _ (by omega)]
    have hne : (eQ q).val ≠ outW := by omega
    simp only [hne, ↓reduceIte, LayerGate.eval_copy]
    exact hT_rel.1 q
  have hvC_out : lookup vC outW = false := by
    rw [lookup_evalLayer_mkLayer x vT (revSimW k Q Γ T) _ outW houtW]; simp [LayerGate.eval]
  unfold LayeredCircuit.eval SimTM.accepts
  simp only [C, allLayers, evalLayers_append, evalLayers]
  change lookup (evalLayers x (accAcceptLayers eQ M.accept (revSimW k Q Γ T) outW qList) vC) outW =
    M.accept (M.run x α T).state
  rw [evalLayers_accAcceptLayers eQ M.accept (revSimW k Q Γ T) outW houtW (by omega) x
    (M.run x α T).state qList vC hvC_q, hvC_out]
  simp [hqAll]

end ReversalToDepth

/-! ## Section 3: Direction 1A — Layered Circuit Width/Size to Oblivious Time/Space -/

/-- Compile a single `LayerGate` into `MicroOp`s assuming `inHead = 0`, `workHead 0 = 0`, and
`workHead 1 = w`, leaving `inHead = 0`, `workHead 0 = 0`, `workHead 1 = w + 1`, and writing the
gate's value to work tape `1` at cell `w`. -/
def compileWidthGate (g : LayerGate) : List MicroOp :=
  (match g with
  | .const b => [.setA b]
  | .input idx => moveInN .R idx ++ [.loadInA] ++ moveInN .L idx
  | .gate op a b =>
      moveWorkN 0 .R a ++ [.loadWorkA 0] ++ moveWorkN 0 .L a ++
      moveWorkN 0 .R b ++ [.loadWorkB 0] ++ moveWorkN 0 .L b ++ [.applyOp op]) ++
  [.storeWorkA 1, .moveWork 1 .R]

/-- Compile a single layer of width `W` into `MicroOp`s: evaluate all gates from tape `0` into
tape `1`, rewind tape `1`, copy tape `1` back to tape `0`, and rewind tapes `0` and `1`. -/
def compileWidthLayer (W : ℕ) (layer : List LayerGate) : List MicroOp :=
  layer.flatMap compileWidthGate ++
  moveWorkN 1 .L W ++
  copyWorkR 1 0 W ++
  moveWorkN 0 .L W ++
  moveWorkN 1 .L W

/-- Compile an entire layered circuit `C` into a width-preserving `MicroOp` program on `microTM`. -/
def compileWidthCircuit (C : LayeredCircuit) : List MicroOp :=
  C.layers.flatMap (compileWidthLayer C.width) ++
  moveWorkN 0 .R C.outputWire ++
  [.loadWorkA 0]

private theorem compileWidthGate_length_le (n W : ℕ) (g : LayerGate) (hg : g.Valid n W) :
    (compileWidthGate g).length ≤ 4 * (n + W) + 5 := by
  cases g with
  | const b => simp [compileWidthGate]
  | input idx =>
      simp only [LayerGate.Valid] at hg
      simp [compileWidthGate, moveInN]; omega
  | gate op a b =>
      simp only [LayerGate.Valid] at hg
      simp [compileWidthGate, moveWorkN]; omega

private theorem execMicroProg_compileWidthGate (x : Word) (W : ℕ) (prev : List Bool)
    (g : LayerGate) (hg : g.Valid x.length W) (m : MicroMem)
    (hin : m.inHead = 0) (hw0 : m.workHead 0 = 0)
    (hprev : ∀ i < W, m.workTape 0 (i : ℤ) = lookup prev i) :
    let out := execMicroProg x (compileWidthGate g) m
    out.inHead = 0 ∧ out.workHead 0 = 0 ∧ out.workHead 1 = m.workHead 1 + 1 ∧
    out.workHead 2 = m.workHead 2 ∧
    (∀ pos, out.workTape 0 pos = m.workTape 0 pos) ∧
    (∀ pos, out.workTape 1 pos = if pos = m.workHead 1 then g.eval x prev else m.workTape 1 pos) := by
  cases g with
  | const b =>
      refine ⟨?_, ?_, ?_, ?_, fun pos => ?_, fun pos => ?_⟩
      · simp [compileWidthGate, execMicroOp, MicroOp.inDir, Dir.toInt, hin]
      · simp [compileWidthGate, execMicroOp, MicroOp.workDir, Dir.toInt, hw0]
      · simp [compileWidthGate, execMicroOp, MicroOp.workDir, Dir.toInt]
      · simp [compileWidthGate, execMicroOp, MicroOp.workDir, Dir.toInt]
      · simp only [compileWidthGate, execMicroProg_append, execMicroProg_cons, execMicroProg_nil,
          execMicroOp_workTape_moveWork, execMicroOp_workTape_storeWorkA, execMicroOp_workTape_setA]
        simp
      · simp only [compileWidthGate, execMicroProg_append, execMicroProg_cons, execMicroProg_nil,
          execMicroOp_workTape_moveWork, execMicroOp_workTape_storeWorkA, execMicroOp_workTape_setA]
        simp [execMicroOp, microNextA, MicroOp.workDir, Dir.toInt, LayerGate.eval]
  | input idx =>
      simp only [LayerGate.Valid] at hg
      refine ⟨?_, ?_, ?_, ?_, fun pos => ?_, fun pos => ?_⟩
      · simp [compileWidthGate, execMicroProg_moveInN, execMicroOp, MicroOp.inDir, Dir.toInt, hin]
      · simp [compileWidthGate, execMicroProg_moveInN, execMicroOp, MicroOp.workDir, Dir.toInt, hw0]
      · simp [compileWidthGate, execMicroProg_moveInN, execMicroOp, MicroOp.workDir, Dir.toInt]
      · simp [compileWidthGate, execMicroProg_moveInN, execMicroOp, MicroOp.workDir, Dir.toInt]
      · simp only [compileWidthGate, execMicroProg_append, execMicroProg_moveInN,
          execMicroProg_cons, execMicroProg_nil, execMicroOp_workTape_moveWork,
          execMicroOp_workTape_storeWorkA, execMicroOp_workTape_loadInA]
        simp
      · simp only [compileWidthGate, execMicroProg_append, execMicroProg_moveInN,
          execMicroProg_cons, execMicroProg_nil, execMicroOp_workTape_moveWork,
          execMicroOp_workTape_storeWorkA, execMicroOp_workTape_loadInA]
        simp [execMicroOp, microNextA, MicroOp.workDir, Dir.toInt, LayerGate.eval, hin,
          readROTape, hg, lookup]
  | gate op a b =>
      simp only [LayerGate.Valid] at hg
      refine ⟨?_, ?_, ?_, ?_, fun pos => ?_, fun pos => ?_⟩
      · simp [compileWidthGate, execMicroProg_moveWorkN, execMicroOp, MicroOp.inDir, Dir.toInt, hin]
      · simp [compileWidthGate, execMicroProg_moveWorkN, execMicroOp, MicroOp.workDir, Dir.toInt, hw0]
      · simp [compileWidthGate, execMicroProg_moveWorkN, execMicroOp, MicroOp.workDir, Dir.toInt]
      · simp [compileWidthGate, execMicroProg_moveWorkN, execMicroOp, MicroOp.workDir, Dir.toInt]
      · simp only [compileWidthGate, execMicroProg_append, execMicroProg_moveWorkN,
          execMicroProg_cons, execMicroProg_nil, execMicroOp_workTape_moveWork,
          execMicroOp_workTape_storeWorkA, execMicroOp_workTape_applyOp,
          execMicroOp_workTape_loadWorkB, execMicroOp_workTape_loadWorkA]
        simp
      · simp only [compileWidthGate, execMicroProg_append, execMicroProg_moveWorkN,
          execMicroProg_cons, execMicroProg_nil, execMicroOp_workTape_moveWork,
          execMicroOp_workTape_storeWorkA, execMicroOp_workTape_applyOp,
          execMicroOp_workTape_loadWorkB, execMicroOp_workTape_loadWorkA]
        simp [execMicroOp, microNextA, microNextB, MicroOp.workDir, Dir.toInt, hw0,
          hprev a hg.1, hprev b hg.2, LayerGate.eval]

private theorem microSpaceBound_compileWidthGate (n W : ℕ) (g : LayerGate) (hg : g.Valid n W)
    (m : MicroMem) (hw0 : m.workHead 0 = 0)
    (hw1 : 0 ≤ m.workHead 1 ∧ m.workHead 1 < W) (hw2 : m.workHead 2 = 0) :
    MicroSpaceBound (W + 1) m (compileWidthGate g) := by
  have hm : ∀ j : Fin 3, 0 ≤ m.workHead j ∧ m.workHead j < (W + 1 : ℕ) := by
    intro j; fin_cases j <;> simp [hw0, hw2]; omega
  have htail : ∀ m' : MicroMem, m'.workHead = m.workHead →
      MicroSpaceBound (W + 1) m' [.storeWorkA 1, .moveWork 1 .R] := by
    intro m' hmw
    refine microSpaceBound_congr (W + 1) _ m m' hmw.symm ?_
    refine ⟨hm, fun j => by simpa [execMicroOp, MicroOp.workDir, Dir.toInt] using hm j, fun j => ?_⟩
    fin_cases j <;> simp [execMicroOp, MicroOp.workDir, Dir.toInt, hw0, hw2]; omega
  cases g with
  | const b =>
      refine ⟨hm, htail (execMicroOp [] (.setA b) m) ?_⟩
      funext j; simp [execMicroOp, MicroOp.workDir, Dir.toInt]
  | input idx =>
      simp only [compileWidthGate]
      refine microSpaceBound_append (W + 1) [] m _ _
        (microSpaceBound_append (W + 1) [] m _ _
          (microSpaceBound_append (W + 1) [] m _ _ (microSpaceBound_moveInN (W + 1) .R idx m hm) ?_)
          ?_) (htail _ ?_)
      · refine ⟨fun j => by simpa [execMicroProg_moveInN] using hm j,
          fun j => by simpa [execMicroProg_moveInN, execMicroOp, MicroOp.workDir, Dir.toInt] using hm j⟩
      · exact microSpaceBound_moveInN (W + 1) .L idx _ fun j => by
          simpa [execMicroProg_moveInN, execMicroOp, MicroOp.workDir, Dir.toInt] using hm j
      · funext j; simp [execMicroProg_moveInN, execMicroOp, MicroOp.workDir, Dir.toInt]
  | gate op a b =>
      simp only [LayerGate.Valid] at hg
      have hreadOp : ∀ (r : ℕ) (hr : r < W) (ld : MicroOp),
          (∀ j : Fin 3, ld.workDir j = .S) →
          ∀ m0 : MicroMem, m0.workHead = m.workHead →
            MicroSpaceBound (W + 1) m0 (moveWorkN 0 .R r ++ [ld] ++ moveWorkN 0 .L r) ∧
            (execMicroProg [] (moveWorkN 0 .R r ++ [ld] ++ moveWorkN 0 .L r) m0).workHead =
              m.workHead := by
        intro r hr ld hld m0 hm0
        have hm0' : ∀ j : Fin 3, 0 ≤ m0.workHead j ∧ m0.workHead j < (W + 1 : ℕ) := by
          intro j; rw [hm0]; exact hm j
        have hw0' : m0.workHead 0 = 0 := by rw [hm0]; exact hw0
        have hstep1 : MicroSpaceBound (W + 1) m0 (moveWorkN 0 .R r ++ [ld]) := by
          refine microSpaceBound_append (W + 1) [] m0 _ _
            (microSpaceBound_moveWorkN_R (W + 1) 0 r m0 hm0' (by omega))
            ⟨fun j => by
              rw [execMicroProg_moveWorkN]; fin_cases j <;> simp [hm0, hw0, hw2, Dir.toInt] <;> omega,
             fun j => by
              simp only [execMicroOp, hld, Dir.toInt, add_zero, execMicroProg_moveWorkN]
              fin_cases j <;> simp [hm0, hw0, hw2] <;> omega⟩
        refine ⟨microSpaceBound_append (W + 1) [] m0 _ _ hstep1
          (microSpaceBound_moveWorkN_L (W + 1) 0 r _
            (fun j => by
              simp only [execMicroProg_append, execMicroProg_cons, execMicroProg_nil, execMicroOp,
                hld, Dir.toInt, add_zero, execMicroProg_moveWorkN]
              fin_cases j <;> simp [hm0, hw0, hw2] <;> omega)
            (by simp [execMicroProg_append, execMicroProg_cons, execMicroProg_nil, execMicroOp,
              hld, Dir.toInt, execMicroProg_moveWorkN, hw0'])), ?_⟩
        funext j
        simp only [execMicroProg_append, execMicroProg_cons, execMicroProg_nil, execMicroOp,
          hld, Dir.toInt, add_zero, execMicroProg_moveWorkN]
        fin_cases j <;> simp [hm0, hw0]
      obtain ⟨hsA, hwA⟩ := hreadOp a hg.1 (.loadWorkA 0) (fun _ => rfl) m rfl
      set mA := execMicroProg [] (moveWorkN 0 .R a ++ [.loadWorkA 0] ++ moveWorkN 0 .L a) m
      obtain ⟨hsB, hwB⟩ := hreadOp b hg.2 (.loadWorkB 0) (fun _ => rfl) mA hwA
      have hreassoc : compileWidthGate (.gate op a b) =
          (moveWorkN 0 .R a ++ [.loadWorkA 0] ++ moveWorkN 0 .L a) ++
          ((moveWorkN 0 .R b ++ [.loadWorkB 0] ++ moveWorkN 0 .L b) ++
            ([.applyOp op] ++ [.storeWorkA 1, .moveWork 1 .R])) := by
        simp [compileWidthGate, List.append_assoc]
      rw [hreassoc]
      refine microSpaceBound_append (W + 1) [] m _ _ hsA
        (microSpaceBound_append (W + 1) [] mA _ _ hsB ?_)
      set mB := execMicroProg [] (moveWorkN 0 .R b ++ [.loadWorkB 0] ++ moveWorkN 0 .L b) mA
      refine microSpaceBound_append (W + 1) [] mB [.applyOp op] _ ?_ (htail _ ?_)
      · refine ⟨fun j => by rw [show mB.workHead = m.workHead from hwB]; exact hm j,
          fun j => by
            simp only [execMicroOp, MicroOp.workDir, Dir.toInt, add_zero]
            rw [show mB.workHead = m.workHead from hwB]; exact hm j⟩
      · funext j
        simp only [execMicroProg_cons, execMicroProg_nil, execMicroOp, MicroOp.workDir, Dir.toInt,
          add_zero]
        exact congrFun hwB j

private theorem execMicroProg_compileWidthLayer (x : Word) (W : ℕ) (layer : List LayerGate)
    (hlen : layer.length = W) (hval : ∀ g ∈ layer, g.Valid x.length W) (prev : List Bool)
    (m : MicroMem) (hin : m.inHead = 0) (hw : ∀ j : Fin 3, m.workHead j = 0)
    (hprev : ∀ i < W, m.workTape 0 (i : ℤ) = lookup prev i) :
    let out := execMicroProg x (compileWidthLayer W layer) m
    out.inHead = 0 ∧ (∀ j : Fin 3, out.workHead j = 0) ∧
    (∀ i < W, out.workTape 0 (i : ℤ) = lookup (evalLayer x prev layer) i) ∧
    MicroSpaceBound (W + 1) m (compileWidthLayer W layer) := by
  have hgates : ∀ (gs : List LayerGate) (k : ℕ) (m0 : MicroMem),
      k + gs.length ≤ W → (∀ g ∈ gs, g.Valid x.length W) →
      m0.inHead = 0 → m0.workHead 0 = 0 → m0.workHead 1 = (k : ℤ) → m0.workHead 2 = 0 →
      (∀ i < W, m0.workTape 0 (i : ℤ) = lookup prev i) →
      let out := execMicroProg x (gs.flatMap compileWidthGate) m0
      out.inHead = 0 ∧ out.workHead 0 = 0 ∧ out.workHead 1 = ((k + gs.length : ℕ) : ℤ) ∧
      out.workHead 2 = 0 ∧
      (∀ pos, out.workTape 0 pos = m0.workTape 0 pos) ∧
      (∀ i, i < k → out.workTape 1 (i : ℤ) = m0.workTape 1 (i : ℤ)) ∧
      (∀ i (hi : i < gs.length), out.workTape 1 ((k + i : ℕ) : ℤ) = (gs[i]).eval x prev) ∧
      MicroSpaceBound (W + 1) m0 (gs.flatMap compileWidthGate) := by
    intro gs; induction gs with
    | nil =>
        intro k m0 _ _ hi0 h0 h1 h2 _
        exact ⟨hi0, h0, by simpa using h1, h2, fun _ => rfl, fun _ _ => rfl,
          fun i hi => by simp at hi, fun j => by fin_cases j <;> simp_all; omega⟩
    | cons g rest ih =>
        intro k m0 hle hv hi0 h0 h1 h2 hp0
        simp only [List.flatMap_cons, execMicroProg_append]
        have hgv := hv g (List.mem_cons_self ..)
        obtain ⟨hi1, hw01, hw11, hw21, ht01, ht11⟩ :=
          execMicroProg_compileWidthGate x W prev g hgv m0 hi0 h0 hp0
        have hsb1 := microSpaceBound_compileWidthGate x.length W g hgv m0 h0
          (by simp only [List.length_cons] at hle; omega) h2
        obtain ⟨hi2, hw02, hw12, hw22, ht02, ht12_pre, ht12_in, hsb2⟩ :=
          ih (k + 1) (execMicroProg x (compileWidthGate g) m0)
            (by simp only [List.length_cons] at hle; omega)
            (fun g' hg' => hv g' (List.mem_cons_of_mem _ hg'))
            hi1 hw01 (by push_cast; omega) (hw21.trans h2)
            (fun i hi => (ht01 (i : ℤ)).trans (hp0 i hi))
        refine ⟨hi2, hw02, by simp only [List.length_cons]; push_cast at hw12 ⊢; omega, hw22,
          fun pos => (ht02 pos).trans (ht01 pos),
          fun i hi => (ht12_pre i (by omega)).trans (by rw [ht11]; simp [h1, show (i : ℤ) ≠ k by omega]),
          fun i hi => ?_, microSpaceBound_append (W + 1) x m0 _ _ hsb1 hsb2⟩
        cases i with
        | zero =>
            simpa [h1] using (ht12_pre k (by omega)).trans (by rw [ht11]; simp [h1])
        | succ i' =>
            have hidx : k + (i' + 1) = (k + 1) + i' := by omega
            rw [hidx]
            exact ht12_in i' (by simpa using hi)
  obtain ⟨hi1, hw01, hw11, hw21, ht01, _, ht11, hsb1⟩ :=
    hgates layer 0 m (by omega) hval hin (hw 0) (by simpa using hw 1) (hw 2) hprev
  set m1 := execMicroProg x (layer.flatMap compileWidthGate) m
  set m2 := execMicroProg x (moveWorkN 1 .L W) m1
  set m3 := execMicroProg x (copyWorkR 1 0 W) m2
  set m4 := execMicroProg x (moveWorkN 0 .L W) m3
  set m5 := execMicroProg x (moveWorkN 1 .L W) m4
  have hm2_eq : m2 = ⟨m1.rA, m1.rB, m1.inHead,
      fun i => if i = 1 then m1.workHead 1 + (W : ℤ) * Dir.L.toInt else m1.workHead i, m1.workTape⟩ :=
    execMicroProg_moveWorkN x 1 .L W m1
  have hm2_wh : ∀ j : Fin 3, m2.workHead j = 0 := by
    intro j; rw [hm2_eq]; fin_cases j <;> simp [hw01, hw11, hw21, hlen, Dir.toInt]
  have hm2_in : m2.inHead = 0 := by rw [hm2_eq]; exact hi1
  have hm3_spec := execMicroProg_copyWorkR x 1 0 (by decide) W m2
  have hm3_in : m3.inHead = m2.inHead := hm3_spec.1
  have hm3_wh : ∀ j : Fin 3, m3.workHead j =
      if j = 1 ∨ j = 0 then m2.workHead j + (W : ℤ) else m2.workHead j := hm3_spec.2.1
  have hm3_tp : ∀ j pos, m3.workTape j pos =
      if j = 0 ∧ m2.workHead 0 ≤ pos ∧ pos < m2.workHead 0 + (W : ℤ) then
        m2.workTape 1 (m2.workHead 1 + (pos - m2.workHead 0))
      else m2.workTape j pos := hm3_spec.2.2
  have hm4_eq : m4 = ⟨m3.rA, m3.rB, m3.inHead,
      fun i => if i = 0 then m3.workHead 0 + (W : ℤ) * Dir.L.toInt else m3.workHead i, m3.workTape⟩ :=
    execMicroProg_moveWorkN x 0 .L W m3
  have hm5_eq : m5 = ⟨m4.rA, m4.rB, m4.inHead,
      fun i => if i = 1 then m4.workHead 1 + (W : ℤ) * Dir.L.toInt else m4.workHead i, m4.workTape⟩ :=
    execMicroProg_moveWorkN x 1 .L W m4
  have hout : execMicroProg x (compileWidthLayer W layer) m = m5 := by
    simp [compileWidthLayer, m5, m4, m3, m2, m1]
  rw [hout]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hm5_eq, hm4_eq]; exact hm3_in.trans hm2_in
  · intro j; rw [hm5_eq, hm4_eq]
    fin_cases j <;> simp [hm3_wh, hm2_wh, Dir.toInt]
  · intro i hi
    rw [hm5_eq, hm4_eq]; dsimp only
    rw [hm3_tp 0 (i : ℤ), hm2_wh 0, hm2_wh 1]
    simp only [true_and, Int.natCast_nonneg, zero_add, Int.ofNat_lt.mpr hi, ↓reduceIte, sub_zero]
    rw [hm2_eq]; dsimp only
    rw [lookup_evalLayer x prev layer i (by omega)]
    simpa using ht11 i (by omega)
  · simp only [compileWidthLayer, List.append_assoc]
    refine microSpaceBound_append (W + 1) x m _ _ hsb1
      (microSpaceBound_append (W + 1) x m1 _ _
        (microSpaceBound_moveWorkN_L (W + 1) 1 W m1
          (fun j => by fin_cases j <;> simp [hw01, hw11, hw21, hlen])
          (by simp [hw11, hlen]))
        (microSpaceBound_append (W + 1) x m2 _ _
          (microSpaceBound_copyWorkR (W + 1) 1 0 (by decide) W m2
            (fun j => by simp [hm2_wh]) (by simp [hm2_wh]) (by simp [hm2_wh]))
          (microSpaceBound_append (W + 1) x m3 _ _
            (microSpaceBound_moveWorkN_L (W + 1) 0 W m3
              (fun j => by fin_cases j <;> simp [hm3_wh, hm2_wh])
              (by simp [hm3_wh, hm2_wh]))
            (microSpaceBound_moveWorkN_L (W + 1) 1 W m4
              (fun j => by rw [hm4_eq]; fin_cases j <;> simp [hm3_wh, hm2_wh, Dir.toInt])
              (by rw [hm4_eq]; simp [hm3_wh, hm2_wh])))))

/-- **Direction 1A (`SIZE_WIDTH(S, W) ⊆ TISP_oblivious(O(S · (n + W)), O(W))`):**
Every well-formed layered Boolean circuit `C` on `n` inputs compiles into an oblivious 3-work-tape
`microTM` program using work space `≤ C.width + 1` and time
`≤ 6 * ((4 * (n + C.width) + 12) * C.size + C.width + 1)`. -/
theorem layeredCircuit_to_oblivious_tisp (C : LayeredCircuit) (hC : C.WellFormed) :
    let ops := compileWidthCircuit C
    let α := encodeMicroProg ops
    let T := 6 * ops.length
    let sched := microSchedule ops
    microTM.FollowsSchedule C.varCount α T sched ∧
    sched.SpaceBounded T (C.width + 1) ∧
    T ≤ 6 * ((4 * (C.varCount + C.width) + 12) * C.size + C.width + 1) ∧
    ∀ x : Word, x.length = C.varCount → microTM.accepts x α T = C.eval x := by
  intro ops α T sched
  obtain ⟨hfol, _, hrun, hsp_bridge⟩ := microTM_run_program C.varCount ops
  have hlayers_eval : ∀ (x : Word), x.length = C.varCount →
      ∀ (ls : List (List LayerGate)) (prev : List Bool) (m : MicroMem),
        (∀ l ∈ ls, l.length = C.width ∧ ∀ g ∈ l, g.Valid C.varCount C.width) →
        m.inHead = 0 → (∀ j : Fin 3, m.workHead j = 0) →
        (∀ i < C.width, m.workTape 0 (i : ℤ) = lookup prev i) →
        let out := execMicroProg x (ls.flatMap (compileWidthLayer C.width)) m
        out.inHead = 0 ∧ (∀ j : Fin 3, out.workHead j = 0) ∧
        (∀ i < C.width, out.workTape 0 (i : ℤ) = lookup (evalLayers x ls prev) i) ∧
        MicroSpaceBound (C.width + 1) m (ls.flatMap (compileWidthLayer C.width)) := by
    intro x hx ls; induction ls with
    | nil =>
        intro prev m _ hi hw hp
        exact ⟨hi, hw, hp, fun j => by simp [hw j]⟩
    | cons l rest ih =>
        intro prev m hvl hi hw hp
        simp only [List.flatMap_cons, execMicroProg_append, evalLayers]
        obtain ⟨hlen, hvg⟩ := hvl l (List.mem_cons_self ..)
        obtain ⟨hi1, hw1, ht1, hsb1⟩ := execMicroProg_compileWidthLayer x C.width l hlen
          (by simpa [hx] using hvg) prev m hi hw hp
        obtain ⟨hi2, hw2, ht2, hsb2⟩ := ih (evalLayer x prev l) _
          (fun l' hl' => hvl l' (List.mem_cons_of_mem _ hl')) hi1 hw1 ht1
        exact ⟨hi2, hw2, ht2, microSpaceBound_append (C.width + 1) x m _ _ hsb1 hsb2⟩
  have hlen_ops : ops.length ≤ (4 * (C.varCount + C.width) + 12) * C.size + C.width + 1 := by
    have hlayer_len : ∀ l ∈ C.layers,
        (compileWidthLayer C.width l).length ≤ (4 * (C.varCount + C.width) + 12) * C.width := by
      intro l hl
      obtain ⟨hlen, hvg⟩ := hC.2.2 l hl
      have hfl : (l.flatMap compileWidthGate).length ≤ (4 * (C.varCount + C.width) + 5) * C.width := by
        rw [List.length_flatMap]
        calc (l.map (fun g => (compileWidthGate g).length)).sum
            ≤ l.length * (4 * (C.varCount + C.width) + 5) :=
              list_sum_le_mul l (fun g => (compileWidthGate g).length)
                (4 * (C.varCount + C.width) + 5) (fun g hg => compileWidthGate_length_le _ _ g (hvg g hg))
          _ = (4 * (C.varCount + C.width) + 5) * C.width := by rw [hlen, Nat.mul_comm]
      have hcp : (copyWorkR 1 0 C.width).length = 4 * C.width := by
        unfold copyWorkR
        rw [List.length_flatten, List.map_replicate, List.sum_replicate]; simp; omega
      simp only [compileWidthLayer, List.length_append, moveWorkN, List.length_replicate, hcp]
      linarith
    have hflat : (C.layers.flatMap (compileWidthLayer C.width)).length ≤
        (4 * (C.varCount + C.width) + 12) * C.size := by
      rw [List.length_flatMap]
      calc (C.layers.map (fun l => (compileWidthLayer C.width l).length)).sum
          ≤ C.layers.length * ((4 * (C.varCount + C.width) + 12) * C.width) :=
            list_sum_le_mul C.layers (fun l => (compileWidthLayer C.width l).length)
              ((4 * (C.varCount + C.width) + 12) * C.width) hlayer_len
        _ = (4 * (C.varCount + C.width) + 12) * C.size := by
            unfold LayeredCircuit.size LayeredCircuit.depth; ring
    simp only [ops, compileWidthCircuit, List.length_append, List.length_singleton, moveWorkN,
      List.length_replicate]
    have hout : C.outputWire < C.width := hC.2.1
    omega
  have hsb_full : MicroSpaceBound (C.width + 1) initMicroMem ops := by
    obtain ⟨_, hw1, _, hsb1⟩ := hlayers_eval (List.replicate C.varCount false) (by simp)
      C.layers (List.replicate C.width false) initMicroMem hC.2.2 rfl (fun _ => rfl)
      (fun i hi => by simp [initMicroMem, lookup, hi])
    simp only [ops, compileWidthCircuit, List.append_assoc]
    refine microSpaceBound_append (C.width + 1) (List.replicate C.varCount false) initMicroMem _ _
      hsb1 (microSpaceBound_append (C.width + 1) (List.replicate C.varCount false) _ _ _
        (microSpaceBound_moveWorkN_R (C.width + 1) 0 C.outputWire _
          (fun j => by simp [hw1 j]) (by simp [hw1 0]; have := hC.2.1; omega))
        ⟨fun j => by
          rw [execMicroProg_moveWorkN]; fin_cases j <;> simp [hw1, Dir.toInt];
          have := hC.2.1; omega,
         fun j => by
          simp only [execMicroOp, MicroOp.workDir, Dir.toInt, add_zero, execMicroProg_moveWorkN]
          fin_cases j <;> simp [hw1]; have := hC.2.1; omega⟩)
  refine ⟨hfol, hsp_bridge (C.width + 1) hsb_full, by omega, fun x hx => ?_⟩
  rw [(hrun x).2]
  obtain ⟨_, hw1, ht1, _⟩ := hlayers_eval x hx C.layers (List.replicate C.width false) initMicroMem
    hC.2.2 rfl (fun _ => rfl) (fun i hi => by simp [initMicroMem, lookup, hi])
  simp only [ops, compileWidthCircuit, execMicroProg_append, execMicroProg_moveWorkN,
    execMicroProg_cons, execMicroProg_nil, execMicroOp, microNextA, hw1 0, zero_add, Dir.toInt,
    mul_one, ↓reduceIte, ht1 C.outputWire hC.2.1, LayeredCircuit.eval]


end PNP.Pipp79
