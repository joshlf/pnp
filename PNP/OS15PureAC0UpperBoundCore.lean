/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OS15AC0pCompressionLowerBoundCore

/-!
# OS '15 Single-Round Pure-`AC⁰_d` Compression Upper Bound (`Lemma 3.1`) & Two-Sided `Theorem 1.1`

This module formalizes the matching single-round pure-`AC⁰_d` compression upper bound (`Lemma 3.1`)
and the two-sided `Theorem 1.1` characterization for `Majority_N` from Igor Carboni Oliveira and
Rahul Santhanam, *Majority is Incompressible by `AC⁰[p]` Circuits*, *30th Conference on
Computational Complexity (CCC 2015)*, LIPIcs Vol. 33, pp. 124–157
(`https://doi.org/10.4230/LIPIcs.CCC.2015.124`; *ECCC TR14-173*,
`https://eccc.weizmann.ac.il/report/2014/173/`):

1. **Pure-`AC⁰` Predicates & Dual-Rail Layer-Collapse Engine (`Section 1`):**
   - Defines `IsPureAC0Gate`, `IsPureAC0Circuit`, `IsPureAC0Protocol`, and `IsSingleRoundProtocol`.
   - Builds an inductive dual-rail alternating positive-DNF / positive-CNF layer-collapse engine
     (`DualRailBundle`, `baseDualRailBundle`, `stepDualRailBundle`, `extractDualRailCircuit`) that
     iteratively sums Hamming weights in `(d - 1)` block-summing stages of width `s_0 = 1`,
     `s_k = k * ⌈log₂(⌊log₂ n⌋ + 1)⌉` (`k ≥ 1`) with **exact depth `≤ d`** and cubic size `≤ n^3`
     (exponent `3` independent of `d`).
2. **Matching Single-Round Upper Bound (`Lemma 3.1`) & Two-Sided `Theorem 1.1`:**
   - Proves `os15_lemma_3_1_pure_ac0_upper_bound`: every symmetric Boolean function on `n` bits
     admits a single-round pure-`AC⁰_d` compression protocol of depth `≤ d`, size `≤ n^3`, and
     communication cost `≤ 64^(d - 1) * (d - 1)! * n * (log log n / log n)^(d - 1)`.
   - Packages `os15_theorem_1_1_two_sided_majority_compression`, uniting `Theorem 3.7(i)`
     (`N / (log N)^(2d + 11)` lower bound across arbitrary rounds and all primes `p`) with
     `Lemma 3.1` (`O_d(N (log log N / log N)^(d - 1))` single-round pure-`AC⁰_d` upper bound).
-/

set_option autoImplicit false

namespace PNP.OS15PureAC0UpperBoundCore

open scoped BigOperators
open PNP.Smol93HilbertDimensionCore
open PNP.Smol93ExactModAndMajDegreeCore
open PNP.Smol93AC0pLinearAlgebraLBTheorem
open PNP.OS15ProbPolyLowErrorCore
open PNP.OS15DisjointORModQLowerBoundCore
open PNP.OS15AC0pCompressionLowerBoundCore

/-! ## Section 1: Single-Round Pure-`AC⁰_d` Upper Bound (`Lemma 3.1`) & Two-Sided `Theorem 1.1` -/

/-- Predicate stating that an `AC0pGateOp` uses no `.modP` modular-counting gate (`const`, `not`,
`bigOr`, or `bigAnd` only). -/
def IsPureAC0Gate {m : Nat} : AC0pGateOp m → Prop
  | .modP _ => False
  | _ => True

/-- Predicate stating that every internal gate of `C : AC0pDagCircuit n p` is a pure `AC⁰` gate. -/
def IsPureAC0Circuit {n p : Nat} (C : AC0pDagCircuit n p) : Prop :=
  ∀ i : Fin C.numGates, IsPureAC0Gate (C.gates i)

/-- Predicate stating that every Alice round circuit in `proto` is a pure `AC⁰` circuit. -/
def IsPureAC0Protocol {n p : Nat} (proto : AC0pCompressionProtocol n p) : Prop :=
  ∀ (i : Fin proto.rounds) (k : Fin (proto.aliceBits i)),
    IsPureAC0Circuit (proto.aliceCircuits i k)

/-- Predicate stating that `proto` is a one-way single-round Alice-to-Bob compression protocol
(`rounds ≤ 1` and Bob sends `0` bits). -/
def IsSingleRoundProtocol {n p : Nat} (proto : AC0pCompressionProtocol n p) : Prop :=
  proto.rounds ≤ 1 ∧ ∀ i : Fin proto.rounds, proto.bobBits i = 0

private def castGateOpLe {m₁ m₂ : Nat} (h : m₁ ≤ m₂) : AC0pGateOp m₁ → AC0pGateOp m₂
  | .const b => .const b
  | .not u => .not ⟨u.val, lt_of_lt_of_le u.isLt h⟩
  | .bigOr ws =>
      .bigOr (ws.map ⟨fun u : Fin m₁ => (⟨u.val, lt_of_lt_of_le u.isLt h⟩ : Fin m₂),
        fun a b hab => Fin.ext (by simpa using congrArg (fun z : Fin m₂ => z.val) hab)⟩)
  | .bigAnd ws =>
      .bigAnd (ws.map ⟨fun u : Fin m₁ => (⟨u.val, lt_of_lt_of_le u.isLt h⟩ : Fin m₂),
        fun a b hab => Fin.ext (by simpa using congrArg (fun z : Fin m₂ => z.val) hab)⟩)
  | .modP ws =>
      .modP (ws.map ⟨fun u : Fin m₁ => (⟨u.val, lt_of_lt_of_le u.isLt h⟩ : Fin m₂),
        fun a b hab => Fin.ext (by simpa using congrArg (fun z : Fin m₂ => z.val) hab)⟩)

private theorem castGateOpLe_isPure {m₁ m₂ : Nat} (h : m₁ ≤ m₂) (g : AC0pGateOp m₁)
    (_hp : IsPureAC0Gate g) : IsPureAC0Gate (castGateOpLe h g) := by
  cases g <;> trivial

private theorem circuit_prefix_preserve {n p : Nat} (C C' : AC0pDagCircuit n p)
    (hle : C.numGates ≤ C'.numGates)
    (hagree : ∀ i : Fin C.numGates,
      C'.gates ⟨i.val, lt_of_lt_of_le i.isLt hle⟩ = C.gates i) :
    (∀ (x : Cube n) (w : Fin (n + C.numGates)),
      C'.evalWire x ⟨w.val, by have := w.isLt; omega⟩ = C.evalWire x w) ∧
    (∀ w : Fin (n + C.numGates),
      C'.wireDepth ⟨w.val, by have := w.isLt; omega⟩ = C.wireDepth w) := by
  refine ⟨fun x w₀ => ?_, fun w₀ => ?_⟩
  · suffices ∀ (m : Nat) (w : Fin (n + C.numGates)), w.val = m →
        C'.evalWire x ⟨w.val, by have := w.isLt; omega⟩ = C.evalWire x w from
      this w₀.val w₀ rfl
    intro m; induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro w hm
      by_cases hlt : w.val < n
      · rw [evalWire_input C' x _ hlt, evalWire_input C x w hlt]
      · have hi_lt : w.val - n < C.numGates := by have := w.isLt; omega
        have hlt' : ¬ (⟨w.val, by have := w.isLt; omega⟩ : Fin (n + C'.numGates)).val < n := hlt
        rw [evalWire_gate C' x _ hlt' ⟨w.val - n, lt_of_lt_of_le hi_lt hle⟩ rfl,
          evalWire_gate C x w hlt ⟨w.val - n, hi_lt⟩ rfl, hagree ⟨w.val - n, hi_lt⟩]
        cases C.gates ⟨w.val - n, hi_lt⟩ with
        | const _ => rfl
        | not u =>
          dsimp only
          have hub : u.val < n + (w.val - n) := u.isLt
          exact congrArg Bool.not (ih u.val (by omega) ⟨u.val, by omega⟩ rfl)
        | bigOr ws =>
          dsimp only; apply decide_eq_decide.mpr
          exact ⟨fun ⟨u, hu, he⟩ =>
                   have hub : u.val < n + (w.val - n) := u.isLt
                   ⟨u, hu, (ih u.val (by omega) ⟨u.val, by omega⟩ rfl).symm.trans he⟩,
                 fun ⟨u, hu, he⟩ =>
                   have hub : u.val < n + (w.val - n) := u.isLt
                   ⟨u, hu, (ih u.val (by omega) ⟨u.val, by omega⟩ rfl).trans he⟩⟩
        | bigAnd ws =>
          dsimp only; apply decide_eq_decide.mpr
          exact ⟨fun hall u hu =>
                   have hub : u.val < n + (w.val - n) := u.isLt
                   (ih u.val (by omega) ⟨u.val, by omega⟩ rfl).symm.trans (hall u hu),
                 fun hall u hu =>
                   have hub : u.val < n + (w.val - n) := u.isLt
                   (ih u.val (by omega) ⟨u.val, by omega⟩ rfl).trans (hall u hu)⟩
        | modP ws =>
          dsimp only; apply decide_eq_decide.mpr
          have hf : ws.filter (fun u => C'.evalWire x
              ⟨u.val, by have hub : u.val < n + (w.val - n) := u.isLt; omega⟩ = true) =
            ws.filter (fun u => C.evalWire x
              ⟨u.val, by have hub : u.val < n + (w.val - n) := u.isLt; omega⟩ = true) := by
            apply Finset.filter_congr; intro u _
            have hub : u.val < n + (w.val - n) := u.isLt
            rw [ih u.val (by omega) ⟨u.val, by omega⟩ rfl]
          rw [hf]
  · suffices ∀ (m : Nat) (w : Fin (n + C.numGates)), w.val = m →
        C'.wireDepth ⟨w.val, by have := w.isLt; omega⟩ = C.wireDepth w from
      this w₀.val w₀ rfl
    intro m; induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro w hm
      by_cases hlt : w.val < n
      · rw [wireDepth_input C' _ hlt, wireDepth_input C w hlt]
      · have hi_lt : w.val - n < C.numGates := by have := w.isLt; omega
        have hlt' : ¬ (⟨w.val, by have := w.isLt; omega⟩ : Fin (n + C'.numGates)).val < n := hlt
        rw [wireDepth_gate C' _ hlt' ⟨w.val - n, lt_of_lt_of_le hi_lt hle⟩ rfl,
          wireDepth_gate C w hlt ⟨w.val - n, hi_lt⟩ rfl, hagree ⟨w.val - n, hi_lt⟩]
        cases C.gates ⟨w.val - n, hi_lt⟩ with
        | const _ => rfl
        | not u =>
          dsimp only
          have hub : u.val < n + (w.val - n) := u.isLt
          exact ih u.val (by omega) ⟨u.val, by omega⟩ rfl
        | bigOr ws | bigAnd ws | modP ws =>
          dsimp only; congr 1; apply Finset.sup_congr rfl; intro u _
          have hub : u.val < n + (w.val - n) := u.isLt
          exact ih u.val (by omega) ⟨u.val, by omega⟩ rfl

/-- Dual-rail pure-`AC⁰` wire bundle representing `M` logical functions `val : Cube n → Fin M → Bool`
at wire-depth budget `r`:
- when `isAndSub = true`, `val x j` is the conjunction of `subPos j` and `!(val x j)` is the
  conjunction of `subNeg j` (each over wires of depth `≤ r`);
- when `isAndSub = false`, `val x j` is the disjunction of `subPos j` and `!(val x j)` is the
  disjunction of `subNeg j` (each over wires of depth `≤ r`). -/
private structure DualRailBundle (n p M r : Nat) (isAndSub : Bool)
    (val : Cube n → Fin M → Bool) where
  pref : AC0pDagCircuit n p
  pure_pref : IsPureAC0Circuit pref
  subPos : Fin M → Finset (Fin (n + pref.numGates))
  subNeg : Fin M → Finset (Fin (n + pref.numGates))
  depth_pos : ∀ (j : Fin M), ∀ w ∈ subPos j, pref.wireDepth w ≤ r
  depth_neg : ∀ (j : Fin M), ∀ w ∈ subNeg j, pref.wireDepth w ≤ r
  eval_pos : ∀ (x : Cube n) (j : Fin M),
    (if isAndSub then decide (∀ w ∈ subPos j, pref.evalWire x w = true)
     else decide (∃ w ∈ subPos j, pref.evalWire x w = true)) = val x j
  eval_neg : ∀ (x : Cube n) (j : Fin M),
    (if isAndSub then decide (∀ w ∈ subNeg j, pref.evalWire x w = true)
     else decide (∃ w ∈ subNeg j, pref.evalWire x w = true)) = !(val x j)

/-- Base `r = 0`, `isAndSub = true` dual-rail bundle on the `n` raw input coordinates
(`numGates = n + 1`). -/
private def baseDualRailBundle (n p : Nat) :
    DualRailBundle n p n 0 true (fun x i => x i) :=
  let pref₀ : AC0pDagCircuit n p :=
    { numGates := n + 1
      gates := fun i => if _ : i.val < n then .not ⟨i.val, by omega⟩ else .const false
      output := ⟨n, by omega⟩ }
  { pref := pref₀
    pure_pref := fun i => by
      dsimp only [pref₀]; split_ifs <;> trivial
    subPos := fun i =>
      { (⟨i.val, show i.val < n + (n + 1) by have := i.isLt; omega⟩ : Fin (n + (n + 1))) }
    subNeg := fun i =>
      { (⟨n + i.val, show n + i.val < n + (n + 1) by have := i.isLt; omega⟩ : Fin (n + (n + 1))) }
    depth_pos := fun i w hw => by
      rw [Finset.mem_singleton] at hw; subst hw
      rw [wireDepth_input pref₀ _ i.isLt]
    depth_neg := fun i w hw => by
      rw [Finset.mem_singleton] at hw; subst hw
      have hnw : ¬ (⟨n + i.val, show n + i.val < n + (n + 1) by
          have := i.isLt; omega⟩ : Fin (n + pref₀.numGates)).val < n := by
        dsimp; omega
      rw [wireDepth_gate pref₀ _ hnw ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
        (Fin.ext (Nat.add_sub_cancel_left n i.val).symm)]
      have hg : pref₀.gates ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ =
          .not ⟨i.val, by omega⟩ := by
        dsimp only [pref₀]; simp [i.isLt]
      rw [hg]; dsimp only
      rw [wireDepth_input pref₀ _ i.isLt]
    eval_pos := fun x i => by
      simp only [↓reduceIte, Finset.mem_singleton, forall_eq]
      have hev := evalWire_input pref₀ x
        ⟨i.val, show i.val < n + (n + 1) by have := i.isLt; omega⟩ i.isLt
      change decide (pref₀.evalWire x ⟨i.val, _⟩ = true) = x i
      rw [hev]; cases x i <;> rfl
    eval_neg := fun x i => by
      simp only [↓reduceIte, Finset.mem_singleton, forall_eq]
      have hnw : ¬ (⟨n + i.val, show n + i.val < n + (n + 1) by
          have := i.isLt; omega⟩ : Fin (n + pref₀.numGates)).val < n := by
        dsimp; omega
      have hev : pref₀.evalWire x ⟨n + i.val, show n + i.val < n + (n + 1) by
          have := i.isLt; omega⟩ = !(x i) := by
        rw [evalWire_gate pref₀ x _ hnw ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
          (Fin.ext (Nat.add_sub_cancel_left n i.val).symm)]
        have hg : pref₀.gates ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ =
            .not ⟨i.val, by omega⟩ := by
          dsimp only [pref₀]; simp [i.isLt]
        rw [hg]; dsimp only
        exact congrArg Bool.not (evalWire_input pref₀ x _ i.isLt)
      change decide (pref₀.evalWire x ⟨n + i.val, _⟩ = true) = !(x i)
      rw [hev]; cases x i <;> rfl }

/-- Extracts output bit `j : Fin M` from a `DualRailBundle` at depth budget `r` as a standalone
pure-`AC⁰` `AC0pDagCircuit n p` of depth `≤ r + 1` and size `pref.numGates + 1`. -/
private def extractDualRailCircuit {n p M r : Nat} {isAndSub : Bool}
    {val : Cube n → Fin M → Bool} (B : DualRailBundle n p M r isAndSub val) (j : Fin M) :
    AC0pDagCircuit n p :=
  let G := B.pref.numGates
  let topOp : AC0pGateOp (n + G) :=
    if isAndSub then .bigAnd (B.subPos j) else .bigOr (B.subPos j)
  { numGates := G + 1
    gates := fun i =>
      if h : i.val < G then
        B.pref.gates ⟨i.val, h⟩
      else
        castGateOpLe (show n + G ≤ n + i.val by omega) topOp
    output := ⟨n + G, by omega⟩ }

private theorem extractDualRailCircuit_spec {n p M r : Nat} {isAndSub : Bool}
    {val : Cube n → Fin M → Bool} (B : DualRailBundle n p M r isAndSub val) (j : Fin M) :
    let C := extractDualRailCircuit B j
    IsPureAC0Circuit C ∧
    C.size = B.pref.numGates + 1 ∧
    C.depth ≤ r + 1 ∧
    (∀ x : Cube n, C.eval x = val x j) := by
  intro C
  let G := B.pref.numGates
  let topOp : AC0pGateOp (n + G) :=
    if isAndSub then .bigAnd (B.subPos j) else .bigOr (B.subPos j)
  have htop_pure : IsPureAC0Gate topOp := by dsimp only [topOp]; cases isAndSub <;> trivial
  have hpure : IsPureAC0Circuit C := fun i => by
    dsimp only [C, extractDualRailCircuit]
    by_cases h : i.val < B.pref.numGates
    · simp only [h, ↓reduceDIte]; exact B.pure_pref ⟨i.val, h⟩
    · simp only [h, ↓reduceDIte]; exact castGateOpLe_isPure _ topOp htop_pure
  have hpres := circuit_prefix_preserve B.pref C (Nat.le_succ G) (fun i => by
    dsimp only [C, extractDualRailCircuit]
    simp only [i.isLt, ↓reduceDIte])
  have hnwG : ¬ C.output.val < n := by change ¬ (n + G) < n; omega
  have hgG : C.gates ⟨G, Nat.lt_succ_self G⟩ = castGateOpLe (le_refl (n + G)) topOp := by
    dsimp only [C, extractDualRailCircuit, G]
    have hnn : ¬ (B.pref.numGates < B.pref.numGates) := lt_irrefl _
    simp only [hnn, ↓reduceDIte]
    rfl
  have hmap_id : ∀ S : Finset (Fin (n + G)),
      S.map ⟨fun u : Fin (n + G) => (⟨u.val, u.isLt⟩ : Fin (n + G)),
        fun a b hab => Fin.ext (by simpa using congrArg (fun z : Fin (n + G) => z.val) hab)⟩ = S :=
    fun S => by
      ext w; simp only [Finset.mem_map]
      exact ⟨fun ⟨a, ha, h⟩ => by subst h; exact ha, fun hw => ⟨w, hw, rfl⟩⟩
  have hCn : C.numGates = G + 1 := rfl
  refine ⟨hpure, rfl, ?_, fun x => ?_⟩
  · change C.wireDepth C.output ≤ r + 1
    rw [wireDepth_gate C C.output hnwG ⟨G, Nat.lt_succ_self G⟩
      (Fin.ext (Nat.add_sub_cancel_left n G).symm), hgG]
    have hstep : ∀ S : Finset (Fin (n + G)), (∀ u ∈ S, B.pref.wireDepth u ≤ r) →
        1 + S.sup (fun u => C.wireDepth ⟨u.val, by have := u.isLt; omega⟩) ≤ r + 1 := by
      intro S hS; rw [Nat.add_comm r 1]; apply Nat.add_le_add_left; apply Finset.sup_le
      intro u hu; rw [hpres.2 u]; exact hS u hu
    by_cases his : isAndSub = true
    · have htop : topOp = .bigAnd (B.subPos j) := by dsimp only [topOp]; simp only [his, ↓reduceIte]
      rw [htop]; dsimp only [castGateOpLe]; rw [hmap_id]; exact hstep _ (B.depth_pos j)
    · have hisf : isAndSub = false := Bool.eq_false_iff.mpr his
      have htop : topOp = .bigOr (B.subPos j) := by
        dsimp only [topOp]; simp only [hisf, Bool.false_eq_true, ↓reduceIte]
      rw [htop]; dsimp only [castGateOpLe]; rw [hmap_id]; exact hstep _ (B.depth_pos j)
  · change C.evalWire x C.output = val x j
    rw [evalWire_gate C x C.output hnwG ⟨G, Nat.lt_succ_self G⟩
      (Fin.ext (Nat.add_sub_cancel_left n G).symm), hgG]
    have hev_pos := B.eval_pos x j
    by_cases his : isAndSub = true
    · have htop : topOp = .bigAnd (B.subPos j) := by dsimp only [topOp]; simp only [his, ↓reduceIte]
      rw [htop]; dsimp only [castGateOpLe]; rw [hmap_id]
      simp only [his, ↓reduceIte] at hev_pos
      rw [← hev_pos]; apply decide_eq_decide.mpr
      exact ⟨fun hall u hu => by have he := hall u hu; rwa [hpres.1 x u] at he,
             fun hall u hu => by rw [hpres.1 x u]; exact hall u hu⟩
    · have hisf : isAndSub = false := Bool.eq_false_iff.mpr his
      have htop : topOp = .bigOr (B.subPos j) := by
        dsimp only [topOp]; simp only [hisf, Bool.false_eq_true, ↓reduceIte]
      rw [htop]; dsimp only [castGateOpLe]; rw [hmap_id]
      simp only [hisf, Bool.false_eq_true, ↓reduceIte] at hev_pos
      rw [← hev_pos]; apply decide_eq_decide.mpr
      exact ⟨fun ⟨u, hu, he⟩ => ⟨u, hu, by rwa [hpres.1 x u] at he⟩,
             fun ⟨u, hu, he⟩ => ⟨u, hu, by rw [hpres.1 x u]; exact he⟩⟩

-- Alternating Positive-DNF / Positive-CNF Layer-Collapse Step (`stepDualRailBundle`):
-- composes an `M'`-bit family of `L`-input truth tables `fn` over selected wires/constants `sel`
-- onto a `DualRailBundle` at depth budget `r`, yielding depth `r + 1`, flipped polarity `!isAndSub`,
-- and `pref.numGates + M' * 2^L` gates.
private noncomputable def stepDualRailBundle {n p M M' L r : Nat} {isAndSub : Bool}
    {val : Cube n → Fin M → Bool}
    (B : DualRailBundle n p M r isAndSub val)
    (sel : Fin M' → Fin L → Fin M ⊕ Bool)
    (fn : Fin M' → Cube L → Bool) :
    DualRailBundle n p M' (r + 1) (!isAndSub)
      (fun x k => fn k (fun u => Sum.elim (val x) id (sel k u))) := by
  classical
  let G := B.pref.numGates
  have hG_pos : 1 ≤ n + G := by
    by_cases hn0 : n = 0
    · subst hn0
      have hout := B.pref.output.isLt
      omega
    · omega
  let T := 2 ^ L
  have hT_pos : 1 ≤ T := Nat.pow_pos (by decide : 0 < 2)
  let eqvCube : Fin T ≃ Cube L :=
    (Fintype.equivFinOfCardEq (by unfold Cube; simp [T])).symm
  let termWires : Fin M' → Cube L → Finset (Fin (n + G)) :=
    fun k α =>
      Finset.univ.biUnion (fun u : Fin L =>
        match sel k u with
        | .inr _ => ∅
        | .inl j =>
            if isAndSub then
              if α u then B.subPos j else B.subNeg j
            else
              if α u then B.subNeg j else B.subPos j)
  let constCompat : Fin M' → Cube L → Bool :=
    fun k α =>
      decide (∀ u : Fin L, ∀ b : Bool, sel k u = .inr b → α u = b)
  let prefNext : AC0pDagCircuit n p :=
    { numGates := G + M' * T
      gates := fun idx =>
        if h : idx.val < G then
          B.pref.gates ⟨idx.val, h⟩
        else
          let off := idx.val - G
          have hoff : off < M' * T := by have := idx.isLt; omega
          let k : Fin M' := ⟨off / T, (Nat.div_lt_iff_lt_mul hT_pos).mpr hoff⟩
          let tIdx : Fin T := ⟨off % T, Nat.mod_lt off hT_pos⟩
          let α := eqvCube tIdx
          let baseOp : AC0pGateOp (n + G) :=
            if isAndSub then .bigAnd (termWires k α) else .bigOr (termWires k α)
          castGateOpLe (show n + G ≤ n + idx.val by omega) baseOp
      output := ⟨0, by omega⟩ }
  have hpureNext : IsPureAC0Circuit prefNext := fun idx => by
    dsimp only [prefNext]
    by_cases h : idx.val < G
    · simp only [h, ↓reduceDIte]; exact B.pure_pref ⟨idx.val, h⟩
    · simp only [h, ↓reduceDIte]; apply castGateOpLe_isPure
      cases isAndSub <;> trivial
  have hpres := circuit_prefix_preserve B.pref prefNext (Nat.le_add_right G (M' * T)) (fun i => by
    dsimp only [prefNext]
    have hiG : i.val < G := i.isLt
    simp only [hiG, ↓reduceDIte])
  have hG_next : prefNext.numGates = G + M' * T := rfl
  have hG_def : G = B.pref.numGates := rfl
  let gateWire : Fin M' → Fin T → Fin (n + (G + M' * T)) :=
    fun k tIdx => ⟨n + (G + (k.val * T + tIdx.val)), by
      have hkT : k.val * T + tIdx.val < M' * T := by
        calc k.val * T + tIdx.val
            < k.val * T + T := Nat.add_lt_add_left tIdx.isLt _
          _ = (k.val + 1) * T := by ring
          _ ≤ M' * T := Nat.mul_le_mul_right T k.isLt
      omega⟩
  have hgate_idx : ∀ (k : Fin M') (tIdx : Fin T),
      let idxval := G + (k.val * T + tIdx.val)
      ¬ (idxval < G) ∧ (idxval - G) / T = k.val ∧ (idxval - G) % T = tIdx.val := by
    intro k tIdx
    refine ⟨by omega, ?_, ?_⟩
    · rw [Nat.add_sub_cancel_left, Nat.mul_comm k.val T, Nat.mul_add_div hT_pos,
        Nat.div_eq_of_lt tIdx.isLt, Nat.add_zero]
    · rw [Nat.add_sub_cancel_left, Nat.mul_comm k.val T, Nat.mul_add_mod,
        Nat.mod_eq_of_lt tIdx.isLt]
  have hlt_MT : ∀ (k : Fin M') (tIdx : Fin T), k.val * T + tIdx.val < M' * T := fun k tIdx => by
    calc k.val * T + tIdx.val < k.val * T + T := Nat.add_lt_add_left tIdx.isLt _
      _ = (k.val + 1) * T := by ring
      _ ≤ M' * T := Nat.mul_le_mul_right T k.isLt
  have hg_kt : ∀ (k : Fin M') (tIdx : Fin T),
      prefNext.gates ⟨G + (k.val * T + tIdx.val), by have := hlt_MT k tIdx; omega⟩ =
        castGateOpLe (show n + G ≤ n + (G + (k.val * T + tIdx.val)) by omega)
          (if isAndSub then .bigAnd (termWires k (eqvCube tIdx))
           else .bigOr (termWires k (eqvCube tIdx))) := by
    intro k tIdx
    obtain ⟨hnotG, hdiv, hmod⟩ := hgate_idx k tIdx
    have hlt := hlt_MT k tIdx
    dsimp only [prefNext]; simp only [hnotG, ↓reduceDIte]
    have hk_eq : (⟨(G + (k.val * T + tIdx.val) - G) / T,
        (Nat.div_lt_iff_lt_mul hT_pos).mpr (by omega)⟩ : Fin M') = k := Fin.ext hdiv
    have ht_eq : (⟨(G + (k.val * T + tIdx.val) - G) % T,
        Nat.mod_lt _ hT_pos⟩ : Fin T) = tIdx := Fin.ext hmod
    rw [hk_eq, ht_eq]
  have hterm_depth : ∀ (k : Fin M') (tIdx : Fin T),
      prefNext.wireDepth (gateWire k tIdx) ≤ r + 1 := by
    intro k tIdx
    have hlt := hlt_MT k tIdx
    have hnw : ¬ (gateWire k tIdx).val < n := by dsimp only [gateWire]; omega
    rw [wireDepth_gate prefNext (gateWire k tIdx) hnw
      ⟨G + (k.val * T + tIdx.val), by omega⟩ (Fin.ext (Nat.add_sub_cancel_left n _).symm),
      hg_kt k tIdx]
    have htw_le : ∀ w ∈ termWires k (eqvCube tIdx), B.pref.wireDepth w ≤ r := by
      intro w hw
      simp only [termWires, Finset.mem_biUnion, Finset.mem_univ, true_and] at hw
      rcases hw with ⟨u, hu⟩
      cases hsel : sel k u with
      | inr b => rw [hsel] at hu; dsimp only at hu; exact absurd hu (Finset.notMem_empty w)
      | inl j =>
        simp only [hsel] at hu
        by_cases his : isAndSub = true <;> by_cases hα : eqvCube tIdx u = true <;>
          simp only [his, hα, ↓reduceIte] at hu
        · exact B.depth_pos j w hu
        · exact B.depth_neg j w hu
        · exact B.depth_neg j w hu
        · exact B.depth_pos j w hu
    have hsup_le : ∀ (S : Finset (Fin (n + G))), (∀ w ∈ S, B.pref.wireDepth w ≤ r) →
        1 + (S.map ⟨fun u : Fin (n + G) =>
            (⟨u.val, by have := u.isLt; omega⟩ : Fin (n + (G + (k.val * T + tIdx.val)))),
          fun a b h => Fin.ext (by
            simpa using congrArg (fun z : Fin (n + (G + (k.val * T + tIdx.val))) => z.val) h)⟩).sup
          (fun w' => prefNext.wireDepth ⟨w'.val, by have := w'.isLt; omega⟩) ≤ r + 1 := by
      intro S hS; rw [Nat.add_comm r 1]; apply Nat.add_le_add_left; apply Finset.sup_le
      intro w' hw'; simp only [Finset.mem_map] at hw'; rcases hw' with ⟨w, hw, rfl⟩
      change prefNext.wireDepth ⟨w.val, by have := w.isLt; omega⟩ ≤ r
      rw [hpres.2 w]; exact hS w hw
    by_cases his : isAndSub = false
    · have hcast_eq : castGateOpLe (show n + G ≤ n + (G + (k.val * T + tIdx.val)) by omega)
          (if isAndSub then .bigAnd (termWires k (eqvCube tIdx))
           else .bigOr (termWires k (eqvCube tIdx))) =
          castGateOpLe (show n + G ≤ n + (G + (k.val * T + tIdx.val)) by omega)
            (.bigOr (termWires k (eqvCube tIdx))) := by
        simp only [his, Bool.false_eq_true, ↓reduceIte]
      rw [hcast_eq]; exact hsup_le _ htw_le
    · have hist : isAndSub = true := by cases h : isAndSub <;> simp_all
      have hcast_eq : castGateOpLe (show n + G ≤ n + (G + (k.val * T + tIdx.val)) by omega)
          (if isAndSub then .bigAnd (termWires k (eqvCube tIdx))
           else .bigOr (termWires k (eqvCube tIdx))) =
          castGateOpLe (show n + G ≤ n + (G + (k.val * T + tIdx.val)) by omega)
            (.bigAnd (termWires k (eqvCube tIdx))) := by
        simp only [hist, ↓reduceIte]
      rw [hcast_eq]; exact hsup_le _ htw_le
  have hterm_eval : ∀ (x : Cube n) (k : Fin M') (tIdx : Fin T),
      let z : Cube L := fun u => Sum.elim (val x) id (sel k u)
      constCompat k (eqvCube tIdx) = true →
      prefNext.evalWire x (gateWire k tIdx) =
        if isAndSub then decide (z = eqvCube tIdx) else decide (z ≠ eqvCube tIdx) := by
    intro x k tIdx z hcompat
    simp only [constCompat, decide_eq_true_eq] at hcompat
    have hlt := hlt_MT k tIdx
    have hnw : ¬ (gateWire k tIdx).val < n := by dsimp only [gateWire]; omega
    rw [evalWire_gate prefNext x (gateWire k tIdx) hnw
      ⟨G + (k.val * T + tIdx.val), by omega⟩ (Fin.ext (Nat.add_sub_cancel_left n _).symm),
      hg_kt k tIdx]
    by_cases his_f : isAndSub = false
    · have his : isAndSub = false := his_f
      have hcast_eq : castGateOpLe (show n + G ≤ n + (G + (k.val * T + tIdx.val)) by omega)
          (if isAndSub then .bigAnd (termWires k (eqvCube tIdx))
           else .bigOr (termWires k (eqvCube tIdx))) =
          castGateOpLe (show n + G ≤ n + (G + (k.val * T + tIdx.val)) by omega)
            (.bigOr (termWires k (eqvCube tIdx))) := by
        simp only [his, Bool.false_eq_true, ↓reduceIte]
      rw [hcast_eq]; simp only [his, Bool.false_eq_true, ↓reduceIte]
      dsimp only [castGateOpLe]; apply decide_eq_decide.mpr
      constructor
      · rintro ⟨w', hw', hev'⟩ heqz
        simp only [Finset.mem_map] at hw'
        rcases hw' with ⟨w, hw, rfl⟩
        change prefNext.evalWire x ⟨w.val, by have := w.isLt; omega⟩ = true at hev'
        rw [hpres.1 x w] at hev'
        simp only [termWires, his, Bool.false_eq_true, ↓reduceIte, Finset.mem_biUnion,
          Finset.mem_univ, true_and] at hw
        rcases hw with ⟨u, hu⟩
        cases hsel : sel k u with
        | inr b => rw [hsel] at hu; dsimp only at hu; exact absurd hu (Finset.notMem_empty w)
        | inl j =>
          simp only [hsel] at hu
          have hzu : val x j = eqvCube tIdx u := by
            have := congrFun heqz u; simpa [z, hsel] using this
          cases hαu : eqvCube tIdx u
          · simp only [hαu, Bool.false_eq_true, ↓reduceIte] at hu
            have hpos := B.eval_pos x j
            simp only [his, Bool.false_eq_true, ↓reduceIte] at hpos
            have htrue : decide (∃ w₀ ∈ B.subPos j, B.pref.evalWire x w₀ = true) = true :=
              decide_eq_true ⟨w, hu, hev'⟩
            rw [htrue] at hpos; rw [← hpos, hαu] at hzu; cases hzu
          · simp only [hαu, ↓reduceIte] at hu
            have hneg := B.eval_neg x j
            simp only [his, Bool.false_eq_true, ↓reduceIte] at hneg
            have htrue : decide (∃ w₀ ∈ B.subNeg j, B.pref.evalWire x w₀ = true) = true :=
              decide_eq_true ⟨w, hu, hev'⟩
            rw [htrue] at hneg; rw [hαu] at hzu; rw [hzu] at hneg; cases hneg
      · intro hnez
        have hex_u : ∃ u : Fin L, z u ≠ eqvCube tIdx u := by
          by_contra hall; push Not at hall
          exact hnez (funext hall)
        rcases hex_u with ⟨u, hne_u⟩
        cases hsel : sel k u with
        | inr b =>
          have hb1 : z u = b := by simp [z, hsel]
          have hb2 : eqvCube tIdx u = b := hcompat u b hsel
          exact absurd (hb1.trans hb2.symm) hne_u
        | inl j =>
          have hzu : z u = val x j := by simp [z, hsel]
          rw [hzu] at hne_u
          cases hαu : eqvCube tIdx u
          · have hvj : val x j = true := by
              cases h : val x j
              · exact absurd (h.trans hαu.symm) hne_u
              · rfl
            have hpos := B.eval_pos x j
            simp only [his, Bool.false_eq_true, ↓reduceIte, hvj, decide_eq_true_eq] at hpos
            rcases hpos with ⟨w, hw, hevw⟩
            refine ⟨⟨w.val, by have := w.isLt; omega⟩, ?_, ?_⟩
            · simp only [Finset.mem_map]
              refine ⟨w, ?_, rfl⟩
              simp only [termWires, his, Bool.false_eq_true, ↓reduceIte, Finset.mem_biUnion,
                Finset.mem_univ, true_and]
              exact ⟨u, by simp only [hsel, hαu, Bool.false_eq_true, ↓reduceIte]; exact hw⟩
            · rwa [hpres.1 x w]
          · have hvj : val x j = false := by
              cases h : val x j
              · rfl
              · exact absurd (h.trans hαu.symm) hne_u
            have hneg := B.eval_neg x j
            simp only [his, Bool.false_eq_true, ↓reduceIte, hvj, Bool.not_false,
              decide_eq_true_eq] at hneg
            rcases hneg with ⟨w, hw, hevw⟩
            refine ⟨⟨w.val, by have := w.isLt; omega⟩, ?_, ?_⟩
            · simp only [Finset.mem_map]
              refine ⟨w, ?_, rfl⟩
              simp only [termWires, his, Bool.false_eq_true, ↓reduceIte, Finset.mem_biUnion,
                Finset.mem_univ, true_and]
              exact ⟨u, by simp only [hsel, hαu, ↓reduceIte]; exact hw⟩
            · rwa [hpres.1 x w]
    · have his : isAndSub = true := by cases h : isAndSub <;> simp_all
      have hcast_eq : castGateOpLe (show n + G ≤ n + (G + (k.val * T + tIdx.val)) by omega)
          (if isAndSub then .bigAnd (termWires k (eqvCube tIdx))
           else .bigOr (termWires k (eqvCube tIdx))) =
          castGateOpLe (show n + G ≤ n + (G + (k.val * T + tIdx.val)) by omega)
            (.bigAnd (termWires k (eqvCube tIdx))) := by
        simp only [his, ↓reduceIte]
      rw [hcast_eq]; simp only [his, ↓reduceIte]
      dsimp only [castGateOpLe]; apply decide_eq_decide.mpr
      constructor
      · intro hall
        funext u
        cases hsel : sel k u with
        | inr b =>
          have hb1 : z u = b := by simp [z, hsel]
          exact hb1.trans (hcompat u b hsel).symm
        | inl j =>
          have hzu : z u = val x j := by simp [z, hsel]
          rw [hzu]
          cases hαu : eqvCube tIdx u
          · have hneg := B.eval_neg x j
            simp only [his, ↓reduceIte] at hneg
            have htrue : decide (∀ w ∈ B.subNeg j, B.pref.evalWire x w = true) = true := by
              apply decide_eq_true; intro w hw
              have hev' := hall ⟨w.val, by have := w.isLt; omega⟩ (by
                simp only [Finset.mem_map]
                refine ⟨w, ?_, rfl⟩
                simp only [termWires, his, ↓reduceIte, Finset.mem_biUnion, Finset.mem_univ,
                  true_and]
                exact ⟨u, by simp only [hsel, hαu, Bool.false_eq_true, ↓reduceIte]; exact hw⟩)
              rwa [hpres.1 x w] at hev'
            rw [htrue] at hneg
            cases h : val x j
            · rfl
            · rw [h] at hneg; cases hneg
          · have hpos := B.eval_pos x j
            simp only [his, ↓reduceIte] at hpos
            have htrue : decide (∀ w ∈ B.subPos j, B.pref.evalWire x w = true) = true := by
              apply decide_eq_true; intro w hw
              have hev' := hall ⟨w.val, by have := w.isLt; omega⟩ (by
                simp only [Finset.mem_map]
                refine ⟨w, ?_, rfl⟩
                simp only [termWires, his, ↓reduceIte, Finset.mem_biUnion, Finset.mem_univ,
                  true_and]
                exact ⟨u, by simp only [hsel, hαu, ↓reduceIte]; exact hw⟩)
              rwa [hpres.1 x w] at hev'
            rw [htrue] at hpos; exact hpos.symm
      · intro heqz w' hw'
        simp only [Finset.mem_map] at hw'
        rcases hw' with ⟨w, hw, rfl⟩
        change prefNext.evalWire x ⟨w.val, by have := w.isLt; omega⟩ = true
        rw [hpres.1 x w]
        simp only [termWires, his, ↓reduceIte, Finset.mem_biUnion, Finset.mem_univ,
          true_and] at hw
        rcases hw with ⟨u, hu⟩
        cases hsel : sel k u with
        | inr b => rw [hsel] at hu; dsimp only at hu; exact absurd hu (Finset.notMem_empty w)
        | inl j =>
          simp only [hsel] at hu
          have hzu : val x j = eqvCube tIdx u := by
            have := congrFun heqz u; simpa [z, hsel] using this
          cases hαu : eqvCube tIdx u
          · simp only [hαu, Bool.false_eq_true, ↓reduceIte] at hu
            have hneg := B.eval_neg x j
            simp only [his, ↓reduceIte, hzu, hαu, Bool.not_false, decide_eq_true_eq] at hneg
            exact hneg w hu
          · simp only [hαu, ↓reduceIte] at hu
            have hpos := B.eval_pos x j
            simp only [his, ↓reduceIte, hzu, hαu, decide_eq_true_eq] at hpos
            exact hpos w hu
  let embWire : Fin M' → Fin T ↪ Fin (n + (G + M' * T)) :=
    fun k => ⟨gateWire k, fun a b h => by
      have hv : n + (G + (k.val * T + a.val)) = n + (G + (k.val * T + b.val)) :=
        congrArg Fin.val h
      exact Fin.ext (by omega)⟩
  let railOf : Bool → Fin M' → Finset (Fin (n + (G + M' * T))) :=
    fun want k =>
      (Finset.univ.filter (fun tIdx : Fin T =>
        constCompat k (eqvCube tIdx) = true ∧
          fn k (eqvCube tIdx) = (if isAndSub then want else !want))).map (embWire k)
  have heval_rail : ∀ (want : Bool) (x : Cube n) (k : Fin M'),
      (if !isAndSub then decide (∀ w ∈ railOf want k, prefNext.evalWire x w = true)
       else decide (∃ w ∈ railOf want k, prefNext.evalWire x w = true)) =
        (if want then fn k (fun u => Sum.elim (val x) id (sel k u))
         else !(fn k (fun u => Sum.elim (val x) id (sel k u)))) := by
    intro want x k
    let z : Cube L := fun u => Sum.elim (val x) id (sel k u)
    have hz_compat : constCompat k z = true := by
      simp only [constCompat, decide_eq_true_eq]
      intro u b hsel; dsimp only [z]; rw [hsel]; rfl
    by_cases his_f : isAndSub = false
    · have his : isAndSub = false := his_f
      simp only [his, Bool.not_false, ↓reduceIte]
      by_cases hmatch : fn k z = want
      · have hrhs : (if want then fn k z else !(fn k z)) = true := by
          cases want <;> simp [hmatch]
        rw [hrhs]; apply decide_eq_true; intro w hw
        simp only [railOf, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          his, Bool.false_eq_true, ↓reduceIte] at hw
        rcases hw with ⟨tIdx, ⟨hc, hne⟩, rfl⟩
        have hte := hterm_eval x k tIdx hc
        simp only [his, Bool.false_eq_true, ↓reduceIte] at hte
        change prefNext.evalWire x (gateWire k tIdx) = true
        rw [hte]; apply decide_eq_true; intro heq
        change z = eqvCube tIdx at heq; rw [← heq, hmatch] at hne; cases want <;> cases hne
      · have hrhs : (if want then fn k z else !(fn k z)) = false := by
          cases want <;> cases hfn : fn k z <;> simp_all
        rw [hrhs]; apply decide_eq_false; intro hall
        let tStar := eqvCube.symm z
        have hfn_not : fn k z = !want := by cases want <;> cases hfn : fn k z <;> simp_all
        have hmem : embWire k tStar ∈ railOf want k := by
          simp only [railOf, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            his, Bool.false_eq_true, ↓reduceIte]
          exact ⟨tStar, ⟨by simpa [tStar] using hz_compat, by simpa [tStar] using hfn_not⟩, rfl⟩
        have hev := hall _ hmem
        have hte := hterm_eval x k tStar (by simpa [tStar] using hz_compat)
        simp only [his, Bool.false_eq_true, ↓reduceIte, tStar, Equiv.apply_symm_apply] at hte
        change prefNext.evalWire x (gateWire k (eqvCube.symm z)) = true at hev
        rw [hev] at hte; simp [z] at hte
    · have his : isAndSub = true := by cases h : isAndSub <;> simp_all
      simp only [his, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hmatch : fn k z = want
      · have hrhs : (if want then fn k z else !(fn k z)) = true := by
          cases want <;> simp [hmatch]
        rw [hrhs]; apply decide_eq_true
        let tStar := eqvCube.symm z
        refine ⟨embWire k tStar, ?_, ?_⟩
        · simp only [railOf, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            his, ↓reduceIte]
          exact ⟨tStar, ⟨by simpa [tStar] using hz_compat, by simpa [tStar] using hmatch⟩, rfl⟩
        · have hte := hterm_eval x k tStar (by simpa [tStar] using hz_compat)
          simp only [his, ↓reduceIte, tStar, Equiv.apply_symm_apply] at hte
          change prefNext.evalWire x (gateWire k (eqvCube.symm z)) = true
          rw [hte]; simp [z]
      · have hrhs : (if want then fn k z else !(fn k z)) = false := by
          cases want <;> cases hfn : fn k z <;> simp_all
        rw [hrhs]; apply decide_eq_false; rintro ⟨w, hw, hev⟩
        simp only [railOf, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          his, ↓reduceIte] at hw
        rcases hw with ⟨tIdx, ⟨hc, hfw⟩, rfl⟩
        have hte := hterm_eval x k tIdx hc
        simp only [his, ↓reduceIte] at hte
        change prefNext.evalWire x (gateWire k tIdx) = true at hev
        rw [hev] at hte
        have heq : z = eqvCube tIdx := of_decide_eq_true hte.symm
        rw [← heq] at hfw; exact hmatch hfw
  exact
    { pref := prefNext
      pure_pref := hpureNext
      subPos := railOf true
      subNeg := railOf false
      depth_pos := fun k w hw => by
        simp only [railOf, Finset.mem_map, embWire] at hw
        rcases hw with ⟨tIdx, _, rfl⟩; exact hterm_depth k tIdx
      depth_neg := fun k w hw => by
        simp only [railOf, Finset.mem_map, embWire] at hw
        rcases hw with ⟨tIdx, _, rfl⟩; exact hterm_depth k tIdx
      eval_pos := fun x k => by simpa using heval_rail true x k
      eval_neg := fun x k => by simpa using heval_rail false x k }

private theorem stepDualRailBundle_numGates {n p M M' L r : Nat} {isAndSub : Bool}
    {val : Cube n → Fin M → Bool}
    (B : DualRailBundle n p M r isAndSub val)
    (sel : Fin M' → Fin L → Fin M ⊕ Bool)
    (fn : Fin M' → Cube L → Bool) :
    (stepDualRailBundle B sel fn).pref.numGates = B.pref.numGates + M' * 2 ^ L := by
  unfold stepDualRailBundle
  rfl

/-- Unsigned little-endian integer decoding `∑_{b < s} a_b · 2^b` of an `s`-bit string `a : Cube s`. -/
def decodeBin {s : Nat} (a : Cube s) : Nat :=
  ∑ b : Fin s, if a b then 2 ^ b.val else 0

/-- Little-endian `s`-bit binary encoding of a natural number `v`. -/
def encodeBin (s v : Nat) : Cube s :=
  fun b => decide ((v / 2 ^ b.val) % 2 = 1)

private theorem decodeBin_lt_two_pow {s : Nat} (a : Cube s) :
    decodeBin a < 2 ^ s := by
  suffices ∀ s' (a' : Cube s'), decodeBin a' ≤ 2 ^ s' - 1 by
    have h1 := this s a
    have hpos : 1 ≤ 2 ^ s := Nat.pow_pos (by decide)
    omega
  intro s'; induction s' with
  | zero => intro _; simp [decodeBin]
  | succ s' ih =>
    intro a'
    dsimp only [decodeBin]
    rw [Fin.sum_univ_castSucc]
    have hhead := ih (fun i : Fin s' => a' i.castSucc)
    dsimp only [decodeBin] at hhead
    have hpos : 1 ≤ 2 ^ s' := Nat.pow_pos (by decide)
    simp only [Fin.val_castSucc, Fin.val_last, pow_succ]
    cases a' (Fin.last s') <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega

private theorem decodeBin_encodeBin {s v : Nat} (hv : v < 2 ^ s) :
    decodeBin (encodeBin s v) = v := by
  induction s generalizing v with
  | zero =>
    have hv0 : v = 0 := by simp at hv; omega
    subst hv0; simp [decodeBin]
  | succ s ih =>
    unfold decodeBin
    rw [Fin.sum_univ_succ]
    have hhead : (if encodeBin (s + 1) v 0 = true then 2 ^ (0 : Fin (s + 1)).val else 0) =
        v % 2 := by
      simp only [encodeBin, Fin.val_zero, pow_zero, Nat.div_one]
      rcases Nat.mod_two_eq_zero_or_one v with h0 | h1
      · simp [h0]
      · simp [h1]
    have htail : (∑ i : Fin s,
        if encodeBin (s + 1) v i.succ = true then 2 ^ i.succ.val else 0) =
        2 * decodeBin (encodeBin s (v / 2)) := by
      unfold decodeBin
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      have henc : encodeBin (s + 1) v i.succ = encodeBin s (v / 2) i := by
        unfold encodeBin
        simp only [Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul]
      rw [henc, Fin.val_succ, pow_succ']
      cases encodeBin s (v / 2) i <;> simp
    rw [hhead, htail, ih (by rw [pow_succ'] at hv; omega)]
    have hdm := Nat.div_add_mod v 2
    omega

private theorem sum_double_fin_eq_range (m_next t : Nat) (F : Nat → Nat) :
    (∑ grp : Fin m_next, ∑ sub : Fin t, F (grp.val * t + sub.val)) =
      ∑ q ∈ Finset.range (m_next * t), F q := by
  induction m_next with
  | zero => simp
  | succ m_next ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Nat.succ_mul, Finset.sum_range_add]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun i => F (m_next * t + i))]

private theorem sum_groups_eq_sum_blocks {m t m_next : Nat} (hm : m ≤ m_next * t)
    (g : Fin m → Nat) :
    (∑ grp : Fin m_next, ∑ sub : Fin t,
      if h : grp.val * t + sub.val < m then g ⟨grp.val * t + sub.val, h⟩ else 0) =
    ∑ blk : Fin m, g blk := by
  let F : Nat → Nat := fun q => if h : q < m then g ⟨q, h⟩ else 0
  change (∑ grp : Fin m_next, ∑ sub : Fin t, F (grp.val * t + sub.val)) = ∑ blk : Fin m, g blk
  rw [sum_double_fin_eq_range m_next t F]
  have hsplit : m_next * t = m + (m_next * t - m) := (Nat.add_sub_cancel' hm).symm
  rw [hsplit, Finset.sum_range_add]
  have htail : (∑ x ∈ Finset.range (m_next * t - m), F (m + x)) = 0 := by
    apply Finset.sum_eq_zero; intro x _
    have hnot : ¬ (m + x < m) := by omega
    dsimp only [F]; simp [hnot]
  rw [htail, Nat.add_zero, ← Fin.sum_univ_eq_sum_range F]
  apply Finset.sum_congr rfl; intro blk _
  dsimp only [F]; simp [blk.isLt]

/-- Stage-`k` block bit-width `s_k` in `Lemma 3.1`: `s_0 = 1` and `s_k = k * lam` for `k ≥ 1`. -/
def lem31Width (lam : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * lam

/-- Stage-`k` grouping factor `t_k = B / s_k` in `Lemma 3.1`. -/
def lem31GroupSize (B lam k : Nat) : Nat :=
  B / lem31Width lam k

/-- Stage-`k` block count `m_k` in `Lemma 3.1`: `m_0 = n` and `m_{k+1} = ⌈m_k / t_k⌉`. -/
def lem31Blocks (B lam n : Nat) : Nat → Nat
  | 0 => n
  | k + 1 =>
      let t := lem31GroupSize B lam k
      (lem31Blocks B lam n k + t - 1) / t

private theorem prod_lem31Width (lam r : Nat) :
    (∏ k ∈ Finset.range (r + 1), (lem31Width lam k : ℝ)) =
      (r.factorial : ℝ) * (lam : ℝ) ^ r := by
  induction r with
  | zero => simp [lem31Width]
  | succ r ih =>
    rw [Finset.prod_range_succ, ih]
    dsimp only [lem31Width]
    rw [Nat.factorial_succ, pow_succ]
    push_cast; ring

private theorem mul_add_lt_mul {a b m s : Nat} (ha : a < m) (hb : b < s) : a * s + b < m * s := by
  calc a * s + b < a * s + s := Nat.add_lt_add_left hb _
    _ = (a + 1) * s := by ring
    _ ≤ m * s := Nat.mul_le_mul_right s ha

private theorem buildLem31Stage {n p B lam : Nat} (hB_lam : B < 2 ^ lam)
    (hlam_pos : 1 ≤ lam)
    (k : Nat) (ht_pos : ∀ j < k, 1 ≤ lem31GroupSize B lam j ∧
      lem31GroupSize B lam j * lem31Width lam j ≤ B) :
    ∃ (val : Cube n → Fin (lem31Blocks B lam n k * lem31Width lam k) → Bool)
      (bundle : DualRailBundle n p (lem31Blocks B lam n k * lem31Width lam k) k
        (if k % 2 = 0 then true else false) val),
      bundle.pref.numGates ≤
        (n + 1) + (∑ j ∈ Finset.range k,
          lem31Blocks B lam n (j + 1) * lem31Width lam (j + 1)) * 2 ^ B ∧
      (∀ x : Cube n,
        (∑ blk : Fin (lem31Blocks B lam n k),
          decodeBin (fun b : Fin (lem31Width lam k) =>
            val x ⟨blk.val * lem31Width lam k + b.val, mul_add_lt_mul blk.isLt b.isLt⟩)) =
        hammingWeight x) := by
  induction k with
  | zero =>
    have hM0 : lem31Blocks B lam n 0 * lem31Width lam 0 = n := Nat.mul_one n
    let val₀ : Cube n → Fin (lem31Blocks B lam n 0 * lem31Width lam 0) → Bool :=
      fun x idx => x ⟨idx.val, by have := idx.isLt; simp only [hM0] at this; exact this⟩
    have hcast : ∀ (M : Nat) (hM : n = M),
        ∃ B0 : DualRailBundle n p M 0 true (fun x idx => x ⟨idx.val, hM ▸ idx.isLt⟩),
        B0.pref.numGates = n + 1 := by
      intro M hM; subst hM; exact ⟨baseDualRailBundle n p, rfl⟩
    obtain ⟨B0, hG0⟩ := hcast _ hM0.symm
    refine ⟨val₀, B0, by simp [hG0], fun x => ?_⟩
    dsimp only [lem31Blocks, lem31Width, val₀]; unfold hammingWeight; rw [Finset.card_filter]
    apply Finset.sum_congr rfl; intro blk _
    dsimp only [decodeBin]; rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, Nat.mul_one, Nat.add_zero]
  | succ k ih =>
    obtain ⟨val_k, B_k, hG_k, hsum_k⟩ := ih (fun j hj => ht_pos j (Nat.lt_succ_of_lt hj))
    obtain ⟨htk_pos, htk_le_B⟩ := ht_pos k (Nat.lt_succ_self k)
    let m_k := lem31Blocks B lam n k
    let s_k := lem31Width lam k
    let t_k := lem31GroupSize B lam k
    let m_next := lem31Blocks B lam n (k + 1)
    let s_next := lem31Width lam (k + 1)
    have hs_next_pos : 1 ≤ s_next := Nat.mul_pos (by omega) hlam_pos
    let L := t_k * s_k
    have hs_k_pos : 1 ≤ s_k := by
      cases k with
      | zero => simp [s_k, lem31Width]
      | succ k' => exact Nat.mul_pos (by omega) hlam_pos
    let sel : Fin (m_next * s_next) → Fin L → Fin (m_k * s_k) ⊕ Bool :=
      fun outIdx u =>
        let srcBlk := (outIdx.val / s_next) * t_k + (u.val / s_k)
        if hblk : srcBlk < m_k then
          .inl ⟨srcBlk * s_k + u.val % s_k, mul_add_lt_mul hblk (Nat.mod_lt u.val hs_k_pos)⟩
        else .inr false
    let sumGroup : Cube L → Nat := fun z =>
      ∑ sub : Fin t_k, decodeBin (fun b : Fin s_k =>
        z ⟨sub.val * s_k + b.val, mul_add_lt_mul sub.isLt b.isLt⟩)
    let fn : Fin (m_next * s_next) → Cube L → Bool := fun outIdx z =>
      encodeBin s_next (sumGroup z) ⟨outIdx.val % s_next, Nat.mod_lt _ hs_next_pos⟩
    let B_next := stepDualRailBundle B_k sel fn
    have hpol : (!(if k % 2 = 0 then true else false)) =
        (if (k + 1) % 2 = 0 then true else false) := by
      by_cases hk0 : k % 2 = 0 <;> simp [hk0, show (k + 1) % 2 = 0 ↔ k % 2 ≠ 0 by omega]
    let val_next : Cube n → Fin (m_next * s_next) → Bool :=
      fun x outIdx => fn outIdx (fun u => Sum.elim (val_k x) id (sel outIdx u))
    have hB_cast : ∃ B_next' : DualRailBundle n p (m_next * s_next) (k + 1)
        (if (k + 1) % 2 = 0 then true else false) val_next,
        B_next'.pref.numGates = B_next.pref.numGates := by
      have hcast_pol : ∀ (b1 b2 : Bool) (_h : b1 = b2)
          (B0 : DualRailBundle n p (m_next * s_next) (k + 1) b1 val_next),
          ∃ B1 : DualRailBundle n p (m_next * s_next) (k + 1) b2 val_next,
          B1.pref.numGates = B0.pref.numGates := by rintro b1 _ rfl B0; exact ⟨B0, rfl⟩
      exact hcast_pol _ _ hpol B_next
    obtain ⟨B_next', hG_eq⟩ := hB_cast
    refine ⟨val_next, B_next', ?_, fun x => ?_⟩
    · rw [hG_eq, stepDualRailBundle_numGates, Finset.sum_range_succ, Nat.add_mul]
      have h2L : 2 ^ L ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) htk_le_B
      calc B_k.pref.numGates + (m_next * s_next) * 2 ^ L
          ≤ ((n + 1) + (∑ j ∈ Finset.range k,
              lem31Blocks B lam n (j + 1) * lem31Width lam (j + 1)) * 2 ^ B) +
              (m_next * s_next) * 2 ^ B := Nat.add_le_add hG_k (Nat.mul_le_mul_left _ h2L)
        _ = (n + 1) + ((∑ j ∈ Finset.range k,
              lem31Blocks B lam n (j + 1) * lem31Width lam (j + 1)) * 2 ^ B +
              m_next * s_next * 2 ^ B) := by ring
    · have hgroup_lt : ∀ z : Cube L, sumGroup z < 2 ^ s_next := by
        intro z
        have hle_sum : sumGroup z ≤ t_k * (2 ^ s_k - 1) := by
          calc sumGroup z ≤ ∑ _sub : Fin t_k, (2 ^ s_k - 1) :=
                Finset.sum_le_sum fun sub _ => by
                  have hlt_pow := decodeBin_lt_two_pow (fun b : Fin s_k =>
                    z ⟨sub.val * s_k + b.val, mul_add_lt_mul sub.isLt b.isLt⟩); omega
            _ = t_k * (2 ^ s_k - 1) := by simp
        have htk_le_B0 : t_k ≤ B := Nat.div_le_self B s_k
        cases k with
        | zero =>
          dsimp only [s_k, s_next, lem31Width] at hle_sum ⊢
          have h1 : t_k * (2 ^ 1 - 1) = t_k := Nat.mul_one t_k
          rw [h1] at hle_sum; rw [Nat.zero_add, Nat.one_mul]
          exact lt_of_le_of_lt (hle_sum.trans htk_le_B0) hB_lam
        | succ k' =>
          have hpow_pos : 1 ≤ 2 ^ s_k := Nat.pow_pos (by decide)
          have hstrict : t_k * (2 ^ s_k - 1) < B * 2 ^ s_k := by
            have h1 : t_k * (2 ^ s_k - 1) + t_k = t_k * 2 ^ s_k := by
              calc t_k * (2 ^ s_k - 1) + t_k = t_k * ((2 ^ s_k - 1) + 1) := by ring
                _ = t_k * 2 ^ s_k := by rw [Nat.sub_add_cancel hpow_pos]
            have h2 : t_k * 2 ^ s_k ≤ B * 2 ^ s_k := Nat.mul_le_mul_right _ htk_le_B0; omega
          have hB_pow : B * 2 ^ s_k < 2 ^ s_next := by
            dsimp only [s_k, s_next, lem31Width]
            rw [show (k' + 1 + 1) * lam = lam + (k' + 1) * lam by ring, pow_add]
            exact Nat.mul_lt_mul_of_pos_right hB_lam (Nat.pow_pos (by decide))
          exact lt_of_le_of_lt hle_sum (lt_trans hstrict hB_pow)
      let zGrp : Fin m_next → Cube L := fun grp u =>
        let srcBlk := grp.val * t_k + u.val / s_k
        if hblk : srcBlk < m_k then
          val_k x ⟨srcBlk * s_k + u.val % s_k, mul_add_lt_mul hblk (Nat.mod_lt u.val hs_k_pos)⟩
        else false
      have hgrp_decode : ∀ grp : Fin m_next,
          decodeBin (fun b : Fin s_next =>
            val_next x ⟨grp.val * s_next + b.val, mul_add_lt_mul grp.isLt b.isLt⟩) =
          sumGroup (zGrp grp) := by
        intro grp
        have hbits : (fun b : Fin s_next =>
            val_next x ⟨grp.val * s_next + b.val, mul_add_lt_mul grp.isLt b.isLt⟩) =
            encodeBin s_next (sumGroup (zGrp grp)) := by
          funext b
          have hdiv : (grp.val * s_next + b.val) / s_next = grp.val := by
            rw [Nat.mul_comm grp.val s_next, Nat.mul_add_div hs_next_pos,
              Nat.div_eq_of_lt b.isLt, Nat.add_zero]
          have hmod : (grp.val * s_next + b.val) % s_next = b.val := by
            rw [Nat.mul_comm grp.val s_next, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
          dsimp only [val_next, fn]
          have hmod_fin : (⟨(grp.val * s_next + b.val) % s_next, Nat.mod_lt _ hs_next_pos⟩ :
              Fin s_next) = b := Fin.ext hmod
          rw [hmod_fin]
          have harg_eq : (fun u : Fin L =>
              Sum.elim (val_k x) id (sel ⟨grp.val * s_next + b.val,
                mul_add_lt_mul grp.isLt b.isLt⟩ u)) = zGrp grp := by
            funext u; dsimp only [sel, zGrp]; simp only [hdiv]; split_ifs <;> rfl
          rw [harg_eq]
        rw [hbits, decodeBin_encodeBin (hgroup_lt (zGrp grp))]
      have hsum_step : (∑ grp : Fin m_next,
          decodeBin (fun b : Fin s_next =>
            val_next x ⟨grp.val * s_next + b.val, mul_add_lt_mul grp.isLt b.isLt⟩)) =
          ∑ grp : Fin m_next, ∑ sub : Fin t_k,
            if hblk : grp.val * t_k + sub.val < m_k then
              decodeBin (fun bit : Fin s_k =>
                val_k x ⟨(grp.val * t_k + sub.val) * s_k + bit.val,
                  mul_add_lt_mul hblk bit.isLt⟩)
            else 0 := by
        apply Finset.sum_congr rfl; intro grp _
        rw [hgrp_decode grp]; dsimp only [sumGroup]
        apply Finset.sum_congr rfl; intro sub _
        have hsub_div : ∀ bit : Fin s_k, (sub.val * s_k + bit.val) / s_k = sub.val := fun bit => by
          rw [Nat.mul_comm sub.val s_k, Nat.mul_add_div hs_k_pos,
            Nat.div_eq_of_lt bit.isLt, Nat.add_zero]
        have hsub_mod : ∀ bit : Fin s_k, (sub.val * s_k + bit.val) % s_k = bit.val := fun bit => by
          rw [Nat.mul_comm sub.val s_k, Nat.mul_add_mod, Nat.mod_eq_of_lt bit.isLt]
        by_cases hblk : grp.val * t_k + sub.val < m_k
        · simp only [hblk, ↓reduceDIte]; congr 1; funext bit
          dsimp only [zGrp]; simp only [hsub_div bit, hsub_mod bit, hblk, ↓reduceDIte]
        · simp only [hblk, ↓reduceDIte]
          have hfalse : (fun bit : Fin s_k =>
              zGrp grp ⟨sub.val * s_k + bit.val, mul_add_lt_mul sub.isLt bit.isLt⟩) =
              (fun _ => false) := by
            funext bit; dsimp only [zGrp]; simp only [hsub_div bit, hblk, ↓reduceDIte]
          rw [hfalse]; simp [decodeBin]
      have hm_cover : m_k ≤ m_next * t_k := by
        dsimp only [m_next, lem31Blocks]; change m_k ≤ ((m_k + t_k - 1) / t_k) * t_k
        have hdm := Nat.div_add_mod (m_k + t_k - 1) t_k
        have hlt := Nat.mod_lt (m_k + t_k - 1) htk_pos
        rw [Nat.mul_comm] at hdm; dsimp only [m_k, t_k] at hdm hlt htk_pos ⊢; omega
      let gBlk : Fin m_k → Nat :=
        fun blk => decodeBin (fun bit : Fin s_k =>
          val_k x ⟨blk.val * s_k + bit.val, by
            calc blk.val * s_k + bit.val < blk.val * s_k + s_k :=
                  Nat.add_lt_add_left bit.isLt _
              _ = (blk.val + 1) * s_k := by ring
              _ ≤ m_k * s_k := Nat.mul_le_mul_right s_k blk.isLt⟩)
      change (∑ grp : Fin m_next,
        decodeBin (fun b : Fin s_next =>
          val_next x ⟨grp.val * s_next + b.val, by
            calc grp.val * s_next + b.val < grp.val * s_next + s_next :=
                  Nat.add_lt_add_left b.isLt _
              _ = (grp.val + 1) * s_next := by ring
              _ ≤ m_next * s_next := Nat.mul_le_mul_right s_next grp.isLt⟩)) = hammingWeight x
      rw [hsum_step, sum_groups_eq_sum_blocks hm_cover gBlk]
      exact hsum_k x

private theorem quad_le_two_pow {q : Nat} (hq : 6 ≤ q) : (q + 1) * q ≤ 2 ^ q := by
  induction q with
  | zero => omega
  | succ q ih =>
    by_cases hq6 : q < 6
    · have hq5 : q = 5 := by omega
      subst hq5; decide
    · have hih := ih (by omega)
      have hstep : (q + 2) * (q + 1) ≤ 2 * ((q + 1) * q) := by nlinarith
      calc (q + 1 + 1) * (q + 1) = (q + 2) * (q + 1) := by ring
        _ ≤ 2 * ((q + 1) * q) := hstep
        _ ≤ 2 * 2 ^ q := Nat.mul_le_mul_left 2 hih
        _ = 2 ^ (q + 1) := by rw [pow_succ']

private theorem real_log_two_le_one : Real.log 2 ≤ 1 := by
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by
    have h := Real.add_one_le_exp (1 : ℝ); linarith
  have h := Real.log_le_log (by norm_num) h2e
  rwa [Real.log_exp] at h

/-- `Majority_n` (`majBool n`) is a symmetric Boolean function. -/
theorem majBool_isSymmetric (n : Nat) : IsSymmetricBool (majBool n) :=
  ⟨fun w => decide (n ≤ 2 * w), fun _ => rfl⟩

/-- **Matching Single-Round Pure-`AC⁰_d` Symmetric Compression Upper Bound (`Lemma 3.1` of
Oliveira–Santhanam '15):**
For every depth `d ≥ 1` and prime `p` (`[Fact p.Prime]`, unused by the pure-`AC⁰` circuits), there
exists `N₀ : Nat` such that for all `n ≥ N₀` and every symmetric Boolean function
`f : Cube n → Bool`, there exists a single-round pure-`AC⁰_d` compression protocol
`proto : AC0pCompressionProtocol n p` computing `f` with:
1. `IsPureAC0Protocol proto` (no `.modP` gates),
2. `IsSingleRoundProtocol proto` (`rounds ≤ 1`, Bob sends `0` bits),
3. `proto.maxDepth ≤ d`,
4. `proto.maxSize ≤ n ^ 3` (cubic size exponent independent of `d`),
5. `proto.maxArity ≤ n`,
6. `(proto.cost : ℝ) ≤ 64^(d - 1) * (d - 1)! * n * (log (log n) / log n)^(d - 1)`. -/
theorem os15_lemma_3_1_pure_ac0_upper_bound {p : Nat} (d : Nat) (hd : 1 ≤ d) :
    ∃ N₀ : Nat, ∀ n ≥ N₀, ∀ f : Cube n → Bool, IsSymmetricBool f →
      ∃ proto : AC0pCompressionProtocol n p,
        IsPureAC0Protocol proto ∧
        IsSingleRoundProtocol proto ∧
        proto.maxDepth ≤ d ∧
        proto.maxSize ≤ n ^ 3 ∧
        proto.maxArity ≤ n ∧
        (∀ x : Cube n, proto.eval x = f x) ∧
        (proto.cost : ℝ) ≤
          (64 : ℝ) ^ (d - 1) * ((d - 1).factorial : ℝ) * (n : ℝ) *
            (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) ^ (d - 1) := by
  obtain ⟨N₁, hN₁⟩ := exists_nat_threshold_polylog_le_sqrt (d + 2)
    (16 * ((d + 2 : Nat) : ℝ) ^ 2 + 2) (A := (2 : ℝ) ^ (d + 2)) (by positivity)
  refine ⟨max N₁ 64, fun n hn f hsym => ?_⟩
  rcases hsym with ⟨fWeight, hf⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn64 : 64 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨hlog2, hlog_big, hpoly_sqrt⟩ := hN₁ n hn1
  let B : Nat := Nat.log 2 n
  let lam : Nat := Nat.clog 2 (B + 1)
  have hlog_n_le_B1 : Real.log (n : ℝ) ≤ (B : ℝ) + 1 := by
    have hlt : n < 2 ^ (B + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
    have hle_r : (n : ℝ) ≤ (2 : ℝ) ^ (B + 1) := by exact_mod_cast le_of_lt hlt
    have hl := Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) hle_r
    rw [Real.log_pow] at hl
    have hmul : ((B + 1 : Nat) : ℝ) * Real.log 2 ≤ ((B + 1 : Nat) : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left real_log_two_le_one (Nat.cast_nonneg _)
    push_cast at hl hmul
    linarith
  have hB_ge_quad : 16 * (d + 2) ^ 2 ≤ B := by
    push_cast at hlog_big
    have hr : ((16 * (d + 2) ^ 2 : Nat) : ℝ) ≤ (B : ℝ) := by push_cast; linarith
    exact_mod_cast hr
  have hB64 : 64 ≤ B := by
    have : 16 * 3 ^ 2 ≤ 16 * (d + 2) ^ 2 := Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 2)
    omega
  have hB_le_2log : (B : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have hpow : 2 ^ B ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hpow_r : (2 : ℝ) ^ B ≤ (n : ℝ) := by exact_mod_cast hpow
    have hl := Real.log_le_log (by positivity) hpow_r
    rw [Real.log_pow] at hl
    have hhalf := real_log_two_ge_half
    nlinarith
  have hB_pow_le_n : B ^ (d + 2) ≤ n := by
    have h1 : (B : ℝ) ^ (d + 2) ≤ Real.sqrt (n : ℝ) := by
      calc (B : ℝ) ^ (d + 2) ≤ (2 * Real.log (n : ℝ)) ^ (d + 2) :=
            pow_le_pow_left₀ (Nat.cast_nonneg B) hB_le_2log _
        _ = (2 : ℝ) ^ (d + 2) * (Real.log (n : ℝ)) ^ (d + 2) := mul_pow _ _ _
        _ ≤ Real.sqrt (n : ℝ) := hpoly_sqrt
    have hsqrt_le : Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have hn1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      exact le_of_sq_le_sq (by rw [Real.sq_sqrt (by positivity)]; nlinarith) (by positivity)
    exact_mod_cast (h1.trans hsqrt_le)
  have hB_lam : B < 2 ^ lam := by
    have hle : B + 1 ≤ 2 ^ lam := Nat.le_pow_clog (by decide : 1 < 2) (B + 1)
    omega
  have hlam_ge2 : 2 ≤ lam := by
    by_contra hlt
    have hlam1 : lam ≤ 1 := by omega
    have hpow : 2 ^ lam ≤ 2 := Nat.pow_le_pow_right (by decide) hlam1
    omega
  have h4dlam : 4 * (d + 1) * lam ≤ B := by
    let q := B / (4 * (d + 1))
    have hq_ge : 4 * (d + 2) ≤ q := by
      dsimp only [q]
      rw [Nat.le_div_iff_mul_le (by omega)]
      have : 4 * (d + 2) * (4 * (d + 1)) ≤ 16 * (d + 2) ^ 2 := by nlinarith
      exact this.trans hB_ge_quad
    have hB1_le : B + 1 ≤ 2 ^ q := by
      have hdm := Nat.div_add_mod B (4 * (d + 1))
      have hmod := Nat.mod_lt B (show 0 < 4 * (d + 1) by omega)
      have hB_lt : B + 1 ≤ (q + 1) * (4 * (d + 1)) := by
        dsimp only [q] at hdm ⊢; nlinarith
      have hmul : (q + 1) * (4 * (d + 1)) ≤ (q + 1) * q :=
        Nat.mul_le_mul_left (q + 1) (by omega)
      exact (hB_lt.trans hmul).trans (quad_le_two_pow (by omega))
    have hlam_le_q : lam ≤ q := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hB1_le
    calc 4 * (d + 1) * lam ≤ 4 * (d + 1) * q := Nat.mul_le_mul_left _ hlam_le_q
      _ ≤ B := Nat.mul_div_le B (4 * (d + 1))
  have hloglog_ge3 : (3 : ℝ) ≤ Real.log (Real.log (n : ℝ)) := by
    have h64 : (64 : ℝ) ≤ Real.log (n : ℝ) := by
      have : (64 : ℝ) ≤ 16 * ((d + 2 : Nat) : ℝ) ^ 2 + 2 := by
        have hd1 : (3 : ℝ) ≤ ((d + 2 : Nat) : ℝ) := by exact_mod_cast (show 3 ≤ d + 2 by omega)
        nlinarith
      linarith
    have hl := Real.log_le_log (by norm_num) h64
    rw [show (64 : ℝ) = (2 : ℝ) ^ 6 by norm_num, Real.log_pow] at hl
    push_cast at hl
    linarith [real_log_two_ge_half]
  have hlam_le_5loglog : (lam : ℝ) ≤ 5 * Real.log (Real.log (n : ℝ)) := by
    have hpred_le : 2 ^ (lam - 1) ≤ B := by
      by_contra hgt
      have hB1 : B + 1 ≤ 2 ^ (lam - 1) := by omega
      have hcl : lam ≤ lam - 1 := (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hB1
      omega
    have hpred_r : (2 : ℝ) ^ (lam - 1) ≤ (B : ℝ) := by exact_mod_cast hpred_le
    have hl1 := Real.log_le_log (by positivity) hpred_r
    rw [Real.log_pow] at hl1
    have hl2 : Real.log (B : ℝ) ≤ Real.log 2 + Real.log (Real.log (n : ℝ)) := by
      have h := Real.log_le_log (by exact_mod_cast (show 0 < B by omega)) hB_le_2log
      rwa [Real.log_mul (by norm_num) (by linarith)] at h
    have hpred_eq : ((lam - 1 : Nat) : ℝ) = (lam : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [hpred_eq] at hl1
    have hhalf := real_log_two_ge_half
    have hle1 := real_log_two_le_one
    have hlam1_nn : 0 ≤ (lam : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlam_ge2
      linarith
    have hstep : ((lam : ℝ) - 1) * (1 / 2) ≤ ((lam : ℝ) - 1) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hhalf hlam1_nn
    linarith
  have ht_props : ∀ j ≤ d - 1,
      1 ≤ lem31GroupSize B lam j ∧
      lem31GroupSize B lam j * lem31Width lam j ≤ B ∧
      B ≤ 2 * (lem31GroupSize B lam j * lem31Width lam j) := by
    intro j hj
    have hs_pos : 1 ≤ lem31Width lam j := by
      cases j with
      | zero => simp [lem31Width]
      | succ j' => dsimp only [lem31Width]; exact Nat.mul_pos (by omega) (by omega)
    have h4s_le : 4 * lem31Width lam j ≤ B := by
      cases j with
      | zero => dsimp only [lem31Width]; omega
      | succ j' =>
        dsimp only [lem31Width]
        have h1 : 4 * ((j' + 1) * lam) ≤ 4 * ((d + 1) * lam) :=
          Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right lam (by omega))
        have h4 : 4 * ((d + 1) * lam) = 4 * (d + 1) * lam := (Nat.mul_assoc 4 (d + 1) lam).symm
        exact (h1.trans_eq h4).trans h4dlam
    have hdiv_pos : 1 ≤ B / lem31Width lam j :=
      (Nat.le_div_iff_mul_le hs_pos).mpr (by omega)
    have hmul_le : (B / lem31Width lam j) * lem31Width lam j ≤ B := Nat.div_mul_le_self B _
    have hdm := Nat.div_add_mod B (lem31Width lam j)
    have hmod := Nat.mod_lt B hs_pos
    rw [Nat.mul_comm] at hdm
    exact ⟨hdiv_pos, hmul_le, by dsimp only [lem31GroupSize]; omega⟩
  have hm_lb : ∀ k ≤ d, B ^ (d + 1 - k) ≤ lem31Blocks B lam n k := by
    intro k hk
    induction k with
    | zero =>
      dsimp only [lem31Blocks]
      exact (Nat.pow_le_pow_right (by omega) (by omega)).trans hB_pow_le_n
    | succ k ih =>
      have hk_le : k ≤ d - 1 := by omega
      have hih := ih (by omega)
      obtain ⟨htk_pos, _, _⟩ := ht_props k hk_le
      have htk_le_B : lem31GroupSize B lam k ≤ B := Nat.div_le_self B _
      have hcov : lem31Blocks B lam n k ≤ lem31Blocks B lam n (k + 1) * lem31GroupSize B lam k := by
        dsimp only [lem31Blocks]
        have hdm := Nat.div_add_mod (lem31Blocks B lam n k + lem31GroupSize B lam k - 1)
          (lem31GroupSize B lam k)
        have hmod := Nat.mod_lt (lem31Blocks B lam n k + lem31GroupSize B lam k - 1) htk_pos
        rw [Nat.mul_comm] at hdm
        omega
      have hmul : B ^ (d + 1 - (k + 1)) * B ≤ lem31Blocks B lam n (k + 1) * B := by
        calc B ^ (d + 1 - (k + 1)) * B = B ^ (d + 1 - k) := by
              rw [← pow_succ]; congr 1; omega
          _ ≤ lem31Blocks B lam n k := hih
          _ ≤ lem31Blocks B lam n (k + 1) * lem31GroupSize B lam k := hcov
          _ ≤ lem31Blocks B lam n (k + 1) * B := Nat.mul_le_mul_left _ htk_le_B
      exact Nat.le_of_mul_le_mul_right hmul (by omega)
  have hm_step : ∀ k < d - 1,
      lem31Blocks B lam n (k + 1) * B ≤ 4 * lem31Blocks B lam n k * lem31Width lam k := by
    intro k hk
    obtain ⟨htk_pos, _, hB_2ts⟩ := ht_props k (by omega)
    have htk_le_mk : lem31GroupSize B lam k ≤ lem31Blocks B lam n k := by
      have h1 : lem31GroupSize B lam k ≤ B := Nat.div_le_self B _
      have h2 : B ≤ B ^ (d + 1 - k) := by
        simpa [pow_one] using Nat.pow_le_pow_right (show 1 ≤ B by omega) (show 1 ≤ d + 1 - k by omega)
      exact (h1.trans h2).trans (hm_lb k (by omega))
    have hmk1_t : lem31Blocks B lam n (k + 1) * lem31GroupSize B lam k ≤
        2 * lem31Blocks B lam n k := by
      dsimp only [lem31Blocks]
      have h1 := Nat.div_mul_le_self (lem31Blocks B lam n k + lem31GroupSize B lam k - 1)
        (lem31GroupSize B lam k)
      omega
    calc lem31Blocks B lam n (k + 1) * B
        ≤ lem31Blocks B lam n (k + 1) * (2 * (lem31GroupSize B lam k * lem31Width lam k)) :=
          Nat.mul_le_mul_left _ hB_2ts
      _ = 2 * (lem31Blocks B lam n (k + 1) * lem31GroupSize B lam k) * lem31Width lam k := by ring
      _ ≤ 2 * (2 * lem31Blocks B lam n k) * lem31Width lam k :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hmk1_t)
      _ = 4 * lem31Blocks B lam n k * lem31Width lam k := by ring
  have hm_prod_ub : ∀ k ≤ d - 1,
      lem31Blocks B lam n k * B ^ k ≤
        4 ^ k * n * (∏ j ∈ Finset.range k, lem31Width lam j) := by
    intro k hk
    induction k with
    | zero => simp [lem31Blocks]
    | succ k ih =>
      have hih := ih (by omega)
      have hst := hm_step k (by omega)
      rw [Finset.prod_range_succ, pow_succ, pow_succ]
      calc lem31Blocks B lam n (k + 1) * (B ^ k * B)
          = (lem31Blocks B lam n (k + 1) * B) * B ^ k := by ring
        _ ≤ (4 * lem31Blocks B lam n k * lem31Width lam k) * B ^ k :=
            Nat.mul_le_mul_right _ hst
        _ = 4 * (lem31Blocks B lam n k * B ^ k) * lem31Width lam k := by ring
        _ ≤ 4 * (4 ^ k * n * ∏ j ∈ Finset.range k, lem31Width lam j) * lem31Width lam k :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hih)
        _ = 4 ^ k * 4 * n * ((∏ j ∈ Finset.range k, lem31Width lam j) * lem31Width lam k) := by
            ring
  have hms_le_n : ∀ k ≤ d - 1, lem31Blocks B lam n k * lem31Width lam k ≤ n := by
    intro k hk
    induction k with
    | zero => simp [lem31Blocks, lem31Width]
    | succ k ih =>
      have hih := ih (by omega)
      have hst := hm_step k (by omega)
      have h4s_next : 4 * lem31Width lam (k + 1) ≤ B := by
        dsimp only [lem31Width]
        have h1 : 4 * ((k + 1) * lam) ≤ 4 * ((d + 1) * lam) :=
          Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right lam (by omega))
        have h4 : 4 * ((d + 1) * lam) = 4 * (d + 1) * lam := (Nat.mul_assoc 4 (d + 1) lam).symm
        exact (h1.trans_eq h4).trans h4dlam
      have h4mul : 4 * (lem31Blocks B lam n (k + 1) * lem31Width lam (k + 1)) ≤
          4 * (lem31Blocks B lam n k * lem31Width lam k) := by
        calc 4 * (lem31Blocks B lam n (k + 1) * lem31Width lam (k + 1))
            = lem31Blocks B lam n (k + 1) * (4 * lem31Width lam (k + 1)) := by ring
          _ ≤ lem31Blocks B lam n (k + 1) * B := Nat.mul_le_mul_left _ h4s_next
          _ ≤ 4 * lem31Blocks B lam n k * lem31Width lam k := hst
          _ = 4 * (lem31Blocks B lam n k * lem31Width lam k) := by ring
      exact (Nat.le_of_mul_le_mul_left h4mul (by decide : 0 < 4)).trans hih
  obtain ⟨val, bundle, hG_ub, hsum_eq⟩ :=
    buildLem31Stage (n := n) (p := p) hB_lam (by omega) (d - 1) (fun j hj => by
      obtain ⟨h1, h2, _⟩ := ht_props j (by omega)
      exact ⟨h1, h2⟩)
  let M := lem31Blocks B lam n (d - 1) * lem31Width lam (d - 1)
  let proto : AC0pCompressionProtocol n p :=
    { rounds := 1
      aliceBits := fun _ => M
      bobBits := fun _ => 0
      roundArity := fun _ => n
      wireSource := fun _ u => .inputBit u
      aliceCircuits := fun _ j => extractDualRailCircuit bundle j
      bobStrategy := fun _ _ => Fin.elim0
      accept := fun w =>
        fWeight (∑ blk : Fin (lem31Blocks B lam n (d - 1)),
          decodeBin (fun b : Fin (lem31Width lam (d - 1)) =>
            (w ⟨0, Nat.zero_lt_one⟩).1
              ⟨blk.val * lem31Width lam (d - 1) + b.val, mul_add_lt_mul blk.isLt b.isLt⟩)) }
  have hpure_proto : IsPureAC0Protocol proto := fun _ j =>
    (extractDualRailCircuit_spec bundle j).1
  have hsingle_proto : IsSingleRoundProtocol proto := ⟨le_refl 1, fun _ => rfl⟩
  have hdepth_proto : proto.maxDepth ≤ d := by
    dsimp only [AC0pCompressionProtocol.maxDepth]
    apply Finset.sup_le; intro i _
    apply Finset.sup_le; intro j _
    have hdep := (extractDualRailCircuit_spec bundle j).2.2.1
    change (extractDualRailCircuit bundle j).depth ≤ d
    omega
  have hsize_proto : proto.maxSize ≤ n ^ 3 := by
    dsimp only [AC0pCompressionProtocol.maxSize]
    apply Finset.sup_le; intro i _
    apply Finset.sup_le; intro j _
    have hsz := (extractDualRailCircuit_spec bundle j).2.1
    have hsum_le : (∑ u ∈ Finset.range (d - 1),
        lem31Blocks B lam n (u + 1) * lem31Width lam (u + 1)) ≤ (d - 1) * n := by
      calc (∑ u ∈ Finset.range (d - 1),
            lem31Blocks B lam n (u + 1) * lem31Width lam (u + 1))
          ≤ ∑ _u ∈ Finset.range (d - 1), n :=
            Finset.sum_le_sum fun u hu => hms_le_n (u + 1) (by
              have := Finset.mem_range.mp hu; omega)
        _ = (d - 1) * n := by simp
    have h2B_le_n : 2 ^ B ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hd1_le_B : d - 1 ≤ B := by
      have : d + 2 ≤ 16 * (d + 2) ^ 2 := by nlinarith
      omega
    have hB2_le_n : B + 2 ≤ n := by
      have : B + 2 ≤ B ^ 2 := by nlinarith only [hB64]
      exact this.trans ((Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ d + 2)).trans hB_pow_le_n)
    have hn_cube : (n + 1) + (B * n) * n + 1 ≤ n ^ 3 := by
      have : (n + 1) + (B * n) * n + 1 ≤ (B + 2) * n ^ 2 := by nlinarith only [hn64]
      calc (n + 1) + (B * n) * n + 1 ≤ (B + 2) * n ^ 2 := this
        _ ≤ n * n ^ 2 := Nat.mul_le_mul_right _ hB2_le_n
        _ = n ^ 3 := by ring
    change (extractDualRailCircuit bundle j).size ≤ n ^ 3
    rw [hsz]
    calc bundle.pref.numGates + 1
        ≤ ((n + 1) + (∑ u ∈ Finset.range (d - 1),
            lem31Blocks B lam n (u + 1) * lem31Width lam (u + 1)) * 2 ^ B) + 1 :=
          Nat.add_le_add_right hG_ub 1
      _ ≤ ((n + 1) + ((d - 1) * n) * n) + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul hsum_le h2B_le_n) _) 1
      _ ≤ ((n + 1) + (B * n) * n) + 1 :=
          Nat.add_le_add_right (Nat.add_le_add_left
            (Nat.mul_le_mul_right n (Nat.mul_le_mul_right n hd1_le_B)) _) 1
      _ ≤ n ^ 3 := hn_cube
  have harity_proto : proto.maxArity ≤ n := by
    dsimp only [AC0pCompressionProtocol.maxArity]
    apply Finset.sup_le; intro _ _; exact le_refl n
  have heval_proto : ∀ x : Cube n, proto.eval x = f x := by
    intro x
    have halice := (proto.transcript_consistent_unique x).1 ⟨0, Nat.zero_lt_one⟩
    have hbit : ∀ j : Fin M, (proto.transcript x ⟨0, Nat.zero_lt_one⟩).1 j = val x j := fun j => by
      have h1 := halice j
      have hinp : proto.evalRoundInput ⟨0, Nat.zero_lt_one⟩ x (proto.transcript x) = x := by
        funext u; rfl
      rw [hinp] at h1
      exact h1.trans ((extractDualRailCircuit_spec bundle j).2.2.2 x)
    dsimp only [AC0pCompressionProtocol.eval, proto]
    rw [hf x]; congr 1
    have hsum_tr : (∑ blk : Fin (lem31Blocks B lam n (d - 1)),
        decodeBin (fun b : Fin (lem31Width lam (d - 1)) =>
          (proto.transcript x ⟨0, Nat.zero_lt_one⟩).1
            ⟨blk.val * lem31Width lam (d - 1) + b.val, mul_add_lt_mul blk.isLt b.isLt⟩)) =
        ∑ blk : Fin (lem31Blocks B lam n (d - 1)),
          decodeBin (fun b : Fin (lem31Width lam (d - 1)) =>
            val x ⟨blk.val * lem31Width lam (d - 1) + b.val, mul_add_lt_mul blk.isLt b.isLt⟩) := by
      apply Finset.sum_congr rfl; intro blk _; congr 1; funext b; exact hbit _
    rw [hsum_tr, hsum_eq x]
  have hcost_eq : proto.cost = M := by
    dsimp only [AC0pCompressionProtocol.cost, proto]; simp
  have hcost_ub : (proto.cost : ℝ) ≤
      (64 : ℝ) ^ (d - 1) * ((d - 1).factorial : ℝ) * (n : ℝ) *
        (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) ^ (d - 1) := by
    rw [hcost_eq]
    have hnat_M : M * B ^ (d - 1) ≤
        4 ^ (d - 1) * n * (∏ j ∈ Finset.range d, lem31Width lam j) := by
      have h1 := hm_prod_ub (d - 1) (le_refl _)
      have hd_eq : (d - 1) + 1 = d := Nat.sub_add_cancel hd
      rw [← hd_eq, Finset.prod_range_succ]
      calc M * B ^ (d - 1) = (lem31Blocks B lam n (d - 1) * B ^ (d - 1)) * lem31Width lam (d - 1) :=
            by dsimp only [M]; ring
        _ ≤ (4 ^ (d - 1) * n * ∏ j ∈ Finset.range (d - 1), lem31Width lam j) *
              lem31Width lam (d - 1) := Nat.mul_le_mul_right _ h1
        _ = 4 ^ (d - 1) * n *
              ((∏ j ∈ Finset.range (d - 1), lem31Width lam j) * lem31Width lam (d - 1)) := by ring
    have hr_M : (M : ℝ) * (B : ℝ) ^ (d - 1) ≤
        (4 : ℝ) ^ (d - 1) * (n : ℝ) * (((d - 1).factorial : ℝ) * (lam : ℝ) ^ (d - 1)) := by
      have h1 : ((M * B ^ (d - 1) : Nat) : ℝ) ≤
          ((4 ^ (d - 1) * n * ∏ j ∈ Finset.range d, lem31Width lam j : Nat) : ℝ) := by
        exact_mod_cast hnat_M
      push_cast at h1
      have hd_eq : (d - 1) + 1 = d := Nat.sub_add_cancel hd
      rw [← hd_eq, prod_lem31Width lam (d - 1)] at h1
      exact h1
    have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
    have hB_ge_half_log : Real.log (n : ℝ) / 2 ≤ (B : ℝ) := by
      have hB1 : (B : ℝ) + 1 ≤ 2 * (B : ℝ) := by
        have : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast (show 1 ≤ B by omega)
        linarith
      linarith
    have hratio : (lam : ℝ) / (B : ℝ) ≤
        10 * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) := by
      have hlog_pos : (0 : ℝ) < Real.log (n : ℝ) := by linarith
      rw [div_le_iff₀ hB_pos]
      calc (lam : ℝ) ≤ 5 * Real.log (Real.log (n : ℝ)) := hlam_le_5loglog
        _ = 10 * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) * (Real.log (n : ℝ) / 2) := by
            field_simp [ne_of_gt hlog_pos]; ring
        _ ≤ 10 * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) * (B : ℝ) :=
            mul_le_mul_of_nonneg_left hB_ge_half_log (by positivity)
    have hM_div : (M : ℝ) ≤
        (4 : ℝ) ^ (d - 1) * (n : ℝ) * ((d - 1).factorial : ℝ) * ((lam : ℝ) / (B : ℝ)) ^ (d - 1) := by
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hB_pos (d - 1))]
      linarith
    calc (M : ℝ)
        ≤ (4 : ℝ) ^ (d - 1) * (n : ℝ) * ((d - 1).factorial : ℝ) *
            ((lam : ℝ) / (B : ℝ)) ^ (d - 1) := hM_div
      _ ≤ (4 : ℝ) ^ (d - 1) * (n : ℝ) * ((d - 1).factorial : ℝ) *
            (10 * (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ))) ^ (d - 1) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact pow_le_pow_left₀ (by positivity) hratio _
      _ = (40 : ℝ) ^ (d - 1) * ((d - 1).factorial : ℝ) * (n : ℝ) *
            (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) ^ (d - 1) := by
          rw [mul_pow, show (40 : ℝ) = 4 * 10 by norm_num, mul_pow]; ring
      _ ≤ (64 : ℝ) ^ (d - 1) * ((d - 1).factorial : ℝ) * (n : ℝ) *
            (Real.log (Real.log (n : ℝ)) / Real.log (n : ℝ)) ^ (d - 1) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg n)
          apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
          exact pow_le_pow_left₀ (by norm_num) (by norm_num : (40 : ℝ) ≤ 64) _
  exact ⟨proto, hpure_proto, hsingle_proto, hdepth_proto, hsize_proto, harity_proto,
    heval_proto, hcost_ub⟩

/-- **Two-Sided `Theorem 1.1` — `Majority_N` `AC⁰_d[p]`-Compression Lower Bound vs. Matching
Single-Round Pure-`AC⁰_d` Upper Bound:**
For **every** prime `p`, every depth `d ≥ 1`, and every polynomial size exponent `k ≥ 3`, there
exists `N₀ : Nat` such that for all `N ≥ N₀`:
1. **(Lower Bound across arbitrary rounds & `MOD_p` gates, `Theorem 1.1(i) / Theorem 3.7(i)`):**
   every deterministic `AC⁰_d[p]`-compression protocol computing `Majority_N` of depth `≤ d`, size
   `≤ N^k`, and arity `≤ N^k` requires communication `≥ N / (log N)^(2d + 11)`;
2. **(Matching Upper Bound in a single pure-`AC⁰_d` round, `Lemma 3.1`):**
   there exists a single-round pure-`AC⁰_d` compression protocol computing `Majority_N` of depth
   `≤ d`, cubic size `≤ N^3 ≤ N^k`, arity `≤ N`, and communication
   `≤ 64^(d - 1) * (d - 1)! * N * (log log N / log N)^(d - 1)`. -/
theorem os15_theorem_1_1_two_sided_majority_compression {p : Nat} [Fact p.Prime]
    (d k : Nat) (hd : 1 ≤ d) (hk : 3 ≤ k) :
    ∃ N₀ : Nat, ∀ N ≥ N₀,
      (∀ proto : AC0pCompressionProtocol N p,
        proto.maxDepth ≤ d →
        proto.maxSize ≤ N ^ k →
        proto.maxArity ≤ N ^ k →
        (∀ x : Cube N, proto.eval x = majBool N x) →
        (N : ℝ) / (Real.log (N : ℝ)) ^ (2 * d + os15Thm37Const) ≤ (proto.cost : ℝ)) ∧
      (∃ proto : AC0pCompressionProtocol N p,
        IsPureAC0Protocol proto ∧
        IsSingleRoundProtocol proto ∧
        proto.maxDepth ≤ d ∧
        proto.maxSize ≤ N ^ k ∧
        proto.maxArity ≤ N ∧
        (∀ x : Cube N, proto.eval x = majBool N x) ∧
        (proto.cost : ℝ) ≤
          (64 : ℝ) ^ (d - 1) * ((d - 1).factorial : ℝ) * (N : ℝ) *
            (Real.log (Real.log (N : ℝ)) / Real.log (N : ℝ)) ^ (d - 1)) := by
  obtain ⟨N₁, hN₁⟩ := os15_theorem_3_7_majority_deterministic_lb (p := p) d k (by omega)
  obtain ⟨N₂, hN₂⟩ := os15_lemma_3_1_pure_ac0_upper_bound (p := p) d hd
  refine ⟨max (max N₁ N₂) 2, fun N hN => ?_⟩
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN2 : N₂ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN_ge2 : 2 ≤ N := (le_max_right _ _).trans hN
  refine ⟨hN₁ N hN1, ?_⟩
  obtain ⟨proto, hpure, hsingle, hdep, hsz3, har, hev, hcost⟩ :=
    hN₂ N hN2 (majBool N) (majBool_isSymmetric N)
  exact ⟨proto, hpure, hsingle, hdep,
    hsz3.trans (Nat.pow_le_pow_right (by omega) hk), har, hev, hcost⟩

end PNP.OS15PureAC0UpperBoundCore
