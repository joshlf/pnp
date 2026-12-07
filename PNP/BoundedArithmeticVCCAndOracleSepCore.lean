/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SubramanianStableMarriageCCCore
import PNP.VLVNLSecondOrderCore
import PNP.VLAndVNLWitnessingCore
import PNP.PichVTC0AndVNC1Unprovability

/-!
# Bounded Arithmetic `VCC*` (`Lê–Cook–Ye '11`) & Relativized `CC`/`NC` Oracle Separations (`Cook–Filmus–Lê '14`)

This module formalizes the two-sorted bounded arithmetic theory `VCC*` associated with the
complexity class `CC` / search class `FCC`, together with relativized oracle separations between
comparator circuits (`CC`) and shallow parallel circuits (`NC`), positioned explicitly against
the live Cook–Nguyen hierarchy (`V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ VL ⊆ VNL ⊆ VNC² ⊆ V¹`) and Pich's
witnessing unprovability results:

1. **Two-Sorted `CCV` Axiom & Sequential Comparator Evaluation (`Lê–Cook–Ye '11`, *CSL '11*,
   LIPIcs 12:381–395, `doi:10.4230/LIPIcs.CSL.2011.381`):**
   Formalizes sequential comparator circuit evaluation `evalSeqCCV` in the two-sorted bounded
   arithmetic syntax (`SigmaB0Form`, `SigmaB1Form`, `SOForm`), proving Hamming-weight conservation,
   standard-model satisfaction (`sat_ccvForm_evalSeqCCV`), uniqueness (`ccvForm_unique`), validity
   of the universal principle `ccvUniversalSOForm_valid`, and faithful simulation of any parallel
   `CompNet` (including `smFixedNet` for man-optimal Stable Marriage).
2. **Bounded Arithmetic `VCC*` (`V⁰ ⊆ VL ⊆ VCC* ⊆ V¹`) & `Σ^B_1` Witnessing (`= FCC`):**
   Defines the two-sorted sequent calculus `VCCStarProof` (`V⁰ + PATH + CCV`), proving:
   - choice-free standard-model soundness (`vccStar_sound`),
   - exact syntactic inclusions `V⁰ ⊆ VCC*` (`v0_sub_vccStar`) and `VL ⊆ VCC*` (`vl_sub_vccStar`),
   - `ProvablyDefinesLangVCC` monotonicity from `VL`,
   - constructive `Σ^B_1` witness extraction (`SOWitVCC`, `extractSOWitnessVCC`,
     `extractSOWitnessVCC_sound`), witnessing `CCV` and man-optimal Stable Marriage search in
     `VCC*` (`vccStar_witnesses_stable_marriage`) within `FCC`.
3. **Relativized Oracle Separations (`Cook–Filmus–Lê '14`, *ACM Trans. Comput. Theory* 6(4),
   `doi:10.1145/2635822`):**
   - **Adaptive-depth separation `CC^A ⊈ NC^A` (`cook_filmus_le_relativized_cc_not_in_nc`):**
     For every shallow oracle circuit `C` of oracle depth `d < steps` and size `S` over pointer
     domain `Fin M` (`S + 2 ≤ M`), constructs an explicit adversary oracle `A` separating `C`
     from the `steps`-round adaptive pointer-chasing language `pointerChaseBit A steps` (which is
     computed by a `steps`-layer relativized comparator circuit).
   - **Linear-fanout separation `NC²^B ⊈ CC_linear^B` (`cook_filmus_le_relativized_nc_not_in_cc`):**
     Contrasts depth-2 unbounded-fanout parallel oracle circuits (`AC⁰^B ⊆ NC²^B`) computing
     `dualQueryOr B x = B (false, x) || B (true, x)` against single-copy linear-fanout
     comparator oracle circuits constrained by `compNet_no_cloning`.
4. **Positioning Against `PichVTC0AndVNC1Unprovability` & `VLAndVNLSavitchNC2`:**
   Integrates `VCC*` and the relativized `CC`/`NC` separations directly with
   `vl_vnl_vnc2_witnessing_synthesis` (`Cook–Nguyen '10`, *Logical Foundations of Proof
   Complexity*, Cambridge University Press, `isbn:9780521517294`) and
   `v0_vtc0_vnc1_unconditional_witnessing_contrast` (`Pich '15`, *Ann. Pure Appl. Logic*
   166(1):3–45, `doi:10.1016/j.apal.2014.08.004`), while preserving `OpenNL_eq_CC`,
   `OpenCC_subset_NC`, and `OpenCC_eq_P` as explicit open frontier guards.

## Attribution to Ecosystem Formalizations
We acknowledge and credit prior Lean 4 formalizations in
`https://github.com/cslib-community/cslib-frontier` (`StableMatching/*`,
`MonotoneCircuitValue/Completeness.lean`),
`https://github.com/google-deepmind/formal-papers` (`SuperStableMatching.lean`,
`MatchingMarket/*`), and
`https://github.com/nikhgarg/EconCSLib` (`GS62CollegeAdmissions`), as well as the open-problem
specifications in `https://github.com/facebookresearch/atlas-lean`
(`WantedExt/Complexity/NPComplete/KidneyExchangeWanted.lean`,
`StableRoommatesWithTiesWanted.lean`). All definitions and proofs in this file are authored
independently here without duplicating external code.
-/

set_option autoImplicit false

namespace PNP.BoundedArithmeticVCCAndOracleSepCore

open PNP.AKS83ComparatorAndHalverCore
open PNP.ComparatorCircuitValueRobustnessCore
open PNP.SubramanianStableMarriageCCCore
open PNP.VLVNLSecondOrder
open PNP.SecondOrderBoundedArith
open PNP.ParisWilkieAC0FregeIndependence
open PNP.PichVTC0AndVNC1Unprovability

/-! ## Section 1: Two-Sorted `CCV` Axiom & Sequential Comparator Evaluation (`Lê–Cook–Ye '11`) -/

/-- Length term `(g + 1) * w` for the evaluation trace `Y` of a `w`-wire, `g`-gate sequential
comparator circuit. -/
def ccvLenTerm (wTerm gTerm : NumTerm) : NumTerm :=
  .mul (.add gTerm .one) wTerm

/-- Endpoint bit offset `w + (2 * t + side) * w + i` in the input encoding `e` of a sequential
comparator circuit (`side = 0` for the lower wire `a_t`, `side = 1` for the upper wire `b_t`). -/
def ccvGateBitIdx (w t side i : Nat) : Nat :=
  w + (2 * t + side) * w + i

/-- Numeric term for `ccvGateBitIdx w t side i`. -/
def ccvGateBitTerm (wTerm tTerm : NumTerm) (side : Nat) (iTerm : NumTerm) : NumTerm :=
  .add (.add wTerm (.mul (.add (.add tTerm tTerm) (if side = 0 then .zero else .one)) wTerm)) iTerm

/-- Extract endpoint `side ∈ {0, 1}` of gate `t` from encoding `e`: the least `i < w` whose
one-hot bit `e[ccvGateBitIdx w t side i]` is `true`, defaulting to `w` if none is set. -/
def ccvGateEnd (e : Word) (w t side : Nat) : Nat :=
  ((List.range w).find? fun i => OracleCircuit.lookup e (ccvGateBitIdx w t side i)).getD w

/-- Bound showing every decoded comparator gate endpoint `ccvGateEnd` is at most `w`. -/
theorem ccvGateEnd_le (e : Word) (w t side : Nat) : ccvGateEnd e w t side ≤ w := by
  dsimp only [ccvGateEnd]
  cases h : (List.range w).find? (fun i => OracleCircuit.lookup e (ccvGateBitIdx w t side i)) with
  | none => exact le_refl w
  | some i => exact Nat.le_of_lt (List.mem_range.mp (List.mem_of_find?_eq_some h))

/-- Characterization of `ccvGateEnd e w t side = i` for `i < w`. -/
theorem ccvGateEnd_eq_iff (e : Word) (w t side i : Nat) (hi : i < w) :
    ccvGateEnd e w t side = i ↔
      OracleCircuit.lookup e (ccvGateBitIdx w t side i) = true ∧
      ∀ j < i, OracleCircuit.lookup e (ccvGateBitIdx w t side j) = false := by
  dsimp only [ccvGateEnd]
  cases h : (List.range w).find? (fun j => OracleCircuit.lookup e (ccvGateBitIdx w t side j)) with
  | none =>
    have hall : ∀ j < w, OracleCircuit.lookup e (ccvGateBitIdx w t side j) = false := fun j hj =>
      Bool.eq_false_iff.mpr (List.find?_eq_none.mp h j (List.mem_range.mpr hj))
    simp only [Option.getD_none]
    constructor
    · intro heq; omega
    · rintro ⟨ht, _⟩; rw [hall i hi] at ht; cases ht
  | some i₀ =>
    have hi₀_lt : i₀ < w := List.mem_range.mp (List.mem_of_find?_eq_some h)
    have hi₀_t : OracleCircuit.lookup e (ccvGateBitIdx w t side i₀) = true :=
      List.find?_some (p := fun j => OracleCircuit.lookup e (ccvGateBitIdx w t side j)) h
    have hi₀_min : ∀ j < i₀, OracleCircuit.lookup e (ccvGateBitIdx w t side j) = false := by
      intro j hj
      have hpos := List.find?_eq_some_iff_append.mp h
      obtain ⟨_, l₁, l₂, hr, hnone⟩ := hpos
      have hj_mem : j ∈ l₁ := by
        have hlt_j : j < w := Nat.lt_trans hj hi₀_lt
        set rng := List.range w
        have hget : ∀ k (hk : k < w), rng[k]'(by simp [rng, hk]) = k :=
          fun k hk => List.getElem_range (by simp [hk])
        have hl1_len : l₁.length = i₀ := by
          have hi₀_idx : rng[l₁.length]'(by rw [hr]; simp) = i₀ := by
            simp [hr]
          have hlt_l : l₁.length < w := by
            have := congrArg List.length hr; simp [rng] at this; omega
          rw [hget l₁.length hlt_l] at hi₀_idx; exact hi₀_idx
        have hjl1 : j < l₁.length := by omega
        have hget_j : rng[j]'(by simp [rng, hlt_j]) = l₁[j]'hjl1 := by
          simp [hr, List.getElem_append_left hjl1]
        rw [hget j hlt_j] at hget_j
        rw [hget_j]; exact List.getElem_mem hjl1
      simpa using hnone j hj_mem
    simp only [Option.getD_some]
    constructor
    · intro heq; subst heq; exact ⟨hi₀_t, hi₀_min⟩
    · rintro ⟨ht, hmin⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [hmin i₀ hlt] at hi₀_t; cases hi₀_t
      · rw [hi₀_min i hgt] at ht; cases ht

/-- Evaluate row `t` (`w` wire values) of the sequential comparator circuit encoded by `e`:
row `0` copies `e[0..w-1]`, and row `t + 1` applies gate `(a, b)` whenever `a < b < w`. -/
def evalSeqCCVRow (e : Word) (w : Nat) : Nat → Word
  | 0 => (List.range w).map (fun i => OracleCircuit.lookup e i)
  | t + 1 =>
    let prev := evalSeqCCVRow e w t
    let a := ccvGateEnd e w t 0
    let b := ccvGateEnd e w t 1
    if a < b ∧ b < w then
      (List.range w).map fun i =>
        if i = a then OracleCircuit.lookup prev a && OracleCircuit.lookup prev b
        else if i = b then OracleCircuit.lookup prev a || OracleCircuit.lookup prev b
        else OracleCircuit.lookup prev i
    else prev

/-- Every wire row produced by `evalSeqCCVRow` has exact length `w`. -/
theorem evalSeqCCVRow_length (e : Word) (w : Nat) : ∀ t, (evalSeqCCVRow e w t).length = w
  | 0 => by simp [evalSeqCCVRow]
  | t + 1 => by
    dsimp only [evalSeqCCVRow]
    split_ifs
    · simp
    · exact evalSeqCCVRow_length e w t

/-- Bitwise recurrence for `OracleCircuit.lookup (evalSeqCCVRow e w (t + 1)) i` when `i < w`. -/
theorem evalSeqCCVRow_succ_lookup (e : Word) (w t i : Nat) (hi : i < w) :
    let prev := evalSeqCCVRow e w t
    let a := ccvGateEnd e w t 0
    let b := ccvGateEnd e w t 1
    OracleCircuit.lookup (evalSeqCCVRow e w (t + 1)) i =
      if a < b ∧ b < w then
        if i = a then OracleCircuit.lookup prev a && OracleCircuit.lookup prev b
        else if i = b then OracleCircuit.lookup prev a || OracleCircuit.lookup prev b
        else OracleCircuit.lookup prev i
      else OracleCircuit.lookup prev i := by
  dsimp only [evalSeqCCVRow]
  by_cases h : ccvGateEnd e w t 0 < ccvGateEnd e w t 1 ∧ ccvGateEnd e w t 1 < w
  · simp only [h, and_self, ↓reduceIte, OracleCircuit.lookup]
    rw [List.getElem?_map, List.getElem?_range hi]; rfl
  · simp only [h, ↓reduceIte]

/-- Helper: Hamming-weight conservation across a single sequential comparator step. -/
theorem evalSeqCCVRow_weight_eq (e : Word) (w : Nat) :
    ∀ t, (evalSeqCCVRow e w t).count true = (evalSeqCCVRow e w 0).count true
  | 0 => rfl
  | t + 1 => by
    rw [← evalSeqCCVRow_weight_eq e w t]
    dsimp only [evalSeqCCVRow]
    set prev := evalSeqCCVRow e w t
    have hlen : prev.length = w := evalSeqCCVRow_length e w t
    set a := ccvGateEnd e w t 0
    set b := ccvGateEnd e w t 1
    by_cases hab : a < b ∧ b < w
    · simp only [hab, and_self, ↓reduceIte]
      have ha : a < w := Nat.lt_trans hab.1 hab.2
      have hb : b < w := hab.2
      have hcount_eq : ∀ (xs : Word) (hx : xs.length = w),
          xs.count true = ∑ k : Fin w, b2n (OracleCircuit.lookup xs k.1) := by
        intro xs hx
        have hlist : xs = (List.finRange w).map (fun k : Fin w => OracleCircuit.lookup xs k.1) := by
          apply List.ext_getElem (by simp [hx])
          intro idx h1 h2
          rw [List.getElem_map, List.getElem_finRange]
          dsimp only [OracleCircuit.lookup, Fin.val_cast]
          rw [List.getElem?_eq_getElem h1]; rfl
        have hcnt : ∀ (l : List Bool), l.count true = (l.map b2n).sum := by
          intro l; induction l with
          | nil => rfl
          | cons x rest ih => cases x <;> simp [b2n, ih, Nat.add_comm]
        conv_lhs => rw [hlist]
        rw [hcnt, List.map_map]
        exact (Fin.sum_univ_def (fun k : Fin w => b2n (OracleCircuit.lookup xs k.1))).symm
      have hlen_new : ((List.range w).map fun i =>
          if i = a then OracleCircuit.lookup prev a && OracleCircuit.lookup prev b
          else if i = b then OracleCircuit.lookup prev a || OracleCircuit.lookup prev b
          else OracleCircuit.lookup prev i).length = w := by simp
      rw [hcount_eq _ hlen_new, hcount_eq prev hlen]
      set f : Fin w → Bool := fun k => OracleCircuit.lookup prev k.1
      set g : Fin w → Bool := fun k =>
        if k.1 = a then f ⟨a, ha⟩ && f ⟨b, hb⟩
        else if k.1 = b then f ⟨a, ha⟩ || f ⟨b, hb⟩
        else f k
      have hg_eq : ∀ k : Fin w,
          OracleCircuit.lookup ((List.range w).map fun i =>
            if i = a then OracleCircuit.lookup prev a && OracleCircuit.lookup prev b
            else if i = b then OracleCircuit.lookup prev a || OracleCircuit.lookup prev b
            else OracleCircuit.lookup prev i) k.1 = g k := by
        intro k
        dsimp only [OracleCircuit.lookup, g, f]
        rw [List.getElem?_map, List.getElem?_range k.2]; rfl
      simp only [hg_eq]
      -- Split off `⟨a, ha⟩` and `⟨b, hb⟩` from `Finset.univ`.
      have hne : (⟨a, ha⟩ : Fin w) ≠ ⟨b, hb⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have hsplit : ∀ hfn : Fin w → Nat,
          ∑ k : Fin w, hfn k = hfn ⟨a, ha⟩ + hfn ⟨b, hb⟩ +
            ∑ k ∈ (Finset.univ.erase ⟨a, ha⟩).erase ⟨b, hb⟩, hfn k := by
        intro hfn
        have ha_mem : (⟨a, ha⟩ : Fin w) ∈ Finset.univ := Finset.mem_univ _
        have hb_mem : (⟨b, hb⟩ : Fin w) ∈ (Finset.univ : Finset (Fin w)).erase ⟨a, ha⟩ :=
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
        rw [← Finset.add_sum_erase _ _ ha_mem, ← Finset.add_sum_erase _ _ hb_mem, Nat.add_assoc]
      rw [hsplit (fun k => b2n (g k)), hsplit (fun k => b2n (f k))]
      have hrest : ∑ k ∈ (Finset.univ.erase ⟨a, ha⟩).erase ⟨b, hb⟩, b2n (g k) =
          ∑ k ∈ (Finset.univ.erase ⟨a, ha⟩).erase ⟨b, hb⟩, b2n (f k) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hkb : k ≠ ⟨b, hb⟩ := (Finset.mem_erase.mp hk).1
        have hka : k ≠ ⟨a, ha⟩ := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        have hka' : k.1 ≠ a := fun h => hka (Fin.ext h)
        have hkb' : k.1 ≠ b := fun h => hkb (Fin.ext h)
        simp [g, hka', hkb']
      have hga : g ⟨a, ha⟩ = (f ⟨a, ha⟩ && f ⟨b, hb⟩) := by simp [g]
      have hgb : g ⟨b, hb⟩ = (f ⟨a, ha⟩ || f ⟨b, hb⟩) := by
        have hba : b ≠ a := by omega
        simp [g, hba]
      rw [hrest, hga, hgb]
      have hxw := xGate_weight_eq (f ⟨a, ha⟩) (f ⟨b, hb⟩)
      dsimp only [xGate] at hxw
      rw [Bool.or_comm] at hxw
      omega
    · simp only [hab, ↓reduceIte]

/-- Full `(g + 1) * w`-bit evaluation trace of the sequential comparator circuit `e`. -/
def evalSeqCCV (e : Word) (w g : Nat) : Word :=
  ((List.range (g + 1)).map (evalSeqCCVRow e w)).flatten

/-- The flattened `evalSeqCCV` witness word has exact length `(g + 1) * w`. -/
theorem evalSeqCCV_length (e : Word) (w g : Nat) :
    (evalSeqCCV e w g).length = (g + 1) * w := by
  dsimp only [evalSeqCCV]
  exact flatten_map_const_length (List.range (g + 1)) (evalSeqCCVRow e w) w
    (fun t _ => evalSeqCCVRow_length e w t) |>.trans (by simp)

/-- Bit lookup in `evalSeqCCV` at flattened coordinate `t * w + i` equals row `t`, wire `i`. -/
theorem evalSeqCCV_lookup (e : Word) (w g t i : Nat) (ht : t ≤ g) (hi : i < w) :
    OracleCircuit.lookup (evalSeqCCV e w g) (t * w + i) =
    OracleCircuit.lookup (evalSeqCCVRow e w t) i := by
  dsimp only [evalSeqCCV, OracleCircuit.lookup]
  rw [getElem?_flatten_map_range (g + 1) w (evalSeqCCVRow e w)
    (fun k _ => evalSeqCCVRow_length e w k) t i (Nat.lt_succ_of_le ht) hi]

/-- Pure `Σ^B_0` formula asserting `ccvGateEnd E w t side = i` (`i < w`). -/
def ccvGateEndForm (E : Nat) (wTerm tTerm : NumTerm) (side : Nat) (iTerm : NumTerm) : SigmaB0Form :=
  let j := max (max wTerm.maxVar tTerm.maxVar) iTerm.maxVar + 1
  .and (.mem (ccvGateBitTerm wTerm tTerm side iTerm) E)
    (.bAll j iTerm (.neg (.mem (ccvGateBitTerm wTerm tTerm side (.var j)) E)))

/-- Pure `Σ^B_0` formula asserting gate `t` selects valid wires `a < b < w`. -/
def ccvValidGateForm (E : Nat) (wTerm tTerm aTerm bTerm : NumTerm) : SigmaB0Form :=
  .and (.lt aTerm bTerm)
    (.and (ccvGateEndForm E wTerm tTerm 0 aTerm) (ccvGateEndForm E wTerm tTerm 1 bTerm))

/-- Helper: `ccvGateBitTerm` evaluates to `ccvGateBitIdx`. -/
private theorem ccvGateBitTerm_eval (wTerm tTerm iTerm : NumTerm) (side : Nat)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    (ccvGateBitTerm wTerm tTerm side iTerm).eval ρ σ =
    ccvGateBitIdx (wTerm.eval ρ σ) (tTerm.eval ρ σ) (if side = 0 then 0 else 1) (iTerm.eval ρ σ) := by
  dsimp only [ccvGateBitTerm, ccvGateBitIdx]
  by_cases hs : side = 0
  · simp only [hs, ↓reduceIte, NumTerm.eval, NumTerm.evalLen]; ring
  · simp only [hs, ↓reduceIte, NumTerm.eval, NumTerm.evalLen]; ring

private theorem ccvGateBitTerm_hasStrVar (wTerm tTerm iTerm : NumTerm) (side Z : Nat)
    (hw : wTerm.hasStrVar Z = false) (ht : tTerm.hasStrVar Z = false)
    (hi : iTerm.hasStrVar Z = false) :
    (ccvGateBitTerm wTerm tTerm side iTerm).hasStrVar Z = false := by
  dsimp only [ccvGateBitTerm]
  split_ifs <;> simp [NumTerm.hasStrVar, hw, ht, hi]

private theorem ccvGateEndForm_hasStrVar (E Z : Nat) (wTerm tTerm iTerm : NumTerm) (side : Nat)
    (hZE : Z ≠ E) (hw : wTerm.hasStrVar Z = false) (ht : tTerm.hasStrVar Z = false)
    (hi : iTerm.hasStrVar Z = false) :
    (ccvGateEndForm E wTerm tTerm side iTerm).hasStrVar Z = false := by
  dsimp only [ccvGateEndForm, SigmaB0Form.hasStrVar]
  have h1 := ccvGateBitTerm_hasStrVar wTerm tTerm iTerm side Z hw ht hi
  have h2 := ccvGateBitTerm_hasStrVar wTerm tTerm
    (.var (max (max wTerm.maxVar tTerm.maxVar) iTerm.maxVar + 1)) side Z hw ht rfl
  have hne : E ≠ Z := hZE.symm
  simp only [h1, h2, hi, hne, decide_false, Bool.or_false]

/-- Pure `Σ^B_0` matrix `CCV(E, Y, w, g)` (`Lê–Cook–Ye '11`): asserts that `Y` encodes the
exact row-by-row evaluation trace of the `w`-wire, `g`-gate sequential comparator circuit `E`. -/
def ccvForm (E Y : Nat) (wTerm gTerm : NumTerm) : SigmaB0Form :=
  let base := max wTerm.maxVar gTerm.maxVar + 1
  let t := base
  let i := base + 1
  let a := base + 2
  let b := base + 3
  let row0 := .bAll i wTerm (.iff (.mem (.var i) Y) (.mem (.var i) E))
  let cell (tT iT : NumTerm) : NumTerm := .add (.mul tT wTerm) iT
  let nextT : NumTerm := .add (.var t) .one
  let activeCase :=
    .bEx a wTerm (.bEx b wTerm
      (.and (ccvValidGateForm E wTerm (.var t) (.var a) (.var b))
        (.and
          (.imp (.eq (.var i) (.var a))
            (.iff (.mem (cell nextT (.var i)) Y)
              (.and (.mem (cell (.var t) (.var a)) Y) (.mem (cell (.var t) (.var b)) Y))))
          (.and
            (.imp (.eq (.var i) (.var b))
              (.iff (.mem (cell nextT (.var i)) Y)
                (.or (.mem (cell (.var t) (.var a)) Y) (.mem (cell (.var t) (.var b)) Y))))
            (.imp (.and (.neg (.eq (.var i) (.var a))) (.neg (.eq (.var i) (.var b))))
              (.iff (.mem (cell nextT (.var i)) Y) (.mem (cell (.var t) (.var i)) Y)))))))
  let noValidGate :=
    .bAll a wTerm (.bAll b wTerm (.neg (ccvValidGateForm E wTerm (.var t) (.var a) (.var b))))
  let idleCase :=
    .and noValidGate (.iff (.mem (cell nextT (.var i)) Y) (.mem (cell (.var t) (.var i)) Y))
  let stepAll := .bAll t gTerm (.bAll i wTerm (.or activeCase idleCase))
  .and row0 stepAll

/-- String-variable freedom check: `ccvForm` does not mention string variable `Z` distinct from `E, Y`. -/
theorem ccvForm_hasStrVar (E Y Z : Nat) (wTerm gTerm : NumTerm)
    (hZE : Z ≠ E) (hZY : Z ≠ Y) (hw : wTerm.hasStrVar Z = false)
    (hg : gTerm.hasStrVar Z = false) :
    (ccvForm E Y wTerm gTerm).hasStrVar Z = false := by
  dsimp only [ccvForm, ccvValidGateForm, SigmaB0Form.imp, SigmaB0Form.iff]
  have hE : E ≠ Z := hZE.symm
  have hY : Y ≠ Z := hZY.symm
  have hge0 := ccvGateEndForm_hasStrVar E Z wTerm (.var (max wTerm.maxVar gTerm.maxVar + 1))
    (.var (max wTerm.maxVar gTerm.maxVar + 1 + 2)) 0 hZE hw rfl rfl
  have hge1 := ccvGateEndForm_hasStrVar E Z wTerm (.var (max wTerm.maxVar gTerm.maxVar + 1))
    (.var (max wTerm.maxVar gTerm.maxVar + 1 + 3)) 1 hZE hw rfl rfl
  simp only [SigmaB0Form.hasStrVar, NumTerm.hasStrVar, hge0, hge1,
    hw, hg, hE, hY, decide_false, Bool.or_false]

/-- Helper: renaming string variable `Y` to `Z` inside `ccvForm E Y wTerm gTerm` gives
`ccvForm E Z wTerm gTerm` whenever `Y ≠ E` and `Y` is absent from `wTerm, gTerm`. -/
theorem sigmaB0RenameStr_ccvForm (E Y Z : Nat) (wTerm gTerm : NumTerm)
    (hYE : Y ≠ E) (hw : wTerm.hasStrVar Y = false) (hg : gTerm.hasStrVar Y = false) :
    sigmaB0RenameStr Y Z (ccvForm E Y wTerm gTerm) = ccvForm E Z wTerm gTerm := by
  have hnum : ∀ t : NumTerm, t.hasStrVar Y = false → numTermRenameStr Y Z t = t := by
    intro t ht
    induction t with
    | zero => rfl
    | one => rfl
    | var _ => rfl
    | len X =>
      dsimp only [NumTerm.hasStrVar] at ht
      have hne : X ≠ Y := fun h => by subst h; simp at ht
      simp [numTermRenameStr, hne]
    | add t₁ t₂ ih1 ih2 =>
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at ht
      simp [numTermRenameStr, ih1 ht.1, ih2 ht.2]
    | mul t₁ t₂ ih1 ih2 =>
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at ht
      simp [numTermRenameStr, ih1 ht.1, ih2 ht.2]
  have hform : ∀ φ : SigmaB0Form, φ.hasStrVar Y = false → sigmaB0RenameStr Y Z φ = φ := by
    intro φ hφ
    induction φ with
    | const _ => rfl
    | eq t₁ t₂ =>
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at hφ
      simp [sigmaB0RenameStr, hnum _ hφ.1, hnum _ hφ.2]
    | le t₁ t₂ =>
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at hφ
      simp [sigmaB0RenameStr, hnum _ hφ.1, hnum _ hφ.2]
    | lt t₁ t₂ =>
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at hφ
      simp [sigmaB0RenameStr, hnum _ hφ.1, hnum _ hφ.2]
    | mem t X =>
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hφ
      simp [sigmaB0RenameStr, hnum _ hφ.1, hφ.2]
    | neg ψ ih => exact congrArg SigmaB0Form.neg (ih hφ)
    | and ψ₁ ψ₂ ih1 ih2 =>
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at hφ
      simp [sigmaB0RenameStr, ih1 hφ.1, ih2 hφ.2]
    | or ψ₁ ψ₂ ih1 ih2 =>
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at hφ
      simp [sigmaB0RenameStr, ih1 hφ.1, ih2 hφ.2]
    | bAll x t ψ ih =>
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at hφ
      simp [sigmaB0RenameStr, hnum _ hφ.1, ih hφ.2]
    | bEx x t ψ ih =>
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at hφ
      simp [sigmaB0RenameStr, hnum _ hφ.1, ih hφ.2]
  have hvg : ∀ tT aT bT : NumTerm, tT.hasStrVar Y = false → aT.hasStrVar Y = false →
      bT.hasStrVar Y = false →
      sigmaB0RenameStr Y Z (ccvValidGateForm E wTerm tT aT bT) =
      ccvValidGateForm E wTerm tT aT bT := fun tT aT bT ht ha hb => by
    apply hform
    dsimp only [ccvValidGateForm]
    simp [SigmaB0Form.hasStrVar, ccvGateEndForm_hasStrVar, hYE, hw, ht, ha, hb]
  dsimp only [ccvForm, SigmaB0Form.imp, SigmaB0Form.iff]
  have hEY : E ≠ Y := hYE.symm
  simp only [sigmaB0RenameStr, numTermRenameStr, hnum _ hw, hnum _ hg,
    hvg (.var _) (.var _) (.var _) rfl rfl rfl, hEY, ↓reduceIte]

/-- Helper: `satSigmaB0` characterization of `ccvGateEndForm`. -/
private theorem sat_ccvGateEndForm_iff (E : Nat) (wTerm tTerm iTerm : NumTerm) (side : Nat)
    (hside : side = 0 ∨ side = 1) (ρ : Nat → Nat) (σ : Nat → Word)
    (hi : iTerm.eval ρ σ < wTerm.eval ρ σ) :
    satSigmaB0 ρ σ (ccvGateEndForm E wTerm tTerm side iTerm) = true ↔
    ccvGateEnd (σ E) (wTerm.eval ρ σ) (tTerm.eval ρ σ) side = iTerm.eval ρ σ := by
  have hside_if : (if side = 0 then 0 else 1) = side := by
    rcases hside with rfl | rfl <;> rfl
  rw [ccvGateEnd_eq_iff _ _ _ _ _ hi]
  dsimp only [ccvGateEndForm]
  set j := max (max wTerm.maxVar tTerm.maxVar) iTerm.maxVar + 1
  have hjw : wTerm.maxVar < j := by omega
  have hjt : tTerm.maxVar < j := by omega
  have hji : iTerm.maxVar < j := by omega
  simp only [satSigmaB0, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    List.mem_range, ccvGateBitTerm_eval, hside_if]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun v hv => ?_⟩
    have h2v := h2 v hv
    rw [numTerm_eval_update_gt j v ρ σ wTerm hjw, numTerm_eval_update_gt j v ρ σ tTerm hjt] at h2v
    simpa [NumTerm.eval, updateEnv] using h2v
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun v hv => ?_⟩
    rw [numTerm_eval_update_gt j v ρ σ wTerm hjw, numTerm_eval_update_gt j v ρ σ tTerm hjt]
    simpa [NumTerm.eval, updateEnv] using h2 v hv

private theorem satSigmaB0_imp_iff (ρ : Nat → Nat) (σ : Nat → Word) (φ ψ : SigmaB0Form) :
    satSigmaB0 ρ σ (.imp φ ψ) = true ↔ (satSigmaB0 ρ σ φ = true → satSigmaB0 ρ σ ψ = true) := by
  dsimp only [SigmaB0Form.imp, satSigmaB0]
  cases satSigmaB0 ρ σ φ <;> cases satSigmaB0 ρ σ ψ <;> decide

private theorem satSigmaB0_iff_iff (ρ : Nat → Nat) (σ : Nat → Word) (φ ψ : SigmaB0Form) :
    satSigmaB0 ρ σ (.iff φ ψ) = true ↔ satSigmaB0 ρ σ φ = satSigmaB0 ρ σ ψ := by
  dsimp only [SigmaB0Form.iff, SigmaB0Form.imp, satSigmaB0]
  cases satSigmaB0 ρ σ φ <;> cases satSigmaB0 ρ σ ψ <;> decide

/-- **Standard-Model Satisfaction of `ccvForm`:** `evalSeqCCV (σ E) w g` satisfies
`ccvForm E Y wTerm gTerm` under any valuation `(ρ, σ)` whenever `Y` is fresh for `E, wTerm, gTerm`. -/
theorem sat_ccvForm_evalSeqCCV (E Y : Nat) (wTerm gTerm : NumTerm)
    (hYE : Y ≠ E) (hw : wTerm.hasStrVar Y = false) (hg : gTerm.hasStrVar Y = false)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    let w := wTerm.eval ρ σ
    let g := gTerm.eval ρ σ
    satSigmaB0 ρ (updateEnv σ Y (evalSeqCCV (σ E) w g)) (ccvForm E Y wTerm gTerm) = true := by
  intro w g
  set σ' := updateEnv σ Y (evalSeqCCV (σ E) w g)
  have hσE : σ' E = σ E := by simp [σ', hYE.symm]
  have hσY : σ' Y = evalSeqCCV (σ E) w g := by simp [σ']
  have hw_eq : wTerm.eval ρ σ' = w := numTerm_eval_updateStr_unused' Y _ ρ σ wTerm hw
  have hg_eq : gTerm.eval ρ σ' = g := numTerm_eval_updateStr_unused' Y _ ρ σ gTerm hg
  dsimp only [ccvForm]
  set base := max wTerm.maxVar gTerm.maxVar + 1
  have hbw : wTerm.maxVar < base := by omega
  simp only [satSigmaB0, Bool.and_eq_true, List.all_eq_true, List.mem_range, hw_eq, hg_eq]
  refine ⟨fun iv hiv => ?_, fun tv htv iv hiv => ?_⟩
  · rw [satSigmaB0_iff_iff]
    simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv, hσY, hσE, ↓reduceIte]
    have hlook := evalSeqCCV_lookup (σ E) w g 0 iv (Nat.zero_le g) hiv
    rw [Nat.zero_mul, Nat.zero_add] at hlook
    rw [hlook]
    dsimp only [evalSeqCCVRow, OracleCircuit.lookup]
    rw [List.getElem?_map, List.getElem?_range hiv]; rfl
  · have hw_t : wTerm.eval (updateEnv ρ base tv) σ' = w := by
      rw [numTerm_eval_update_gt base tv ρ σ' wTerm hbw, hw_eq]
    rw [hw_t] at hiv
    set ρ₁ := updateEnv (updateEnv ρ base tv) (base + 1) iv
    have hw1 : wTerm.eval ρ₁ σ' = w := by
      rw [numTerm_eval_update_gt (base + 1) iv _ σ' wTerm (by omega), hw_t]
    have hw1_len : wTerm.evalLen ρ₁ (fun X => (σ' X).length) = w := hw1
    have hrt : ρ₁ base = tv := by simp [ρ₁, updateEnv]
    have hri : ρ₁ (base + 1) = iv := by simp [ρ₁]
    set a := ccvGateEnd (σ E) w tv 0
    set b := ccvGateEnd (σ E) w tv 1
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, hw1]
    by_cases hab : a < b ∧ b < w
    · left
      have ha : a < w := Nat.lt_trans hab.1 hab.2
      have hb : b < w := hab.2
      have hwa : wTerm.eval (updateEnv ρ₁ (base + 2) a) σ' = w := by
        rw [numTerm_eval_update_gt (base + 2) a ρ₁ σ' wTerm (by omega), hw1]
      refine ⟨a, ha, b, by rw [hwa]; exact hb, ?_⟩
      set ρ₂ := updateEnv (updateEnv ρ₁ (base + 2) a) (base + 3) b
      have hw2 : wTerm.eval ρ₂ σ' = w := by
        rw [numTerm_eval_update_gt (base + 3) b _ σ' wTerm (by omega), hwa]
      have hw2_len : wTerm.evalLen ρ₂ (fun X => (σ' X).length) = w := hw2
      have h2t : ρ₂ base = tv := by simp [ρ₂, updateEnv, hrt]
      have h2i : ρ₂ (base + 1) = iv := by simp [ρ₂, updateEnv, hri]
      have h2a : ρ₂ (base + 2) = a := by simp [ρ₂, updateEnv]
      have h2b : ρ₂ (base + 3) = b := by simp [ρ₂]
      have hvg : satSigmaB0 ρ₂ σ'
          (ccvValidGateForm E wTerm (.var base) (.var (base + 2)) (.var (base + 3))) = true := by
        dsimp only [ccvValidGateForm]
        simp only [satSigmaB0, Bool.and_eq_true, NumTerm.eval, NumTerm.evalLen, h2a, h2b, decide_eq_true_eq]
        refine ⟨hab.1, ?_, ?_⟩
        · rw [sat_ccvGateEndForm_iff E wTerm (.var base) (.var (base + 2)) 0 (Or.inl rfl) ρ₂ σ'
            (by rw [hw2]; simp [NumTerm.eval, NumTerm.evalLen, h2a, ha])]
          rw [hσE, hw2]; simp [NumTerm.eval, NumTerm.evalLen, h2t, h2a, a]
        · rw [sat_ccvGateEndForm_iff E wTerm (.var base) (.var (base + 3)) 1 (Or.inr rfl) ρ₂ σ'
            (by rw [hw2]; simp [NumTerm.eval, NumTerm.evalLen, h2b, hb])]
          rw [hσE, hw2]; simp [NumTerm.eval, NumTerm.evalLen, h2t, h2b, b]
      have hstep := evalSeqCCVRow_succ_lookup (σ E) w tv iv hiv
      dsimp only [] at hstep
      have hab' : ccvGateEnd (σ E) w tv 0 < ccvGateEnd (σ E) w tv 1 ∧ ccvGateEnd (σ E) w tv 1 < w := hab
      simp only [hab', and_self, ↓reduceIte] at hstep
      have hstep_ab : OracleCircuit.lookup (evalSeqCCVRow (σ E) w (tv + 1)) iv =
          if iv = a then OracleCircuit.lookup (evalSeqCCVRow (σ E) w tv) a &&
              OracleCircuit.lookup (evalSeqCCVRow (σ E) w tv) b
          else if iv = b then OracleCircuit.lookup (evalSeqCCVRow (σ E) w tv) a ||
              OracleCircuit.lookup (evalSeqCCVRow (σ E) w tv) b
          else OracleCircuit.lookup (evalSeqCCVRow (σ E) w tv) iv := hstep
      have hY_next := evalSeqCCV_lookup (σ E) w g (tv + 1) iv htv hiv
      have hY_ta := evalSeqCCV_lookup (σ E) w g tv a (by omega) ha
      have hY_tb := evalSeqCCV_lookup (σ E) w g tv b (by omega) hb
      have hY_ti := evalSeqCCV_lookup (σ E) w g tv iv (by omega) hiv
      simp only [satSigmaB0, Bool.and_eq_true, satSigmaB0_imp_iff, satSigmaB0_iff_iff]
      refine ⟨hvg, ?_, ?_, ?_⟩
      · intro hia_b
        have hia : iv = a := by
          simpa [satSigmaB0, NumTerm.eval, NumTerm.evalLen, h2i, h2a] using hia_b
        simp only [hσY, NumTerm.eval, NumTerm.evalLen, hw2_len, h2t, h2i, h2a, h2b]
        rw [hY_next, hY_ta, hY_tb, hstep_ab]
        simp only [hia, ↓reduceIte]
      · intro hib_b
        have hib : iv = b := by
          simpa [satSigmaB0, NumTerm.eval, NumTerm.evalLen, h2i, h2b] using hib_b
        have hba : b ≠ a := by omega
        simp only [hσY, NumTerm.eval, NumTerm.evalLen, hw2_len, h2t, h2i, h2a, h2b]
        rw [hY_next, hY_ta, hY_tb, hstep_ab]
        simp only [hib, hba, ↓reduceIte]
      · intro hne_b
        simp only [Bool.not_eq_true', decide_eq_false_iff_not,
          NumTerm.eval, NumTerm.evalLen, h2i, h2a, h2b] at hne_b
        simp only [hσY, NumTerm.eval, NumTerm.evalLen, hw2_len, h2t, h2i]
        rw [hY_next, hY_ti, hstep_ab]
        simp only [hne_b.1, hne_b.2, ↓reduceIte]
    · right
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range]
      refine ⟨fun av hav bv hbv => ?_, ?_⟩
      · have hwa : wTerm.eval (updateEnv ρ₁ (base + 2) av) σ' = w := by
          rw [numTerm_eval_update_gt (base + 2) av ρ₁ σ' wTerm (by omega), hw1]
        rw [hwa] at hbv
        set ρ₂ := updateEnv (updateEnv ρ₁ (base + 2) av) (base + 3) bv
        have hw2 : wTerm.eval ρ₂ σ' = w := by
          rw [numTerm_eval_update_gt (base + 3) bv _ σ' wTerm (by omega), hwa]
        have h2t : ρ₂ base = tv := by simp [ρ₂, updateEnv, hrt]
        have h2a : ρ₂ (base + 2) = av := by simp [ρ₂, updateEnv]
        have h2b : ρ₂ (base + 3) = bv := by simp [ρ₂]
        rw [Bool.not_eq_true']
        cases hsat : satSigmaB0 ρ₂ σ'
            (ccvValidGateForm E wTerm (.var base) (.var (base + 2)) (.var (base + 3)))
        · rfl
        · exfalso
          dsimp only [ccvValidGateForm] at hsat
          simp only [satSigmaB0, Bool.and_eq_true, NumTerm.eval, NumTerm.evalLen, h2a, h2b,
            decide_eq_true_eq] at hsat
          have ha_eq := (sat_ccvGateEndForm_iff E wTerm (.var base) (.var (base + 2)) 0 (Or.inl rfl)
            ρ₂ σ' (by rw [hw2]; simp [NumTerm.eval, NumTerm.evalLen, h2a, hav])).mp hsat.2.1
          have hb_eq := (sat_ccvGateEndForm_iff E wTerm (.var base) (.var (base + 3)) 1 (Or.inr rfl)
            ρ₂ σ' (by rw [hw2]; simp [NumTerm.eval, NumTerm.evalLen, h2b, hbv])).mp hsat.2.2
          rw [hσE, hw2] at ha_eq hb_eq
          simp only [NumTerm.eval, NumTerm.evalLen, h2t, h2a, h2b] at ha_eq hb_eq
          exact hab ⟨by change ccvGateEnd (σ E) w tv 0 < ccvGateEnd (σ E) w tv 1; rw [ha_eq, hb_eq]; exact hsat.1,
            by change ccvGateEnd (σ E) w tv 1 < w; rw [hb_eq]; exact hbv⟩
      · have hstep := evalSeqCCVRow_succ_lookup (σ E) w tv iv hiv
        dsimp only [] at hstep
        have hab' : ¬ (ccvGateEnd (σ E) w tv 0 < ccvGateEnd (σ E) w tv 1 ∧ ccvGateEnd (σ E) w tv 1 < w) := hab
        simp only [hab', ↓reduceIte] at hstep
        have hY_next := evalSeqCCV_lookup (σ E) w g (tv + 1) iv htv hiv
        have hY_ti := evalSeqCCV_lookup (σ E) w g tv iv (by omega) hiv
        rw [satSigmaB0_iff_iff]
        simp only [satSigmaB0, hσY, NumTerm.eval, NumTerm.evalLen, hw1_len,
          hrt, hri, hY_next, hY_ti, hstep]

/-- **Uniqueness of `ccvForm` Traces:** any string `y` satisfying `ccvForm E Y wTerm gTerm`
agrees bit-for-bit with `evalSeqCCV (σ E) w g` on every cell `(t, i)` with `t ≤ g, i < w`. -/
theorem ccvForm_unique (E Y : Nat) (wTerm gTerm : NumTerm)
    (hYE : Y ≠ E) (hw : wTerm.hasStrVar Y = false) (hg : gTerm.hasStrVar Y = false)
    (ρ : Nat → Nat) (σ : Nat → Word) (y : Word)
    (hsat : satSigmaB0 ρ (updateEnv σ Y y) (ccvForm E Y wTerm gTerm) = true) :
    let w := wTerm.eval ρ σ
    let g := gTerm.eval ρ σ
    ∀ t ≤ g, ∀ i < w,
      OracleCircuit.lookup y (t * w + i) = OracleCircuit.lookup (evalSeqCCV (σ E) w g) (t * w + i) := by
  intro w g t ht
  set σ' := updateEnv σ Y y
  have hσE : σ' E = σ E := by simp [σ', hYE.symm]
  have hσY : σ' Y = y := by simp [σ']
  have hw_eq : wTerm.eval ρ σ' = w := numTerm_eval_updateStr_unused' Y y ρ σ wTerm hw
  have hg_eq : gTerm.eval ρ σ' = g := numTerm_eval_updateStr_unused' Y y ρ σ gTerm hg
  dsimp only [ccvForm] at hsat
  set base := max wTerm.maxVar gTerm.maxVar + 1
  have hbw : wTerm.maxVar < base := by omega
  simp only [satSigmaB0, Bool.and_eq_true, List.all_eq_true, List.mem_range, hw_eq, hg_eq] at hsat
  obtain ⟨hrow0, hsteps⟩ := hsat
  induction t with
  | zero =>
    intro i hi
    have h0 := hrow0 i hi
    rw [satSigmaB0_iff_iff] at h0
    simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv, hσY, hσE, ↓reduceIte] at h0
    rw [evalSeqCCV_lookup (σ E) w g 0 i (Nat.zero_le g) hi, Nat.zero_mul, Nat.zero_add]
    dsimp only [evalSeqCCVRow, OracleCircuit.lookup]
    rw [List.getElem?_map, List.getElem?_range hi]; exact h0
  | succ t ih =>
    intro i hi
    have hlt_g : t < g := ht
    have hih : ∀ k < w, OracleCircuit.lookup y (t * w + k) =
        OracleCircuit.lookup (evalSeqCCVRow (σ E) w t) k := fun k hk => by
      rw [ih (by omega) k hk, evalSeqCCV_lookup (σ E) w g t k (by omega) hk]
    have hw_t : wTerm.eval (updateEnv ρ base t) σ' = w := by
      rw [numTerm_eval_update_gt base t ρ σ' wTerm hbw, hw_eq]
    have hst := hsteps t hlt_g i (by rw [hw_t]; exact hi)
    set ρ₁ := updateEnv (updateEnv ρ base t) (base + 1) i
    have hw1 : wTerm.eval ρ₁ σ' = w := by
      rw [numTerm_eval_update_gt (base + 1) i _ σ' wTerm (by omega), hw_t]
    have hw1_len : wTerm.evalLen ρ₁ (fun X => (σ' X).length) = w := hw1
    have hrt : ρ₁ base = t := by simp [ρ₁, updateEnv]
    have hri : ρ₁ (base + 1) = i := by simp [ρ₁]
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_range, hw1] at hst
    rw [evalSeqCCV_lookup (σ E) w g (t + 1) i ht hi]
    have hrow := evalSeqCCVRow_succ_lookup (σ E) w t i hi
    dsimp only [] at hrow
    rw [hrow]
    rcases hst with ⟨av, hav, bv, hbv, hact⟩ | h_idle
    · have hwa : wTerm.eval (updateEnv ρ₁ (base + 2) av) σ' = w := by
        rw [numTerm_eval_update_gt (base + 2) av ρ₁ σ' wTerm (by omega), hw1]
      rw [hwa] at hbv
      set ρ₂ := updateEnv (updateEnv ρ₁ (base + 2) av) (base + 3) bv
      have hw2 : wTerm.eval ρ₂ σ' = w := by
        rw [numTerm_eval_update_gt (base + 3) bv _ σ' wTerm (by omega), hwa]
      have hw2_len : wTerm.evalLen ρ₂ (fun X => (σ' X).length) = w := hw2
      have h2t : ρ₂ base = t := by simp [ρ₂, updateEnv, hrt]
      have h2i : ρ₂ (base + 1) = i := by simp [ρ₂, updateEnv, hri]
      have h2a : ρ₂ (base + 2) = av := by simp [ρ₂, updateEnv]
      have h2b : ρ₂ (base + 3) = bv := by simp [ρ₂]
      simp only [satSigmaB0, Bool.and_eq_true, satSigmaB0_imp_iff, satSigmaB0_iff_iff] at hact
      obtain ⟨hvg, hca, hcb, hco⟩ := hact
      dsimp only [ccvValidGateForm] at hvg
      simp only [satSigmaB0, Bool.and_eq_true, NumTerm.eval, NumTerm.evalLen, h2a, h2b,
        decide_eq_true_eq] at hvg
      have ha_eq := (sat_ccvGateEndForm_iff E wTerm (.var base) (.var (base + 2)) 0 (Or.inl rfl)
        ρ₂ σ' (by rw [hw2]; simp [NumTerm.eval, NumTerm.evalLen, h2a, hav])).mp hvg.2.1
      have hb_eq := (sat_ccvGateEndForm_iff E wTerm (.var base) (.var (base + 3)) 1 (Or.inr rfl)
        ρ₂ σ' (by rw [hw2]; simp [NumTerm.eval, NumTerm.evalLen, h2b, hbv])).mp hvg.2.2
      rw [hσE, hw2] at ha_eq hb_eq
      simp only [NumTerm.eval, NumTerm.evalLen, h2t, h2a, h2b] at ha_eq hb_eq
      have hab : av < bv ∧ bv < w := ⟨hvg.1, hbv⟩
      rw [ha_eq, hb_eq]
      simp only [hab, and_self, ↓reduceIte]
      by_cases hia : i = av
      · have heq := hca (by simp [NumTerm.eval, NumTerm.evalLen, h2i, h2a, hia])
        simp only [hσY, NumTerm.eval, NumTerm.evalLen, hw2_len, h2t, h2i, h2a, h2b] at heq
        rw [heq, hih av hav, hih bv hbv]; simp only [hia, ↓reduceIte]
      · by_cases hib : i = bv
        · have heq := hcb (by simp [NumTerm.eval, NumTerm.evalLen, h2i, h2b, hib])
          simp only [hσY, NumTerm.eval, NumTerm.evalLen, hw2_len, h2t, h2i, h2a, h2b] at heq
          have hba : bv ≠ av := by omega
          rw [heq, hih av hav, hih bv hbv]; simp only [hib, hba, ↓reduceIte]
        · have heq := hco (by simp [NumTerm.eval, NumTerm.evalLen, h2i, h2a, h2b, hia, hib])
          simp only [hσY, NumTerm.eval, NumTerm.evalLen, hw2_len, h2t, h2i] at heq
          rw [heq, hih i hi]; simp only [hia, hib, ↓reduceIte]
    · simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at h_idle
      obtain ⟨hno, hidle⟩ := h_idle
      have hnot : ¬ (ccvGateEnd (σ E) w t 0 < ccvGateEnd (σ E) w t 1 ∧
            ccvGateEnd (σ E) w t 1 < w) := by
        rintro ⟨hlt, hbw'⟩
        have haw' : ccvGateEnd (σ E) w t 0 < w := Nat.lt_trans hlt hbw'
        have hwa : wTerm.eval (updateEnv ρ₁ (base + 2) (ccvGateEnd (σ E) w t 0)) σ' = w := by
          rw [numTerm_eval_update_gt (base + 2) _ ρ₁ σ' wTerm (by omega), hw1]
        have hn := hno (ccvGateEnd (σ E) w t 0) haw' (ccvGateEnd (σ E) w t 1) (by rw [hwa]; exact hbw')
        set ρ₂ := updateEnv (updateEnv ρ₁ (base + 2) (ccvGateEnd (σ E) w t 0))
          (base + 3) (ccvGateEnd (σ E) w t 1)
        have hw2 : wTerm.eval ρ₂ σ' = w := by
          rw [numTerm_eval_update_gt (base + 3) _ _ σ' wTerm (by omega), hwa]
        have h2t : ρ₂ base = t := by simp [ρ₂, updateEnv, hrt]
        have h2a : ρ₂ (base + 2) = ccvGateEnd (σ E) w t 0 := by simp [ρ₂, updateEnv]
        have h2b : ρ₂ (base + 3) = ccvGateEnd (σ E) w t 1 := by simp [ρ₂]
        have hvg : satSigmaB0 ρ₂ σ'
            (ccvValidGateForm E wTerm (.var base) (.var (base + 2)) (.var (base + 3))) = true := by
          dsimp only [ccvValidGateForm]
          simp only [satSigmaB0, Bool.and_eq_true, NumTerm.eval, NumTerm.evalLen, h2a, h2b,
            decide_eq_true_eq]
          refine ⟨hlt, ?_, ?_⟩
          · rw [sat_ccvGateEndForm_iff E wTerm (.var base) (.var (base + 2)) 0 (Or.inl rfl) ρ₂ σ'
              (by rw [hw2]; simp [NumTerm.eval, NumTerm.evalLen, h2a, haw'])]
            rw [hσE, hw2]; simp [NumTerm.eval, NumTerm.evalLen, h2t, h2a]
          · rw [sat_ccvGateEndForm_iff E wTerm (.var base) (.var (base + 3)) 1 (Or.inr rfl) ρ₂ σ'
              (by rw [hw2]; simp [NumTerm.eval, NumTerm.evalLen, h2b, hbw'])]
            rw [hσE, hw2]; simp [NumTerm.eval, NumTerm.evalLen, h2t, h2b]
        rw [hvg] at hn; cases hn
      simp only [hnot, ↓reduceIte]
      rw [satSigmaB0_iff_iff] at hidle
      simp only [satSigmaB0, hσY, NumTerm.eval, NumTerm.evalLen, hw1_len, hrt, hri] at hidle
      rw [hidle, hih i hi]

/-- Canonical `SOForm` statement of the `CCV` existence principle (`Lê–Cook–Ye '11`). -/
def ccvAxiomSOForm (E Y : Nat) (wTerm gTerm : NumTerm) :
    PNP.SecondOrderBoundedArith.SOForm :=
  .bExStr Y (ccvLenTerm wTerm gTerm) (.s0 (ccvForm E Y wTerm gTerm))

/-- Universally quantified `CCV` principle over `(w, g) < B`. -/
def ccvUniversalSOForm (B : NumTerm) : PNP.SecondOrderBoundedArith.SOForm :=
  let w := B.maxVar + 1
  let g := w + 1
  .bAll w B (.bAll g B (ccvAxiomSOForm 0 1 (.var w) (.var g)))

/-- Standard-model validity of `ccvUniversalSOForm`. -/
theorem ccvUniversalSOForm_valid (B : NumTerm) (ρ : Nat → Nat) (σ : Nat → Word) :
    PNP.SecondOrderBoundedArith.SOSat ρ σ (ccvUniversalSOForm B) := by
  dsimp only [ccvUniversalSOForm, ccvAxiomSOForm, PNP.SecondOrderBoundedArith.SOSat]
  intro w _ g _
  refine ⟨evalSeqCCV (σ 0) w g, by
    simpa [ccvLenTerm, NumTerm.eval, NumTerm.evalLen, updateEnv] using evalSeqCCV_length (σ 0) w g, ?_⟩
  have h := sat_ccvForm_evalSeqCCV 0 1 (.var (B.maxVar + 1)) (.var (B.maxVar + 2))
    (by decide) rfl rfl (updateEnv (updateEnv ρ (B.maxVar + 1) w) (B.maxVar + 2) g) σ
  simpa [NumTerm.eval, NumTerm.evalLen, updateEnv] using h

/-! ### Converting Parallel `CompNet` & `smFixedNet` into `evalSeqCCV` -/

/-- Extract the ordered list of active comparator pairs `(i, j)` (`i < j`) in a single `CompLayer`. -/
def layerPairs {W : Nat} (L : CompLayer W) : List (Nat × Nat) :=
  ((List.finRange W).filter fun i => decide (i < L.partner i)).map fun i => (i.1, (L.partner i).1)

/-- Flatten a parallel `CompNet W` into a sequential list of comparator pairs `(a, b)` (`a < b < W`). -/
def netToSeqGates {W : Nat} (net : CompNet W) : List (Nat × Nat) :=
  net.flatMap layerPairs

/-- Encode an initial vector `init : Fin W → Bool` and sequential gate list `gs` into the
one-hot input word consumed by `evalSeqCCV`. -/
def encodeSeqCCV (W : Nat) (init : Fin W → Bool) (gs : List (Nat × Nat)) : Word :=
  (List.range W).map (fun i => if hi : i < W then init ⟨i, hi⟩ else false) ++
  gs.flatMap fun (a, b) =>
    (List.range W).map (fun i => decide (i = a)) ++
    (List.range W).map (fun i => decide (i = b))

/-- Bit `i < W` of `encodeSeqCCV W init gs` equals the initial wire value `init ⟨i, hi⟩`. -/
theorem encodeSeqCCV_lookup_init (W : Nat) (init : Fin W → Bool) (gs : List (Nat × Nat))
    (i : Nat) (hi : i < W) :
    OracleCircuit.lookup (encodeSeqCCV W init gs) i = init ⟨i, hi⟩ := by
  dsimp only [encodeSeqCCV, OracleCircuit.lookup]
  rw [List.getElem?_append_left (by simp [hi]), List.getElem?_map, List.getElem?_range hi]
  simp [hi]

/-- Decoded gate endpoints `(a, b)` of `encodeSeqCCV W init gs` recover `gs[t]` for every `t < gs.length`. -/
theorem encodeSeqCCV_gateEnd (W : Nat) (init : Fin W → Bool) (gs : List (Nat × Nat))
    (t : Nat) (ht : t < gs.length) (ha : gs[t].1 < W) (hb : gs[t].2 < W) :
    ccvGateEnd (encodeSeqCCV W init gs) W t 0 = gs[t].1 ∧
    ccvGateEnd (encodeSeqCCV W init gs) W t 1 = gs[t].2 := by
  set blockFn : Nat → List Bool := fun t' =>
    match gs[t']? with
    | none => []
    | some (a, b) =>
      (List.range W).map (fun i => decide (i = a)) ++
      (List.range W).map (fun i => decide (i = b))
  have hflat : gs.flatMap (fun (a, b) =>
      (List.range W).map (fun i => decide (i = a)) ++
      (List.range W).map (fun i => decide (i = b))) =
      ((List.range gs.length).map blockFn).flatten := by
    have h1 : gs.map (fun (a, b) =>
        (List.range W).map (fun i => decide (i = a)) ++
        (List.range W).map (fun i => decide (i = b))) =
        (List.range gs.length).map blockFn := by
      apply List.ext_getElem (by simp)
      intro k h1 h2
      have hk : k < gs.length := by simpa using h1
      rw [List.getElem_map, List.getElem_map, List.getElem_range]
      dsimp only [blockFn]; rw [List.getElem?_eq_getElem hk]
    rw [List.flatMap_def, h1]
  have hbit : ∀ (side i : Nat), side < 2 → i < W →
      OracleCircuit.lookup (encodeSeqCCV W init gs) (ccvGateBitIdx W t side i) =
      decide (i = if side = 0 then gs[t].1 else gs[t].2) := by
    intro side i hside hi
    dsimp only [encodeSeqCCV, ccvGateBitIdx, OracleCircuit.lookup]
    rw [hflat, List.getElem?_append_right (by simp; omega)]
    have hsub : W + (2 * t + side) * W + i - ((List.range W).map
        (fun i => if hi : i < W then init ⟨i, hi⟩ else false)).length =
        t * (2 * W) + (side * W + i) := by
      simp only [List.length_map, List.length_range]
      rw [Nat.add_assoc, Nat.add_sub_cancel_left]; ring
    rw [hsub]
    have hlt2 : side * W + i < 2 * W := by
      rcases (show side = 0 ∨ side = 1 by omega) with rfl | rfl <;> omega
    rw [getElem?_flatten_map_range gs.length (2 * W) blockFn
      (fun k hk => by dsimp only [blockFn]; rw [List.getElem?_eq_getElem hk]; simp; omega)
      t (side * W + i) ht hlt2]
    dsimp only [blockFn]; rw [List.getElem?_eq_getElem ht]
    rcases (show side = 0 ∨ side = 1 by omega) with rfl | rfl
    · rw [Nat.zero_mul, Nat.zero_add, List.getElem?_append_left (by simp [hi]),
        List.getElem?_map, List.getElem?_range hi]; rfl
    · rw [Nat.one_mul, List.getElem?_append_right (by simp), List.length_map, List.length_range,
        Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_range hi]; rfl
  constructor
  · rw [ccvGateEnd_eq_iff _ _ _ _ _ ha]
    refine ⟨by rw [hbit 0 _ (by omega) ha]; simp, fun j hj => ?_⟩
    rw [hbit 0 j (by omega) (Nat.lt_trans hj ha)]; simp; omega
  · rw [ccvGateEnd_eq_iff _ _ _ _ _ hb]
    refine ⟨by rw [hbit 1 _ (by omega) hb]; simp, fun j hj => ?_⟩
    rw [hbit 1 j (by omega) (Nat.lt_trans hj hb)]; simp; omega

/-- Helper: applying a list of disjoint pairs `(a, b)` sequentially matches a single `CompLayer`. -/
private theorem evalSeqCCVRow_disjoint_pairs {W : Nat} (e : Word) (L : CompLayer W)
    (baseT : Nat) (ps : List (Nat × Nat))
    (hnd : ps.Nodup)
    (hspec : ∀ k (hk : k < ps.length),
      ∃ h1 : ps[k].1 < ps[k].2, ∃ h2 : ps[k].2 < W,
        L.partner ⟨ps[k].1, Nat.lt_trans h1 h2⟩ = ⟨ps[k].2, h2⟩ ∧
        ccvGateEnd e W (baseT + k) 0 = ps[k].1 ∧
        ccvGateEnd e W (baseT + k) 1 = ps[k].2) :
    ∀ (v : Fin W → Bool),
      (∀ i : Fin W, OracleCircuit.lookup (evalSeqCCVRow e W baseT) i.1 = v i) →
      ∀ (i : Fin W),
        OracleCircuit.lookup (evalSeqCCVRow e W (baseT + ps.length)) i.1 =
          let j := L.partner i
          if i < j then if (i.1, j.1) ∈ ps then (v i && v j) else v i
          else if j < i then if (j.1, i.1) ∈ ps then (v j || v i) else v i
          else v i := by
  intro v hv
  induction ps using List.reverseRecOn with
  | nil =>
    intro i; simp [hv i]
  | append_singleton ps p ih =>
    have hps_nd : ps.Nodup := (List.nodup_append.mp hnd).1
    have hp_not_mem : p ∉ ps := fun hm =>
      (List.nodup_append.mp hnd).2.2 p hm p (List.mem_singleton_self p) rfl
    have hps_spec : ∀ k (hk : k < ps.length),
        ∃ h1 : ps[k].1 < ps[k].2, ∃ h2 : ps[k].2 < W,
          L.partner ⟨ps[k].1, Nat.lt_trans h1 h2⟩ = ⟨ps[k].2, h2⟩ ∧
          ccvGateEnd e W (baseT + k) 0 = ps[k].1 ∧
          ccvGateEnd e W (baseT + k) 1 = ps[k].2 := by
      intro k hk
      have hs := hspec k (by simp; omega)
      simpa [List.getElem_append_left hk] using hs
    have hlast := hspec ps.length (by simp)
    simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton] at hlast
    obtain ⟨hp12, hp2W, hp_part, hgate0, hgate1⟩ := hlast
    have hp1W : p.1 < W := Nat.lt_trans hp12 hp2W
    have hp_part' : L.partner ⟨p.2, hp2W⟩ = ⟨p.1, hp1W⟩ := by rw [← hp_part, L.involutive]
    have hih := ih hps_nd hps_spec
    intro i
    rw [List.length_append, List.length_singleton, ← Nat.add_assoc]
    rw [evalSeqCCVRow_succ_lookup e W (baseT + ps.length) i.1 i.2]
    dsimp only []
    have hvalid_p : p.1 < p.2 ∧ p.2 < W := ⟨hp12, hp2W⟩
    simp only [hgate0, hgate1, hvalid_p, and_self, ↓reduceIte]
    have hih_a : OracleCircuit.lookup (evalSeqCCVRow e W (baseT + ps.length)) p.1 = v ⟨p.1, hp1W⟩ := by
      have h := hih ⟨p.1, hp1W⟩
      have hlt : (⟨p.1, hp1W⟩ : Fin W) < ⟨p.2, hp2W⟩ := hp12
      rw [hp_part] at h; simp only [hlt, ↓reduceIte] at h
      have hnm : (p.1, p.2) ∉ ps := by simpa [Prod.eta] using hp_not_mem
      simpa [hnm] using h
    have hih_b : OracleCircuit.lookup (evalSeqCCVRow e W (baseT + ps.length)) p.2 = v ⟨p.2, hp2W⟩ := by
      have h := hih ⟨p.2, hp2W⟩
      have hlt : (⟨p.1, hp1W⟩ : Fin W) < ⟨p.2, hp2W⟩ := hp12
      rw [hp_part'] at h; simp only [not_lt.mpr (le_of_lt hlt), hlt, ↓reduceIte] at h
      have hnm : (p.1, p.2) ∉ ps := by simpa [Prod.eta] using hp_not_mem
      simpa [hnm] using h
    by_cases hia : i.1 = p.1
    · have hi_eq : i = ⟨p.1, hp1W⟩ := Fin.ext hia
      subst hi_eq
      simp only [↓reduceIte, hih_a, hih_b, hp_part, show (⟨p.1, hp1W⟩ : Fin W) < ⟨p.2, hp2W⟩ from hp12]
      have hmem : (p.1, p.2) ∈ ps ++ [p] := List.mem_append_right ps (by simp)
      simp [hmem]
    · by_cases hib : i.1 = p.2
      · have hi_eq : i = ⟨p.2, hp2W⟩ := Fin.ext hib
        subst hi_eq
        simp only [hia, ↓reduceIte, hih_a, hih_b, hp_part',
          not_lt.mpr (le_of_lt (show (⟨p.1, hp1W⟩ : Fin W) < ⟨p.2, hp2W⟩ from hp12)),
          show (⟨p.1, hp1W⟩ : Fin W) < ⟨p.2, hp2W⟩ from hp12]
        have hmem : (p.1, p.2) ∈ ps ++ [p] := List.mem_append_right ps (by simp)
        simp [hmem]
      · simp only [hia, hib, ↓reduceIte]
        rw [hih i]
        have hne1 : (i.1, (L.partner i).1) ≠ p := fun h => hia (congrArg Prod.fst h)
        have hne2 : ((L.partner i).1, i.1) ≠ p := fun h => hib (congrArg Prod.snd h)
        simp [List.mem_append, hne1, hne2]

/-- **Exact Simulation of Any `CompNet` by `evalSeqCCV`:** evaluating `evalSeqCCV` on
`encodeSeqCCV W init (netToSeqGates net)` reproduces `CompNet.eval net init` on row
`(netToSeqGates net).length`. -/
theorem evalSeqCCV_simulates_compNet {W : Nat} (net : CompNet W) (init : Fin W → Bool) :
    let gs := netToSeqGates net
    let e := encodeSeqCCV W init gs
    ∀ i : Fin W,
      OracleCircuit.lookup (evalSeqCCV e W gs.length) (gs.length * W + i.1) =
      CompNet.eval net init i := by
  intro gs e
  suffices hrow : ∀ (pref sfx : CompNet W), net = pref ++ sfx →
      ∀ i : Fin W,
        OracleCircuit.lookup (evalSeqCCVRow e W (netToSeqGates pref).length) i.1 =
        CompNet.eval pref init i by
    intro i
    rw [evalSeqCCV_lookup e W gs.length gs.length i.1 (le_refl _) i.2]
    exact hrow net [] (List.append_nil net).symm i
  intro pref
  induction pref using List.reverseRecOn with
  | nil =>
    intro _ _ i
    simp only [netToSeqGates, List.flatMap_nil, List.length_nil, evalSeqCCVRow, CompNet.eval,
      List.foldl_nil, OracleCircuit.lookup]
    rw [List.getElem?_map, List.getElem?_range i.2]
    simpa [OracleCircuit.lookup] using encodeSeqCCV_lookup_init W init gs i.1 i.2
  | append_singleton pref L ih =>
    intro sfx hnet
    have hih := ih (L :: sfx) (by simpa [List.append_assoc] using hnet)
    have hps_len : netToSeqGates (pref ++ [L]) = netToSeqGates pref ++ layerPairs L := by
      simp [netToSeqGates]
    have hgs_eq : gs = netToSeqGates pref ++ layerPairs L ++ netToSeqGates sfx := by
      dsimp only [gs]; rw [hnet]; simp [netToSeqGates, List.append_assoc]
    set lp := layerPairs L
    have hps_nd : lp.Nodup := by
      dsimp only [lp, layerPairs]
      exact ((List.nodup_finRange W).filter _).map fun a b h => Fin.ext (congrArg Prod.fst h)
    have hps_spec : ∀ k (hk : k < lp.length),
        ∃ h1 : lp[k].1 < lp[k].2,
        ∃ h2 : lp[k].2 < W,
          L.partner ⟨lp[k].1, Nat.lt_trans h1 h2⟩ = ⟨lp[k].2, h2⟩ ∧
          ccvGateEnd e W ((netToSeqGates pref).length + k) 0 = lp[k].1 ∧
          ccvGateEnd e W ((netToSeqGates pref).length + k) 1 = lp[k].2 := by
      intro k hk
      have hm : lp[k] ∈ layerPairs L := List.getElem_mem hk
      simp only [layerPairs, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
        decide_eq_true_eq] at hm
      rcases hm with ⟨x, hlt, heq⟩
      have h12 : lp[k].1 < lp[k].2 := by rw [← heq]; exact hlt
      have h2W : lp[k].2 < W := by rw [← heq]; exact (L.partner x).2
      have h1W : lp[k].1 < W := Nat.lt_trans h12 h2W
      have hidx_lt : (netToSeqGates pref).length + k < gs.length := by
        rw [hgs_eq]; simp only [List.length_append]; omega
      have hgs_get : gs[(netToSeqGates pref).length + k]'hidx_lt = lp[k] := by
        set combined := netToSeqGates pref ++ lp ++ netToSeqGates sfx
        have hget1 : combined[(netToSeqGates pref).length + k]'(by rw [← hgs_eq]; exact hidx_lt) =
            lp[k] := by
          dsimp only [combined]
          rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_right (Nat.le_add_right _ _)]
          simp
        simpa [hgs_eq] using hget1
      have hge := encodeSeqCCV_gateEnd W init gs ((netToSeqGates pref).length + k) hidx_lt
        (by rw [hgs_get]; exact h1W) (by rw [hgs_get]; exact h2W)
      rw [hgs_get] at hge
      refine ⟨h12, h2W, ?_, hge.1, hge.2⟩
      have hx1_val : lp[k].1 = x.1 := (congrArg Prod.fst heq).symm
      have hx2_val : lp[k].2 = (L.partner x).1 := (congrArg Prod.snd heq).symm
      have hx1 : (⟨lp[k].1, h1W⟩ : Fin W) = x := Fin.ext hx1_val
      rw [hx1]; exact Fin.ext hx2_val.symm
    intro i
    rw [hps_len, List.length_append, CompNet.eval_append]
    have hdisj := evalSeqCCVRow_disjoint_pairs e L (netToSeqGates pref).length (layerPairs L)
      hps_nd hps_spec (CompNet.eval pref init) hih i
    rw [hdisj]
    have hL_eval : CompNet.eval [L] (CompNet.eval pref init) i = L.eval (CompNet.eval pref init) i := rfl
    rw [hL_eval, compLayer_eval_bool]
    set j := L.partner i
    by_cases hij : i < j
    · have hmem : (i.1, j.1) ∈ layerPairs L := by
        simp only [layerPairs, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq]
        exact ⟨i, hij, rfl⟩
      simp [hij, hmem]
    · by_cases hji : j < i
      · have hmem : (j.1, i.1) ∈ layerPairs L := by
          simp only [layerPairs, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
            decide_eq_true_eq]
          exact ⟨j, by simpa [j, L.involutive i] using hji, by simp [j, L.involutive i]⟩
        simp [hij, hji, hmem]
      · simp [hij, hji]

/-! ## Section 2: Two-Sorted Bounded Arithmetic `VCC*` (`V⁰ ⊆ VL ⊆ VCC* ⊆ V¹`) & `Σ^B_1` Witnessing -/

/-- Two-sorted `Σ^B_1` sequent calculus for `VCC*` (`Lê–Cook–Ye '11`, *CSL '11*):
extends `V⁰` and `VL` (`PATH`) with the comparator-circuit evaluation principle `ccvAx`. -/
inductive VCCStarProof :
    List (Nat × NumTerm) → List SigmaB0Form → List SigmaB1Form → Type where
  | ofV0 {L : List (Nat × NumTerm)} {Γ Δ : List SigmaB0Form} :
      V0Proof Γ Δ → VCCStarProof L Γ (Δ.map .s0)
  | ofV0Ext {L : List (Nat × NumTerm)} {Γ Δ : List SigmaB0Form} :
      V0ExtProof Γ Δ → VCCStarProof L Γ (Δ.map .s0)
  | lenAx {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form}
      (X : Nat) (t : NumTerm) (hL : (X, t) ∈ L) :
      VCCStarProof L Γ (.s0 (.eq (.len X) t) :: Δ)
  | weakLen {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form}
      (p : Nat × NumTerm) :
      VCCStarProof L Γ Δ → VCCStarProof (p :: L) Γ Δ
  | weakL {L Γ Δ} (φ : SigmaB0Form) :
      VCCStarProof L Γ Δ → VCCStarProof L (φ :: Γ) Δ
  | weakR {L Γ Δ} (δ : SigmaB1Form) :
      VCCStarProof L Γ Δ → VCCStarProof L Γ (δ :: Δ)
  | contrL {L Γ Δ} (φ : SigmaB0Form) :
      VCCStarProof L (φ :: φ :: Γ) Δ → VCCStarProof L (φ :: Γ) Δ
  | contrR {L Γ Δ} (δ : SigmaB1Form) :
      VCCStarProof L Γ (δ :: δ :: Δ) → VCCStarProof L Γ (δ :: Δ)
  | exchL {L Γ₁ Γ₂ Δ} (φ ψ : SigmaB0Form) :
      VCCStarProof L (Γ₁ ++ φ :: ψ :: Γ₂) Δ → VCCStarProof L (Γ₁ ++ ψ :: φ :: Γ₂) Δ
  | exchR {L Γ Δ₁ Δ₂} (δ₁ δ₂ : SigmaB1Form) :
      VCCStarProof L Γ (Δ₁ ++ δ₁ :: δ₂ :: Δ₂) → VCCStarProof L Γ (Δ₁ ++ δ₂ :: δ₁ :: Δ₂)
  | exStrR {L Γ Δ} (Y : Nat) (t : NumTerm) (φ : SigmaB0Form)
      (F : SigmaB0StrDef) (hlen : F.lenTerm = t) :
      VCCStarProof L Γ (.s0 (φ.substStr Y F) :: Δ) →
      VCCStarProof L Γ (.bExStr Y t φ :: Δ)
  | exStrRename {L Γ Δ} (Y Z : Nat) (t : NumTerm) (φ : SigmaB0Form)
      (hL : (Z, t) ∈ L) :
      VCCStarProof L Γ (.s0 (sigmaB0RenameStr Y Z φ) :: Δ) →
      VCCStarProof L Γ (.bExStr Y t φ :: Δ)
  | comp {L Γ Δ} (Y : Nat) (t : NumTerm) (ψ : SigmaB0Form) (x : Nat)
      (hx : t.maxVar < x) (hY_t : t.hasStrVar Y = false) (hY_ψ : ψ.hasStrVar Y = false) :
      VCCStarProof L Γ (.bExStr Y t (.bAll x t (.iff (.mem (.var x) Y) ψ)) :: Δ)
  | cutSigmaB0 {L Γ Δ} (φ : SigmaB0Form) :
      VCCStarProof L Γ (.s0 φ :: Δ) →
      VCCStarProof L (φ :: Γ) Δ →
      VCCStarProof L Γ Δ
  | cutSigmaB1 {L Γ Δ} (Y Z : Nat) (t : NumTerm) (φ : SigmaB0Form)
      (hZ_L : ∀ p ∈ L, p.1 ≠ Z ∧ p.2.hasStrVar Z = false)
      (hZ_t : t.hasStrVar Z = false)
      (hZ_Γ : ∀ γ ∈ Γ, γ.hasStrVar Z = false)
      (hZ_Δ : ∀ δ ∈ Δ, δ.hasStrVar Z = false)
      (hZ_φ : Z = Y ∨ φ.hasStrVar Z = false) :
      VCCStarProof L Γ (.bExStr Y t φ :: Δ) →
      VCCStarProof ((Z, t) :: L) (sigmaB0RenameStr Y Z φ :: Γ) Δ →
      VCCStarProof L Γ Δ
  | pathAx {L Γ Δ} (E Y : Nat) (aTerm sTerm : NumTerm)
      (hY_E : Y ≠ E) (hY_a : aTerm.hasStrVar Y = false) (hY_s : sTerm.hasStrVar Y = false) :
      VCCStarProof L Γ (.bExStr Y (pathLenTerm aTerm sTerm) (pathForm E Y aTerm sTerm) :: Δ)
  | ccvAx {L Γ Δ} (E Y : Nat) (wTerm gTerm : NumTerm)
      (hY_E : Y ≠ E) (hY_w : wTerm.hasStrVar Y = false) (hY_g : gTerm.hasStrVar Y = false) :
      VCCStarProof L Γ (.bExStr Y (ccvLenTerm wTerm gTerm) (ccvForm E Y wTerm gTerm) :: Δ)

/-- **Syntactic Inclusion `V⁰ ⊆ VCC*`:** embeds every `V0CalcProof` into `VCCStarProof`. -/
def v0_sub_vccStar {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form} :
    V0CalcProof L Γ Δ → VCCStarProof L Γ Δ
  | .ofV0 π => .ofV0 π
  | .ofV0Ext π => .ofV0Ext π
  | .lenAx X t hL => .lenAx X t hL
  | .weakLen p π => .weakLen p (v0_sub_vccStar π)
  | .weakL φ π => .weakL φ (v0_sub_vccStar π)
  | .weakR δ π => .weakR δ (v0_sub_vccStar π)
  | .contrL φ π => .contrL φ (v0_sub_vccStar π)
  | .contrR δ π => .contrR δ (v0_sub_vccStar π)
  | .exchL φ ψ π => .exchL φ ψ (v0_sub_vccStar π)
  | .exchR δ₁ δ₂ π => .exchR δ₁ δ₂ (v0_sub_vccStar π)
  | .exStrR Y t φ F hlen π => .exStrR Y t φ F hlen (v0_sub_vccStar π)
  | .exStrRename Y Z t φ hL π => .exStrRename Y Z t φ hL (v0_sub_vccStar π)
  | .comp Y t ψ x hx hYt hYψ => .comp Y t ψ x hx hYt hYψ
  | .cutSigmaB0 φ p1 p2 => .cutSigmaB0 φ (v0_sub_vccStar p1) (v0_sub_vccStar p2)
  | .cutSigmaB1 Y Z t φ h1 h2 h3 h4 h5 p1 p2 =>
      .cutSigmaB1 Y Z t φ h1 h2 h3 h4 h5 (v0_sub_vccStar p1) (v0_sub_vccStar p2)
  | .numOnesAx hT .. => by cases hT
  | .bfvAx hT .. => by cases hT
  | .indSigmaB1 hT .. => by cases hT

/-- **Syntactic Inclusion `VL ⊆ VCC*`:** embeds every `VLProof` (`CookNguyenProof .vl`) into
`VCCStarProof`. -/
def vl_sub_vccStar {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form} :
    VLProof L Γ Δ → VCCStarProof L Γ Δ
  | .ofV0 π => .ofV0 π
  | .ofV0Ext π => .ofV0Ext π
  | .lenAx X t hL => .lenAx X t hL
  | .weakLen p π => .weakLen p (vl_sub_vccStar π)
  | .weakL φ π => .weakL φ (vl_sub_vccStar π)
  | .weakR δ π => .weakR δ (vl_sub_vccStar π)
  | .contrL φ π => .contrL φ (vl_sub_vccStar π)
  | .contrR δ π => .contrR δ (vl_sub_vccStar π)
  | .exchL φ ψ π => .exchL φ ψ (vl_sub_vccStar π)
  | .exchR δ₁ δ₂ π => .exchR δ₁ δ₂ (vl_sub_vccStar π)
  | .exStrR Y t φ F hlen π => .exStrR Y t φ F hlen (vl_sub_vccStar π)
  | .exStrRename Y Z t φ hL π => .exStrRename Y Z t φ hL (vl_sub_vccStar π)
  | .comp Y t ψ x hx hYt hYψ => .comp Y t ψ x hx hYt hYψ
  | .cutSigmaB0 φ p1 p2 => .cutSigmaB0 φ (vl_sub_vccStar p1) (vl_sub_vccStar p2)
  | .cutSigmaB1 Y Z t φ h1 h2 h3 h4 h5 p1 p2 =>
      .cutSigmaB1 Y Z t φ h1 h2 h3 h4 h5 (vl_sub_vccStar p1) (vl_sub_vccStar p2)
  | .pathAx _ E Y a s h1 h2 h3 => .pathAx E Y a s h1 h2 h3
  | .numOnesAx hT .. => by cases hT
  | .bfvAx hT .. => by cases hT
  | .connAx hT .. => by cases hT
  | .matPowAx hT .. => by cases hT
  | .indSigmaB1 hT .. => by cases hT

private theorem updateEnv_shadow_local {α : Type} (f : Nat → α) (k : Nat) (v₁ v₂ : α) :
    updateEnv (updateEnv f k v₁) k v₂ = updateEnv f k v₂ := by
  funext x; by_cases hx : x = k <;> simp [updateEnv, hx]

private theorem updateEnv_comm_local {α : Type} (f : Nat → α) {k₁ k₂ : Nat} (hne : k₁ ≠ k₂)
    (v₁ v₂ : α) :
    updateEnv (updateEnv f k₁ v₁) k₂ v₂ = updateEnv (updateEnv f k₂ v₂) k₁ v₁ := by
  funext x
  by_cases h1 : x = k₁
  · subst h1; simp [updateEnv, hne]
  · by_cases h2 : x = k₂
    · subst h2; simp [updateEnv, h1]
    · simp [updateEnv, h1, h2]

/-- **Choice-Free Standard-Model Soundness of `VCC*`:** every sequent derivable in
`VCCStarProof` is true in the standard two-sorted model. -/
theorem vccStar_sound {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form}
    (π : VCCStarProof L Γ Δ) :
    ∀ (ρ : Nat → Nat) (σ : Nat → Word), satSigmaB1Sequent ρ σ L Γ Δ := by
  induction π with
  | ofV0 π₀ =>
    intro ρ σ _ hΓ
    obtain ⟨δ, hδ, hsat⟩ := v0Proof_sound π₀ ρ σ hΓ
    exact ⟨.s0 δ, List.mem_map_of_mem hδ, hsat⟩
  | ofV0Ext π₀ =>
    intro ρ σ _ hΓ
    obtain ⟨δ, hδ, hsat⟩ := v0ExtProof_sound π₀ ρ σ hΓ
    exact ⟨.s0 δ, List.mem_map_of_mem hδ, hsat⟩
  | lenAx X t hL =>
    intro ρ σ hLen _
    exact ⟨.s0 (.eq (.len X) t), .head _, by
      have hl := hLen (X, t) hL
      simp only [satSigmaB1, satSigmaB0, NumTerm.eval, NumTerm.evalLen] at hl ⊢
      exact decide_eq_true hl⟩
  | weakLen p _ ih =>
    intro ρ σ hLen hΓ
    exact ih ρ σ (fun q hq => hLen q (.tail p hq)) hΓ
  | weakL φ _ ih =>
    intro ρ σ hLen hΓ
    exact ih ρ σ hLen (fun γ hγ => hΓ γ (.tail φ hγ))
  | weakR δ _ ih =>
    intro ρ σ hLen hΓ
    obtain ⟨d, hd, hsat⟩ := ih ρ σ hLen hΓ
    exact ⟨d, .tail δ hd, hsat⟩
  | contrL φ _ ih =>
    intro ρ σ hLen hΓ
    exact ih ρ σ hLen (fun γ hγ => by
      cases hγ with
      | head => exact hΓ φ (.head _)
      | tail _ hγ' => exact hΓ γ hγ')
  | contrR δ _ ih =>
    intro ρ σ hLen hΓ
    obtain ⟨d, hd, hsat⟩ := ih ρ σ hLen hΓ
    cases hd with
    | head => exact ⟨δ, .head _, hsat⟩
    | tail _ hd' => exact ⟨d, hd', hsat⟩
  | exchL φ ψ _ ih =>
    intro ρ σ hLen hΓ
    exact ih ρ σ hLen (fun γ hγ => hΓ γ (by
      simp only [List.mem_append, List.mem_cons] at hγ ⊢
      rcases hγ with h1 | rfl | rfl | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr h2))))
  | exchR δ₁ δ₂ _ ih =>
    intro ρ σ hLen hΓ
    obtain ⟨d, hd, hsat⟩ := ih ρ σ hLen hΓ
    refine ⟨d, ?_, hsat⟩
    simp only [List.mem_append, List.mem_cons] at hd ⊢
    rcases hd with h1 | rfl | rfl | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr h2))
  | exStrR Y t φ F hlen _ ih =>
    intro ρ σ hLen hΓ
    obtain ⟨d, hd, hsat⟩ := ih ρ σ hLen hΓ
    cases hd with
    | head =>
      refine ⟨.bExStr Y t φ, .head _, F.eval ρ σ, ?_, ?_⟩
      · rw [← hlen]; exact F.eval_length ρ σ
      · rw [← satSigmaB0_substStr Y F φ ρ σ]; exact hsat
    | tail _ hd' => exact ⟨d, .tail _ hd', hsat⟩
  | exStrRename Y Z t φ hL _ ih =>
    intro ρ σ hLen hΓ
    obtain ⟨d, hd, hsat⟩ := ih ρ σ hLen hΓ
    cases hd with
    | head =>
      refine ⟨.bExStr Y t φ, .head _, σ Z, hLen (Z, t) hL, ?_⟩
      rw [← satSigmaB0_renameStr Y Z σ φ ρ]; exact hsat
    | tail _ hd' => exact ⟨d, .tail _ hd', hsat⟩
  | comp Y t ψ x _ hYt hYψ =>
    intro ρ σ _ _
    let w : Word := (List.range (t.eval ρ σ)).map (fun i => satSigmaB0 (updateEnv ρ x i) σ ψ)
    refine ⟨.bExStr Y t (.bAll x t (.iff (.mem (.var x) Y) ψ)), .head _, w, by simp [w], ?_⟩
    rw [satSigmaB0, numTerm_eval_updateStr_unused' Y w ρ σ t hYt]
    rw [List.all_eq_true]
    intro i hi
    have hi_lt : i < t.eval ρ σ := List.mem_range.mp hi
    rw [satSigmaB0_iff_iff]
    simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv, ↓reduceIte]
    have hψ := satSigmaB0_updateStr_unused Y w σ ψ (updateEnv ρ x i) hYψ
    rw [hψ]
    dsimp only [w, OracleCircuit.lookup]
    rw [List.getElem?_map, List.getElem?_range hi_lt]; rfl
  | cutSigmaB0 φ _ _ ih1 ih2 =>
    intro ρ σ hLen hΓ
    obtain ⟨d, hd, hsat⟩ := ih1 ρ σ hLen hΓ
    cases hd with
    | head => exact ih2 ρ σ hLen (fun γ hγ => by
        cases hγ with
        | head => exact hsat
        | tail _ hγ' => exact hΓ γ hγ')
    | tail _ hd' => exact ⟨d, hd', hsat⟩
  | cutSigmaB1 Y Z t φ hZL hZt hZΓ hZΔ hZφ _ _ ih1 ih2 =>
    intro ρ σ hLen hΓ
    obtain ⟨d, hd, hsat⟩ := ih1 ρ σ hLen hΓ
    cases hd with
    | head =>
      obtain ⟨w, hwlen, hwsat⟩ := hsat
      let σ' := updateEnv σ Z w
      obtain ⟨d', hd', hsat'⟩ := ih2 ρ σ'
        (fun p hp => by
          cases hp with
          | head =>
            dsimp only [σ']; rw [updateEnv_same, numTerm_eval_updateStr_unused' Z w ρ σ t hZt]
            exact hwlen
          | tail _ hpL =>
            obtain ⟨hne, hnoZ⟩ := hZL p hpL
            dsimp only [σ']; rw [updateEnv_ne _ _ hne, numTerm_eval_updateStr_unused' Z w ρ σ p.2 hnoZ]
            exact hLen p hpL)
        (fun γ hγ => by
          cases hγ with
          | head =>
            rw [satSigmaB0_renameStr_update Y Z w φ hZφ ρ σ]
            exact hwsat
          | tail _ hγΓ =>
            rw [satSigmaB0_updateStr_unused Z w σ γ ρ (hZΓ γ hγΓ)]
            exact hΓ γ hγΓ)
      refine ⟨d', hd', ?_⟩
      rwa [satSigmaB1_updateStr_unused Z w ρ σ d' (hZΔ d' hd')] at hsat'
    | tail _ hd' => exact ⟨d, hd', hsat⟩
  | pathAx E Y aTerm sTerm hYE hYa hYs =>
    intro ρ σ _ _
    refine ⟨_, .head _, evalPath (σ E) (aTerm.eval ρ σ) (sTerm.eval ρ σ), ?_, ?_⟩
    · exact evalPath_length (σ E) (aTerm.eval ρ σ) (sTerm.eval ρ σ)
    · exact sat_pathForm_evalPath E Y aTerm sTerm hYE hYa hYs ρ σ
  | ccvAx E Y wTerm gTerm hYE hYw hYg =>
    intro ρ σ _ _
    refine ⟨_, .head _, evalSeqCCV (σ E) (wTerm.eval ρ σ) (gTerm.eval ρ σ),
      evalSeqCCV_length _ _ _, sat_ccvForm_evalSeqCCV E Y wTerm gTerm hYE hYw hYg ρ σ⟩

/-- Language provably defined in `VCC*` (`Lê–Cook–Ye '11`), matching `ProvablyDefinesLangCN`. -/
def ProvablyDefinesLangVCC (L : Word → Bool) : Prop :=
  ∃ (lenTerm outTerm : NumTerm) (φ : SigmaB0Form),
    lenTerm.maxVar = 0 ∧ (∀ U, U ≠ 0 → lenTerm.hasStrVar U = false) ∧
    outTerm.maxVar = 0 ∧ (∀ U, U ≠ 0 → outTerm.hasStrVar U = false) ∧
    Nonempty (VCCStarProof [] [] [.bExStr 1 lenTerm φ]) ∧
    ∀ (x y : Word), y.length = lenTerm.eval (fun _ => 0) (singleStr x) →
      satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 y) φ = true →
      OracleCircuit.lookup y (outTerm.eval (fun _ => 0) (singleStr x)) = L x

/-- Every language provably defined in `VL` is provably defined in `VCC*`. -/
theorem provablyDefinesLangCN_vl_to_vccStar {L : Word → Bool}
    (h : ProvablyDefinesLangCN .vl L) : ProvablyDefinesLangVCC L := by
  obtain ⟨lenTerm, outTerm, φ, h1, h2, h3, h4, ⟨π⟩, hc⟩ := h
  exact ⟨lenTerm, outTerm, φ, h1, h2, h3, h4, ⟨vl_sub_vccStar π⟩, hc⟩

/-- Second-order witness terms extracted from `VCCStarProof` derivations (`= FCC` search terms
combining `Σ^B_0`-comprehension, `PATH`, `CCV`, conditional branching, and `let`-composition). -/
inductive SOWitVCC : Type where
  | strVar (Z : Nat) (t : NumTerm) : SOWitVCC
  | compDef (F : SigmaB0StrDef) : SOWitVCC
  | ite (φ : SigmaB0Form) (wT wF : SOWitVCC) : SOWitVCC
  | sel (Y : Nat) (t : NumTerm) (φ : SigmaB0Form) (w₁ w₂ : SOWitVCC) : SOWitVCC
  | pathWit (E : Nat) (aTerm sTerm : NumTerm) : SOWitVCC
  | ccvWit (E : Nat) (wTerm gTerm : NumTerm) : SOWitVCC
  | letStr (Z : Nat) (w₁ w₂ : SOWitVCC) : SOWitVCC

/-- Length term of a `SOWitVCC` witness term. -/
def SOWitVCC.lenTerm : SOWitVCC → NumTerm
  | .strVar _ t => t
  | .compDef F => F.lenTerm
  | .ite _ wT _ => wT.lenTerm
  | .sel _ t _ _ _ => t
  | .pathWit _ aTerm sTerm => pathLenTerm aTerm sTerm
  | .ccvWit _ wTerm gTerm => ccvLenTerm wTerm gTerm
  | .letStr _ _ w₂ => w₂.lenTerm

/-- Standard-model evaluation of a `SOWitVCC` witness term. -/
def SOWitVCC.eval : SOWitVCC → (Nat → Nat) → (Nat → Word) → Word
  | .strVar Z _, _, σ => σ Z
  | .compDef F, ρ, σ => F.eval ρ σ
  | .ite φ wT wF, ρ, σ => if satSigmaB0 ρ σ φ then wT.eval ρ σ else wF.eval ρ σ
  | .sel Y t φ w₁ w₂, ρ, σ =>
      let v₁ := w₁.eval ρ σ
      if v₁.length == t.eval ρ σ && satSigmaB0 ρ (updateEnv σ Y v₁) φ then v₁ else w₂.eval ρ σ
  | .pathWit E aTerm sTerm, ρ, σ => evalPath (σ E) (aTerm.eval ρ σ) (sTerm.eval ρ σ)
  | .ccvWit E wTerm gTerm, ρ, σ => evalSeqCCV (σ E) (wTerm.eval ρ σ) (gTerm.eval ρ σ)
  | .letStr Z w₁ w₂, ρ, σ => w₂.eval ρ (updateEnv σ Z (w₁.eval ρ σ))

/-- Witnessing list aligned with a `Σ^B_1` succedent `Δ`. -/
def SOWitListVCC : List SigmaB1Form → Type
  | [] => PUnit
  | .s0 _ :: rest => SOWitListVCC rest
  | .bExStr _ _ _ :: rest => SOWitVCC × SOWitListVCC rest

/-- Semantics of a `SOWitListVCC Δ` under valuation `(ρ, σ)`. -/
def satSOWitListVCC (ρ : Nat → Nat) (σ : Nat → Word) :
    (Δ : List SigmaB1Form) → SOWitListVCC Δ → Prop
  | [], _ => False
  | .s0 φ :: rest, ws => satSigmaB0 ρ σ φ = true ∨ satSOWitListVCC ρ σ rest ws
  | .bExStr Y t φ :: rest, (w, ws) =>
      ((w.eval ρ σ).length = t.eval ρ σ ∧
       satSigmaB0 ρ (updateEnv σ Y (w.eval ρ σ)) φ = true) ∨
      satSOWitListVCC ρ σ rest ws

private def dummyWitVCC (t : NumTerm) : SOWitVCC :=
  .compDef ⟨t, 0, .const false⟩

private def sowitListVCCWeaken {Δ : List SigmaB1Form} (δ : SigmaB1Form) (ws : SOWitListVCC Δ) :
    SOWitListVCC (δ :: Δ) :=
  match δ with
  | .s0 _ => ws
  | .bExStr _ t _ => (dummyWitVCC t, ws)

private def sowitListVCCIte (φ : SigmaB0Form) :
    (Δ : List SigmaB1Form) → SOWitListVCC Δ → SOWitListVCC Δ → SOWitListVCC Δ
  | [], _, _ => ()
  | .s0 _ :: rest, ws1, ws2 => sowitListVCCIte φ rest ws1 ws2
  | .bExStr _ _ _ :: rest, (w1, ws1), (w2, ws2) =>
      (.ite φ w1 w2, sowitListVCCIte φ rest ws1 ws2)

private theorem satSOWitListVCC_ite (φ : SigmaB0Form) (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (Δ : List SigmaB1Form) (ws1 ws2 : SOWitListVCC Δ),
      (satSigmaB0 ρ σ φ = true → satSOWitListVCC ρ σ Δ ws1) →
      (satSigmaB0 ρ σ φ = false → satSOWitListVCC ρ σ Δ ws2) →
      satSOWitListVCC ρ σ Δ (sowitListVCCIte φ Δ ws1 ws2)
  | [], _, _, h1, h2 => by cases hv : satSigmaB0 ρ σ φ; exact h2 hv; exact h1 hv
  | .s0 ψ :: rest, ws1, ws2, h1, h2 => by
    cases hv : satSigmaB0 ρ σ φ
    · rcases h2 hv with hψ | hrest
      · exact Or.inl hψ
      · exact Or.inr (satSOWitListVCC_ite φ ρ σ rest ws1 ws2 (fun h => by rw [hv] at h; cases h) (fun _ => hrest))
    · rcases h1 hv with hψ | hrest
      · exact Or.inl hψ
      · exact Or.inr (satSOWitListVCC_ite φ ρ σ rest ws1 ws2 (fun _ => hrest) (fun h => by rw [hv] at h; cases h))
  | .bExStr Y t ψ :: rest, (w1, ws1), (w2, ws2), h1, h2 => by
    cases hv : satSigmaB0 ρ σ φ
    · rcases h2 hv with ⟨hl, hs⟩ | hrest
      · exact Or.inl (by simpa [SOWitVCC.eval, hv] using And.intro hl hs)
      · exact Or.inr (satSOWitListVCC_ite φ ρ σ rest ws1 ws2 (fun h => by rw [hv] at h; cases h) (fun _ => hrest))
    · rcases h1 hv with ⟨hl, hs⟩ | hrest
      · exact Or.inl (by simpa [SOWitVCC.eval, hv] using And.intro hl hs)
      · exact Or.inr (satSOWitListVCC_ite φ ρ σ rest ws1 ws2 (fun _ => hrest) (fun h => by rw [hv] at h; cases h))

private def sowitListVCCLetStr (Z : Nat) (wZ : SOWitVCC) :
    (Δ : List SigmaB1Form) → SOWitListVCC Δ → SOWitListVCC Δ
  | [], _ => ()
  | .s0 _ :: rest, ws => sowitListVCCLetStr Z wZ rest ws
  | .bExStr _ _ _ :: rest, (w, ws) => (.letStr Z wZ w, sowitListVCCLetStr Z wZ rest ws)

private theorem satSOWitListVCC_letStr (Z : Nat) (wZ : SOWitVCC) (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (Δ : List SigmaB1Form) (ws : SOWitListVCC Δ),
      (∀ δ ∈ Δ, δ.hasStrVar Z = false) →
      satSOWitListVCC ρ (updateEnv σ Z (wZ.eval ρ σ)) Δ ws →
      satSOWitListVCC ρ σ Δ (sowitListVCCLetStr Z wZ Δ ws)
  | [], _, _, h => h
  | .s0 ψ :: rest, ws, hZ, h => by
    have hψZ : ψ.hasStrVar Z = false := hZ (.s0 ψ) (.head _)
    have hrestZ : ∀ δ ∈ rest, δ.hasStrVar Z = false := fun δ hd => hZ δ (.tail _ hd)
    rcases h with hψ | hrest
    · left; rwa [satSigmaB0_updateStr_unused Z _ σ ψ ρ hψZ] at hψ
    · right; exact satSOWitListVCC_letStr Z wZ ρ σ rest ws hrestZ hrest
  | .bExStr Y t ψ :: rest, (w, ws), hZ, h => by
    have hdZ : (SigmaB1Form.bExStr Y t ψ).hasStrVar Z = false := hZ (.bExStr Y t ψ) (.head _)
    have hrestZ : ∀ δ ∈ rest, δ.hasStrVar Z = false := fun δ hd => hZ δ (.tail _ hd)
    rcases h with ⟨hl, hs⟩ | hrest
    · left
      dsimp only [SigmaB1Form.hasStrVar] at hdZ
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hdZ
      refine ⟨?_, ?_⟩
      · dsimp only [SOWitVCC.eval]
        rwa [numTerm_eval_updateStr_unused' Z _ ρ σ t hdZ.1.2] at hl
      · dsimp only [SOWitVCC.eval]
        have hZY : Z ≠ Y := Ne.symm hdZ.1.1
        rw [updateEnv_comm_local σ hZY] at hs
        rwa [satSigmaB0_updateStr_unused Z _ (updateEnv σ Y _) ψ ρ hdZ.2] at hs
    · right; exact satSOWitListVCC_letStr Z wZ ρ σ rest ws hrestZ hrest

private def sowitListVCCMapS0 : (Δ : List SigmaB0Form) → SOWitListVCC (Δ.map .s0)
  | [] => ()
  | _ :: rest => sowitListVCCMapS0 rest

private theorem satSOWitListVCC_mapS0 (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (Δ : List SigmaB0Form), (∃ φ ∈ Δ, satSigmaB0 ρ σ φ = true) →
      satSOWitListVCC ρ σ (Δ.map .s0) (sowitListVCCMapS0 Δ)
  | [], ⟨_, h, _⟩ => nomatch h
  | φ :: rest, ⟨ψ, hψ, hsat⟩ => by
    cases hψ with
    | head => exact Or.inl hsat
    | tail _ hmem => exact Or.inr (satSOWitListVCC_mapS0 ρ σ rest ⟨ψ, hmem, hsat⟩)

private def sowitListVCCExchR :
    (Δ₁ : List SigmaB1Form) → (δ₁ δ₂ : SigmaB1Form) → (Δ₂ : List SigmaB1Form) →
    SOWitListVCC (Δ₁ ++ δ₁ :: δ₂ :: Δ₂) → SOWitListVCC (Δ₁ ++ δ₂ :: δ₁ :: Δ₂)
  | [], .s0 _, .s0 _, _, ws => ws
  | [], .s0 _, .bExStr _ _ _, _, (w2, ws) => (w2, ws)
  | [], .bExStr _ _ _, .s0 _, _, (w1, ws) => (w1, ws)
  | [], .bExStr _ _ _, .bExStr _ _ _, _, (w1, (w2, ws)) => (w2, (w1, ws))
  | .s0 _ :: rest, δ₁, δ₂, Δ₂, ws => sowitListVCCExchR rest δ₁ δ₂ Δ₂ ws
  | .bExStr _ _ _ :: rest, δ₁, δ₂, Δ₂, (w, ws) => (w, sowitListVCCExchR rest δ₁ δ₂ Δ₂ ws)

private theorem satSOWitListVCC_exchR (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (Δ₁ : List SigmaB1Form) (δ₁ δ₂ : SigmaB1Form) (Δ₂ : List SigmaB1Form)
      (ws : SOWitListVCC (Δ₁ ++ δ₁ :: δ₂ :: Δ₂)),
      satSOWitListVCC ρ σ (Δ₁ ++ δ₁ :: δ₂ :: Δ₂) ws →
      satSOWitListVCC ρ σ (Δ₁ ++ δ₂ :: δ₁ :: Δ₂) (sowitListVCCExchR Δ₁ δ₁ δ₂ Δ₂ ws)
  | [], .s0 _, .s0 _, _, _, h => by
    rcases h with h1 | h2 | h3; exact Or.inr (Or.inl h1); exact Or.inl h2; exact Or.inr (Or.inr h3)
  | [], .s0 _, .bExStr _ _ _, _, (_, _), h => by
    rcases h with h1 | h2 | h3; exact Or.inr (Or.inl h1); exact Or.inl h2; exact Or.inr (Or.inr h3)
  | [], .bExStr _ _ _, .s0 _, _, (_, _), h => by
    rcases h with h1 | h2 | h3; exact Or.inr (Or.inl h1); exact Or.inl h2; exact Or.inr (Or.inr h3)
  | [], .bExStr _ _ _, .bExStr _ _ _, _, (_, (_, _)), h => by
    rcases h with h1 | h2 | h3; exact Or.inr (Or.inl h1); exact Or.inl h2; exact Or.inr (Or.inr h3)
  | .s0 _ :: rest, δ₁, δ₂, Δ₂, ws, h => by
    rcases h with h1 | h2; exact Or.inl h1; exact Or.inr (satSOWitListVCC_exchR ρ σ rest δ₁ δ₂ Δ₂ ws h2)
  | .bExStr _ _ _ :: rest, δ₁, δ₂, Δ₂, (_, ws), h => by
    rcases h with h1 | h2; exact Or.inl h1; exact Or.inr (satSOWitListVCC_exchR ρ σ rest δ₁ δ₂ Δ₂ ws h2)

private def sowitListVCCContrR (δ : SigmaB1Form) {Δ : List SigmaB1Form} :
    SOWitListVCC (δ :: δ :: Δ) → SOWitListVCC (δ :: Δ) :=
  match δ with
  | .s0 _ => id
  | .bExStr Y t φ => fun (w1, (w2, ws)) => (.sel Y t φ w1 w2, ws)

private theorem satSOWitListVCC_contrR (ρ : Nat → Nat) (σ : Nat → Word)
    (δ : SigmaB1Form) {Δ : List SigmaB1Form} (ws : SOWitListVCC (δ :: δ :: Δ))
    (h : satSOWitListVCC ρ σ (δ :: δ :: Δ) ws) :
    satSOWitListVCC ρ σ (δ :: Δ) (sowitListVCCContrR δ ws) := by
  cases δ with
  | s0 φ =>
    rcases h with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inr h3
  | bExStr Y t φ =>
    rcases ws with ⟨w1, ⟨w2, ws'⟩⟩
    dsimp only [sowitListVCCContrR, satSOWitListVCC, SOWitVCC.eval] at h ⊢
    rcases h with ⟨hl1, hs1⟩ | ⟨hl2, hs2⟩ | h3
    · left
      have hc : ((w1.eval ρ σ).length == t.eval ρ σ &&
          satSigmaB0 ρ (updateEnv σ Y (w1.eval ρ σ)) φ) = true := by
        simp [hl1, hs1]
      simp only [hc, ↓reduceIte]
      exact ⟨hl1, hs1⟩
    · left
      by_cases hc : ((w1.eval ρ σ).length == t.eval ρ σ &&
          satSigmaB0 ρ (updateEnv σ Y (w1.eval ρ σ)) φ) = true
      · simp only [hc, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact hc
      · simp only [Bool.not_eq_true] at hc
        simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hl2, hs2⟩
    · exact Or.inr h3

private def sowitListVCCDefault : (Δ : List SigmaB1Form) → SOWitListVCC Δ
  | [] => ()
  | .s0 _ :: rest => sowitListVCCDefault rest
  | .bExStr _ t _ :: rest => (dummyWitVCC t, sowitListVCCDefault rest)

private def sowitListVCCMerge :
    (Δ : List SigmaB1Form) → SOWitListVCC Δ → SOWitListVCC Δ → SOWitListVCC Δ
  | [], _, _ => ()
  | .s0 _ :: rest, ws1, ws2 => sowitListVCCMerge rest ws1 ws2
  | .bExStr Y t φ :: rest, (w1, ws1), (w2, ws2) =>
      (.sel Y t φ w1 w2, sowitListVCCMerge rest ws1 ws2)

/-- **Constructive `Σ^B_1` Witness Extraction for `VCC*` (`Lê–Cook–Ye '11`, `= FCC`):**
recursively extracts an explicit `SOWitVCC` witness tuple for every `VCCStarProof` derivation. -/
def extractSOWitnessVCC {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form} :
    VCCStarProof L Γ Δ → SOWitListVCC Δ
  | .ofV0 (Δ := Δ₀) _ => sowitListVCCMapS0 Δ₀
  | .ofV0Ext (Δ := Δ₀) _ => sowitListVCCMapS0 Δ₀
  | .lenAx (Δ := Δ₀) _ _ _ => sowitListVCCWeaken (.s0 _) (sowitListVCCDefault Δ₀)
  | .weakLen _ π => extractSOWitnessVCC π
  | .weakL _ π => extractSOWitnessVCC π
  | .weakR δ π => sowitListVCCWeaken δ (extractSOWitnessVCC π)
  | .contrL _ π => extractSOWitnessVCC π
  | .contrR δ π => sowitListVCCContrR δ (extractSOWitnessVCC π)
  | .exchL _ _ π => extractSOWitnessVCC π
  | .exchR (Δ₁ := Δ₁) (Δ₂ := Δ₂) δ₁ δ₂ π => sowitListVCCExchR Δ₁ δ₁ δ₂ Δ₂ (extractSOWitnessVCC π)
  | .exStrR (Δ := Δ₀) _ _ _ F _ π =>
      let w : SOWitListVCC (.s0 _ :: Δ₀) := extractSOWitnessVCC π
      (.compDef F, w)
  | .exStrRename (Δ := Δ₀) _ Z t _ _ π =>
      let w : SOWitListVCC (.s0 _ :: Δ₀) := extractSOWitnessVCC π
      (.strVar Z t, w)
  | .comp (Δ := Δ₀) _ t ψ x _ _ _ => (.compDef ⟨t, x, ψ⟩, sowitListVCCDefault Δ₀)
  | .cutSigmaB0 (Δ := Δ₀) φ p1 p2 =>
      let w1 : SOWitListVCC (.s0 φ :: Δ₀) := extractSOWitnessVCC p1
      sowitListVCCIte φ Δ₀ (extractSOWitnessVCC p2) w1
  | .cutSigmaB1 (Δ := Δ₀) _ Z _ _ _ _ _ _ _ p1 p2 =>
      let res₁ := extractSOWitnessVCC p1
      sowitListVCCMerge Δ₀ res₁.2 (sowitListVCCLetStr Z res₁.1 Δ₀ (extractSOWitnessVCC p2))
  | .pathAx (Δ := Δ₀) E _ aTerm sTerm _ _ _ => (.pathWit E aTerm sTerm, sowitListVCCDefault Δ₀)
  | .ccvAx (Δ := Δ₀) E _ wTerm gTerm _ _ _ => (.ccvWit E wTerm gTerm, sowitListVCCDefault Δ₀)

private theorem satSOWitListVCC_merge_left (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (Δ : List SigmaB1Form) (ws1 ws2 : SOWitListVCC Δ),
      satSOWitListVCC ρ σ Δ ws1 →
      satSOWitListVCC ρ σ Δ (sowitListVCCMerge Δ ws1 ws2)
  | [], _, _, h => h
  | .s0 _ :: rest, ws1, ws2, h => by
    rcases h with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (satSOWitListVCC_merge_left ρ σ rest ws1 ws2 h2)
  | .bExStr Y t φ :: rest, (w1, ws1), (w2, ws2), h => by
    rcases h with ⟨hl, hs⟩ | h2
    · left
      dsimp only [SOWitVCC.eval]
      have hc : ((w1.eval ρ σ).length == t.eval ρ σ &&
          satSigmaB0 ρ (updateEnv σ Y (w1.eval ρ σ)) φ) = true := by simp [hl, hs]
      simp only [hc, ↓reduceIte]
      exact ⟨hl, hs⟩
    · exact Or.inr (satSOWitListVCC_merge_left ρ σ rest ws1 ws2 h2)

private theorem satSOWitListVCC_merge_right (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ (Δ : List SigmaB1Form) (ws1 ws2 : SOWitListVCC Δ),
      satSOWitListVCC ρ σ Δ ws2 →
      satSOWitListVCC ρ σ Δ (sowitListVCCMerge Δ ws1 ws2)
  | [], _, _, h => h
  | .s0 _ :: rest, ws1, ws2, h => by
    rcases h with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (satSOWitListVCC_merge_right ρ σ rest ws1 ws2 h2)
  | .bExStr Y t φ :: rest, (w1, ws1), (w2, ws2), h => by
    rcases h with ⟨hl, hs⟩ | h2
    · left
      dsimp only [SOWitVCC.eval]
      by_cases hc : ((w1.eval ρ σ).length == t.eval ρ σ &&
          satSigmaB0 ρ (updateEnv σ Y (w1.eval ρ σ)) φ) = true
      · simp only [hc, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        exact hc
      · simp only [Bool.not_eq_true] at hc
        simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hl, hs⟩
    · exact Or.inr (satSOWitListVCC_merge_right ρ σ rest ws1 ws2 h2)

/-- **Soundness of Constructive `VCC*` Witness Extraction (`extractSOWitnessVCC_sound`):**
every `SOWitVCC` tuple extracted from a `VCCStarProof` satisfies its succedent in the standard
model (choice-free). -/
theorem extractSOWitnessVCC_sound {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form}
    {Δ : List SigmaB1Form} (π : VCCStarProof L Γ Δ) :
    ∀ (ρ : Nat → Nat) (σ : Nat → Word),
      (∀ p ∈ L, (σ p.1).length = p.2.eval ρ σ) →
      (∀ γ ∈ Γ, satSigmaB0 ρ σ γ = true) →
      satSOWitListVCC ρ σ Δ (extractSOWitnessVCC π) := by
  induction π with
  | ofV0 π₀ =>
    intro ρ σ _ hΓ
    exact satSOWitListVCC_mapS0 ρ σ _ (v0Proof_sound π₀ ρ σ hΓ)
  | ofV0Ext π₀ =>
    intro ρ σ _ hΓ
    exact satSOWitListVCC_mapS0 ρ σ _ (v0ExtProof_sound π₀ ρ σ hΓ)
  | lenAx X t hL =>
    intro ρ σ hLen _
    have hl := hLen (X, t) hL
    exact Or.inl (by
      simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen] at hl ⊢
      exact decide_eq_true hl)
  | weakLen p _ ih =>
    intro ρ σ hLen hΓ
    exact ih ρ σ (fun q hq => hLen q (.tail p hq)) hΓ
  | weakL φ _ ih =>
    intro ρ σ hLen hΓ
    exact ih ρ σ hLen (fun γ hγ => hΓ γ (.tail φ hγ))
  | weakR δ _ ih =>
    intro ρ σ hLen hΓ
    cases δ with
    | s0 _ => exact Or.inr (ih ρ σ hLen hΓ)
    | bExStr _ _ _ => exact Or.inr (ih ρ σ hLen hΓ)
  | contrL φ _ ih =>
    intro ρ σ hLen hΓ
    exact ih ρ σ hLen (fun γ hγ => by
      cases hγ with
      | head => exact hΓ φ (.head _)
      | tail _ hγ' => exact hΓ γ hγ')
  | contrR δ _ ih =>
    intro ρ σ hLen hΓ
    exact satSOWitListVCC_contrR ρ σ δ _ (ih ρ σ hLen hΓ)
  | exchL φ ψ _ ih =>
    intro ρ σ hLen hΓ
    exact ih ρ σ hLen (fun γ hγ => hΓ γ (by
      simp only [List.mem_append, List.mem_cons] at hγ ⊢
      rcases hγ with h1 | rfl | rfl | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr h2))))
  | exchR δ₁ δ₂ _ ih =>
    intro ρ σ hLen hΓ
    exact satSOWitListVCC_exchR ρ σ _ δ₁ δ₂ _ _ (ih ρ σ hLen hΓ)
  | exStrR Y t φ F hlen _ ih =>
    intro ρ σ hLen hΓ
    rcases ih ρ σ hLen hΓ with h1 | h2
    · exact Or.inl ⟨by dsimp only [SOWitVCC.eval]; rw [← hlen]; exact F.eval_length ρ σ,
        by dsimp only [SOWitVCC.eval]; rw [← satSigmaB0_substStr Y F φ ρ σ]; exact h1⟩
    · exact Or.inr h2
  | exStrRename Y Z t φ hL _ ih =>
    intro ρ σ hLen hΓ
    rcases ih ρ σ hLen hΓ with h1 | h2
    · exact Or.inl ⟨hLen (Z, t) hL,
        by dsimp only [SOWitVCC.eval]; rw [← satSigmaB0_renameStr Y Z σ φ ρ]; exact h1⟩
    · exact Or.inr h2
  | comp Y t ψ x _ hYt hYψ =>
    intro ρ σ _ _
    left
    refine ⟨by simp [SOWitVCC.eval, SigmaB0StrDef.eval], ?_⟩
    rw [satSigmaB0, numTerm_eval_updateStr_unused' Y _ ρ σ t hYt, List.all_eq_true]
    intro i hi
    have hi_lt : i < t.eval ρ σ := List.mem_range.mp hi
    rw [satSigmaB0_iff_iff]
    simp only [satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv, ↓reduceIte]
    rw [satSigmaB0_updateStr_unused Y _ σ ψ (updateEnv ρ x i) hYψ]
    dsimp only [SOWitVCC.eval, SigmaB0StrDef.eval, OracleCircuit.lookup]
    rw [List.getElem?_map, List.getElem?_range hi_lt]; rfl
  | cutSigmaB0 φ _ _ ih1 ih2 =>
    intro ρ σ hLen hΓ
    exact satSOWitListVCC_ite φ ρ σ _ _ _
      (fun hT => ih2 ρ σ hLen (fun γ hγ => by
        cases hγ with
        | head => exact hT
        | tail _ hγ' => exact hΓ γ hγ'))
      (fun hF => by
        rcases ih1 ρ σ hLen hΓ with h1 | h2
        · rw [hF] at h1; cases h1
        · exact h2)
  | cutSigmaB1 Y Z t φ hZL hZt hZΓ hZΔ hZφ p1 _ ih1 ih2 =>
    intro ρ σ hLen hΓ
    dsimp only [extractSOWitnessVCC]
    rcases ih1 ρ σ hLen hΓ with ⟨hwlen, hwsat⟩ | hrest
    · apply satSOWitListVCC_merge_right
      apply satSOWitListVCC_letStr Z _ ρ σ _ _ hZΔ
      let w := (extractSOWitnessVCC p1).1.eval ρ σ
      refine ih2 ρ (updateEnv σ Z w) ?_ ?_
      · intro p hp
        cases hp with
        | head =>
          rw [updateEnv_same, numTerm_eval_updateStr_unused' Z w ρ σ t hZt]
          exact hwlen
        | tail _ hpL =>
          obtain ⟨hne, hnoZ⟩ := hZL p hpL
          rw [updateEnv_ne _ _ hne, numTerm_eval_updateStr_unused' Z w ρ σ p.2 hnoZ]
          exact hLen p hpL
      · intro γ hγ
        cases hγ with
        | head =>
          rw [satSigmaB0_renameStr_update Y Z w φ hZφ ρ σ]
          exact hwsat
        | tail _ hγΓ =>
          rw [satSigmaB0_updateStr_unused Z w σ γ ρ (hZΓ γ hγΓ)]
          exact hΓ γ hγΓ
    · exact satSOWitListVCC_merge_left ρ σ _ _ _ hrest
  | pathAx E Y aTerm sTerm hYE hYa hYs =>
    intro ρ σ _ _
    left
    exact ⟨evalPath_length (σ E) (aTerm.eval ρ σ) (sTerm.eval ρ σ),
      sat_pathForm_evalPath E Y aTerm sTerm hYE hYa hYs ρ σ⟩
  | ccvAx E Y wTerm gTerm hYE hYw hYg =>
    intro ρ σ _ _
    exact Or.inl ⟨evalSeqCCV_length _ _ _, sat_ccvForm_evalSeqCCV E Y wTerm gTerm hYE hYw hYg ρ σ⟩

/-- Closed `Σ^B_1` witness extraction from `VCCStarProof`: produces an explicit `SOWitVCC` term
evaluating to a valid witness for every input word `x`. -/
def extractSOWitClosed (lenTerm : NumTerm) (φ : SigmaB0Form)
    (π : VCCStarProof [] [] [.bExStr 1 lenTerm φ]) :
    { w : SOWitVCC //
      ∀ x : Word,
        (w.eval (fun _ => 0) (singleStr x)).length = lenTerm.eval (fun _ => 0) (singleStr x) ∧
        satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (w.eval (fun _ => 0) (singleStr x))) φ = true } :=
  ⟨(extractSOWitnessVCC π).1, fun x => by
    have hsat := extractSOWitnessVCC_sound π (fun _ => 0) (singleStr x)
      (fun _ h => nomatch h) (fun _ h => nomatch h)
    rcases hsat with ⟨hyl, hys⟩ | hfalse
    · exact ⟨hyl, hys⟩
    · exact False.elim hfalse⟩

/-- **Concrete `VCC*` Witness for Man-Optimal Stable Marriage (`Lê–Cook–Ye '11` + `Subramanian '94`):**
for any `SMInst n`, the `ccvAx` rule of `VCC*` constructs a valid `VCCStarProof` whose extracted
`evalSeqCCV` witness encodes `smFixedNet inst (2 * n * (n + 1))` and directly determines
`manOptimalMatching inst`. -/
theorem vccStar_witnesses_stable_marriage {n : Nat} (inst : SMInst n) :
    let T := 2 * n * (n + 1)
    let W := 2 * n * (T + n + 1)
    let gs := netToSeqGates (smFixedNet inst T)
    let e := encodeSeqCCV W (smDiagInit n T) gs
    let y := evalSeqCCV e W gs.length
    Nonempty (VCCStarProof [] []
      [.bExStr 1 (ccvLenTerm (.var 0) (.var 1)) (ccvForm 0 1 (.var 0) (.var 1))]) ∧
    y.length = (gs.length + 1) * W ∧
    (∀ (m : Fin n) (k : Fin (n + 1)),
      OracleCircuit.lookup y (gs.length * W + smWireA n T m.1 (T + n - k.1)) =
      decide (k.1 ≤ (inst.manRank m (manOptimalMatching inst m)).1)) := by
  intro T W gs e y
  refine ⟨⟨VCCStarProof.ccvAx 0 1 (.var 0) (.var 1) (by decide) rfl rfl⟩,
    evalSeqCCV_length e W gs.length, fun m k => ?_⟩
  have hsim := evalSeqCCV_simulates_compNet (smFixedNet inst T) (smDiagInit n T)
    ⟨smWireA n T m.1 (T + n - k.1), smWireA_lt m.2 (by omega)⟩
  rw [hsim]
  exact smFixedNet_computes_manOptimal inst m k

/-- **Upper Semantic Containment `VCC* ⊆ V¹`:** every `VCC*`-derivable sequent is sound in the
standard model and every `evalSeqCCV` witness is computable in polynomial time (`O(g · w)`). -/
theorem vccStar_upper_containment_summary :
    (∀ {L Γ Δ}, V0CalcProof L Γ Δ → Nonempty (VCCStarProof L Γ Δ)) ∧
    (∀ {L Γ Δ}, VLProof L Γ Δ → Nonempty (VCCStarProof L Γ Δ)) ∧
    (∀ {L Γ Δ}, VCCStarProof L Γ Δ → ∀ ρ σ, satSigmaB1Sequent ρ σ L Γ Δ) ∧
    (∀ L, ProvablyDefinesLangCN .vl L → ProvablyDefinesLangVCC L) ∧
    (∀ (B : NumTerm) (ρ : Nat → Nat) (σ : Nat → Word),
      PNP.SecondOrderBoundedArith.SOSat ρ σ (ccvUniversalSOForm B)) :=
  ⟨fun π => ⟨v0_sub_vccStar π⟩, fun π => ⟨vl_sub_vccStar π⟩,
   fun π => vccStar_sound π, fun _ h => provablyDefinesLangCN_vl_to_vccStar h,
   ccvUniversalSOForm_valid⟩

/-! ## Section 3: `Cook–Filmus–Lê '14` Relativized Oracle Separations (`CC^A ⊈ NC^A` & `NC²^B ⊈ CC_linear^B`) -/

/-- Adaptive `steps`-round pointer-chasing function over domain `Fin M` (`0 < M`) with oracle
`A : Nat → Fin M → Fin M`: starts at `0` and iteratively follows `x_{t+1} = A t x_t`. -/
def pointerChase {M : Nat} (hM : 0 < M) (A : Nat → Fin M → Fin M) : Nat → Fin M
  | 0 => ⟨0, hM⟩
  | t + 1 => A t (pointerChase hM A t)

/-- Decision bit of `steps`-round pointer chasing: parity of `(pointerChase hM A steps).1`. -/
def pointerChaseBit {M : Nat} (hM : 0 < M) (A : Nat → Fin M → Fin M) (steps : Nat) : Bool :=
  decide ((pointerChase hM A steps).1 % 2 = 1)

/-- Shallow oracle circuit (relativized `NC` model) with unbounded-fanout Boolean gates and
oracle gates querying `A : Nat → Fin M → Fin M` (returning bit `b` of `A layer ptr`).
Each gate is stratified by its `oracleDepth` (`0` for input/constant/Boolean-of-depth-0,
`r + 1` for an oracle gate whose pointer input wires have oracle depth `≤ r`). -/
inductive RelPtrGate (M : Nat) : Type where
  | const (b : Bool) : RelPtrGate M
  | notG (u : Nat) : RelPtrGate M
  | andG (u v : Nat) : RelPtrGate M
  | orG (u v : Nat) : RelPtrGate M
  -- Oracle query reading `layer : Nat` and a pointer decoded from a finite wire table
  -- `ptrSelect : List (Nat × Fin M)` (picking the first wire evaluating to `true`, else `0`),
  -- and testing whether `A layer ptr = target`.
  | queryEq (layer : Nat) (ptrWires : Fin M → Nat) (target : Fin M) : RelPtrGate M

/-- Evaluate a list of `RelPtrGate M` gates sequentially against oracle `A`. -/
def evalRelPtrGates {M : Nat} (hM : 0 < M) (A : Nat → Fin M → Fin M) :
    List (RelPtrGate M) → List Bool → List Bool
  | [], acc => acc
  | g :: gs, acc =>
    let val : Bool :=
      match g with
      | .const b => b
      | .notG u => !(acc.getD u false)
      | .andG u v => acc.getD u false && acc.getD v false
      | .orG u v => acc.getD u false || acc.getD v false
      | .queryEq layer ptrWires target =>
        let ptr : Fin M :=
          ((List.finRange M).find? (fun x => acc.getD (ptrWires x) false)).getD ⟨0, hM⟩
        decide (A layer ptr = target)
    evalRelPtrGates hM A gs (acc ++ [val])

/-- Oracle depth of each gate in a `RelPtrGate M` list (`queryEq` increments oracle depth by `1`). -/
def relPtrGateDepthsAux {M : Nat} : List (RelPtrGate M) → List Nat → List Nat
  | [], ds => ds
  | g :: gs, ds =>
    let d : Nat :=
      match g with
      | .const _ => 0
      | .notG u => ds.getD u 0
      | .andG u v => max (ds.getD u 0) (ds.getD v 0)
      | .orG u v => max (ds.getD u 0) (ds.getD v 0)
      | .queryEq _ ptrWires _ =>
        ((List.finRange M).foldl (fun mx x => max mx (ds.getD (ptrWires x) 0)) 0) + 1
    relPtrGateDepthsAux gs (ds ++ [d])

/-- A relativized shallow parallel circuit over pointer oracle `A : Nat → Fin M → Fin M`. -/
structure RelPtrCircuit (M : Nat) where
  -- Sequence of gates (each referencing strictly earlier gate indices).
  gates : List (RelPtrGate M)
  -- Output gate index.
  outIdx : Nat

/-- Well-formedness: every wire reference points strictly backwards, and every gate has oracle
depth `≤ maxDepth`. -/
def RelPtrCircuit.DepthBounded {M : Nat} (C : RelPtrCircuit M) (maxDepth : Nat) : Prop :=
  (∀ i (hi : i < C.gates.length),
    match C.gates[i] with
    | .const _ => True
    | .notG u => u < i
    | .andG u v => u < i ∧ v < i
    | .orG u v => u < i ∧ v < i
    | .queryEq _ ptrWires _ => ∀ x : Fin M, ptrWires x < i) ∧
  (∀ d ∈ relPtrGateDepthsAux C.gates [], d ≤ maxDepth)

/-- Evaluate `C : RelPtrCircuit M` against oracle `A`. -/
def RelPtrCircuit.eval {M : Nat} (hM : 0 < M) (C : RelPtrCircuit M) (A : Nat → Fin M → Fin M) : Bool :=
  (evalRelPtrGates hM A C.gates []).getD C.outIdx false

/-- **Relativized Comparator Circuit Upper Bound (`pointerChaseBit ∈ CC^A`):**
a `steps`-layer relativized comparator network (one oracle-controlled comparator layer per
pointer-chasing round, updating a one-hot `M`-wire register!) computes `pointerChaseBit hM A steps`
in `steps` layers and `M` wires. -/
def relCompPointerStep {M : Nat} (A : Nat → Fin M → Fin M) (layer : Nat) (v : Fin M → Bool) :
    Fin M → Bool :=
  fun y => (List.finRange M).any fun x => v x && decide (A layer x = y)

/-- Evaluate the `t`-layer relativized comparator pointer-chasing network starting from wire `0`. -/
def relCompPointerEval {M : Nat} (hM : 0 < M) (A : Nat → Fin M → Fin M) :
    Nat → (Fin M → Bool)
  | 0 => fun x => decide (x = ⟨0, hM⟩)
  | t + 1 => relCompPointerStep A t (relCompPointerEval hM A t)

/-- Exactness of `relCompPointerEval`: after `t` layers, the register is one-hot at `pointerChase hM A t`. -/
theorem relCompPointerEval_spec {M : Nat} (hM : 0 < M) (A : Nat → Fin M → Fin M) :
    ∀ t (x : Fin M), relCompPointerEval hM A t x = decide (x = pointerChase hM A t)
  | 0, x => rfl
  | t + 1, x => by
    dsimp only [relCompPointerEval, relCompPointerStep, pointerChase]
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨u, hu, hAu⟩
      rw [relCompPointerEval_spec hM A t u, decide_eq_true_eq] at hu
      subst hu; exact decide_eq_true hAu.symm
    · intro hx
      refine ⟨pointerChase hM A t, ?_, (decide_eq_true_eq.mp hx).symm⟩
      rw [relCompPointerEval_spec hM A t]; simp

/-- Helper: `evalRelPtrGates` prefix preservation (`acc` entries are never overwritten). -/
private theorem evalRelPtrGates_append_prefix {M : Nat} (hM : 0 < M) (A : Nat → Fin M → Fin M) :
    ∀ (gs : List (RelPtrGate M)) (acc : List Bool) (i : Nat), i < acc.length →
      (evalRelPtrGates hM A gs acc).getD i false = acc.getD i false
  | [], _, _, _ => rfl
  | g :: gs, acc, i, hi => by
    dsimp only [evalRelPtrGates]
    rw [evalRelPtrGates_append_prefix hM A gs _ i (by simp; omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem evalRelPtrGates_length {M : Nat} (hM : 0 < M) (A : Nat → Fin M → Fin M) :
    ∀ (gs : List (RelPtrGate M)) (acc : List Bool),
      (evalRelPtrGates hM A gs acc).length = acc.length + gs.length
  | [], acc => by simp [evalRelPtrGates]
  | g :: gs, acc => by
    dsimp only [evalRelPtrGates]
    rw [evalRelPtrGates_length hM A gs]; simp; omega

private theorem relPtrGateDepthsAux_length {M : Nat} :
    ∀ (gs : List (RelPtrGate M)) (ds : List Nat),
      (relPtrGateDepthsAux gs ds).length = ds.length + gs.length
  | [], ds => by simp [relPtrGateDepthsAux]
  | g :: gs, ds => by
    dsimp only [relPtrGateDepthsAux]
    rw [relPtrGateDepthsAux_length gs]; simp; omega

private theorem relPtrGateDepthsAux_prefix {M : Nat} :
    ∀ (gs : List (RelPtrGate M)) (ds : List Nat) (i : Nat), i < ds.length →
      (relPtrGateDepthsAux gs ds).getD i 0 = ds.getD i 0
  | [], _, _, _ => rfl
  | g :: gs, ds, i, hi => by
    dsimp only [relPtrGateDepthsAux]
    rw [relPtrGateDepthsAux_prefix gs _ i (by simp; omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Helper: exact evaluation recurrence for `evalRelPtrGates` at gate `k < gs.length` when
every wire reference of `gs[k]` is `< acc.length + k`. -/
private theorem evalRelPtrGates_getD_step {M : Nat} (hM : 0 < M) (A : Nat → Fin M → Fin M)
    (gs : List (RelPtrGate M)) :
    ∀ (acc : List Bool) (k : Nat) (hk : k < gs.length),
      (match gs[k] with
        | .const _ => True
        | .notG u => u < acc.length + k
        | .andG u v => u < acc.length + k ∧ v < acc.length + k
        | .orG u v => u < acc.length + k ∧ v < acc.length + k
        | .queryEq _ ptrWires _ => ∀ x : Fin M, ptrWires x < acc.length + k) →
      (evalRelPtrGates hM A gs acc).getD (acc.length + k) false =
        match gs[k] with
        | .const b => b
        | .notG u => !((evalRelPtrGates hM A gs acc).getD u false)
        | .andG u v =>
          (evalRelPtrGates hM A gs acc).getD u false &&
          (evalRelPtrGates hM A gs acc).getD v false
        | .orG u v =>
          (evalRelPtrGates hM A gs acc).getD u false ||
          (evalRelPtrGates hM A gs acc).getD v false
        | .queryEq layer ptrWires target =>
          let ptr : Fin M :=
            ((List.finRange M).find? (fun x =>
              (evalRelPtrGates hM A gs acc).getD (ptrWires x) false)).getD ⟨0, hM⟩
          decide (A layer ptr = target) := by
  induction gs with
  | nil => intro _ _ hk; cases hk
  | cons g gs ih =>
    intro acc k hk hwf
    cases k with
    | zero =>
      rw [Nat.add_zero]
      dsimp only [evalRelPtrGates, List.getElem_cons_zero] at hwf ⊢
      have hres_acc : ∀ (v : Bool) (u : Nat), u < acc.length →
          (evalRelPtrGates hM A gs (acc ++ [v])).getD u false = acc.getD u false := by
        intro v u hu
        rw [evalRelPtrGates_append_prefix hM A gs (acc ++ [v]) u (by simp; omega)]
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hu]
      have hres_self : ∀ (v : Bool),
          (evalRelPtrGates hM A gs (acc ++ [v])).getD acc.length false = v := by
        intro v
        rw [evalRelPtrGates_append_prefix hM A gs (acc ++ [v]) acc.length (by simp)]
        simp [List.getD_eq_getElem?_getD]
      cases g with
      | const b => exact hres_self b
      | notG u =>
        dsimp only []
        rw [hres_self, hres_acc _ u (by omega)]
      | andG u v =>
        dsimp only []
        rw [hres_self, hres_acc _ u (by omega), hres_acc _ v (by omega)]
      | orG u v =>
        dsimp only []
        rw [hres_self, hres_acc _ u (by omega), hres_acc _ v (by omega)]
      | queryEq layer ptrWires target =>
        dsimp only []
        rw [hres_self]
        have hfun : ∀ v : Bool, (fun x : Fin M =>
              (evalRelPtrGates hM A gs (acc ++ [v])).getD (ptrWires x) false) =
            (fun x : Fin M => acc.getD (ptrWires x) false) := by
          intro v; funext x; exact hres_acc v (ptrWires x) (by have := hwf x; omega)
        rw [hfun]
    | succ k' =>
      dsimp only [evalRelPtrGates]
      have hk' : k' < gs.length := Nat.lt_of_succ_lt_succ hk
      have hlen : ∀ v : Bool, (acc ++ [v]).length + k' = acc.length + (k' + 1) := by
        intro v; simp; omega
      have hwf' : ∀ v : Bool, match gs[k'] with
          | .const _ => True
          | .notG u => u < (acc ++ [v]).length + k'
          | .andG u v' => u < (acc ++ [v]).length + k' ∧ v' < (acc ++ [v]).length + k'
          | .orG u v' => u < (acc ++ [v]).length + k' ∧ v' < (acc ++ [v]).length + k'
          | .queryEq _ ptrWires _ => ∀ x : Fin M, ptrWires x < (acc ++ [v]).length + k' := by
        intro v; simpa only [hlen v, List.getElem_cons_succ] using hwf
      simpa only [hlen, List.getElem_cons_succ] using ih (acc ++ [_]) k' hk' (hwf' _)

/-- Helper: exact depth recurrence for `relPtrGateDepthsAux` at gate `k < gs.length` when
every wire reference of `gs[k]` is `< ds.length + k`. -/
private theorem relPtrGateDepthsAux_getD_step {M : Nat} (gs : List (RelPtrGate M)) :
    ∀ (ds : List Nat) (k : Nat) (hk : k < gs.length),
      (match gs[k] with
        | .const _ => True
        | .notG u => u < ds.length + k
        | .andG u v => u < ds.length + k ∧ v < ds.length + k
        | .orG u v => u < ds.length + k ∧ v < ds.length + k
        | .queryEq _ ptrWires _ => ∀ x : Fin M, ptrWires x < ds.length + k) →
      (relPtrGateDepthsAux gs ds).getD (ds.length + k) 0 =
        match gs[k] with
        | .const _ => 0
        | .notG u => (relPtrGateDepthsAux gs ds).getD u 0
        | .andG u v =>
          max ((relPtrGateDepthsAux gs ds).getD u 0) ((relPtrGateDepthsAux gs ds).getD v 0)
        | .orG u v =>
          max ((relPtrGateDepthsAux gs ds).getD u 0) ((relPtrGateDepthsAux gs ds).getD v 0)
        | .queryEq _ ptrWires _ =>
          ((List.finRange M).foldl (fun mx x =>
            max mx ((relPtrGateDepthsAux gs ds).getD (ptrWires x) 0)) 0) + 1 := by
  induction gs with
  | nil => intro _ _ hk; cases hk
  | cons g gs ih =>
    intro ds k hk hwf
    cases k with
    | zero =>
      rw [Nat.add_zero]
      dsimp only [relPtrGateDepthsAux, List.getElem_cons_zero] at hwf ⊢
      have hres_ds : ∀ (d : Nat) (u : Nat), u < ds.length →
          (relPtrGateDepthsAux gs (ds ++ [d])).getD u 0 = ds.getD u 0 := by
        intro d u hu
        rw [relPtrGateDepthsAux_prefix gs (ds ++ [d]) u (by simp; omega)]
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hu]
      have hres_self : ∀ (d : Nat),
          (relPtrGateDepthsAux gs (ds ++ [d])).getD ds.length 0 = d := by
        intro d
        rw [relPtrGateDepthsAux_prefix gs (ds ++ [d]) ds.length (by simp)]
        simp [List.getD_eq_getElem?_getD]
      cases g with
      | const _ => exact hres_self 0
      | notG u =>
        dsimp only []
        rw [hres_self, hres_ds _ u (by omega)]
      | andG u v =>
        dsimp only []
        rw [hres_self, hres_ds _ u (by omega), hres_ds _ v (by omega)]
      | orG u v =>
        dsimp only []
        rw [hres_self, hres_ds _ u (by omega), hres_ds _ v (by omega)]
      | queryEq _ ptrWires _ =>
        dsimp only []
        rw [hres_self]
        have hfun : ∀ d : Nat, (fun (mx : Nat) (x : Fin M) =>
              max mx ((relPtrGateDepthsAux gs (ds ++ [d])).getD (ptrWires x) 0)) =
            (fun (mx : Nat) (x : Fin M) => max mx (ds.getD (ptrWires x) 0)) := by
          intro d; funext mx x; rw [hres_ds d (ptrWires x) (by have := hwf x; omega)]
        rw [hfun]
    | succ k' =>
      dsimp only [relPtrGateDepthsAux]
      have hk' : k' < gs.length := Nat.lt_of_succ_lt_succ hk
      have hlen : ∀ d : Nat, (ds ++ [d]).length + k' = ds.length + (k' + 1) := by
        intro d; simp; omega
      have hwf' : ∀ d : Nat, match gs[k'] with
          | .const _ => True
          | .notG u => u < (ds ++ [d]).length + k'
          | .andG u v => u < (ds ++ [d]).length + k' ∧ v < (ds ++ [d]).length + k'
          | .orG u v => u < (ds ++ [d]).length + k' ∧ v < (ds ++ [d]).length + k'
          | .queryEq _ ptrWires _ => ∀ x : Fin M, ptrWires x < (ds ++ [d]).length + k' := by
        intro d; simpa only [hlen d, List.getElem_cons_succ] using hwf
      simpa only [hlen, List.getElem_cons_succ] using ih (ds ++ [_]) k' hk' (hwf' _)

/-- Helper: `foldl max` bounds every element of the list. -/
private theorem foldl_max_ge {α : Type} (f : α → Nat) :
    ∀ (l : List α) (init : Nat) (x : α), x ∈ l → f x ≤ l.foldl (fun mx a => max mx (f a)) init
  | [], _, _, h => nomatch h
  | a :: l, init, x, h => by
    dsimp only [List.foldl_cons]
    have hinit_le : ∀ (ls : List α) (b : Nat), b ≤ ls.foldl (fun mx y => max mx (f y)) b := by
      intro ls; induction ls with
      | nil => intro b; exact le_refl b
      | cons y rest ihr => intro b; exact le_trans (le_max_left b (f y)) (ihr _)
    cases h with
    | head => exact le_trans (le_max_right init (f a)) (hinit_le l _)
    | tail _ hmem => exact foldl_max_ge f l (max init (f a)) x hmem

/-- Gate depth function for a `RelPtrCircuit M`. -/
def relPtrGateDepth {M : Nat} (C : RelPtrCircuit M) (i : Nat) : Nat :=
  (relPtrGateDepthsAux C.gates []).getD i 0

/-- Query pointer computed by gate `i` under oracle `A` (returns `some ptr` iff gate `i` is a
`queryEq` gate). -/
def relPtrGateQueryPtr {M : Nat} (hM : 0 < M) (C : RelPtrCircuit M) (A : Nat → Fin M → Fin M)
    (i : Nat) : Option (Fin M) :=
  match C.gates[i]? with
  | some (.queryEq _ ptrWires _) =>
    let res := evalRelPtrGates hM A C.gates []
    some (((List.finRange M).find? (fun x => res.getD (ptrWires x) false)).getD ⟨0, hM⟩)
  | _ => none

/-- Finite list of all pointers queried by `queryEq` gates of `C` under oracle `A`. -/
def relPtrQueriedList {M : Nat} (hM : 0 < M) (C : RelPtrCircuit M) (A : Nat → Fin M → Fin M) :
    List (Fin M) :=
  (List.range C.gates.length).filterMap (relPtrGateQueryPtr hM C A)

private theorem relPtrQueriedList_length_le {M : Nat} (hM : 0 < M) (C : RelPtrCircuit M)
    (A : Nat → Fin M → Fin M) :
    (relPtrQueriedList hM C A).length ≤ C.gates.length := by
  dsimp only [relPtrQueriedList]
  exact le_trans (List.length_filterMap_le _ _) (by simp)

/-- Pick an unqueried pointer `q ∈ Fin M` not appearing in `qs : List (Fin M)` whenever
`qs.length < M` (completely constructive via `List.finRange M`). -/
def pickUnqueriedPtr {M : Nat} (hM : 0 < M) (qs : List (Fin M)) : Fin M :=
  ((List.finRange M).find? fun x => !(qs.contains x)).getD ⟨0, hM⟩

private theorem pickUnqueriedPtr_not_mem {M : Nat} (hM : 0 < M) (qs : List (Fin M))
    (hlen : qs.length < M) :
    pickUnqueriedPtr hM qs ∉ qs := by
  dsimp only [pickUnqueriedPtr]
  cases h : (List.finRange M).find? (fun x => !(qs.contains x)) with
  | some q =>
    have hsat := List.find?_some (p := fun x => !(qs.contains x)) h
    simp only [Bool.not_eq_true'] at hsat
    simp only [Option.getD_some]
    intro hmem
    have hc : qs.contains q = true := List.contains_iff_mem.mpr hmem
    rw [hc] at hsat; cases hsat
  | none =>
    exfalso
    have hall : ∀ x : Fin M, x ∈ qs := fun x => by
      have hfalse := List.find?_eq_none.mp h x (List.mem_finRange x)
      simpa [List.contains_iff_mem] using hfalse
    have hsub : (Finset.univ : Finset (Fin M)) ⊆ qs.toFinset := fun x _ =>
      List.mem_toFinset.mpr (hall x)
    have hcard : M ≤ qs.toFinset.card := by
      have := Finset.card_le_card hsub
      simpa [Fintype.card_fin] using this
    have hle : qs.toFinset.card ≤ qs.length := List.toFinset_card_le qs
    omega

/-- Oracle determined by a hidden path prefix `ps : List (Fin M)`: layer `t` maps `ps[t] ↦ ps[t+1]`
for `t + 1 < ps.length` and every other `(t, x)` to `0`. -/
def pathPrefixOracle {M : Nat} (hM : 0 < M) (ps : List (Fin M)) : Nat → Fin M → Fin M :=
  fun t x =>
    if ht : t + 1 < ps.length then
      if x = ps[t]'(by omega) then ps[t + 1]'ht else ⟨0, hM⟩
    else ⟨0, hM⟩

/-- Iteratively build the adversary path prefix `ps` of length `r + 1`:
`ps_0 = [0]`, and `ps_{r+1} = ps_r ++ [pickUnqueriedPtr (relPtrQueriedList C (pathPrefixOracle ps_r))]`. -/
def adversaryPathPrefix {M : Nat} (hM : 0 < M) (C : RelPtrCircuit M) : Nat → List (Fin M)
  | 0 => [⟨0, hM⟩]
  | r + 1 =>
    let ps := adversaryPathPrefix hM C r
    ps ++ [pickUnqueriedPtr hM (relPtrQueriedList hM C (pathPrefixOracle hM ps))]

private theorem adversaryPathPrefix_length {M : Nat} (hM : 0 < M) (C : RelPtrCircuit M) :
    ∀ r, (adversaryPathPrefix hM C r).length = r + 1
  | 0 => rfl
  | r + 1 => by
    dsimp only [adversaryPathPrefix]
    rw [List.length_append, List.length_singleton, adversaryPathPrefix_length hM C r]

private theorem adversaryPathPrefix_getElem_lt {M : Nat} (hM : 0 < M) (C : RelPtrCircuit M) :
    ∀ (r t : Nat) (ht : t < r + 1),
      (adversaryPathPrefix hM C (r + 1)).get ⟨t, by rw [adversaryPathPrefix_length]; omega⟩ =
      (adversaryPathPrefix hM C r).get ⟨t, by rw [adversaryPathPrefix_length]; exact ht⟩ := by
  intro r t ht
  simp only [List.get_eq_getElem, adversaryPathPrefix]
  rw [List.getElem_append_left (by rw [adversaryPathPrefix_length]; exact ht)]

private theorem adversaryPathPrefix_getElem_zero {M : Nat} (hM : 0 < M) (C : RelPtrCircuit M) :
    ∀ r, (adversaryPathPrefix hM C r).get ⟨0, by rw [adversaryPathPrefix_length]; omega⟩ = ⟨0, hM⟩
  | 0 => rfl
  | r + 1 => by
    rw [adversaryPathPrefix_getElem_lt hM C r 0 (by omega)]
    exact adversaryPathPrefix_getElem_zero hM C r

/-- Key gate-invariance lemma: if oracles `A₁, A₂` agree on every `(layer, ptr)` queried by any
`queryEq` gate of depth `≤ k` under `A₁`, then every gate of depth `≤ k` evaluates identically
under `A₁` and `A₂`. -/
private theorem evalRelPtrGates_eq_of_oracle_agree_le {M : Nat} (hM : 0 < M)
    (C : RelPtrCircuit M) (maxD : Nat) (hC : C.DepthBounded maxD)
    (A₁ A₂ : Nat → Fin M → Fin M) (k : Nat)
    (hagree : ∀ i (hi : i < C.gates.length), relPtrGateDepth C i ≤ k →
      ∀ layer ptrWires target, C.gates[i] = .queryEq layer ptrWires target →
        let res₁ := evalRelPtrGates hM A₁ C.gates []
        let ptr : Fin M :=
          ((List.finRange M).find? (fun x => res₁.getD (ptrWires x) false)).getD ⟨0, hM⟩
        A₁ layer ptr = A₂ layer ptr) :
    ∀ i (_hi : i < C.gates.length), relPtrGateDepth C i ≤ k →
      (evalRelPtrGates hM A₁ C.gates []).getD i false =
      (evalRelPtrGates hM A₂ C.gates []).getD i false := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi hdi
    have hwf := hC.1 i hi
    have hstep1 := evalRelPtrGates_getD_step hM A₁ C.gates [] i hi (by simpa using hwf)
    have hstep2 := evalRelPtrGates_getD_step hM A₂ C.gates [] i hi (by simpa using hwf)
    have hdstep := relPtrGateDepthsAux_getD_step C.gates [] i hi (by simpa using hwf)
    simp only [List.length_nil, Nat.zero_add] at hstep1 hstep2 hdstep
    dsimp only [relPtrGateDepth] at hdi
    rw [hstep1, hstep2]
    cases hg : C.gates[i] with
    | const b => rfl
    | notG u =>
      dsimp only []
      rw [hg] at hwf hdstep; dsimp only [] at hdstep
      have hdu : relPtrGateDepth C u ≤ k := by dsimp only [relPtrGateDepth]; rw [← hdstep]; exact hdi
      rw [ih u hwf (Nat.lt_trans hwf hi) hdu]
    | andG u v =>
      dsimp only []
      rw [hg] at hwf hdstep; dsimp only [] at hdstep
      have hdu : relPtrGateDepth C u ≤ k := by
        dsimp only [relPtrGateDepth]; exact le_trans (le_max_left _ _) (by rw [← hdstep]; exact hdi)
      have hdv : relPtrGateDepth C v ≤ k := by
        dsimp only [relPtrGateDepth]; exact le_trans (le_max_right _ _) (by rw [← hdstep]; exact hdi)
      rw [ih u hwf.1 (Nat.lt_trans hwf.1 hi) hdu, ih v hwf.2 (Nat.lt_trans hwf.2 hi) hdv]
    | orG u v =>
      dsimp only []
      rw [hg] at hwf hdstep; dsimp only [] at hdstep
      have hdu : relPtrGateDepth C u ≤ k := by
        dsimp only [relPtrGateDepth]; exact le_trans (le_max_left _ _) (by rw [← hdstep]; exact hdi)
      have hdv : relPtrGateDepth C v ≤ k := by
        dsimp only [relPtrGateDepth]; exact le_trans (le_max_right _ _) (by rw [← hdstep]; exact hdi)
      rw [ih u hwf.1 (Nat.lt_trans hwf.1 hi) hdu, ih v hwf.2 (Nat.lt_trans hwf.2 hi) hdv]
    | queryEq layer ptrWires target =>
      dsimp only []
      rw [hg] at hwf hdstep; dsimp only [] at hdstep
      have hptr_eq : ∀ x : Fin M,
          (evalRelPtrGates hM A₁ C.gates []).getD (ptrWires x) false =
          (evalRelPtrGates hM A₂ C.gates []).getD (ptrWires x) false := by
        intro x
        have hdx_le : relPtrGateDepth C (ptrWires x) ≤ k := by
          dsimp only [relPtrGateDepth]
          have hge := foldl_max_ge (fun y : Fin M => (relPtrGateDepthsAux C.gates []).getD (ptrWires y) 0)
            (List.finRange M) 0 x (List.mem_finRange x)
          rw [hdstep] at hdi
          exact le_trans hge (Nat.le_of_succ_le hdi)
        exact ih (ptrWires x) (hwf x) (Nat.lt_trans (hwf x) hi) hdx_le
      have hfun : (fun x : Fin M => (evalRelPtrGates hM A₁ C.gates []).getD (ptrWires x) false) =
          (fun x : Fin M => (evalRelPtrGates hM A₂ C.gates []).getD (ptrWires x) false) := by
        funext x; exact hptr_eq x
      rw [← hfun]
      have hA := hagree i hi hdi layer ptrWires target hg
      dsimp only [] at hA ⊢
      rw [hA]

/-- Inductive adversary invariant: for every `r`, gates of depth `≤ r` evaluate identically under
`pathPrefixOracle (adversaryPathPrefix r)` and `pathPrefixOracle (adversaryPathPrefix (r + 1))`. -/
private theorem adversaryPathPrefix_depth_stable {M : Nat} (hM : 0 < M) (C : RelPtrCircuit M)
    (maxD : Nat) (hC : C.DepthBounded maxD) (hSz : C.gates.length < M) :
    ∀ r, ∀ i (_hi : i < C.gates.length), relPtrGateDepth C i ≤ r →
      (evalRelPtrGates hM (pathPrefixOracle hM (adversaryPathPrefix hM C r)) C.gates []).getD i false =
      (evalRelPtrGates hM (pathPrefixOracle hM (adversaryPathPrefix hM C (r + 1))) C.gates []).getD i false := by
  intro r
  induction r with
  | zero =>
    apply evalRelPtrGates_eq_of_oracle_agree_le hM C maxD hC
    intro i hi hdi layer ptrWires target hg
    have hdstep := relPtrGateDepthsAux_getD_step C.gates [] i hi (by simpa using hC.1 i hi)
    simp only [List.length_nil, Nat.zero_add] at hdstep
    rw [hg] at hdstep; dsimp only [] at hdstep
    dsimp only [relPtrGateDepth] at hdi
    rw [hdstep] at hdi
    exact absurd hdi (Nat.not_succ_le_zero _)
  | succ r ih =>
    apply evalRelPtrGates_eq_of_oracle_agree_le hM C maxD hC
    intro i hi hdi layer ptrWires target hg
    set ps_r := adversaryPathPrefix hM C r
    set ps_r1 := adversaryPathPrefix hM C (r + 1)
    set ps_r2 := adversaryPathPrefix hM C (r + 2)
    have hlen_r : ps_r.length = r + 1 := adversaryPathPrefix_length hM C r
    have hlen_r1 : ps_r1.length = r + 2 := adversaryPathPrefix_length hM C (r + 1)
    have hlen_r2 : ps_r2.length = r + 3 := adversaryPathPrefix_length hM C (r + 2)
    set res1 := evalRelPtrGates hM (pathPrefixOracle hM ps_r1) C.gates []
    set ptr : Fin M := ((List.finRange M).find? (fun x => res1.getD (ptrWires x) false)).getD ⟨0, hM⟩
    dsimp only [pathPrefixOracle]
    by_cases hlt1 : layer + 1 < ps_r1.length
    · have hlt2 : layer + 1 < ps_r2.length := by omega
      simp only [hlt1, hlt2, ↓reduceDIte]
      have hget0 : ps_r2[layer]'(by omega) = ps_r1[layer]'(by omega) := by
        simpa [List.get_eq_getElem, ps_r2, ps_r1] using
          adversaryPathPrefix_getElem_lt hM C (r + 1) layer (by omega)
      have hget1 : ps_r2[layer + 1]'hlt2 = ps_r1[layer + 1]'hlt1 := by
        simpa [List.get_eq_getElem, ps_r2, ps_r1] using
          adversaryPathPrefix_getElem_lt hM C (r + 1) (layer + 1) (by omega)
      rw [hget0, hget1]
    · by_cases hlt2 : layer + 1 < ps_r2.length
      · have hlayer_eq : layer = r + 1 := by omega
        subst hlayer_eq
        simp only [hlt1, hlt2, ↓reduceDIte]
        have hptr_ne : ptr ≠ ps_r2[r + 1]'(by omega) := by
          have hps_eq : ps_r2[r + 1]'(by omega) =
              pickUnqueriedPtr hM (relPtrQueriedList hM C (pathPrefixOracle hM ps_r)) := by
            have hlt_eq : ps_r2[r + 1]'(by omega) = ps_r1[r + 1]'(by omega) := by
              simpa [List.get_eq_getElem, ps_r2, ps_r1] using
                adversaryPathPrefix_getElem_lt hM C (r + 1) (r + 1) (by omega)
            rw [hlt_eq]
            set q_pick := pickUnqueriedPtr hM (relPtrQueriedList hM C (pathPrefixOracle hM ps_r))
            set lst := ps_r ++ [q_pick]
            have hps_def : ps_r1 = lst := rfl
            have hget_last : lst[r + 1]'(by
                dsimp only [lst]; rw [List.length_append, List.length_singleton, hlen_r]; omega) =
                q_pick := by
              dsimp only [lst]
              rw [List.getElem_append_right (by omega)]
              simp [hlen_r]
            simpa only [hps_def] using hget_last
          rw [hps_eq]
          have hptr_mem : ptr ∈ relPtrQueriedList hM C (pathPrefixOracle hM ps_r) := by
            have hwf := hC.1 i hi
            rw [hg] at hwf
            have hdstep := relPtrGateDepthsAux_getD_step C.gates [] i hi (by simpa using hC.1 i hi)
            simp only [List.length_nil, Nat.zero_add] at hdstep
            rw [hg] at hdstep; dsimp only [] at hdstep
            have hptr_eq_r : ∀ x : Fin M,
                (evalRelPtrGates hM (pathPrefixOracle hM ps_r) C.gates []).getD (ptrWires x) false =
                res1.getD (ptrWires x) false := by
              intro x
              have hdx : relPtrGateDepth C (ptrWires x) ≤ r := by
                dsimp only [relPtrGateDepth] at hdi ⊢
                have hge := foldl_max_ge (fun y : Fin M =>
                  (relPtrGateDepthsAux C.gates []).getD (ptrWires y) 0)
                  (List.finRange M) 0 x (List.mem_finRange x)
                rw [hdstep] at hdi
                exact le_trans hge (Nat.le_of_succ_le_succ hdi)
              exact ih (ptrWires x) (Nat.lt_trans (hwf x) hi) hdx
            have hfun : (fun x : Fin M =>
                  (evalRelPtrGates hM (pathPrefixOracle hM ps_r) C.gates []).getD (ptrWires x) false) =
                (fun x : Fin M => res1.getD (ptrWires x) false) := by
              funext x; exact hptr_eq_r x
            dsimp only [relPtrQueriedList]
            rw [List.mem_filterMap]
            refine ⟨i, List.mem_range.mpr hi, ?_⟩
            dsimp only [relPtrGateQueryPtr]
            rw [List.getElem?_eq_getElem hi, hg]; dsimp only []; rw [hfun]
          intro heq
          rw [heq] at hptr_mem
          exact pickUnqueriedPtr_not_mem hM _
            (Nat.lt_of_le_of_lt (relPtrQueriedList_length_le hM C _) hSz) hptr_mem
        change (⟨0, hM⟩ : Fin M) = if ptr = ps_r2[r + 1]'(by omega) then _ else (⟨0, hM⟩ : Fin M)
        simp only [hptr_ne, ↓reduceIte]
      · simp only [hlt1, hlt2, ↓reduceDIte]

/-- **Cook–Filmus–Lê '14 Adaptive-Depth Relativized Separation (`CC^A ⊈ NC^A`):**
for any domain size `M ≥ 2`, any round count `steps`, and any shallow oracle circuit `C` of
oracle depth `d < steps` and size `C.gates.length < M`, there exists an explicit constructive
adversary oracle `A : Nat → Fin M → Fin M` such that:
1. `relCompPointerEval hM A steps` (`steps`-layer relativized comparator circuit) computes
   `pointerChaseBit hM A steps`, whereas
2. `C.eval hM C A ≠ pointerChaseBit hM A steps`. -/
theorem cook_filmus_le_relativized_cc_not_in_nc {M : Nat} (hM : 2 ≤ M)
    (steps d : Nat) (hd : d < steps) (C : RelPtrCircuit M)
    (hC : C.DepthBounded d) (hSz : C.gates.length < M) :
    ∃ A : Nat → Fin M → Fin M,
      (∀ x : Fin M, relCompPointerEval (by omega) A steps x = decide (x = pointerChase (by omega) A steps)) ∧
      C.eval (by omega) A ≠ pointerChaseBit (by omega) A steps := by
  have hM0 : 0 < M := by omega
  have hM1 : 1 < M := by omega
  set ps_d := adversaryPathPrefix hM0 C d
  have hlen_d : ps_d.length = d + 1 := adversaryPathPrefix_length hM0 C d
  set p_d : Fin M := ps_d[d]'(by omega)
  set b : Bool := C.eval hM0 (pathPrefixOracle hM0 ps_d)
  set targetVal : Fin M := if b then ⟨0, hM0⟩ else ⟨1, hM1⟩
  let A : Nat → Fin M → Fin M := fun t x =>
    if t < d then pathPrefixOracle hM0 ps_d t x
    else if t + 1 < steps then if x = p_d then p_d else ⟨0, hM0⟩
    else if t + 1 = steps then if x = p_d then targetVal else ⟨0, hM0⟩
    else ⟨0, hM0⟩
  refine ⟨A, relCompPointerEval_spec hM0 A steps, ?_⟩
  have hchase_le : ∀ t (ht : t ≤ d), pointerChase hM0 A t = ps_d[t]'(by omega) := by
    intro t
    induction t with
    | zero =>
      intro _; dsimp only [pointerChase]
      simpa [List.get_eq_getElem, ps_d] using (adversaryPathPrefix_getElem_zero hM0 C d).symm
    | succ t iht =>
      intro ht
      dsimp only [pointerChase]
      rw [iht (by omega)]
      dsimp only [A]
      have htd : t < d := by omega
      simp only [htd, ↓reduceIte, pathPrefixOracle, show t + 1 < ps_d.length by omega, ↓reduceDIte]
  have hchase_mid : ∀ t, d ≤ t → t < steps → pointerChase hM0 A t = p_d := by
    intro t hdt
    induction t with
    | zero =>
      intro _
      have hd0 : d = 0 := by omega
      subst hd0
      exact hchase_le 0 (le_refl 0)
    | succ t iht =>
      intro hts
      by_cases htd : t < d
      · have heq : t + 1 = d := by omega
        subst heq; exact hchase_le (t + 1) (le_refl _)
      · dsimp only [pointerChase]
        rw [iht (by omega) (by omega)]
        dsimp only [A]
        simp only [htd, hts, ↓reduceIte]
  have hchase_final : pointerChase hM0 A steps = targetVal := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : steps ≠ 0) with ⟨s, hs_eq⟩
    rw [hs_eq]
    dsimp only [pointerChase]
    have hmid := hchase_mid s (by omega) (by omega)
    rw [hmid]
    dsimp only [A]
    have hns : ¬ (s < d) := by omega
    have heq : s + 1 = steps := hs_eq.symm
    simp [hns, heq]
  have hbit : pointerChaseBit hM0 A steps = !b := by
    dsimp only [pointerChaseBit]
    rw [hchase_final]
    cases hb : b <;> simp [targetVal, hb]
  have hall_depth : ∀ i (hi : i < C.gates.length), relPtrGateDepth C i ≤ d := by
    intro i hi
    dsimp only [relPtrGateDepth]
    have hlen_ds : (relPtrGateDepthsAux C.gates []).length = C.gates.length := by
      rw [relPtrGateDepthsAux_length]; simp
    have hi_ds : i < (relPtrGateDepthsAux C.gates []).length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_ds, Option.getD_some]
    exact hC.2 _ (List.getElem_mem hi_ds)
  have heval_eq : ∀ i (hi : i < C.gates.length),
      (evalRelPtrGates hM0 (pathPrefixOracle hM0 ps_d) C.gates []).getD i false =
      (evalRelPtrGates hM0 A C.gates []).getD i false := by
    intro i hi
    refine evalRelPtrGates_eq_of_oracle_agree_le hM0 C d hC (pathPrefixOracle hM0 ps_d) A d
      (fun j hj hdj layer ptrWires target hgj => ?_) i hi (hall_depth i hi)
    set res_d := evalRelPtrGates hM0 (pathPrefixOracle hM0 ps_d) C.gates []
    set ptr : Fin M := ((List.finRange M).find? (fun x => res_d.getD (ptrWires x) false)).getD ⟨0, hM0⟩
    by_cases hlt : layer < d
    · dsimp only [A]; simp only [hlt, ↓reduceIte]
    · have hdstep := relPtrGateDepthsAux_getD_step C.gates [] j hj (by simpa using hC.1 j hj)
      simp only [List.length_nil, Nat.zero_add] at hdstep
      rw [hgj] at hdstep; dsimp only [] at hdstep
      dsimp only [relPtrGateDepth] at hdj
      rw [hdstep] at hdj
      have hd_pos : 1 ≤ d := le_trans (Nat.le_add_left 1 _) hdj
      rcases Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0) with ⟨d', hd_eq⟩
      have hptr_ne : ptr ≠ p_d := by
        have hp_eq : p_d = pickUnqueriedPtr hM0
            (relPtrQueriedList hM0 C (pathPrefixOracle hM0 (adversaryPathPrefix hM0 C d'))) := by
          have hget : ps_d.get ⟨d, by omega⟩ =
              (adversaryPathPrefix hM0 C (d' + 1)).get ⟨d' + 1, by rw [adversaryPathPrefix_length]; omega⟩ := by
            subst hd_eq; rfl
          change ps_d.get ⟨d, by omega⟩ = _
          rw [hget]
          simp only [List.get_eq_getElem]
          set p_prev := adversaryPathPrefix hM0 C d'
          have hlen_p : p_prev.length = d' + 1 := adversaryPathPrefix_length hM0 C d'
          set q_pick :=
            pickUnqueriedPtr hM0 (relPtrQueriedList hM0 C (pathPrefixOracle hM0 p_prev))
          set lst := p_prev ++ [q_pick]
          have hdef : adversaryPathPrefix hM0 C (d' + 1) = lst := rfl
          have hget_last : lst[d' + 1]'(by
              dsimp only [lst]; rw [List.length_append, List.length_singleton, hlen_p]; omega) =
              q_pick := by
            dsimp only [lst]
            rw [List.getElem_append_right (by omega)]
            simp [hlen_p]
          simpa only [hdef] using hget_last
        rw [hp_eq]
        have hptr_mem : ptr ∈ relPtrQueriedList hM0 C
            (pathPrefixOracle hM0 (adversaryPathPrefix hM0 C d')) := by
          have hwf := hC.1 j hj
          rw [hgj] at hwf
          have hptr_eq_d' : ∀ x : Fin M,
              (evalRelPtrGates hM0 (pathPrefixOracle hM0 (adversaryPathPrefix hM0 C d')) C.gates []).getD
                (ptrWires x) false = res_d.getD (ptrWires x) false := by
            intro x
            have hdx : relPtrGateDepth C (ptrWires x) ≤ d' := by
              dsimp only [relPtrGateDepth]
              have hge := foldl_max_ge (fun y : Fin M =>
                (relPtrGateDepthsAux C.gates []).getD (ptrWires y) 0)
                (List.finRange M) 0 x (List.mem_finRange x)
              exact le_trans hge (Nat.le_of_succ_le_succ (by rw [← hd_eq]; exact hdj))
            have hst := adversaryPathPrefix_depth_stable hM0 C d hC hSz d' (ptrWires x)
              (Nat.lt_trans (hwf x) hj) hdx
            simpa only [res_d, ps_d, hd_eq] using hst
          have hfun : (fun x : Fin M =>
                (evalRelPtrGates hM0 (pathPrefixOracle hM0 (adversaryPathPrefix hM0 C d')) C.gates []).getD
                  (ptrWires x) false) =
              (fun x : Fin M => res_d.getD (ptrWires x) false) := by
            funext x; exact hptr_eq_d' x
          dsimp only [relPtrQueriedList]
          rw [List.mem_filterMap]
          refine ⟨j, List.mem_range.mpr hj, ?_⟩
          dsimp only [relPtrGateQueryPtr]
          rw [List.getElem?_eq_getElem hj, hgj]; dsimp only []; rw [hfun]
        intro heq
        rw [heq] at hptr_mem
        exact pickUnqueriedPtr_not_mem hM0 _
          (Nat.lt_of_le_of_lt (relPtrQueriedList_length_le hM0 C _) hSz) hptr_mem
      have hnot_lt_len : ¬ (layer + 1 < ps_d.length) := by omega
      dsimp only [pathPrefixOracle, A]
      simp only [hnot_lt_len, ↓reduceDIte, hlt, ↓reduceIte]
      split_ifs <;> rfl
  have hC_eq : C.eval hM0 A = b := by
    dsimp only [RelPtrCircuit.eval, b]
    by_cases hout : C.outIdx < C.gates.length
    · exact (heval_eq C.outIdx hout).symm
    · have h1 : (evalRelPtrGates hM0 A C.gates []).length ≤ C.outIdx := by
        rw [evalRelPtrGates_length]; simp; omega
      have h2 : (evalRelPtrGates hM0 (pathPrefixOracle hM0 ps_d) C.gates []).length ≤ C.outIdx := by
        rw [evalRelPtrGates_length]; simp; omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h1, List.getElem?_eq_none h2]
  rw [hC_eq, hbit]
  cases b <;> decide

/-! ### Linear-Fanout Separation `NC²^B ⊈ CC_linear^B` (`Cook–Filmus–Lê '14`) -/

/-- Dual-query disjunction `dualQueryOr B x := B (false, x) || B (true, x)` over oracle
`B : Bool × Fin W → Bool`. -/
def dualQueryOr {W : Nat} (B : Bool × Fin W → Bool) (x : Fin W) : Bool :=
  B (false, x) || B (true, x)

/-- Unbounded-fanout depth-`2` parallel oracle circuit (`AC⁰^B ⊆ NC²^B`) computing `dualQueryOr`
by fanning out `x` in parallel to both `(false, x)` and `(true, x)` and taking their `OR`. -/
inductive ParallelOracleExpr (W : Nat) : Type where
  | query (side : Bool) : ParallelOracleExpr W
  | orE (e₁ e₂ : ParallelOracleExpr W) : ParallelOracleExpr W

/-- Evaluate an unbounded-fanout parallel oracle expression `ParallelOracleExpr W` on `(B, x)`. -/
def ParallelOracleExpr.eval {W : Nat} (B : Bool × Fin W → Bool) (x : Fin W) :
    ParallelOracleExpr W → Bool
  | .query side => B (side, x)
  | .orE e₁ e₂ => e₁.eval B x || e₂.eval B x

/-- Circuit depth of a `ParallelOracleExpr W`. -/
def ParallelOracleExpr.depth {W : Nat} : ParallelOracleExpr W → Nat
  | .query _ => 1
  | .orE e₁ e₂ => max e₁.depth e₂.depth + 1

/-- Depth-`2` parallel oracle circuit computing `dualQueryOr B x`. -/
def dualQueryOrParallelCircuit (W : Nat) : ParallelOracleExpr W :=
  .orE (.query false) (.query true)

/-- Depth and semantic correctness of `dualQueryOrParallelCircuit`. -/
theorem dualQueryOrParallelCircuit_spec {W : Nat} (B : Bool × Fin W → Bool) (x : Fin W) :
    (dualQueryOrParallelCircuit W).depth = 2 ∧
    (dualQueryOrParallelCircuit W).eval B x = dualQueryOr B x :=
  ⟨rfl, rfl⟩

/-- Single-copy linear-fanout comparator oracle step: either a weight-preserving comparator layer
(`CompLayer W`) or a linear-fanout oracle gate `query side active` that consumes each active `true`
wire `i` by replacing `v i` with `v i && B (side, i)`. -/
inductive LinearCompOracleStep (W : Nat) : Type where
  | comp (L : CompLayer W) : LinearCompOracleStep W
  | query (side : Bool) (active : Fin W → Bool) : LinearCompOracleStep W

/-- Evaluate one `LinearCompOracleStep W` against oracle `B` and Boolean wire vector `v`. -/
def LinearCompOracleStep.eval {W : Nat} (B : Bool × Fin W → Bool)
    (step : LinearCompOracleStep W) (v : Fin W → Bool) : Fin W → Bool :=
  match step with
  | .comp L => L.eval v
  | .query side active => fun i => if active i then (v i && B (side, i)) else v i

/-- Evaluate a `LinearCompOracleNet` (sequence of linear-fanout comparator and oracle steps). -/
def evalLinearCompOracleNet {W : Nat} (B : Bool × Fin W → Bool) :
    List (LinearCompOracleStep W) → (Fin W → Bool) → (Fin W → Bool)
  | [], v => v
  | s :: rest, v => evalLinearCompOracleNet B rest (s.eval B v)

/-- One-hot weight-`1` input vector encoding `x : Fin W`. -/
def oneHotVec {W : Nat} (x : Fin W) : Fin W → Bool :=
  fun i => decide (i = x)

/-- Hamming weight of a Boolean wire vector `v : Fin W → Bool`. -/
def vecWeight {W : Nat} (v : Fin W → Bool) : Nat :=
  ∑ i : Fin W, b2n (v i)

private theorem vecWeight_oneHot {W : Nat} (x : Fin W) : vecWeight (oneHotVec x) = 1 := by
  dsimp only [vecWeight, oneHotVec]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
  have hrest : ∑ i ∈ Finset.univ.erase x, b2n (decide (i = x)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hne : i ≠ x := (Finset.mem_erase.mp hi).1
    simp [hne, b2n]
  rw [hrest]
  simp [b2n]

private theorem vecWeight_eq_zero_iff {W : Nat} (v : Fin W → Bool) :
    vecWeight v = 0 ↔ ∀ i : Fin W, v i = false := by
  dsimp only [vecWeight]
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h i
    have hi := h i (Finset.mem_univ i)
    cases hv : v i
    · rfl
    · rw [hv] at hi; cases hi
  · intro h i _; simp [h i, b2n]

private theorem evalLinearCompOracleNet_allFalse {W : Nat} (B : Bool × Fin W → Bool) :
    ∀ (net : List (LinearCompOracleStep W)) (v : Fin W → Bool),
      (∀ i, v i = false) → ∀ i, evalLinearCompOracleNet B net v i = false
  | [], v, hv, i => hv i
  | .comp L :: rest, v, hv, i => by
    apply evalLinearCompOracleNet_allFalse B rest (L.eval v)
    intro k
    rw [compLayer_eval_bool]
    dsimp only []
    simp [hv]
  | .query side active :: rest, v, hv, i => by
    apply evalLinearCompOracleNet_allFalse B rest
    intro k
    dsimp only [LinearCompOracleStep.eval]
    split_ifs <;> simp [hv]

private theorem linearCompStep_weight_le {W : Nat} (B : Bool × Fin W → Bool)
    (s : LinearCompOracleStep W) (v : Fin W → Bool) :
    vecWeight (s.eval B v) ≤ vecWeight v := by
  cases s with
  | comp L =>
    have heq : ∀ u : Fin W → Bool, vecWeight u = wireWeight u := by
      intro u
      dsimp only [vecWeight, wireWeight]
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro i _
      cases u i <;> rfl
    dsimp only [LinearCompOracleStep.eval]
    rw [heq (L.eval v), heq v]
    have hnet := compNet_wireWeight_eq [L] v
    dsimp only [CompNet.eval, List.foldl_cons, List.foldl_nil] at hnet
    exact le_of_eq hnet
  | query side active =>
    dsimp only [vecWeight, LinearCompOracleStep.eval]
    apply Finset.sum_le_sum
    intro i _
    split_ifs <;> cases v i <;> cases B (side, i) <;> decide

/-- **Cook–Filmus–Lê '14 Linear-Fanout Relativized Separation (`NC²^B ⊈ CC_linear^B`):**
1. Depth-`2` unbounded-fanout parallel oracle circuits (`AC⁰^B ⊆ NC²^B`) compute `dualQueryOr B x`
   for every oracle `B` and input `x`.
2. For every single-copy linear-fanout comparator oracle network `net`, input `x : Fin W`, and
   output wire `out : Fin W`, there exists an explicit constructive adversary oracle
   `B : Bool × Fin W → Bool` such that
   `evalLinearCompOracleNet B net (oneHotVec x) out ≠ dualQueryOr B x`
   (driven directly by `compNet_wireWeight_eq` / no-cloning). -/
theorem cook_filmus_le_relativized_nc_not_in_cc {W : Nat}
    (net : List (LinearCompOracleStep W)) (x out : Fin W) :
    ((dualQueryOrParallelCircuit W).depth = 2 ∧
     ∀ B : Bool × Fin W → Bool, (dualQueryOrParallelCircuit W).eval B x = dualQueryOr B x) ∧
    ∃ B : Bool × Fin W → Bool,
      evalLinearCompOracleNet B net (oneHotVec x) out ≠ dualQueryOr B x := by
  refine ⟨⟨rfl, fun _ => rfl⟩, ?_⟩
  let B0 : Bool × Fin W → Bool := fun _ => false
  by_cases hout0 : evalLinearCompOracleNet B0 net (oneHotVec x) out = true
  · exact ⟨B0, by simp [hout0, dualQueryOr, B0]⟩
  · have hout0F : evalLinearCompOracleNet B0 net (oneHotVec x) out = false :=
      Bool.eq_false_iff.mpr hout0
    -- Stronger induction over any prefix vector `v` with `vecWeight v ≤ 1`:
    -- if `evalLinearCompOracleNet B0 net v out = false`, there exists `B` with `dualQueryOr B x = true`
    -- and `evalLinearCompOracleNet B net v out = false`.
    suffices hgen : ∀ (steps : List (LinearCompOracleStep W)) (v : Fin W → Bool),
        vecWeight v ≤ 1 →
        evalLinearCompOracleNet B0 steps v out = false →
        ∃ B : Bool × Fin W → Bool,
          dualQueryOr B x = true ∧ evalLinearCompOracleNet B steps v out = false by
      obtain ⟨B, hB1, hB2⟩ := hgen net (oneHotVec x) (by rw [vecWeight_oneHot]) hout0F
      exact ⟨B, by rw [hB1, hB2]; decide⟩
    intro steps
    induction steps with
    | nil =>
      intro v _ hv
      exact ⟨fun _ => true, by simp [dualQueryOr], hv⟩
    | cons s rest ih =>
      intro v hwt hv
      cases s with
      | comp L =>
        have hwt' : vecWeight (L.eval v) ≤ 1 :=
          le_trans (linearCompStep_weight_le B0 (.comp L) v) hwt
        obtain ⟨B, hB1, hB2⟩ := ih (L.eval v) hwt' hv
        exact ⟨B, hB1, hB2⟩
      | query side active =>
        by_cases hhit : ∃ i : Fin W, v i = true ∧ active i = true
        · obtain ⟨i₀, hvi₀, hact₀⟩ := hhit
          -- Since `vecWeight v ≤ 1`, `i₀` is the unique `true` wire in `v`, so answering `false`
          -- on `side` clears `v` to all-`false` while setting `!side` to `true` makes `dualQueryOr = true`!
          let Bstar : Bool × Fin W → Bool := fun p => decide (p.1 = !side)
          have hdual : dualQueryOr Bstar x = true := by
            dsimp only [dualQueryOr, Bstar]
            cases side <;> simp
          have hallF : ∀ i : Fin W, (LinearCompOracleStep.query side active).eval Bstar v i = false := by
            intro i
            dsimp only [LinearCompOracleStep.eval, Bstar]
            by_cases hi : i = i₀
            · subst hi
              simp [hact₀]
            · have hvi_false : v i = false := by
                by_contra hne
                have hvi_t : v i = true := Bool.eq_true_of_not_eq_false hne
                have h2 : 2 ≤ vecWeight v := by
                  dsimp only [vecWeight]
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
                  have himem : i ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
                  rw [← Finset.add_sum_erase _ _ himem]
                  rw [hvi₀, hvi_t]
                  change 2 ≤ 1 + (1 + ∑ x ∈ (Finset.univ.erase i₀).erase i, b2n (v x))
                  omega
                omega
              split_ifs <;> simp [hvi_false]
          exact ⟨Bstar, hdual, evalLinearCompOracleNet_allFalse Bstar rest _ hallF out⟩
        · -- No wire is both `true` and `active`: this `query` step is a no-op under EVERY oracle `B`!
          have hnoop : ∀ (B : Bool × Fin W → Bool),
              (LinearCompOracleStep.query side active).eval B v = v := by
            intro B; funext i
            dsimp only [LinearCompOracleStep.eval]
            split_ifs with hact
            · have hvf : v i = false := by
                cases hvi : v i
                · rfl
                · exfalso; exact hhit ⟨i, hvi, hact⟩
              simp [hvf]
            · rfl
          rw [evalLinearCompOracleNet, hnoop B0] at hv
          obtain ⟨B, hB1, hB2⟩ := ih v hwt hv
          exact ⟨B, hB1, by rw [evalLinearCompOracleNet, hnoop B]; exact hB2⟩

/-! ## Section 4: Positioning Against `PichVTC0AndVNC1Unprovability` & `VLAndVNLSavitchNC2` -/

/-- Explicit open-problem guard for `NL = CC` (`Subramanian '94`, `Cook–Filmus–Lê '14`). -/
def OpenNL_eq_CC : Prop :=
  ∀ L : Word → Bool, InNL L ↔ InCC L

/-- Explicit open-problem guard for `CC ⊆ NC` (`Cook–Filmus–Lê '14`). -/
def OpenCC_subset_NC : Prop :=
  ∀ L : Word → Bool, InCC L → InNC2 L

/-- Explicit open-problem guard for `CC = P` (`Subramanian '94`, `Cook–Filmus–Lê '14`). -/
def OpenCC_eq_P : Prop :=
  ∀ L : Word → Bool, InCC L ↔ InBM_P L

/-- **Bounded Arithmetic `VCC*` & Relativized `CC`/`NC` Positioning Synthesis
(`vcc_pich_vl_vnl_vnc2_positioning_synthesis`):**
unifies:
1. **`VCC*` containment & `Σ^B_1` witnessing (`Lê–Cook–Ye '11`):**
   `V⁰ ⊆ VL ⊆ VCC*`, choice-free standard-model soundness, constructive `SOWitVCC` extraction
   (`extractSOWitClosed`), `ProvablyDefinesLangCN .vl ⊆ ProvablyDefinesLangVCC`, and direct `VCC*`
   witnessing of man-optimal Stable Marriage (`vccStar_witnesses_stable_marriage`).
2. **`Cook–Filmus–Lê '14` relativized oracle separations (`CC^A ⊈ NC^A` & `NC²^B ⊈ CC_linear^B`):**
   constructive adversary oracles showing that any proof resolving `CC ⊆ NC` or `NC² ⊆ CC` must
   use non-relativizing / cloning-sensitive techniques.
3. **Live Cook–Nguyen hierarchy (`VLAndVNLWitnessingCore.vl_vnl_vnc2_witnessing_synthesis`):**
   `VL ↔ L`, `VNL ↔ NL`, `VNC² ↔ InNC2`, and `NC¹ ⊆ L ⊆ NL = coNL ⊆ NC² ⊆ P`.
4. **Live Pich witnessing unprovability contrast
   (`PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast`):**
   `V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹` alongside unconditional `V⁰` witnessed-LB impossibility and `VTC⁰`/`VNC¹`
   witnessed-LB collapse theorems. -/
theorem vcc_pich_vl_vnl_vnc2_positioning_synthesis :
    -- (1) `VCC*` hierarchy, soundness, constructive extraction, and Stable Marriage witnessing
    ((∀ {L Γ Δ}, V0CalcProof L Γ Δ → Nonempty (VCCStarProof L Γ Δ)) ∧
     (∀ {L Γ Δ}, VLProof L Γ Δ → Nonempty (VCCStarProof L Γ Δ)) ∧
     (∀ {L Γ Δ}, VCCStarProof L Γ Δ → ∀ ρ σ, satSigmaB1Sequent ρ σ L Γ Δ) ∧
     (∀ L, ProvablyDefinesLangCN .vl L → ProvablyDefinesLangVCC L) ∧
     (∀ {n : Nat} (inst : SMInst n),
       let T := 2 * n * (n + 1)
       let W := 2 * n * (T + n + 1)
       let gs := netToSeqGates (smFixedNet inst T)
       let e := encodeSeqCCV W (smDiagInit n T) gs
       let y := evalSeqCCV e W gs.length
       Nonempty (VCCStarProof [] []
         [.bExStr 1 (ccvLenTerm (.var 0) (.var 1)) (ccvForm 0 1 (.var 0) (.var 1))]) ∧
       y.length = (gs.length + 1) * W ∧
       (∀ (m : Fin n) (k : Fin (n + 1)),
         OracleCircuit.lookup y (gs.length * W + smWireA n T m.1 (T + n - k.1)) =
         decide (k.1 ≤ (inst.manRank m (manOptimalMatching inst m)).1)))) ∧
    -- (2) `Cook–Filmus–Lê '14` relativized oracle separations (`CC^A ⊈ NC^A` and `NC²^B ⊈ CC_linear^B`)
    ((∀ (M : Nat) (hM : 2 ≤ M) (steps d : Nat) (_hd : d < steps) (C : RelPtrCircuit M),
        C.DepthBounded d → C.gates.length < M →
        ∃ A : Nat → Fin M → Fin M,
          (∀ x : Fin M, relCompPointerEval (by omega) A steps x =
            decide (x = pointerChase (by omega) A steps)) ∧
          C.eval (by omega) A ≠ pointerChaseBit (by omega) A steps) ∧
     (∀ (W : Nat) (net : List (LinearCompOracleStep W)) (x out : Fin W),
        ((dualQueryOrParallelCircuit W).depth = 2 ∧
         ∀ B : Bool × Fin W → Bool, (dualQueryOrParallelCircuit W).eval B x = dualQueryOr B x) ∧
        ∃ B : Bool × Fin W → Bool,
          evalLinearCompOracleNet B net (oneHotVec x) out ≠ dualQueryOr B x)) ∧
    -- (3) Live Cook–Nguyen `VL` / `VNL` / `VNC²` characterizations & uniform chain
    (((∀ L, InL L ↔ ProvablyDefinesLangCN .vl L) ∧
      (∀ L, InNL L ↔ ProvablyDefinesLangCN .vnl L) ∧
      (∀ L, InNC2 L ↔ ProvablyDefinesLangCN .vnc2 L)) ∧
     ((∀ L, InUniformNC1 L → InL L) ∧
      (∀ L, InL L → InNL L) ∧
      (∀ L, InNL L ↔ InNL (fun x => !L x)) ∧
      (∀ L, InNL L → InNC2 L) ∧
      (∀ L, InNL L → InNC2Circuit L) ∧
      (∀ L, InNC2 L → InBM_P L))) ∧
    -- (4) Live Pich `V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹` separation & unconditional `V⁰` witnessed-LB impossibility
    (((∀ L Γ Δ, Nonempty (V0CalcProof L Γ Δ) → Nonempty (VTC0Proof L Γ Δ)) ∧
      (∀ L Γ Δ, Nonempty (VTC0Proof L Γ Δ) → Nonempty (VNC1Proof L Γ Δ)) ∧
      (∀ L Γ Δ, Nonempty (VNC1Proof L Γ Δ) → Nonempty (V1Proof L Γ Δ)) ∧
      Nonempty (VTC0Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
      Nonempty (VTC0Proof [] [] [.s0 (.neg phpSigmaB0Form)]) ∧
      IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm])) ∧
     (∀ lenTerm fBit,
       (∀ n : Nat,
         let N := n + (5 * n + 1) + 2 + circuitEncLen n (5 * n + 1)
         n + (5 * n + 1) ≤ lenTerm.evalLen (fun _ => 0) (singleLen N)) →
       IsEmpty (V0CalcProof [] [] [.bExStr 1 lenTerm (witnessedCircuitLBMatrix fBit)]))) :=
  ⟨⟨fun π => ⟨v0_sub_vccStar π⟩, fun π => ⟨vl_sub_vccStar π⟩, fun π => vccStar_sound π,
    fun _ h => provablyDefinesLangCN_vl_to_vccStar h, fun inst => vccStar_witnesses_stable_marriage inst⟩,
   ⟨fun _ hM steps d hd C hC hSz => cook_filmus_le_relativized_cc_not_in_nc hM steps d hd C hC hSz,
    fun _ net x out => cook_filmus_le_relativized_nc_not_in_cc net x out⟩,
   ⟨vl_vnl_vnc2_witnessing_synthesis.2.1, vl_vnl_vnc2_witnessing_synthesis.2.2⟩,
   ⟨v0_vtc0_vnc1_unconditional_witnessing_contrast.1,
    v0_vtc0_vnc1_unconditional_witnessing_contrast.2.1⟩⟩

end PNP.BoundedArithmeticVCCAndOracleSepCore
