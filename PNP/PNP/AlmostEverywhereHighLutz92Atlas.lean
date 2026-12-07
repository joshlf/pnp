/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Lutz92SharpnessAndWitnessTheorem
import PNP.NearMaxCircuitAndLinearBounds
import PNP.NaturalProofsBarrier
import PNP.ConstructiveKarpLipton
import PNP.FiniteAutomata
import PNP.GrandBarrierSynthesis

/-!
# Unified Lutz (1992) Atlas: Five Live Public `PNP` Bridges and Grand Synthesis

This module connects our complete formalization of Jack H. Lutz (1992),
*"Almost everywhere high nonuniform complexity"*, *Journal of Computer and System Sciences*
**44**(2):220–258 (`doi:10.1016/0022-0000(92)90020-j`; preliminary version in *4th IEEE SCT '89*,
pp. 37–53, `doi:10.1109/sct.1989.41813`), to five live public `PNP` modules:

## Contents

1. **Bridge 1 — `PNP.NearMaxCircuitAndLinearBounds` (`Section 1`):**
   - Connects `IOSizeClass ((1 / c) · 2 ^ n / n)` (`c ≥ 4`) directly to `NearMaxB2HardAt`, lifting
     single-slice `b2_shannon_near_max_slice` (`firstHardB2Table`) to conditional `pspace`-measure
     `1` almost-everywhere near-maximum `B_2` hardness inside `ESPACE` and explicit witness
     `aeHardExpSpaceLang` beating every `c ≥ 4` at every `n ≥ 5`.
2. **Bridge 2 — `PNP.NaturalProofsBarrier` (`Section 2`):**
   - Defines `lutzHardTruthTableProp` (`T ∉ CircuitSizeSlice n ((p * 2 ^ n) / (q * n))`), proves
     its massive uniform density `2 * uniformHits ≥ 2 ^ (2 ^ n)` for all `n ≥ 5` directly from
     `lutz92_shannon_tail_decay`, and contrasts Lutz's `pspace`-measure largeness with both
     `razborov_rudich_natural_proofs_barrier` and `firstHardTable_useful_yet_anti_large`.
3. **Bridge 3 — `PNP.ConstructiveKarpLipton` (`Section 3`):**
   - Unites Lutz's `pspace`-measure-zero theorem for `i.o.-P/poly` and explicit `ESPACE` witness
     `aeHardExpSpaceLang ∉ IOPPolyClass` with `diagonalHardLang_not_inPPoly`,
     `diagonalHardLang_hard_at_every_length`, and `constructive_karp_lipton_pi2_to_sigma2`.
4. **Bridge 4 — `PNP.FiniteAutomata` (`Section 4`):**
   - Constructs a verified linear-size `DFA → PureCircuit` compiler (`dfaToPureCircuit`), proving
     every regular language (`Language.IsRegular`) lies in `SizeClass (fun n => c * (n + 1))`
     `⊆ PPolyClass ⊆ IOPPolyClass` (hence `HasPSPACEMeasureZero`), covering `compile words` /
     `decideWord words` and `diagonal_language_regular`, and proving `aeHardExpSpaceLang` is
     unconditionally non-regular.
5. **Bridge 5 & Unified Atlas — `PNP.GrandBarrierSynthesis` (`Section 5`):**
   - Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the
     `GrandBarrierSynthesis` bridge and the Unified Lutz (1992) Atlas theorem, uniting all three
     flagship theorems, all three sharpness contrasts, and all five bridges with the choice-free
     constructive core and four-barrier synthesis.
-/

set_option autoImplicit false

namespace PNP.AlmostEverywhereHighLutz92Atlas

open PNP.ConstructiveKarpLipton (wordsOfLen wordsOfLen_length mem_wordsOfLen_iff)
open PNP.Lutz92SpaceBoundedMeasureAndCircuitCore
open PNP.Lutz92AEHighCircuitMeasureCore
open PNP.Lutz92ExplicitAEWitnessCore
open PNP.Lutz92SharpnessAndWitnessTheorem

/-! ## Section 1: Bridge 1 — `PNP.NearMaxCircuitAndLinearBounds` -/

/-- Exact equivalence between failing `NearMaxB2HardAt L c n` infinitely often and membership in
`IOSizeClass (fun n => 2 ^ n / (c * n))`. -/
theorem io_not_nearMaxB2HardAt_iff (L : Lang) (c : Nat) :
    (∀ N : Nat, ∃ n : Nat, N ≤ n ∧ ¬ PNP.NearMaxCircuitAndLinearBounds.NearMaxB2HardAt L c n) ↔
      L ∈ IOSizeClass (fun n => 2 ^ n / (c * n)) := by
  constructor <;> intro h N
  · obtain ⟨n, hn, hnot⟩ := h N
    unfold PNP.NearMaxCircuitAndLinearBounds.NearMaxB2HardAt at hnot
    push Not at hnot
    exact ⟨n, hn, (hasB2Size_iff_isCircuitSizeAtMost L n (2 ^ n / (c * n))).mp hnot⟩
  · obtain ⟨n, hn, hsz⟩ := h N
    refine ⟨n, hn, fun hhard => hhard ?_⟩
    exact (hasB2Size_iff_isCircuitSizeAtMost L n (2 ^ n / (c * n))).mpr hsz

/-- **Bridge 1 (`lutz92_nearMaxB2_bridge`):**
Connects Lutz's `pspace`-measure-zero theorem for `i.o.-SIZE((1/c)·2^n/n)` (`c ≥ 4`) directly to
`PNP.NearMaxCircuitAndLinearBounds.NearMaxB2HardAt`, `b2_shannon_near_max_slice`, and
`exp_gap_over_linear_barrier`. -/
theorem lutz92_nearMaxB2_bridge :
    (∀ c : Nat, 4 ≤ c →
      HasPSPACEMeasureZero
        { L : Lang | ∀ N : Nat, ∃ n : Nat, N ≤ n ∧
          ¬ PNP.NearMaxCircuitAndLinearBounds.NearMaxB2HardAt L c n } ∧
      HasPSPACEMeasureOneIn InESPACE
        { L : Lang | ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
          PNP.NearMaxCircuitAndLinearBounds.NearMaxB2HardAt L c n }) ∧
    (∀ c n : Nat, 4 ≤ c → 5 ≤ n →
      PNP.NearMaxCircuitAndLinearBounds.NearMaxB2HardAt aeHardExpSpaceLang c n) ∧
    (∀ n G : Nat, 2 ≤ n → G ≤ 2 ^ n / (8 * n) →
      ¬ PNP.NearMaxCircuitAndLinearBounds.HasB2Size
        (PNP.ConstructiveKarpLipton.evalTable n
          (PNP.NearMaxCircuitAndLinearBounds.firstHardB2Table n G)) n G) ∧
    (∀ kStep b₀ : Nat, ∃ N₀ : Nat, 2 ≤ N₀ ∧ ∀ n : Nat, N₀ ≤ n →
      kStep * n + b₀ < 2 ^ n / (8 * n)) := by
  refine ⟨fun c hc => ?_, fun c n hc hn => ?_,
    fun n G hn hG => PNP.NearMaxCircuitAndLinearBounds.b2_shannon_near_max_slice hn hG,
    PNP.NearMaxCircuitAndLinearBounds.exp_gap_over_linear_barrier⟩
  · have hq : 0 < c := by omega
    have hpq : 4 * 1 ≤ c := by omega
    have hzero : HasPSPACEMeasureZero (IOSizeClass (fun n => (1 * 2 ^ n) / (c * n))) :=
      hasPSPACEMeasureZero_ioSize_quarterRatio hq hpq
    have heq_io : { L : Lang | ∀ N : Nat, ∃ n : Nat, N ≤ n ∧
        ¬ PNP.NearMaxCircuitAndLinearBounds.NearMaxB2HardAt L c n } =
        IOSizeClass (fun n => (1 * 2 ^ n) / (c * n)) := by
      ext L; simp only [Set.mem_ofPred_eq, Nat.one_mul]; exact io_not_nearMaxB2HardAt_iff L c
    have heq_ae : { L : Lang | ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
        PNP.NearMaxCircuitAndLinearBounds.NearMaxB2HardAt L c n } =
        AEHardClass (fun n => (1 * 2 ^ n) / (c * n)) := by
      ext L
      simp only [Set.mem_ofPred_eq, AEHardClass, Nat.one_mul,
        PNP.NearMaxCircuitAndLinearBounds.NearMaxB2HardAt, hasB2Size_iff_isCircuitSizeAtMost]
    rw [heq_io, heq_ae]
    exact ⟨hzero, hasPSPACEMeasureOneIn_espace_aeHard hq hpq⟩
  · intro hhas
    have hsz := (hasB2Size_iff_isCircuitSizeAtMost aeHardExpSpaceLang n (2 ^ n / (c * n))).mp hhas
    have hmono : 2 ^ n / (c * n) ≤ 2 ^ n / (4 * n) :=
      Nat.div_le_div_left (Nat.mul_le_mul_right n hc) (by omega)
    exact aeHardExpSpaceLang_hard_all_ge_five n hn (isCircuitSizeAtMost_mono hmono hsz)

/-! ## Section 2: Bridge 2 — `PNP.NaturalProofsBarrier` -/

/-- Truth-table hardness property accepting every `n`-input truth table outside
`CircuitSizeSlice n (s n)`. -/
def lutzHardTruthTableProp (s : Nat → Nat) : PNP.NaturalProofsBarrier.TruthTableProperty :=
  fun n T => !(CircuitSizeSlice n (s n)).contains T

private theorem list_filter_compl_length {α : Type} (p : α → Bool) :
    ∀ xs : List α, (xs.filter fun x => !p x).length + (xs.filter p).length = xs.length
  | [] => rfl
  | x :: xs => by
      have ih := list_filter_compl_length p xs
      simp only [List.filter_cons, List.length_cons]
      cases p x <;> simp <;> omega

private theorem filter_contains_length_le {α : Type} [DecidableEq α] [BEq α] [LawfulBEq α]
    (ys : List α) : ∀ xs : List α, xs.Nodup → (xs.filter fun x => ys.contains x).length ≤ ys.length := by
  intro xs hnd
  have hsub : (xs.filter fun x => ys.contains x).toFinset ⊆ ys.toFinset := by
    intro x hx
    rw [List.mem_toFinset] at hx ⊢
    simp only [List.mem_filter, List.contains_eq_mem, decide_eq_true_eq] at hx
    exact hx.2
  have hnd' : (xs.filter fun x => ys.contains x).Nodup := hnd.filter _
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd'] at hcard
  exact le_trans hcard (List.toFinset_card_le ys)

/-- From `lutz92_shannon_tail_decay`, the hard-function property `lutzHardTruthTableProp` for any
threshold `(p / q) · 2 ^ n / n` (`p / q ≤ 1 / 4`) achieves uniform density `≥ 1 / 2` (in fact
`≥ 1 - 2 ^ (-2 ^ (n - 2))`) on every slice `n ≥ 5`. -/
theorem lutzHardTruthTableProp_large_ge_five {p q n : Nat}
    (hq : 0 < q) (hpq : 4 * p ≤ q) (hn : 5 ≤ n) :
    2 ^ (2 ^ n) ≤ 2 * PNP.NaturalProofsBarrier.uniformHits
      (lutzHardTruthTableProp (fun k => (p * 2 ^ k) / (q * k))) n := by
  set s := (p * 2 ^ n) / (q * n)
  have hdecay := lutz92_shannon_tail_decay hq hpq hn (le_refl s)
  have hsum := list_filter_compl_length (fun T => (CircuitSizeSlice n s).contains T)
    (PNP.NaturalProofsBarrier.allTruthTables n)
  have htot : (PNP.NaturalProofsBarrier.allTruthTables n).length = 2 ^ (2 ^ n) :=
    PNP.NaturalProofsBarrier.allTruthTables_length n
  have hle : ((PNP.NaturalProofsBarrier.allTruthTables n).filter
      fun T => (CircuitSizeSlice n s).contains T).length ≤ (CircuitSizeSlice n s).length :=
    filter_contains_length_le (CircuitSizeSlice n s) _
      (PNP.NaturalProofsBarrier.allTruthTables_nodup n)
  have h256 : 2 ≤ 2 ^ (2 ^ (n - 2)) := by
    have h1 : 1 ≤ 2 ^ (n - 2) := Nat.one_le_two_pow
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (2 ^ (n - 2)) := Nat.pow_le_pow_right (by omega) h1
  have hhalf : (CircuitSizeSlice n s).length * 2 ≤ 2 ^ (2 ^ n) :=
    le_trans (Nat.mul_le_mul_left _ h256) hdecay.1
  have hunif : PNP.NaturalProofsBarrier.uniformHits
      (lutzHardTruthTableProp (fun k => (p * 2 ^ k) / (q * k))) n =
      ((PNP.NaturalProofsBarrier.allTruthTables n).filter
        fun T => !(CircuitSizeSlice n s).contains T).length := rfl
  rw [hunif]
  omega

/-- **Bridge 2 (`lutz92_natural_proofs_bridge`):**
Unites Lutz's high-density Shannon largeness (`2 * uniformHits ≥ 2^(2^n)` for `n ≥ 5`, matching
`pspace`-measure `1`) with Razborov–Rudich's barrier (`razborov_rudich_natural_proofs_barrier`)
and `firstHardTable`'s anti-large evasion (`firstHardTable_useful_yet_anti_large`). -/
theorem lutz92_natural_proofs_bridge :
    (∀ {p q n : Nat}, 0 < q → 4 * p ≤ q → 5 ≤ n →
      2 ^ (2 ^ n) ≤ 2 * PNP.NaturalProofsBarrier.uniformHits
        (lutzHardTruthTableProp (fun k => (p * 2 ^ k) / (q * k))) n) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
      PNP.NaturalProofsBarrier.UsefulAgainstBitSize
        (PNP.NaturalProofsBarrier.isFirstHardProp S) S ∧
      (∀ n : Nat, S n + 1 ≤ 2 ^ n →
        PNP.NaturalProofsBarrier.uniformHits
          (PNP.NaturalProofsBarrier.isFirstHardProp S) n = 1)) :=
  ⟨fun hq hpq hn => lutzHardTruthTableProp_large_ge_five hq hpq hn,
   fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
   fun S hS => let h := PNP.NaturalProofsBarrier.firstHardTable_useful_yet_anti_large S hS
     ⟨h.1, h.2.1⟩⟩

/-! ## Section 3: Bridge 3 — `PNP.ConstructiveKarpLipton` -/

/-- **Bridge 3 (`lutz92_constructive_karp_lipton_bridge`):**
Connects Lutz's `μ_{pspace}(i.o.-P/poly) = 0`, `μ_{pspace}(a.e.-hard | ESPACE) = 1`, and explicit
`aeHardExpSpaceLang ∈ InESPACE \ IOPPolyClass` with `ConstructiveKarpLipton.diagonalHardLang`
(`diagonalHardLang_not_inPPoly`, `diagonalHardLang_hard_at_every_length`) and the constructive
Karp–Lipton collapse (`inPPoly_satWord_imp_pi2_iff_sigma2`). -/
theorem lutz92_constructive_karp_lipton_bridge :
    HasPSPACEMeasureZero IOPPolyClass ∧
    (aeHardExpSpaceLang ∈ InESPACE ∧ aeHardExpSpaceLang ∉ IOPPolyClass) ∧
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    (∀ (n : Nat) (C : PNP.OracleCircuit.Circuit),
      (PNP.OracleCircuit.encode C).length < 2 ^ n →
      ¬ PNP.ConstructiveKarpLipton.ComputesSlice C PNP.ConstructiveKarpLipton.diagonalHardLang n) ∧
    (PNP.ConstructiveKarpLipton.InPPoly PNP.SATCertificate.satWord →
      ∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : PNP.FiniteSearch.Formula (n₁ + n₂)),
        PNP.ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
          ∃ Cs : List PNP.OracleCircuit.Circuit,
            Cs.length = (PNP.SATCertificate.encodeFormula φ).length + 1 ∧
            (∀ (m : Nat) (hm : m < Cs.length),
              (PNP.OracleCircuit.encode (Cs[m]'hm)).length ≤ c * (m + 1) ^ k) ∧
            ∀ (u : Word) (hu : u.length = n₁),
              (PNP.ConstructiveKarpLipton.restrictMany φ u hu).eval
                (fun i => PNP.OracleCircuit.lookup
                  (PNP.ConstructiveKarpLipton.circuitSelfReduce Cs
                    (PNP.ConstructiveKarpLipton.restrictMany φ u hu)) i) = true) :=
  ⟨hasPSPACEMeasureZero_ioPPoly,
   ⟨aeHardExpSpaceLang_inESPACE, aeHardExpSpaceLang_not_ioPPoly⟩,
   PNP.ConstructiveKarpLipton.diagonalHardLang_not_inPPoly,
   PNP.ConstructiveKarpLipton.diagonalHardLang_hard_at_every_length,
   PNP.ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2⟩

/-! ## Section 4: Bridge 4 — `PNP.FiniteAutomata` (`REG ⊆ SIZE(O(n)) ⊆ i.o.-P/poly`) -/

/-- Build transition-indicator wires contributing to target state `q'` at input bit `varIdx` from
previous one-hot state wires `prevWires`. -/
def buildDFATransTerms {m : Nat} (step : Fin m → Bool → Fin m) (varIdx : Nat)
    (prevWires : List Nat) (q' : Fin m) : List (Fin m) → Nat → List PureGate × List Nat
  | [], _ => ([], [])
  | q :: qs, nw =>
      let w := prevWires.getD q.val 0
      match decide (step q false = q'), decide (step q true = q') with
      | true, true =>
          let r := buildDFATransTerms step varIdx prevWires q' qs nw
          (r.1, w :: r.2)
      | true, false =>
          let r := buildDFATransTerms step varIdx prevWires q' qs (nw + 1)
          (⟨2, varIdx, w⟩ :: r.1, nw :: r.2)
      | false, true =>
          let r := buildDFATransTerms step varIdx prevWires q' qs (nw + 1)
          (⟨8, varIdx, w⟩ :: r.1, nw :: r.2)
      | false, false =>
          buildDFATransTerms step varIdx prevWires q' qs nw

private theorem buildDFATransTerms_size_le {m : Nat} (step : Fin m → Bool → Fin m) (varIdx : Nat)
    (prevWires : List Nat) (q' : Fin m) :
    ∀ (qs : List (Fin m)) (nw : Nat),
      (buildDFATransTerms step varIdx prevWires q' qs nw).1.length ≤ qs.length ∧
      (buildDFATransTerms step varIdx prevWires q' qs nw).2.length ≤ qs.length
  | [], _ => by simp [buildDFATransTerms]
  | q :: qs, nw => by
      dsimp only [buildDFATransTerms]
      cases decide (step q false = q') <;> cases decide (step q true = q')
      · obtain ⟨h1, h2⟩ := buildDFATransTerms_size_le step varIdx prevWires q' qs nw
        exact ⟨by simp only [List.length_cons]; omega, by simp only [List.length_cons]; omega⟩
      · obtain ⟨h1, h2⟩ := buildDFATransTerms_size_le step varIdx prevWires q' qs (nw + 1)
        exact ⟨by simp; omega, by simp; omega⟩
      · obtain ⟨h1, h2⟩ := buildDFATransTerms_size_le step varIdx prevWires q' qs (nw + 1)
        exact ⟨by simp; omega, by simp; omega⟩
      · obtain ⟨h1, h2⟩ := buildDFATransTerms_size_le step varIdx prevWires q' qs nw
        exact ⟨by simp only [List.length_cons]; omega, by simp; omega⟩

private theorem buildDFATransTerms_wf {m : Nat} (step : Fin m → Bool → Fin m) (varIdx : Nat)
    (prevWires : List Nat) (q' : Fin m) :
    ∀ (qs : List (Fin m)) (nw : Nat),
      varIdx < nw → (∀ q ∈ qs, prevWires.getD q.val 0 < nw) →
      let r := buildDFATransTerms step varIdx prevWires q' qs nw
      (∀ (j : Nat) (hj : j < r.1.length),
        let g := r.1[j]'hj; g.op < 16 ∧ g.lhs < nw + j ∧ g.rhs < nw + j) ∧
      (∀ w ∈ r.2, w < nw + r.1.length)
  | [], nw, _, _ => by
      dsimp only [buildDFATransTerms]
      exact ⟨fun j hj => by simp at hj, fun w hw => by simp at hw⟩
  | q :: qs, nw, hv, hpw => by
      dsimp only [buildDFATransTerms]
      have hqw : prevWires.getD q.val 0 < nw := hpw q (List.mem_cons_self ..)
      have hqsw : ∀ u ∈ qs, prevWires.getD u.val 0 < nw :=
        fun u hu => hpw u (List.mem_cons_of_mem q hu)
      cases decide (step q false = q') <;> cases decide (step q true = q')
      · exact buildDFATransTerms_wf step varIdx prevWires q' qs nw hv hqsw
      · obtain ⟨hwf, hmem⟩ := buildDFATransTerms_wf step varIdx prevWires q' qs (nw + 1)
          (by omega) (fun u hu => by have := hqsw u hu; omega)
        refine ⟨fun j hj => ?_, fun w hw => ?_⟩
        · cases j with
          | zero =>
              simp only [List.getElem_cons_zero]
              exact ⟨by decide, by omega, by omega⟩
          | succ j' =>
              have hj' : j' < (buildDFATransTerms step varIdx prevWires q' qs (nw + 1)).1.length := by
                simp at hj; omega
              simp only [List.getElem_cons_succ]
              have ⟨hop, hl, hr⟩ := hwf j' hj'
              exact ⟨hop, by omega, by omega⟩
        · simp only [List.mem_cons, List.length_cons] at hw ⊢
          rcases hw with rfl | hw'
          · omega
          · have := hmem w hw'; omega
      · obtain ⟨hwf, hmem⟩ := buildDFATransTerms_wf step varIdx prevWires q' qs (nw + 1)
          (by omega) (fun u hu => by have := hqsw u hu; omega)
        refine ⟨fun j hj => ?_, fun w hw => ?_⟩
        · cases j with
          | zero =>
              simp only [List.getElem_cons_zero]
              exact ⟨by decide, by omega, by omega⟩
          | succ j' =>
              have hj' : j' < (buildDFATransTerms step varIdx prevWires q' qs (nw + 1)).1.length := by
                simp at hj; omega
              simp only [List.getElem_cons_succ]
              have ⟨hop, hl, hr⟩ := hwf j' hj'
              exact ⟨hop, by omega, by omega⟩
        · simp only [List.mem_cons, List.length_cons] at hw ⊢
          rcases hw with rfl | hw'
          · omega
          · have := hmem w hw'; omega
      · obtain ⟨hwf, hmem⟩ := buildDFATransTerms_wf step varIdx prevWires q' qs nw hv hqsw
        refine ⟨hwf, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hw'
        · omega
        · exact hmem w hw'

private theorem list_any_congr_atlas {α : Type} {xs : List α} {p q : α → Bool}
    (h : ∀ x ∈ xs, p x = q x) : xs.any p = xs.any q := by
  induction xs with
  | nil => rfl
  | cons x xs' ih =>
      simp only [List.any_cons, h x (List.mem_cons_self ..),
        ih (fun u hu => h u (List.mem_cons_of_mem x hu))]

private theorem buildDFATransTerms_eval {m : Nat} (step : Fin m → Bool → Fin m) (varIdx : Nat)
    (prevWires : List Nat) (q' : Fin m) :
    ∀ (qs : List (Fin m)) (vals : Word),
      varIdx < vals.length → (∀ q ∈ qs, prevWires.getD q.val 0 < vals.length) →
      let r := buildDFATransTerms step varIdx prevWires q' qs vals.length
      let out := evalPureGates r.1 vals
      out.length = vals.length + r.1.length ∧
      r.2.any (fun w => out.getD w false) =
        qs.any (fun q => vals.getD (prevWires.getD q.val 0) false &&
          decide (step q (vals.getD varIdx false) = q'))
  | [], vals, _, _ => by simp [buildDFATransTerms, evalPureGates]
  | q :: qs, vals, hv, hpw => by
      dsimp only [buildDFATransTerms]
      have hqw : prevWires.getD q.val 0 < vals.length := hpw q (List.mem_cons_self ..)
      have hqsw : ∀ u ∈ qs, prevWires.getD u.val 0 < vals.length :=
        fun u hu => hpw u (List.mem_cons_of_mem q hu)
      cases hb0 : decide (step q false = q') <;> cases hb1 : decide (step q true = q')
      · obtain ⟨hlen, hev⟩ := buildDFATransTerms_eval step varIdx prevWires q' qs vals hv hqsw
        refine ⟨hlen, ?_⟩
        rw [hev]
        have hfalse : decide (step q (vals.getD varIdx false) = q') = false := by
          cases vals.getD varIdx false <;> simp [hb0, hb1]
        simp only [List.any_cons, hfalse, Bool.and_false, Bool.false_or]
      · set vnew := evalPureOp 8 (vals.getD varIdx false) (vals.getD (prevWires.getD q.val 0) false)
        set vals1 := vals ++ [vnew]
        have hlen1 : vals1.length = vals.length + 1 := by simp [vals1]
        have hpw1 : ∀ u ∈ qs, prevWires.getD u.val 0 < vals1.length :=
          fun u hu => by have := hqsw u hu; omega
        obtain ⟨hlen, hev⟩ := buildDFATransTerms_eval step varIdx prevWires q' qs vals1 (by omega) hpw1
        rw [hlen1] at hlen hev
        simp only [evalPureGates, List.any_cons, List.length_cons]
        refine ⟨by dsimp only [vals1, vnew] at hlen; omega, ?_⟩
        have hhead : (evalPureGates (buildDFATransTerms step varIdx prevWires q' qs (vals.length + 1)).1 vals1).getD
            vals.length false = vnew := by
          rw [evalPureGates_getD_prefix _ vals1 (by omega)]
          simp [vals1, List.getD_eq_getElem?_getD]
        change ((evalPureGates (buildDFATransTerms step varIdx prevWires q' qs (vals.length + 1)).1 vals1).getD
            vals.length false || _) = _
        rw [hhead, hev]
        have hcongr : qs.any (fun u => vals1.getD (prevWires.getD u.val 0) false &&
              decide (step u (vals1.getD varIdx false) = q')) =
            qs.any (fun u => vals.getD (prevWires.getD u.val 0) false &&
              decide (step u (vals.getD varIdx false) = q')) := by
          apply list_any_congr_atlas
          intro u hu
          have huw := hqsw u hu
          have h1 : vals1.getD (prevWires.getD u.val 0) false = vals.getD (prevWires.getD u.val 0) false := by
            set idx := prevWires.getD u.val 0
            dsimp only [vals1]
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left huw]
          have h2 : vals1.getD varIdx false = vals.getD varIdx false := by
            dsimp only [vals1]
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hv]
          rw [h1, h2]
        rw [hcongr]
        congr 1
        dsimp only [vnew]
        cases hbit : vals.getD varIdx false <;>
          cases vals.getD (prevWires.getD q.val 0) false
        · simp only [hb0, Bool.false_and]; decide
        · simp only [hb0, Bool.true_and]; decide
        · simp only [hb1, Bool.false_and]; decide
        · simp only [hb1, Bool.true_and]; decide
      · set vnew := evalPureOp 2 (vals.getD varIdx false) (vals.getD (prevWires.getD q.val 0) false)
        set vals1 := vals ++ [vnew]
        have hlen1 : vals1.length = vals.length + 1 := by simp [vals1]
        have hpw1 : ∀ u ∈ qs, prevWires.getD u.val 0 < vals1.length :=
          fun u hu => by have := hqsw u hu; omega
        obtain ⟨hlen, hev⟩ := buildDFATransTerms_eval step varIdx prevWires q' qs vals1 (by omega) hpw1
        rw [hlen1] at hlen hev
        simp only [evalPureGates, List.any_cons, List.length_cons]
        refine ⟨by dsimp only [vals1, vnew] at hlen; omega, ?_⟩
        have hhead : (evalPureGates (buildDFATransTerms step varIdx prevWires q' qs (vals.length + 1)).1 vals1).getD
            vals.length false = vnew := by
          rw [evalPureGates_getD_prefix _ vals1 (by omega)]
          simp [vals1, List.getD_eq_getElem?_getD]
        change ((evalPureGates (buildDFATransTerms step varIdx prevWires q' qs (vals.length + 1)).1 vals1).getD
            vals.length false || _) = _
        rw [hhead, hev]
        have hcongr : qs.any (fun u => vals1.getD (prevWires.getD u.val 0) false &&
              decide (step u (vals1.getD varIdx false) = q')) =
            qs.any (fun u => vals.getD (prevWires.getD u.val 0) false &&
              decide (step u (vals.getD varIdx false) = q')) := by
          apply list_any_congr_atlas
          intro u hu
          have huw := hqsw u hu
          have h1 : vals1.getD (prevWires.getD u.val 0) false = vals.getD (prevWires.getD u.val 0) false := by
            set idx := prevWires.getD u.val 0
            dsimp only [vals1]
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left huw]
          have h2 : vals1.getD varIdx false = vals.getD varIdx false := by
            dsimp only [vals1]
            rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hv]
          rw [h1, h2]
        rw [hcongr]
        congr 1
        dsimp only [vnew]
        cases hbit : vals.getD varIdx false <;>
          cases vals.getD (prevWires.getD q.val 0) false
        · simp only [hb0, Bool.false_and]; decide
        · simp only [hb0, Bool.true_and]; decide
        · simp only [hb1, Bool.false_and]; decide
        · simp only [hb1, Bool.true_and]; decide
      · obtain ⟨hlen, hev⟩ := buildDFATransTerms_eval step varIdx prevWires q' qs vals hv hqsw
        refine ⟨hlen, ?_⟩
        simp only [List.any_cons]
        rw [evalPureGates_getD_prefix _ vals hqw, hev]
        congr 1
        cases vals.getD varIdx false <;> simp [hb0, hb1]

private theorem buildOrChain_len_le (ws : List Nat) (nw : Nat) :
    (buildOrChain ws nw).1.length ≤ ws.length + 1 := by
  match ws with
  | [] => simp [buildOrChain]
  | [_] => simp [buildOrChain]
  | _ :: _ :: ws =>
      rw [buildOrChain]
      simp only [List.length_cons]
      have ih := buildOrChain_len_le (nw :: ws) (nw + 1)
      simp only [List.length_cons] at ih
      omega
termination_by ws.length

/-- Build the complete next-state one-hot wire vector for target states `targets : List (Fin m)`. -/
def buildDFANextStates {m : Nat} (step : Fin m → Bool → Fin m) (varIdx : Nat)
    (prevWires : List Nat) : List (Fin m) → Nat → List PureGate × List Nat
  | [], _ => ([], [])
  | q' :: rest, nw =>
      let rT := buildDFATransTerms step varIdx prevWires q' (List.finRange m) nw
      let rO := buildOrChain rT.2 (nw + rT.1.length)
      let nw1 := nw + rT.1.length + rO.1.length
      let rR := buildDFANextStates step varIdx prevWires rest nw1
      (rT.1 ++ rO.1 ++ rR.1, rO.2 :: rR.2)

private theorem buildDFANextStates_size_le {m : Nat} (step : Fin m → Bool → Fin m) (varIdx : Nat)
    (prevWires : List Nat) :
    ∀ (targets : List (Fin m)) (nw : Nat),
      (buildDFANextStates step varIdx prevWires targets nw).1.length ≤
        targets.length * (2 * m + 1) ∧
      (buildDFANextStates step varIdx prevWires targets nw).2.length = targets.length
  | [], _ => by simp [buildDFANextStates]
  | q' :: rest, nw => by
      dsimp only [buildDFANextStates]
      set rT := buildDFATransTerms step varIdx prevWires q' (List.finRange m) nw
      set rO := buildOrChain rT.2 (nw + rT.1.length)
      have hresT := buildDFATransTerms_size_le step varIdx prevWires q' (List.finRange m) nw
      have hT1 : rT.1.length ≤ m := by simpa [rT, List.length_finRange] using hresT.1
      have hT2 : rT.2.length ≤ m := by simpa [rT, List.length_finRange] using hresT.2
      have hO : rO.1.length ≤ rT.2.length + 1 := buildOrChain_len_le rT.2 (nw + rT.1.length)
      obtain ⟨hR1, hR2⟩ := buildDFANextStates_size_le step varIdx prevWires rest
        (nw + rT.1.length + rO.1.length)
      refine ⟨?_, by simp [hR2]⟩
      simp only [List.length_append, List.length_cons]
      have hmul : (rest.length + 1) * (2 * m + 1) = rest.length * (2 * m + 1) + (2 * m + 1) := by ring
      omega

private theorem buildOrChain_wf_aux (n : Nat) (ws : List Nat) (nw : Nat)
    (hn : 0 < n) (hnw : n ≤ nw) (hws : ∀ w ∈ ws, w < nw) :
    let r := buildOrChain ws nw
    (∀ (j : Nat) (hj : j < r.1.length),
      let g := r.1[j]'hj; g.op < 16 ∧ g.lhs < nw + j ∧ g.rhs < nw + j) ∧
    r.2 < nw + r.1.length := by
  match ws with
  | [] =>
      dsimp only
      unfold buildOrChain
      refine ⟨fun j hj => ?_, by simp⟩
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0
      simp only [List.getElem_cons_zero]
      exact ⟨by decide, by omega, by omega⟩
  | [w] =>
      dsimp only
      unfold buildOrChain
      exact ⟨fun j hj => by simp at hj, by simpa using hws w (List.mem_cons_self ..)⟩
  | w₁ :: w₂ :: ws =>
      dsimp only
      unfold buildOrChain
      have hw1 : w₁ < nw := hws w₁ (List.mem_cons_self ..)
      have hw2 : w₂ < nw := hws w₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hws' : ∀ u ∈ nw :: ws, u < nw + 1 := by
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · omega
        · have := hws u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu')); omega
      obtain ⟨hwf, hout⟩ := buildOrChain_wf_aux n (nw :: ws) (nw + 1) hn (by omega) hws'
      refine ⟨fun j hj => ?_, by simp only [List.length_cons]; omega⟩
      cases j with
      | zero =>
          simp only [List.getElem_cons_zero]
          exact ⟨by decide, by omega, by omega⟩
      | succ j' =>
          have hj' : j' < (buildOrChain (nw :: ws) (nw + 1)).1.length := by simp at hj; omega
          simp only [List.getElem_cons_succ]
          have ⟨hop, hl, hr⟩ := hwf j' hj'
          exact ⟨hop, by omega, by omega⟩
termination_by ws.length

private theorem buildOrChain_eval_aux (n : Nat) (ws : List Nat) (vals : Word)
    (hn : 0 < n) (hvn : n ≤ vals.length) (hws : ∀ w ∈ ws, w < vals.length) :
    let r := buildOrChain ws vals.length
    (evalPureGates r.1 vals).getD r.2 false = ws.any (fun w => vals.getD w false) := by
  match ws with
  | [] =>
      dsimp only
      unfold buildOrChain
      simp only [evalPureGates, List.any_nil]
      set v0 := evalPureOp 0 (vals.getD 0 false) (vals.getD 0 false)
      have hget : (vals ++ [v0]).getD vals.length false = v0 := by
        simp [List.getD_eq_getElem?_getD]
      rw [hget]
      dsimp only [v0]
      cases vals.getD 0 false <;> decide
  | [w] =>
      dsimp only
      unfold buildOrChain
      simp [evalPureGates]
  | w₁ :: w₂ :: ws =>
      dsimp only
      unfold buildOrChain
      have hw1 : w₁ < vals.length := hws w₁ (List.mem_cons_self ..)
      have hw2 : w₂ < vals.length := hws w₂ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      set vnew := evalPureOp 14 (vals.getD w₁ false) (vals.getD w₂ false)
      set vals' := vals ++ [vnew]
      have hlen' : vals'.length = vals.length + 1 := by simp [vals']
      have hws' : ∀ u ∈ vals.length :: ws, u < vals'.length := by
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu'
        · omega
        · have := hws u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu')); omega
      simp only [evalPureGates]
      have ih := buildOrChain_eval_aux n (vals.length :: ws) vals' hn (by omega) hws'
      rw [hlen'] at ih
      rw [ih]
      simp only [List.any_cons]
      have hnew : vals'.getD vals.length false = (vals.getD w₁ false || vals.getD w₂ false) := by
        have hget : vals'.getD vals.length false = vnew := by simp [vals', List.getD_eq_getElem?_getD]
        rw [hget]; dsimp only [vnew]
        cases vals.getD w₁ false <;> cases vals.getD w₂ false <;> decide
      have hrest : ws.any (fun w => vals'.getD w false) = ws.any (fun w => vals.getD w false) := by
        have haux : ∀ (xs : List Nat), (∀ u ∈ xs, u < vals.length) →
            xs.any (fun w => vals'.getD w false) = xs.any (fun w => vals.getD w false) := by
          intro xs
          induction xs with
          | nil => intro _; rfl
          | cons u us ihu =>
              intro hus
              have hu_lt := hus u (List.mem_cons_self ..)
              have hu_eq : vals'.getD u false = vals.getD u false := by
                simp [vals', List.getD_eq_getElem?_getD, List.getElem?_append_left hu_lt]
              simp only [List.any_cons, hu_eq, ihu (fun v hv => hus v (List.mem_cons_of_mem u hv))]
        exact haux ws (fun u hu => hws u (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu)))
      rw [hnew, hrest, Bool.or_assoc]
termination_by ws.length

private theorem gates_concat_wf (g1 g2 : List PureGate) (base : Nat)
    (h1 : ∀ (j : Nat) (hj : j < g1.length),
      let g := g1[j]'hj; g.op < 16 ∧ g.lhs < base + j ∧ g.rhs < base + j)
    (h2 : ∀ (j : Nat) (hj : j < g2.length),
      let g := g2[j]'hj; g.op < 16 ∧ g.lhs < base + g1.length + j ∧ g.rhs < base + g1.length + j) :
    ∀ (j : Nat) (hj : j < (g1 ++ g2).length),
      let g := GetElem.getElem (g1 ++ g2) j hj; g.op < 16 ∧ g.lhs < base + j ∧ g.rhs < base + j := by
  intro j hj
  by_cases hj1 : j < g1.length
  · rw [List.getElem_append_left hj1]; exact h1 j hj1
  · rw [List.getElem_append_right (by omega)]
    have hj2 : j - g1.length < g2.length := by simp at hj; omega
    have ⟨hop, hl, hr⟩ := h2 (j - g1.length) hj2
    exact ⟨hop, by omega, by omega⟩

private theorem buildDFANextStates_wf (n : Nat) {m : Nat} (step : Fin m → Bool → Fin m)
    (varIdx : Nat) (prevWires : List Nat) (hn : 0 < n) :
    ∀ (targets : List (Fin m)) (nw : Nat),
      n ≤ nw → varIdx < nw → (∀ q : Fin m, prevWires.getD q.val 0 < nw) →
      let r := buildDFANextStates step varIdx prevWires targets nw
      (∀ (j : Nat) (hj : j < r.1.length),
        let g := r.1[j]'hj; g.op < 16 ∧ g.lhs < nw + j ∧ g.rhs < nw + j) ∧
      (∀ w ∈ r.2, w < nw + r.1.length)
  | [], _, _, _, _ => by
      dsimp only [buildDFANextStates]
      exact ⟨fun j hj => by simp at hj, fun w hw => by simp at hw⟩
  | q' :: rest, nw, hnw, hv, hpw => by
      dsimp only [buildDFANextStates]
      set rT := buildDFATransTerms step varIdx prevWires q' (List.finRange m) nw
      set rO := buildOrChain rT.2 (nw + rT.1.length)
      set rR := buildDFANextStates step varIdx prevWires rest (nw + rT.1.length + rO.1.length)
      have hresT := buildDFATransTerms_wf step varIdx prevWires q' (List.finRange m) nw hv
        (fun q _ => hpw q)
      obtain ⟨hwfT, hmemT⟩ :
          (∀ (j : Nat) (hj : j < rT.1.length),
            let g := rT.1[j]'hj; g.op < 16 ∧ g.lhs < nw + j ∧ g.rhs < nw + j) ∧
          (∀ w ∈ rT.2, w < nw + rT.1.length) := hresT
      have hresO := buildOrChain_wf_aux n rT.2 (nw + rT.1.length) hn (by omega) hmemT
      obtain ⟨hwfO, houtO⟩ :
          (∀ (j : Nat) (hj : j < rO.1.length),
            let g := rO.1[j]'hj
            g.op < 16 ∧ g.lhs < nw + rT.1.length + j ∧ g.rhs < nw + rT.1.length + j) ∧
          rO.2 < nw + rT.1.length + rO.1.length := hresO
      have hresR := buildDFANextStates_wf n step varIdx prevWires hn rest
        (nw + rT.1.length + rO.1.length) (by omega) (by omega) (fun q => by have := hpw q; omega)
      obtain ⟨hwfR, hmemR⟩ :
          (∀ (j : Nat) (hj : j < rR.1.length),
            let g := rR.1[j]'hj
            g.op < 16 ∧ g.lhs < nw + rT.1.length + rO.1.length + j ∧
              g.rhs < nw + rT.1.length + rO.1.length + j) ∧
          (∀ w ∈ rR.2, w < nw + rT.1.length + rO.1.length + rR.1.length) := hresR
      have h12 := gates_concat_wf rT.1 rO.1 nw hwfT hwfO
      have h123 := gates_concat_wf (rT.1 ++ rO.1) rR.1 nw h12
        (by simpa [List.length_append, Nat.add_assoc] using hwfR)
      refine ⟨h123, fun w hw => ?_⟩
      simp only [List.length_append, List.mem_cons] at hw ⊢
      rcases hw with rfl | hw'
      · omega
      · have := hmemR w hw'; omega

private theorem buildDFANextStates_eval (n : Nat) {m : Nat} (step : Fin m → Bool → Fin m)
    (varIdx : Nat) (prevWires : List Nat) (hn : 0 < n) :
    ∀ (targets : List (Fin m)) (vals : Word),
      n ≤ vals.length → varIdx < vals.length → (∀ q : Fin m, prevWires.getD q.val 0 < vals.length) →
      let r := buildDFANextStates step varIdx prevWires targets vals.length
      let out := evalPureGates r.1 vals
      ∀ (j : Nat) (hj : j < targets.length) (hj' : j < r.2.length),
        out.getD (r.2[j]'hj') false =
          (List.finRange m).any (fun q => vals.getD (prevWires.getD q.val 0) false &&
            decide (step q (vals.getD varIdx false) = targets[j]'hj))
  | [], _, _, _, _ => fun j hj => by simp at hj
  | q' :: rest, vals, hvn, hv, hpw => by
      dsimp only [buildDFANextStates]
      set rT := buildDFATransTerms step varIdx prevWires q' (List.finRange m) vals.length
      set rO := buildOrChain rT.2 (vals.length + rT.1.length)
      set valsT := evalPureGates rT.1 vals
      set valsO := evalPureGates rO.1 valsT
      have hresTe := buildDFATransTerms_eval step varIdx prevWires q' (List.finRange m) vals hv
        (fun q _ => hpw q)
      have hlenT : valsT.length = vals.length + rT.1.length := hresTe.1
      have hevT : rT.2.any (fun w => valsT.getD w false) =
          (List.finRange m).any (fun q => vals.getD (prevWires.getD q.val 0) false &&
            decide (step q (vals.getD varIdx false) = q')) := hresTe.2
      have hmemT : ∀ w ∈ rT.2, w < vals.length + rT.1.length :=
        (buildDFATransTerms_wf step varIdx prevWires q' (List.finRange m) vals.length hv
          (fun q _ => hpw q)).2
      have houtO : rO.2 < vals.length + rT.1.length + rO.1.length :=
        (buildOrChain_wf_aux n rT.2 (vals.length + rT.1.length) hn (by omega) hmemT).2
      have hlenO : valsO.length = vals.length + rT.1.length + rO.1.length := by
        simp [valsO, evalPureGates_length, hlenT]
      have hevO := buildOrChain_eval_aux n rT.2 valsT hn (by omega)
        (fun w hw => by rw [hlenT]; exact hmemT w hw)
      have hevO' : valsO.getD rO.2 false = rT.2.any (fun w => valsT.getD w false) := by
        simpa only [valsO, rO, hlenT] using hevO
      have hprefO : ∀ i < vals.length, valsO.getD i false = vals.getD i false := by
        intro i hi
        rw [evalPureGates_getD_prefix rO.1 valsT (by omega), evalPureGates_getD_prefix rT.1 vals hi]
      have hevR := buildDFANextStates_eval n step varIdx prevWires hn rest valsO (by omega) (by omega)
        (fun q => by have := hpw q; omega)
      intro j hj hj'
      rw [evalPureGates_append, evalPureGates_append]
      change (evalPureGates _ valsO).getD _ false = _
      cases j with
      | zero =>
          simp only [List.getElem_cons_zero]
          rw [evalPureGates_getD_prefix _ valsO (by rw [hlenO]; exact houtO), hevO', hevT]
      | succ j' =>
          have hj_rest : j' < rest.length := by simp at hj; omega
          have hj'_rest : j' < (buildDFANextStates step varIdx prevWires rest
              (vals.length + rT.1.length + rO.1.length)).2.length := by simp at hj'; omega
          simp only [List.getElem_cons_succ]
          have hsub := hevR j' hj_rest (by simpa only [hlenO] using hj'_rest)
          simp only [hlenO] at hsub
          rw [hsub]
          apply list_any_congr_atlas
          intro q _
          rw [hprefO _ (hpw q), hprefO _ hv]

/-- Run `rem` DFA transition steps starting from input bit `varIdx` and one-hot wire vector `stateWires`. -/
def buildDFASteps {m : Nat} (step : Fin m → Bool → Fin m) :
    Nat → Nat → List Nat → Nat → List PureGate × List Nat
  | _, 0, stateWires, _ => ([], stateWires)
  | varIdx, rem + 1, stateWires, nw =>
      let r1 := buildDFANextStates step varIdx stateWires (List.finRange m) nw
      let r2 := buildDFASteps step (varIdx + 1) rem r1.2 (nw + r1.1.length)
      (r1.1 ++ r2.1, r2.2)

private theorem buildDFASteps_size_le {m : Nat} (step : Fin m → Bool → Fin m) :
    ∀ (rem varIdx : Nat) (stateWires : List Nat) (nw : Nat),
      stateWires.length = m →
      (buildDFASteps step varIdx rem stateWires nw).1.length ≤ rem * (m * (2 * m + 1)) ∧
      (buildDFASteps step varIdx rem stateWires nw).2.length = m
  | 0, _, _, _, hlen => by simp [buildDFASteps, hlen]
  | rem + 1, varIdx, stateWires, nw, _ => by
      dsimp only [buildDFASteps]
      obtain ⟨h1, h1l⟩ := buildDFANextStates_size_le step varIdx stateWires (List.finRange m) nw
      simp only [List.length_finRange] at h1 h1l
      set r1 := buildDFANextStates step varIdx stateWires (List.finRange m) nw
      obtain ⟨h2, h2l⟩ := buildDFASteps_size_le step rem (varIdx + 1) r1.2 (nw + r1.1.length) h1l
      refine ⟨?_, h2l⟩
      simp only [List.length_append]
      have hmul : (rem + 1) * (m * (2 * m + 1)) = rem * (m * (2 * m + 1)) + m * (2 * m + 1) := by ring
      omega

private theorem buildDFASteps_wf (n : Nat) {m : Nat} (step : Fin m → Bool → Fin m) (hn : 0 < n) :
    ∀ (rem varIdx : Nat) (stateWires : List Nat) (nw : Nat),
      varIdx + rem ≤ n → n ≤ nw → stateWires.length = m → (∀ w ∈ stateWires, w < nw) →
      let r := buildDFASteps step varIdx rem stateWires nw
      (∀ (j : Nat) (hj : j < r.1.length),
        let g := r.1[j]'hj; g.op < 16 ∧ g.lhs < nw + j ∧ g.rhs < nw + j) ∧
      (∀ w ∈ r.2, w < nw + r.1.length)
  | 0, _, stateWires, nw, _, _, _, hsw => by
      dsimp only [buildDFASteps]
      exact ⟨fun j hj => by simp at hj, fun w hw => by simpa using hsw w hw⟩
  | rem + 1, varIdx, stateWires, nw, hvr, hnw, hlen, hsw => by
      dsimp only [buildDFASteps]
      have hpw : ∀ q : Fin m, stateWires.getD q.val 0 < nw := fun q => by
        have hq : q.val < stateWires.length := by omega
        have : stateWires.getD q.val 0 = stateWires[q.val]'hq := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]
        rw [this]; exact hsw _ (List.getElem_mem hq)
      set r1 := buildDFANextStates step varIdx stateWires (List.finRange m) nw
      obtain ⟨hwf1, hmem1⟩ := buildDFANextStates_wf n step varIdx stateWires hn
        (List.finRange m) nw hnw (by omega) hpw
      have hlen1 : r1.2.length = m := by
        simpa [List.length_finRange] using
          (buildDFANextStates_size_le step varIdx stateWires (List.finRange m) nw).2
      obtain ⟨hwf2, hmem2⟩ := buildDFASteps_wf n step hn rem (varIdx + 1) r1.2 (nw + r1.1.length)
        (by omega) (by omega) hlen1 hmem1
      refine ⟨gates_concat_wf r1.1 _ nw hwf1 hwf2, fun w hw => ?_⟩
      have := hmem2 w hw
      simp only [List.length_append]; omega

private theorem buildDFASteps_eval (n : Nat) {m : Nat} (M : DFA Bool (Fin m)) (hn : 0 < n) :
    ∀ (rem varIdx : Nat) (stateWires : List Nat) (vals : Word) (cur : Fin m),
      varIdx + rem ≤ n → n ≤ vals.length → stateWires.length = m →
      (∀ w ∈ stateWires, w < vals.length) →
      (∀ q : Fin m, vals.getD (stateWires.getD q.val 0) false = decide (q = cur)) →
      let r := buildDFASteps M.step varIdx rem stateWires vals.length
      let out := evalPureGates r.1 vals
      ∀ q : Fin m,
        out.getD (r.2.getD q.val 0) false =
          decide (q = M.evalFrom cur ((vals.take (varIdx + rem)).drop varIdx))
  | 0, varIdx, stateWires, vals, cur, _, _, _, _, hone => by
      dsimp only [buildDFASteps, evalPureGates]
      have hnil : (vals.take (varIdx + 0)).drop varIdx = [] := by
        rw [List.drop_eq_nil_iff]; simp [List.length_take]
      rw [hnil, DFA.evalFrom_nil]
      exact hone
  | rem + 1, varIdx, stateWires, vals, cur, hvr, hvn, hlen, hsw, hone => by
      dsimp only [buildDFASteps]
      have hpw : ∀ q : Fin m, stateWires.getD q.val 0 < vals.length := fun q => by
        have hq : q.val < stateWires.length := by omega
        have : stateWires.getD q.val 0 = stateWires[q.val]'hq := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]
        rw [this]; exact hsw _ (List.getElem_mem hq)
      set r1 := buildDFANextStates M.step varIdx stateWires (List.finRange m) vals.length
      set vals1 := evalPureGates r1.1 vals
      have hlen_v1 : vals1.length = vals.length + r1.1.length := evalPureGates_length r1.1 vals
      have hlen1 : r1.2.length = m := by
        simpa [List.length_finRange] using
          (buildDFANextStates_size_le M.step varIdx stateWires (List.finRange m) vals.length).2
      obtain ⟨_, hmem1⟩ := buildDFANextStates_wf n M.step varIdx stateWires hn
        (List.finRange m) vals.length hvn (by omega) hpw
      have hev1 := buildDFANextStates_eval n M.step varIdx stateWires hn
        (List.finRange m) vals hvn (by omega) hpw
      have hone1 : ∀ q : Fin m,
          vals1.getD (r1.2.getD q.val 0) false = decide (q = M.step cur (vals.getD varIdx false)) := by
        intro q
        have hq_r : q.val < r1.2.length := by omega
        have hget : r1.2.getD q.val 0 = r1.2[q.val]'hq_r := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq_r]
        rw [hget, hev1 q.val (by simp) hq_r]
        have hfin_eq : GetElem.getElem (List.finRange m) q.val (by simp) = q := by simp
        rw [hfin_eq]
        rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨u, _, hu⟩
          rw [Bool.and_eq_true, hone u, decide_eq_true_eq, decide_eq_true_eq] at hu
          rcases hu with ⟨rfl, hst⟩
          exact hst.symm
        · intro hq_eq
          refine ⟨cur, List.mem_finRange cur, ?_⟩
          rw [Bool.and_eq_true, hone cur]
          simp only [decide_true, decide_eq_true_eq]
          exact ⟨trivial, hq_eq.symm⟩
      have htake1 : (vals1.take (varIdx + 1 + rem)).drop (varIdx + 1) =
          (vals.take (varIdx + 1 + rem)).drop (varIdx + 1) := by
        have htake_eq : vals1.take (varIdx + 1 + rem) = vals.take (varIdx + 1 + rem) := by
          apply List.ext_getElem
          · simp [List.length_take, hlen_v1]; omega
          · intro i h1 h2
            have hi : i < vals.length := by simp [List.length_take] at h2; omega
            have hi1 : i < vals1.length := by rw [hlen_v1]; omega
            have hg := evalPureGates_getD_prefix r1.1 vals hi
            rw [List.getElem_take, List.getElem_take]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1,
                List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at hg
            exact hg
        rw [htake_eq]
      have hdrop_cons : (vals.take (varIdx + (rem + 1))).drop varIdx =
          vals.getD varIdx false :: (vals.take (varIdx + 1 + rem)).drop (varIdx + 1) := by
        have heq : varIdx + (rem + 1) = varIdx + 1 + rem := by omega
        rw [heq]
        have hv_lt : varIdx < (vals.take (varIdx + 1 + rem)).length := by
          simp [List.length_take]; omega
        rw [List.drop_eq_getElem_cons hv_lt]
        congr 1
        rw [List.getElem_take, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        rfl
      have hih := buildDFASteps_eval n M hn rem (varIdx + 1) r1.2 vals1
        (M.step cur (vals.getD varIdx false)) (by omega) (by omega) hlen1
        (fun w hw => by rw [hlen_v1]; exact hmem1 w hw) hone1
      rw [hlen_v1, htake1] at hih
      intro q
      rw [evalPureGates_append, hdrop_cons, DFA.evalFrom_cons]
      exact hih q

/-- Compile any finite-state `DFA Bool (Fin m)` with Boolean acceptance predicate `acc` on input
length `n` into a well-formed `PureCircuit` of size `O(m ^ 2 * n)`. -/
def dfaToPureCircuit {m : Nat} (M : DFA Bool (Fin m)) (acc : Fin m → Bool) (n : Nat) : PureCircuit :=
  match n with
  | 0 => ⟨0, [], .const (acc M.start)⟩
  | k + 1 =>
      let initGates := (List.finRange m).map fun q =>
        PureGate.mk (if q = M.start then 15 else 0) 0 0
      let initWires := (List.range m).map (k + 1 + ·)
      let rSteps := buildDFASteps M.step 0 (k + 1) initWires (k + 1 + m)
      let accWires := (List.finRange m).filterMap fun q =>
        if acc q then some (rSteps.2.getD q.val 0) else none
      let rAcc := buildOrChain accWires (k + 1 + m + rSteps.1.length)
      ⟨k + 1, initGates ++ rSteps.1 ++ rAcc.1, .wire rAcc.2 false⟩

/-- `dfaToPureCircuit M acc n` is well-formed for every `n`. -/
theorem dfaToPureCircuit_wellFormed {m : Nat} (M : DFA Bool (Fin m)) (acc : Fin m → Bool) (n : Nat) :
    (dfaToPureCircuit M acc n).WellFormed := by
  cases n with
  | zero => exact ⟨fun j hj => by simp [dfaToPureCircuit] at hj, trivial⟩
  | succ k =>
      dsimp only [dfaToPureCircuit, PureCircuit.WellFormed]
      set initGates := (List.finRange m).map fun q => PureGate.mk (if q = M.start then 15 else 0) 0 0
      set initWires := (List.range m).map (k + 1 + ·)
      set rSteps := buildDFASteps M.step 0 (k + 1) initWires (k + 1 + m)
      set accWires := (List.finRange m).filterMap fun q =>
        if acc q then some (rSteps.2.getD q.val 0) else none
      set rAcc := buildOrChain accWires (k + 1 + m + rSteps.1.length)
      have hinit_len : initGates.length = m := by simp [initGates]
      have hwfI : ∀ (j : Nat) (hj : j < initGates.length),
          let g := initGates[j]'hj; g.op < 16 ∧ g.lhs < k + 1 + j ∧ g.rhs < k + 1 + j := by
        intro j hj
        simp only [initGates, List.getElem_map]
        refine ⟨?_, by omega, by omega⟩
        split_ifs <;> decide
      have hinitW_lt : ∀ w ∈ initWires, w < k + 1 + m := by
        intro w hw; simp only [initWires, List.mem_map, List.mem_range] at hw
        rcases hw with ⟨i, hi, rfl⟩; omega
      have hresS := buildDFASteps_wf (k + 1) M.step (by omega) (k + 1) 0 initWires
        (k + 1 + m) (by omega) (by omega) (by simp [initWires]) hinitW_lt
      obtain ⟨hwfS, hmemS⟩ :
          (∀ (j : Nat) (hj : j < rSteps.1.length),
            let g := rSteps.1[j]'hj
            g.op < 16 ∧ g.lhs < k + 1 + m + j ∧ g.rhs < k + 1 + m + j) ∧
          (∀ w ∈ rSteps.2, w < k + 1 + m + rSteps.1.length) := hresS
      have hSlen : rSteps.2.length = m :=
        (buildDFASteps_size_le M.step (k + 1) 0 initWires (k + 1 + m) (by simp [initWires])).2
      have hacc_lt : ∀ w ∈ accWires, w < k + 1 + m + rSteps.1.length := by
        intro w hw
        simp only [accWires, List.mem_filterMap, List.mem_finRange, true_and] at hw
        rcases hw with ⟨q, hq⟩
        split_ifs at hq with ha
        cases hq
        have hq_lt : q.val < rSteps.2.length := by omega
        have hget : rSteps.2.getD q.val 0 = rSteps.2[q.val]'hq_lt := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq_lt]
        rw [hget]; exact hmemS _ (List.getElem_mem hq_lt)
      have hresA := buildOrChain_wf_aux (k + 1) accWires (k + 1 + m + rSteps.1.length)
        (by omega) (by omega) hacc_lt
      obtain ⟨hwfA, houtA⟩ :
          (∀ (j : Nat) (hj : j < rAcc.1.length),
            let g := rAcc.1[j]'hj
            g.op < 16 ∧ g.lhs < k + 1 + m + rSteps.1.length + j ∧
              g.rhs < k + 1 + m + rSteps.1.length + j) ∧
          rAcc.2 < k + 1 + m + rSteps.1.length + rAcc.1.length := hresA
      have h12 := gates_concat_wf initGates rSteps.1 (k + 1) hwfI
        (by simpa [hinit_len] using hwfS)
      have h123 := gates_concat_wf (initGates ++ rSteps.1) rAcc.1 (k + 1) h12
        (by simpa [List.length_append, hinit_len, Nat.add_assoc] using hwfA)
      refine ⟨h123, ?_⟩
      simp only [List.length_append, hinit_len]; omega

/-- Linear-in-`n` circuit-size upper bound of `dfaToPureCircuit M acc n`:
`size ≤ (2 * m * m + 3 * m + 1) * (n + 1)`. -/
theorem dfaToPureCircuit_size_le {m : Nat} (M : DFA Bool (Fin m)) (acc : Fin m → Bool) (n : Nat) :
    (dfaToPureCircuit M acc n).size ≤ (2 * m * m + 3 * m + 1) * (n + 1) := by
  cases n with
  | zero => simp [dfaToPureCircuit, PureCircuit.size]
  | succ k =>
      dsimp only [dfaToPureCircuit, PureCircuit.size]
      simp only [List.length_append, List.length_map, List.length_finRange]
      set initWires := (List.range m).map (k + 1 + ·)
      set rSteps := buildDFASteps M.step 0 (k + 1) initWires (k + 1 + m)
      have hS : rSteps.1.length ≤ (k + 1) * (m * (2 * m + 1)) :=
        (buildDFASteps_size_le M.step (k + 1) 0 initWires (k + 1 + m) (by simp [initWires])).1
      set accWires := (List.finRange m).filterMap fun q =>
        if acc q then some (rSteps.2.getD q.val 0) else none
      have hAlen : accWires.length ≤ m := by
        have h1 := List.length_filterMap_le
          (fun q : Fin m => if acc q then some (rSteps.2.getD q.val 0) else none) (List.finRange m)
        simpa [accWires] using h1
      have hO := buildOrChain_len_le accWires (k + 1 + m + rSteps.1.length)
      have hmul : (2 * m * m + 3 * m + 1) * (k + 1 + 1) =
          (k + 1) * (m * (2 * m + 1)) + (k + 1) * (2 * m + 1) + (2 * m * m + 3 * m + 1) := by ring
      omega

private theorem evalPureGates_init_consts {m : Nat} (start : Fin m) (z : Word)
    (_hz : 0 < z.length) :
    let initGates := (List.finRange m).map fun q => PureGate.mk (if q = start then 15 else 0) 0 0
    let out := evalPureGates initGates z
    out.length = z.length + m ∧
    (∀ i < z.length, out.getD i false = z.getD i false) ∧
    (∀ q : Fin m, out.getD (z.length + q.val) false = decide (q = start)) := by
  have haux : ∀ (qs : List (Fin m)) (vals : Word),
      let gs := qs.map fun q => PureGate.mk (if q = start then 15 else 0) 0 0
      let out := evalPureGates gs vals
      (∀ i < vals.length, out.getD i false = vals.getD i false) ∧
      (∀ (j : Nat) (hj : j < qs.length),
        out.getD (vals.length + j) false = decide (qs[j]'hj = start)) := by
    intro qs
    induction qs with
    | nil => intro vals; exact ⟨fun _ _ => rfl, fun j hj => by simp at hj⟩
    | cons q qs ih =>
        intro vals
        simp only [List.map_cons, evalPureGates]
        set vnew := evalPureOp (if q = start then 15 else 0) (vals.getD 0 false) (vals.getD 0 false)
        have hvnew : vnew = decide (q = start) := by
          dsimp only [vnew]
          by_cases hq : q = start
          · simp only [hq, ↓reduceIte, decide_true]; cases vals.getD 0 false <;> decide
          · simp only [hq, ↓reduceIte, decide_false]; cases vals.getD 0 false <;> decide
        set vals' := vals ++ [vnew]
        have hlen' : vals'.length = vals.length + 1 := by simp [vals']
        obtain ⟨hpref, hrest⟩ := ih vals'
        refine ⟨fun i hi => ?_, fun j hj => ?_⟩
        · rw [hpref i (by omega)]
          simp [vals', List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
        · cases j with
          | zero =>
              rw [Nat.add_zero, hpref vals.length (by omega)]
              simp [vals', hvnew, List.getD_eq_getElem?_getD]
          | succ j' =>
              have hj' : j' < qs.length := by simp at hj; omega
              have heq : vals.length + (j' + 1) = vals'.length + j' := by omega
              rw [heq, hrest j' hj']; rfl
  obtain ⟨hpref, hrest⟩ := haux (List.finRange m) z
  refine ⟨by simp [evalPureGates_length], hpref, fun q => ?_⟩
  have h1 := hrest q.val (by simp)
  simpa using h1

/-- `dfaToPureCircuit M acc n` computes the exact acceptance predicate `acc (M.eval z)` on every
`n`-bit word `z`. -/
theorem dfaToPureCircuit_eval {m : Nat} (M : DFA Bool (Fin m)) (acc : Fin m → Bool) (n : Nat)
    (z : Word) (hz : z.length = n) :
    (dfaToPureCircuit M acc n).eval z = acc (M.eval z) := by
  cases n with
  | zero =>
      have hzn : z = [] := List.eq_nil_of_length_eq_zero hz
      subst hzn; rfl
  | succ k =>
      dsimp only [dfaToPureCircuit, PureCircuit.eval, PureOut.eval]
      rw [Bool.xor_false, evalPureGates_append, evalPureGates_append]
      set initGates := (List.finRange m).map fun q => PureGate.mk (if q = M.start then 15 else 0) 0 0
      set initWires := (List.range m).map (k + 1 + ·)
      set rSteps := buildDFASteps M.step 0 (k + 1) initWires (k + 1 + m)
      set accWires := (List.finRange m).filterMap fun q =>
        if acc q then some (rSteps.2.getD q.val 0) else none
      set rAcc := buildOrChain accWires (k + 1 + m + rSteps.1.length)
      set vInit := evalPureGates initGates z
      set vSteps := evalPureGates rSteps.1 vInit
      have hresI := evalPureGates_init_consts M.start z (by omega)
      have hlenI : vInit.length = k + 1 + m := by simpa [vInit, initGates, hz] using hresI.1
      have hprefI : ∀ i < z.length, vInit.getD i false = z.getD i false := hresI.2.1
      have hqI : ∀ q : Fin m, vInit.getD (k + 1 + q.val) false = decide (q = M.start) := by
        simpa [vInit, initGates, hz] using hresI.2.2
      have hinitW_lt : ∀ w ∈ initWires, w < vInit.length := by
        intro w hw; simp only [initWires, List.mem_map, List.mem_range] at hw
        rcases hw with ⟨i, hi, rfl⟩; omega
      have honeI : ∀ q : Fin m, vInit.getD (initWires.getD q.val 0) false = decide (q = M.start) := by
        intro q
        have hget : initWires.getD q.val 0 = k + 1 + q.val := by
          have hq : q.val < initWires.length := by simp [initWires]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq]
          simp [initWires]
        rw [hget]; exact hqI q
      have htakeI : vInit.take (k + 1) = z := by
        apply List.ext_getElem
        · simp [List.length_take, hlenI, hz]
        · intro i h1 h2
          have hi : i < z.length := by omega
          have hiI : i < vInit.length := by omega
          have hg := hprefI i hi
          rw [List.getElem_take]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiI,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at hg
          exact hg
      have hevS_raw := buildDFASteps_eval (k + 1) M (by omega) (k + 1) 0 initWires vInit M.start
        (by omega) (by omega) (by simp [initWires]) hinitW_lt honeI
      have hevS : ∀ q : Fin m, vSteps.getD (rSteps.2.getD q.val 0) false = decide (q = M.eval z) := by
        intro q
        have h := hevS_raw q
        simp only [hlenI, Nat.zero_add, List.drop_zero, htakeI] at h
        exact h
      have hlenS : vSteps.length = k + 1 + m + rSteps.1.length := by
        simp [vSteps, evalPureGates_length, hlenI]
      have hmemS : ∀ w ∈ rSteps.2, w < k + 1 + m + rSteps.1.length :=
        (buildDFASteps_wf (k + 1) M.step (by omega) (k + 1) 0 initWires
          (k + 1 + m) (by omega) (by omega) (by simp [initWires])
          (fun w hw => by rw [← hlenI]; exact hinitW_lt w hw)).2
      have hSlen : rSteps.2.length = m :=
        (buildDFASteps_size_le M.step (k + 1) 0 initWires (k + 1 + m) (by simp [initWires])).2
      have hacc_lt : ∀ w ∈ accWires, w < vSteps.length := by
        intro w hw
        simp only [accWires, List.mem_filterMap, List.mem_finRange, true_and] at hw
        rcases hw with ⟨q, hq⟩
        split_ifs at hq with ha
        cases hq
        have hq_lt : q.val < rSteps.2.length := by omega
        have hget : rSteps.2.getD q.val 0 = rSteps.2[q.val]'hq_lt := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hq_lt]
        rw [hget, hlenS]; exact hmemS _ (List.getElem_mem hq_lt)
      have hevA := buildOrChain_eval_aux (k + 1) accWires vSteps (by omega) (by omega) hacc_lt
      rw [hlenS] at hevA
      change (evalPureGates rAcc.1 vSteps).getD rAcc.2 false = acc (M.eval z)
      rw [hevA]
      rw [Bool.eq_iff_iff, List.any_eq_true]
      constructor
      · rintro ⟨w, hw, htrue⟩
        simp only [accWires, List.mem_filterMap, List.mem_finRange, true_and] at hw
        rcases hw with ⟨q, hq⟩
        split_ifs at hq with ha
        cases hq
        rw [hevS q, decide_eq_true_eq] at htrue
        rw [← htrue]; exact ha
      · intro hacc
        refine ⟨rSteps.2.getD (M.eval z).val 0, ?_, ?_⟩
        · simp only [accWires, List.mem_filterMap, List.mem_finRange, true_and]
          exact ⟨M.eval z, by simp [hacc]⟩
        · rw [hevS (M.eval z)]; simp

/-- Every regular language `L : Lang` (`Language.IsRegular { x | L x = true }`) admits linear-size
`PureCircuit`s (`SizeClass (fun n => c * (n + 1))`) and therefore lies in `PPolyClass ⊆ IOPPolyClass`. -/
theorem regular_lang_in_linear_size_and_pPoly (L : Lang)
    (hreg : Language.IsRegular ({ x : Word | L x = true } : Language Bool)) :
    (∃ c : Nat, L ∈ SizeClass (fun n => c * (n + 1))) ∧ L ∈ PPolyClass ∧ L ∈ IOPPolyClass := by
  classical
  rcases hreg with ⟨Q, hfin, M, hM⟩
  let e : Q ≃ Fin (Fintype.card Q) := Fintype.equivFin Q
  let M' : DFA Bool (Fin (Fintype.card Q)) :=
    { step := fun q b => e (M.step (e.symm q) b)
      start := e M.start
      accept := { q | e.symm q ∈ M.accept } }
  let acc : Fin (Fintype.card Q) → Bool := fun q => decide (e.symm q ∈ M.accept)
  have heval_eq : ∀ (s : Q) (z : Word), M'.evalFrom (e s) z = e (M.evalFrom s z) := by
    intro s z
    induction z generalizing s with
    | nil => rfl
    | cons b bs ih =>
        rw [DFA.evalFrom_cons, DFA.evalFrom_cons]
        change M'.evalFrom (e (M.step (e.symm (e s)) b)) bs = e (M.evalFrom (M.step s b) bs)
        rw [Equiv.symm_apply_apply]
        exact ih (M.step s b)
  have hacc_eq : ∀ z : Word, acc (M'.eval z) = L z := by
    intro z
    have h1 : M'.eval z = e (M.eval z) := heval_eq M.start z
    dsimp only [acc]
    rw [h1, Equiv.symm_apply_apply]
    have hiff : M.eval z ∈ M.accept ↔ L z = true := by
      have : z ∈ M.accepts ↔ z ∈ ({ x : Word | L x = true } : Language Bool) := by
        rw [hM]
        rfl
      exact this
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact hiff
  let c := 2 * Fintype.card Q * Fintype.card Q + 3 * Fintype.card Q + 1
  have hlin : L ∈ SizeClass (fun n => c * (n + 1)) := by
    intro n
    refine ⟨dfaToPureCircuit M' acc n, dfaToPureCircuit_wellFormed M' acc n,
      by cases n <;> rfl, dfaToPureCircuit_size_le M' acc n, ?_⟩
    apply List.ext_getElem
    · rw [PureCircuit.truthTable_length, sliceTable_length]; cases n <;> rfl
    · intro i h1 h2
      have hi : i < 2 ^ n := by rw [sliceTable_length] at h2; exact h2
      have hi_w : i < (wordsOfLen n).length := by rw [wordsOfLen_length]; exact hi
      have hvc : (dfaToPureCircuit M' acc n).varCount = n := by cases n <;> rfl
      simp only [PureCircuit.truthTable, hvc, List.getElem_map, sliceTable]
      have hz_len : (GetElem.getElem (wordsOfLen n) i hi_w).length = n :=
        (mem_wordsOfLen_iff n _).mp (List.getElem_mem hi_w)
      rw [dfaToPureCircuit_eval M' acc n _ hz_len, hacc_eq]
  have hpp : L ∈ PPolyClass := ⟨c, 1, fun n => by simpa [Nat.pow_one] using hlin n⟩
  have hiopp : L ∈ IOPPolyClass := ⟨c, 1, sizeClass_subset_ioSizeClass _ (by
    intro n; simpa [Nat.pow_one] using hlin n)⟩
  exact ⟨⟨c, hlin⟩, hpp, hiopp⟩

/-- **Bridge 4 (`lutz92_finite_automata_bridge`):**
Every regular language (including `FiniteAutomata.decideWord words` and
`FiniteDiagonal.language run p`) lies in `SIZE(O(n)) ⊆ PPolyClass ⊆ IOPPolyClass`; the entire
class of regular languages has `pspace`-measure ZERO, and `aeHardExpSpaceLang` is unconditionally
non-regular. -/
theorem lutz92_finite_automata_bridge :
    (∀ L : Lang, Language.IsRegular ({ x : Word | L x = true } : Language Bool) →
      (∃ c : Nat, L ∈ SizeClass (fun n => c * (n + 1))) ∧ L ∈ PPolyClass ∧ L ∈ IOPPolyClass) ∧
    HasPSPACEMeasureZero { L : Lang | Language.IsRegular ({ x : Word | L x = true } : Language Bool) } ∧
    (∀ words : List Word,
      (fun x => PNP.FiniteAutomata.decideWord words x) ∈ PPolyClass) ∧
    (∀ (run : PNP.FiniteDiagonal.Runs) (p : Nat),
      PNP.FiniteDiagonal.language run p ∈ PPolyClass) ∧
    ¬ Language.IsRegular ({ x : Word | aeHardExpSpaceLang x = true } : Language Bool) := by
  have hsub : { L : Lang | Language.IsRegular ({ x : Word | L x = true } : Language Bool) } ⊆
      IOPPolyClass := fun L hL => (regular_lang_in_linear_size_and_pPoly L hL).2.2
  refine ⟨regular_lang_in_linear_size_and_pPoly,
    hasPSPACEMeasureZero_subset hsub hasPSPACEMeasureZero_ioPPoly,
    fun words => ?_, fun run p => ?_, fun hreg => ?_⟩
  · have hreg : Language.IsRegular ({ x : Word | PNP.FiniteAutomata.decideWord words x = true } : Language Bool) := by
      have heq : ({ x : Word | PNP.FiniteAutomata.decideWord words x = true } : Language Bool) =
          { x : Word | x ∈ words } := by
        ext x; exact PNP.FiniteAutomata.decideWord_iff words x
      rw [heq]
      exact PNP.FiniteAutomata.list_language_regular words
    exact (regular_lang_in_linear_size_and_pPoly _ hreg).2.1
  · exact (regular_lang_in_linear_size_and_pPoly _
      (PNP.FiniteAutomata.diagonal_language_regular run p)).2.1
  · exact aeHardExpSpaceLang_not_ioPPoly (regular_lang_in_linear_size_and_pPoly _ hreg).2.2

/-! ## Section 5: Bridge 5 (`PNP.GrandBarrierSynthesis`) & Unified Lutz (1992) Atlas -/

/-- **Bridge 5 (`lutz92_grand_barrier_bridge`):**
Unites Lutz's `pspace`-measure-zero / `ESPACE` measure-`1` circuit lower bounds, explicit
`aeHardExpSpaceLang ∈ InESPACE`, `0 → 1` phase transition, and `i.o.`-vs-`a.e.` duality with the
non-wrapper constructive conjuncts of `unconditional_constructive_separations_choice_free` and
`four_barrier_and_escape_route_synthesis` (isolating `Entailment.Consistent Peano` strictly here
and in the unified atlas). -/
theorem lutz92_grand_barrier_bridge
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) Lutz (1992) Flagships 1–3 & Sharpness 1–3:
    (∀ {p q : Nat}, 0 < q → 4 * p ≤ q →
      HasPSPACEMeasureZero (IOSizeClass (fun n => (p * 2 ^ n) / (q * n))) ∧
      HasPSPACEMeasureOneIn InESPACE (AEHardClass (fun n => (p * 2 ^ n) / (q * n)))) ∧
    (aeHardExpSpaceLang ∈ InESPACE ∧
      (∀ n : Nat, 5 ≤ n →
        ¬ IsCircuitSizeAtMost n (2 ^ n / (4 * n)) (sliceTable aeHardExpSpaceLang n))) ∧
    (SizeClass (fun n => 2 ^ (n + 2)) = Set.univ ∧
      HasPSPACEMeasureOne (SizeClass (fun n => 2 ^ (n + 2)))) ∧
    (lacunaryHalfHardLang ∈ IOPPolyClass ∧ lacunaryHalfHardLang ∉ PPolyClass) ∧
    -- (2) Non-wrapper conjuncts of `unconditional_constructive_separations_choice_free`:
    (∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
      PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
    -- (3) Four-barrier & escape-route synthesis (`GrandBarrierSynthesis`):
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (∀ (p : PNP.BinaryMachine.Program) (x : Word) (m T : Nat),
        20 * T ^ 2 ≤ (PNP.WhiteBoxTableauDiagonal.usedVars
          (PNP.SATCertificate.compileTableauFormula p x m T)).card ∧
        200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False)) := by
  have hcf := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  have hfb := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨fun hq hpq =>
      ⟨hasPSPACEMeasureZero_ioSize_quarterRatio hq hpq,
       hasPSPACEMeasureOneIn_espace_aeHard hq hpq⟩,
    ⟨aeHardExpSpaceLang_inESPACE, aeHardExpSpaceLang_hard_all_ge_five⟩,
    ⟨sizeClass_universal_eq_univ, hasPSPACEMeasureOne_sizeClass_universal⟩,
    ⟨lacunaryHalfHardLang_mem_ioPPoly.2, lacunaryHalfHardLang_not_in_pPoly.2⟩,
    hcf.1, hcf.2.1,
    ⟨hfb.2.1.1, hfb.2.2.1.1, hfb.2.2.2.1⟩⟩

/-- **Unified Atlas (`almost_everywhere_high_lutz92_atlas`):**
Master unification of Jack H. Lutz (1992), *"Almost everywhere high nonuniform complexity"*:
Flagship Theorems 1–3 (`lutz92_espace_ae_high_circuit_measure_one`,
`lutz92_explicit_espace_ae_circuit_hard`, `lutz92_lupanov_critical_threshold`),
Sharpness Contrasts 1–3 (`lutz92_io_circuit_stronger_than_all_lengths`,
`lutz92_single_diag_vs_measure_one`, `lutz92_measure_phase_transition`),
and all five live public `PNP` bridges (`NearMaxCircuitAndLinearBounds`,
`NaturalProofsBarrier`, `ConstructiveKarpLipton`, `FiniteAutomata`, `GrandBarrierSynthesis`). -/
theorem almost_everywhere_high_lutz92_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- Flagship 1: Measure-1 a.e. hardness in `ESPACE` and `EXP`
    ((∀ {p q : Nat}, 0 < q → 4 * p ≤ q →
        HasPSPACEMeasureZero (IOSizeClass (fun n => (p * 2 ^ n) / (q * n))) ∧
        HasPSPACEMeasureOneIn InESPACE (AEHardClass (fun n => (p * 2 ^ n) / (q * n)))) ∧
      HasPSPACEMeasureZero IOPPolyClass ∧
      (∀ c k : Nat, HasP2MeasureZero (IOSizeClass (fun n => c * (n + 1) ^ k)) ∧
        HasP2MeasureOneIn InEXP (AEHardClass (fun n => c * (n + 1) ^ k)))) ∧
    -- Flagship 2: Explicit `ESPACE` witness failing `2^n / (4n)` for all `n ≥ 5`
    (aeHardExpSpaceLang ∈ InESPACE ∧
      (∀ n : Nat, 5 ≤ n →
        ¬ IsCircuitSizeAtMost n (2 ^ n / (4 * n)) (sliceTable aeHardExpSpaceLang n)) ∧
      aeHardExpSpaceLang ∉ IOPPolyClass) ∧
    -- Flagship 3 & Sharpness 3: Exact `Θ(2^n / n)` phase transition (Lupanov + universal MUX)
    ((∀ m : Nat, 1 ≤ m →
        IOSizeClass (fun n => ((m + 1) * 2 ^ n) / (m * n)) = Set.univ ∧
        HasPSPACEMeasureOne (IOSizeClass (fun n => ((m + 1) * 2 ^ n) / (m * n)))) ∧
      (SizeClass (fun n => 2 ^ (n + 2)) = Set.univ ∧
        HasPSPACEMeasureOne (SizeClass (fun n => 2 ^ (n + 2))))) ∧
    -- Sharpness 1 & 2: `i.o.` vs `SIZE`, measure `1` vs single diagonalizer
    ((lacunaryHalfHardLang ∈ IOPPolyClass ∧ lacunaryHalfHardLang ∉ PPolyClass) ∧
      (∀ Z : Set Lang, HasPSPACEMeasureZero Z →
        HasPSPACEMeasureOneIn InESPACE (AEHardClass (fun n => 2 ^ n / (4 * n)) \ Z))) ∧
    -- Bridges 1–5: NearMax B2, Natural Proofs, Constructive Karp–Lipton, Regular Languages, Grand Barrier
    ((∀ c n : Nat, 4 ≤ c → 5 ≤ n →
        PNP.NearMaxCircuitAndLinearBounds.NearMaxB2HardAt aeHardExpSpaceLang c n) ∧
      (∀ {p q n : Nat}, 0 < q → 4 * p ≤ q → 5 ≤ n →
        2 ^ (2 ^ n) ≤ 2 * PNP.NaturalProofsBarrier.uniformHits
          (lutzHardTruthTableProp (fun k => (p * 2 ^ k) / (q * k))) n) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      HasPSPACEMeasureZero
        { L : Lang | Language.IsRegular ({ x : Word | L x = true } : Language Bool) } ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) := by
  have hb1 := lutz92_nearMaxB2_bridge
  have hb2 := lutz92_natural_proofs_bridge
  have hb3 := lutz92_constructive_karp_lipton_bridge
  have hb4 := lutz92_finite_automata_bridge
  have hb5 := lutz92_grand_barrier_bridge
  have hs2 := lutz92_single_diag_vs_measure_one
  exact ⟨⟨fun hq hpq =>
      ⟨hasPSPACEMeasureZero_ioSize_quarterRatio hq hpq,
       hasPSPACEMeasureOneIn_espace_aeHard hq hpq⟩,
      hasPSPACEMeasureZero_ioPPoly,
      fun c k => ⟨hasP2MeasureZero_ioSize_poly c k, hasP2MeasureOneIn_exp_aeHard c k⟩⟩,
    ⟨aeHardExpSpaceLang_inESPACE, aeHardExpSpaceLang_hard_all_ge_five, aeHardExpSpaceLang_not_ioPPoly⟩,
    ⟨hasPSPACEMeasureOne_ioSize_lupanov, ⟨sizeClass_universal_eq_univ, hasPSPACEMeasureOne_sizeClass_universal⟩⟩,
    ⟨⟨lacunaryHalfHardLang_mem_ioPPoly.2, lacunaryHalfHardLang_not_in_pPoly.2⟩,
      fun Z hZ => (hs2.1 Z hZ).1⟩,
    ⟨hb1.2.1, hb2.1, hb3.2.2.1, hb4.2.1, hb5.2.2.2.2.2.2.1⟩⟩

end PNP.AlmostEverywhereHighLutz92Atlas

