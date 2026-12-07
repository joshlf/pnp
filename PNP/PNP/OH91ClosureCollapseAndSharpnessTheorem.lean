/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.OH91CountingClassClosureCore

/-!
# Ogiwara–Hemachandra (1991): Closure-Implies-Collapse Equivalences and Sharpness Witnesses

This module proves **Flagship Theorem 2** (closure-implies-collapse equivalences and exact
counting-class inclusions) and **Flagship Theorem 3** (sharpness counterexamples and kernel-checked
`rfl`/`decide` witnesses) for Mitsunori Ogiwara and Lane A. Hemachandra, *"A complexity theory for
feasible closure properties"*, *Proceedings of the 6th Annual Structure in Complexity Theory
Conference (SCT '91)*, pp. 16–29 (1991), `doi:10.1109/sct.1991.160240` (journal version
*J. Comput. System Sci.* 46(3):295–325, 1993):

1. **Concrete Counting-Class Inclusion Chain (Section 1):**
   Proves the unconditional inclusion hierarchy over concrete clocked `BinaryMachine` witness
   verifiers:
   * `P ⊆ UP ⊆ FewP ⊆ NP` (`inP_subset_inUP`, `inUP_subset_inFewP`, `inFewP_subset_inNP`),
   * `UP ⊆ ⊕P` (`inUP_subset_inParityP`, since `#V(x) ≤ 1` makes `#V(x) = 1 ↔ Odd (#V(x))`),
   * `UP ⊆ SPP` (`inUP_subset_inSPP`), `SPP ⊆ ⊕P` (`inSPP_subset_inParityP`), and
     `SPP ⊆ C=P` (`inSPP_subset_inCeqP`), yielding `P ⊆ UP ⊆ SPP ⊆ ⊕P ∩ C=P`.
2. **Flagship Theorem 2 — Closure-Implies-Collapse Characterizations (Section 2):**
   Proves the general `P`-partition transfer theorem `closed_red1TT_iff_closed_compl` and derives
   the exact closure-implies-collapse equivalences:
   * `np_closed_1tt_iff_np_eq_conp`: `NP` is closed under `≤_{1-tt}^p` (equivalently `Compl` or
     `SymDiff`) **`↔ NP = co-NP`** (`InNP = InCoNP`),
   * `up_closed_compl_iff_up_eq_coup`: `UP` is closed under `≤_{1-tt}^p` (equivalently `Compl`)
     **`↔ UP = co-UP`** (`InUP = InCoUP`), plus De Morgan `∪`/`△` closure under `UP = co-UP`,
   * `ceqp_closed_compl_iff_coceqp_eq_ceqp`: `C=P` is closed under `≤_{1-tt}^p` (equivalently
     `Compl`) **`↔ C=P = co-C=P`** (`InCeqP = InCoCeqP`), plus `≤_{dtt}^p` closure under
     `C=P = co-C=P`,
   * `fewp_closed_1tt_iff_fewp_eq_cofewp`: `FewP` is closed under `≤_{1-tt}^p` (equivalently
     `Compl` or `SymDiff`) **`↔ FewP = co-FewP`**.
3. **Flagship Theorem 3 — Sharpness Counterexamples & Kernel-Checked `decide` Witnesses
   (Section 3):**
   * `linear_sum_fails_ceqp_conjunction`: proves concretely that naive linear-sum cancellation
     `#V₁ + #V₂ = t₁ + t₂` admits false positives (`#V₁ = 3 = t₁ + 1, #V₂ = 1 = t₂ - 1` with
     `t₁ = t₂ = 2`), whereas Ogiwara–Hemachandra's quadratic sum-of-squares separates `66 ≠ 64`.
   * `overlapping_up_union_breaks_uniqueness`: proves that for any two `UP` verifiers whose
     languages overlap on some `x ∈ A ∩ B`, their naive tagged union `verSum` has exact witness
     count `2 > 1`, instantiated by two concrete non-disjoint `UP` verifiers with `decide` witness.
   * `oh91_kernel_verified_witnesses`: kernel-checked `rfl`/`decide` witnesses on concrete 3-bit
     witness spaces (`bitstrings 3`, cardinality `8`) verifying `⊕P` parity-ring identities
     (`Compl`, `∩`, `∪`, `SymDiff`), `C=P` sum-of-squares `3`-conjunction (`t = [2, 1, 3]`,
     both exact match `96 = 96` and linear-cancellation counterexample `98 ≠ 96`), and `UP ⊆ ⊕P`.
-/

set_option autoImplicit false

namespace PNP.OH91ClosureCollapseAndSharpnessTheorem

open PNP.HeytingRefutationLattice (pairWord fstWord sndWord
  bitsToNat bitsToNat_natToBits)
open PNP.WindowCollapseAndMetaComplexity (natToBits)
open PNP.HeytingFPBinaryBridge (BMPolyTimeFn CorePolyTimeFn corePolyTimeFn_iff_bmPolyTimeFn
  bmPolyTimeFn_const bmPolyTimeFn_tailW bmPolyTimeFn_headBit bmPolyTimeFn_isNil
  core_const core_headBit core_tailW core_snd core_comp core_pair core_ite)
open PNP.OH91FeasibleClosureOpsCore
open PNP.OH91CountingClassClosureCore

/-! ## Section 1: Concrete Counting-Class Inclusion Chain -/

/-- `InUP` is unconditionally contained in `InFewP` (`#V(x) ≤ 1 = 1 * (|x| + 1)^0`). -/
theorem inUP_subset_inFewP {L : Language} (hL : InUP L) : InFewP L := by
  rcases hL with ⟨V, huniq, hV⟩
  refine ⟨V, 1, 0, fun x => by simpa using huniq x, fun x => ?_⟩
  rw [hV x]
  have hu := huniq x
  omega

/-- `InFewP` is unconditionally contained in `InNP`. -/
theorem inFewP_subset_inNP {L : Language} (hL : InFewP L) : InNP L := by
  rcases hL with ⟨V, _, _, _, hV⟩
  exact ⟨V, hV⟩

/-- `InUP` is unconditionally contained in `InNP`. -/
theorem inUP_subset_inNP {L : Language} (hL : InUP L) : InNP L :=
  inFewP_subset_inNP (inUP_subset_inFewP hL)

/-- `InUP` is unconditionally contained in `InParityP` (`⊕P`): when `#V(x) ≤ 1`,
`#V(x) = 1 ↔ Odd (#V(x))`. -/
theorem inUP_subset_inParityP {L : Language} (hL : InUP L) : InParityP L := by
  rcases hL with ⟨V, huniq, hV⟩
  refine ⟨V, fun x => ?_⟩
  rw [hV x]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (huniq x) with h0 | h1
  · rw [h0]; simp
  · rw [h1]; simp

/-- `InUP` is unconditionally contained in `InSPP` (gap function `g(x) = 0`). -/
theorem inUP_subset_inSPP {L : Language} (hL : InUP L) : InSPP L := by
  rcases hL with ⟨V, huniq, hV⟩
  refine ⟨V, fun _ => 0, bmPolyTimeFn_const (natToBits 0), fun x => ?_, fun x => ?_⟩
  · exact Nat.le_one_iff_eq_zero_or_eq_one.mp (huniq x)
  · simpa using hV x

/-- `InSPP` is unconditionally contained in `InParityP` (`⊕P`): adding `g(x)` witnesses yields
`#V(x) + g(x) ∈ {2·g(x), 2·g(x) + 1}`, which is odd iff `#V(x) = g(x) + 1`. -/
theorem inSPP_subset_inParityP {L : Language} (hL : InSPP L) : InParityP L := by
  rcases hL with ⟨V, g, hg, hgap, hV⟩
  refine ⟨verSum V (verThreshold g hg), fun x => ?_⟩
  rw [witnessCount_verSum, witnessCount_verThreshold, hV x]
  rcases hgap x with h0 | h1
  · rw [h0]
    constructor
    · intro heq; omega
    · rintro ⟨k, hk⟩; omega
  · rw [h1]
    constructor
    · intro _; exact ⟨g x, by omega⟩
    · intro _; rfl

/-- `InSPP` is unconditionally contained in `InCeqP` (`C=P`): testing `#V(x) = g(x) + 1` with
polynomial-time binary successor `addBits (natToBits (g x)) [true]`. -/
theorem inSPP_subset_inCeqP {L : Language} (hL : InSPP L) : InCeqP L := by
  rcases hL with ⟨V, g, hg, _, hV⟩
  have hgCore : CorePolyTimeFn (fun x => natToBits (g x)) :=
    (corePolyTimeFn_iff_bmPolyTimeFn _).mpr hg
  have hsucc : BMPolyTimeFn (fun x => natToBits (g x + 1)) :=
    (corePolyTimeFn_iff_bmPolyTimeFn _).mp
      ((core_comp core_canonicalBits
        (core_comp core_addBits (core_pair hgCore (core_const [true])))).of_eq fun x => by
        simp [bitsToNat_addBits, bitsToNat_natToBits, bitsToNat])
  exact ⟨V, fun x => g x + 1, hsucc, hV⟩

/-- `InUP` is unconditionally contained in `InCeqP` (`C=P`). -/
theorem inUP_subset_inCeqP {L : Language} (hL : InUP L) : InCeqP L :=
  inSPP_subset_inCeqP (inUP_subset_inSPP hL)

/-- Bundled unconditional counting-class inclusion chain:
`P ⊆ UP ⊆ FewP ⊆ NP`, `UP ⊆ SPP ⊆ ⊕P ∩ C=P`. -/
theorem counting_class_inclusion_chain :
    (∀ {L : Language}, InP L → InUP L) ∧
    (∀ {L : Language}, InUP L → InFewP L) ∧
    (∀ {L : Language}, InFewP L → InNP L) ∧
    (∀ {L : Language}, InUP L → InParityP L) ∧
    (∀ {L : Language}, InUP L → InSPP L) ∧
    (∀ {L : Language}, InSPP L → InParityP L) ∧
    (∀ {L : Language}, InSPP L → InCeqP L) :=
  ⟨inP_subset_inUP, inUP_subset_inFewP, inFewP_subset_inNP, inUP_subset_inParityP,
   inUP_subset_inSPP, inSPP_subset_inParityP, inSPP_subset_inCeqP⟩

/-! ## Section 2: Flagship Theorem 2 — Closure-Implies-Collapse Characterizations -/

/-- Closure of `InNP` under `P`-partition (`if p x then A x else B x`). -/
theorem inNP_closed_ifP {p A B : Language} (hp : InP p) (hA : InNP A) (hB : InNP B) :
    InNP (fun x => if p x then A x else B x) := by
  rcases hA with ⟨V₁, hV₁⟩
  rcases hB with ⟨V₂, hV₂⟩
  refine ⟨verIfP p hp V₁ V₂, fun x => ?_⟩
  rw [witnessCount_verIfP]
  cases hpx : p x <;> simp [hpx, hV₁ x, hV₂ x]

/-- General `1-tt` vs. `Compl` transfer theorem: for any complexity class `C` containing `P`,
closed under `≤_m^p`, and closed under `P`-partition, closure under `≤_{1-tt}^p` holds if and
only if `C` is closed under complementation `Compl`. -/
theorem closed_red1TT_iff_closed_compl {C : ComplexityClass}
    (hP : ∀ L, InP L → C L)
    (hM : ClosedUnderRedM C)
    (hIfP : ∀ {p A B : Language}, InP p → C A → C B → C (fun x => if p x then A x else B x)) :
    ClosedUnderRed1TT C ↔ ClosedUnderCompl C := by
  constructor
  · intro h1tt
    exact (closed_red1TT_imp_compl_and_redM h1tt).1
  · intro hCompl L A hA hred
    rcases hred with ⟨q, f0, f1, hq, hf0, hf1, hspec⟩
    have hAq : C (fun x => A (q x)) := hM _ A hA ⟨q, hq, fun _ => rfl⟩
    have hNotAq : C (fun x => !A (q x)) := hCompl _ hAq
    have hTrue : C (fun _ => true) := hP _ (bmPolyTimeFn_const [true])
    have hFalse : C (fun _ => false) := hP _ (bmPolyTimeFn_const [false])
    have hBr1 : C (fun x => if f0 x then true else A (q x)) := hIfP hf0 hTrue hAq
    have hBr0 : C (fun x => if f0 x then !A (q x) else false) := hIfP hf0 hNotAq hFalse
    have hComb : C (fun x =>
        if f1 x then (if f0 x then true else A (q x))
        else (if f0 x then !A (q x) else false)) := hIfP hf1 hBr1 hBr0
    have heq : (fun x =>
        if f1 x then (if f0 x then true else A (q x))
        else (if f0 x then !A (q x) else false)) = L := by
      funext x
      rw [hspec x]
      cases A (q x) <;> cases f1 x <;> cases f0 x <;> rfl
    rw [← heq]
    exact hComb

/-- `InNP` is closed under `Compl` if and only if `InNP = InCoNP`. -/
theorem np_closed_compl_iff_np_eq_conp :
    ClosedUnderCompl InNP ↔ InNP = InCoNP := by
  constructor
  · intro hCompl
    funext L
    apply propext
    constructor
    · intro hL
      exact (inCoNP_iff_compl_inNP L).mpr (hCompl L hL)
    · intro hCoL
      have hNot : InNP (langCompl L) := (inCoNP_iff_compl_inNP L).mp hCoL
      have hNotNot : InNP (langCompl (langCompl L)) := hCompl _ hNot
      have heq : langCompl (langCompl L) = L := by funext x; simp [langCompl]
      rwa [heq] at hNotNot
  · intro heq A hA
    have hCoA : InCoNP A := heq ▸ hA
    exact (inCoNP_iff_compl_inNP A).mp hCoA

/-- `InNP` is closed under `SymDiff` if and only if `InNP` is closed under `Compl`. -/
theorem np_closed_symDiff_iff_compl :
    ClosedUnderSymDiff InNP ↔ ClosedUnderCompl InNP := by
  constructor
  · intro hSym A hA
    have hTrue : InNP (fun _ => true) := inP_subset_inNP (bmPolyTimeFn_const [true])
    have hRes := hSym (fun _ => true) A hTrue hA
    have heq : langSymDiff (fun _ => true) A = langCompl A := by
      funext x; simp [langSymDiff, langCompl]
    rwa [heq] at hRes
  · intro hCompl A B hA hB
    have h1 := inNP_closed_inter A (langCompl B) hA (hCompl B hB)
    have h2 := inNP_closed_inter (langCompl A) B (hCompl A hA) hB
    have hU := inNP_closed_union _ _ h1 h2
    have heq : langUnion (langInter A (langCompl B)) (langInter (langCompl A) B) =
        langSymDiff A B := by
      funext x
      simp only [langUnion, langInter, langCompl, langSymDiff]
      cases A x <;> cases B x <;> rfl
    rwa [heq] at hU

/-- **Flagship Theorem 2A (`NP` Closure-Implies-Collapse Characterization, OH 1991):**
Closure of `NP` under `≤_{1-tt}^p`, closure under `Compl`, and closure under `SymDiff` are all
unconditionally equivalent to `NP = co-NP`. -/
theorem np_closed_1tt_iff_np_eq_conp :
    (ClosedUnderRed1TT InNP ↔ InNP = InCoNP) ∧
    (ClosedUnderCompl InNP ↔ InNP = InCoNP) ∧
    (ClosedUnderSymDiff InNP ↔ InNP = InCoNP) := by
  have h1tt : ClosedUnderRed1TT InNP ↔ ClosedUnderCompl InNP :=
    closed_red1TT_iff_closed_compl (fun _ h => inP_subset_inNP h) inNP_closed_redM
      (fun hp hA hB => inNP_closed_ifP hp hA hB)
  exact ⟨h1tt.trans np_closed_compl_iff_np_eq_conp,
    np_closed_compl_iff_np_eq_conp,
    np_closed_symDiff_iff_compl.trans np_closed_compl_iff_np_eq_conp⟩

/-- **Flagship Theorem 2B (`UP` Closure-Implies-Collapse Characterization, OH 1991):**
Closure of `UP` under `≤_{1-tt}^p` and closure under `Compl` are both unconditionally equivalent
to `UP = co-UP`; moreover, `UP = co-UP` implies `UP` is closed under both `∪` and `△`. -/
theorem up_closed_compl_iff_up_eq_coup :
    (ClosedUnderRed1TT InUP ↔ InUP = InCoUP) ∧
    (ClosedUnderCompl InUP ↔ InUP = InCoUP) ∧
    (InUP = InCoUP → ClosedUnderUnion InUP ∧ ClosedUnderSymDiff InUP) := by
  have hComplEq : ClosedUnderCompl InUP ↔ InUP = InCoUP := by
    constructor
    · intro hCompl
      funext L
      apply propext
      constructor
      · intro hL; exact hCompl L hL
      · intro hCoL
        have hNotNot := hCompl (langCompl L) hCoL
        have heq : langCompl (langCompl L) = L := by funext x; simp [langCompl]
        rwa [heq] at hNotNot
    · intro heq A hA
      have hCoA : InCoUP A := heq ▸ hA
      exact hCoA
  have h1tt : ClosedUnderRed1TT InUP ↔ ClosedUnderCompl InUP :=
    closed_red1TT_iff_closed_compl (fun _ h => inP_subset_inUP h) inUP_closed_redM
      (fun hp hA hB => inUP_closed_ifP hp hA hB)
  refine ⟨h1tt.trans hComplEq, hComplEq, fun heq => ?_⟩
  have hCompl : ClosedUnderCompl InUP := hComplEq.mpr heq
  constructor
  · intro A B hA hB
    have hInter := inUP_closed_inter (langCompl A) (langCompl B) (hCompl A hA) (hCompl B hB)
    have hRes := hCompl _ hInter
    have hDeM : langCompl (langInter (langCompl A) (langCompl B)) = langUnion A B := by
      funext x; simp only [langCompl, langInter, langUnion]; cases A x <;> cases B x <;> rfl
    rwa [hDeM] at hRes
  · intro A B hA hB
    have h1 := inUP_closed_inter A (langCompl B) hA (hCompl B hB)
    have h2 := inUP_closed_inter (langCompl A) B (hCompl A hA) hB
    have hdisj : ∀ x : Word, ¬ (langInter A (langCompl B) x = true ∧
        langInter (langCompl A) B x = true) := by
      intro x ⟨hL, hR⟩
      simp only [langInter, langCompl, Bool.and_eq_true, Bool.not_eq_true'] at hL hR
      rw [hL.1] at hR
      cases hR.1
    have hU := inUP_closed_disjoint_union hdisj h1 h2
    have hSym : langUnion (langInter A (langCompl B)) (langInter (langCompl A) B) =
        langSymDiff A B := by
      funext x; simp only [langUnion, langInter, langCompl, langSymDiff]
      cases A x <;> cases B x <;> rfl
    rwa [hSym] at hU

/-- **Flagship Theorem 2C (`C=P` Closure-Implies-Collapse Characterization, OH 1991):**
Closure of `C=P` under `≤_{1-tt}^p` and closure under `Compl` are both unconditionally equivalent
to `C=P = co-C=P`; moreover, `C=P = co-C=P` implies `C=P` is closed under `≤_{dtt}^p` and `△`. -/
theorem ceqp_closed_compl_iff_coceqp_eq_ceqp :
    (ClosedUnderRed1TT InCeqP ↔ InCeqP = InCoCeqP) ∧
    (ClosedUnderCompl InCeqP ↔ InCeqP = InCoCeqP) ∧
    (InCeqP = InCoCeqP → ClosedUnderRedDTT InCeqP ∧ ClosedUnderSymDiff InCeqP) := by
  have hComplEq : ClosedUnderCompl InCeqP ↔ InCeqP = InCoCeqP := by
    constructor
    · intro hCompl
      funext L
      apply propext
      constructor
      · intro hL; exact hCompl L hL
      · intro hCoL
        have hNotNot := hCompl (langCompl L) hCoL
        have heq : langCompl (langCompl L) = L := by funext x; simp [langCompl]
        rwa [heq] at hNotNot
    · intro heq A hA
      have hCoA : InCoCeqP A := heq ▸ hA
      exact hCoA
  have h1tt : ClosedUnderRed1TT InCeqP ↔ ClosedUnderCompl InCeqP :=
    closed_red1TT_iff_closed_compl (fun _ h => inP_subset_inCeqP h) inCeqP_closed_redM
      (fun hp hA hB => inCeqP_closed_ifP hp hA hB)
  refine ⟨h1tt.trans hComplEq, hComplEq, fun heq => ?_⟩
  have hCompl : ClosedUnderCompl InCeqP := hComplEq.mpr heq
  constructor
  · intro L A hA ⟨qs, hqs, hspec⟩
    have hComplA := hCompl A hA
    have hComplL : InCeqP (langCompl L) := by
      refine inCeqP_closed_redCTT (langCompl L) (langCompl A) hComplA ⟨qs, hqs, fun x => ?_⟩
      rw [langCompl, hspec x]
      induction qs x with
      | nil => rfl
      | cons q rest ih => simp only [List.any_cons, List.all_cons, Bool.not_or, langCompl, ih]
    have hLL : langCompl (langCompl L) = L := by funext x; simp [langCompl]
    rw [← hLL]
    exact hCompl _ hComplL
  · intro A B hA hB
    have h1 := inCeqP_closed_inter A (langCompl B) hA (hCompl B hB)
    have h2 := inCeqP_closed_inter (langCompl A) B (hCompl A hA) hB
    have hU := inCeqP_closed_union _ _ h1 h2
    have hSym : langUnion (langInter A (langCompl B)) (langInter (langCompl A) B) =
        langSymDiff A B := by
      funext x; simp only [langUnion, langInter, langCompl, langSymDiff]
      cases A x <;> cases B x <;> rfl
    rwa [hSym] at hU

/-- **Companion Theorem 2D (`FewP` Closure-Implies-Collapse Characterization):**
Closure of `FewP` under `≤_{1-tt}^p`, `Compl`, and `SymDiff` are all unconditionally equivalent to
`FewP = co-FewP`. -/
theorem fewp_closed_1tt_iff_fewp_eq_cofewp :
    (ClosedUnderRed1TT InFewP ↔ InFewP = InCoFewP) ∧
    (ClosedUnderCompl InFewP ↔ InFewP = InCoFewP) ∧
    (ClosedUnderSymDiff InFewP ↔ InFewP = InCoFewP) := by
  have hComplEq : ClosedUnderCompl InFewP ↔ InFewP = InCoFewP := by
    constructor
    · intro hCompl
      funext L
      apply propext
      constructor
      · intro hL; exact hCompl L hL
      · intro hCoL
        have hNotNot := hCompl (langCompl L) hCoL
        have heq : langCompl (langCompl L) = L := by funext x; simp [langCompl]
        rwa [heq] at hNotNot
    · intro heq A hA
      have hCoA : InCoFewP A := heq ▸ hA
      exact hCoA
  have h1tt : ClosedUnderRed1TT InFewP ↔ ClosedUnderCompl InFewP :=
    closed_red1TT_iff_closed_compl
      (fun _ h => inUP_subset_inFewP (inP_subset_inUP h)) inFewP_closed_redM
      (fun hp hA hB => inFewP_closed_ifP hp hA hB)
  have hSym : ClosedUnderSymDiff InFewP ↔ ClosedUnderCompl InFewP := by
    constructor
    · intro hS A hA
      have hTrue : InFewP (fun _ => true) :=
        inUP_subset_inFewP (inP_subset_inUP (bmPolyTimeFn_const [true]))
      have hRes := hS (fun _ => true) A hTrue hA
      have heq : langSymDiff (fun _ => true) A = langCompl A := by
        funext x; simp [langSymDiff, langCompl]
      rwa [heq] at hRes
    · intro hCompl A B hA hB
      have h1 := inFewP_closed_inter A (langCompl B) hA (hCompl B hB)
      have h2 := inFewP_closed_inter (langCompl A) B (hCompl A hA) hB
      have hU := inFewP_closed_union _ _ h1 h2
      have heq : langUnion (langInter A (langCompl B)) (langInter (langCompl A) B) =
          langSymDiff A B := by
        funext x; simp only [langUnion, langInter, langCompl, langSymDiff]
        cases A x <;> cases B x <;> rfl
      rwa [heq] at hU
  exact ⟨h1tt.trans hComplEq, hComplEq, hSym.trans hComplEq⟩

/-! ## Section 3: Flagship Theorem 3 — Sharpness Counterexamples & Kernel-Checked Witnesses -/

/-- Concrete 3-bit threshold predicate accepting words with `bitsToNat w < k`. -/
def lt3Pred (k : Nat) (w : Word) : Bool :=
  decide (bitsToNat w < k)

/-- Concrete 3-bit verifier with constant accepting witness count `k` (for `k ≤ 8`). -/
def verConst3 (k : Nat) : PolyVerifier where
  eval := fun _ w => lt3Pred k w
  poly := (corePolyTimeFn_iff_bmPolyTimeFn _).mp
    ((core_comp core_ltBits (core_pair core_snd (core_const (natToBits k)))).of_eq fun p => by
      simp [lt3Pred, bitsToNat_natToBits])
  wCoeff := 3
  wDeg := 0

/-- Exact witness count of `verConst3 k` for `k ≤ 8`: literally `k` on every input `x`. -/
theorem witnessCount_verConst3 {k : Nat} (hk : k ≤ 8) (x : Word) :
    witnessCount (verConst3 k) x = k := by
  unfold witnessCount verConst3 PolyVerifier.wLen lt3Pred
  simpa using countWords_lt_nat 3 k (by omega)

/-- **Flagship Theorem 3A (Sum-of-Squares Cancellation Sharpness):**
Proves concretely why naive linear-sum cancellation `(#V₁ - t₁) + (#V₂ - t₂) = 0` (equivalently
`#V₁ + #V₂ = t₁ + t₂`) FAILS to capture `C=P` conjunction: on the concrete 3-bit verifiers
`verConst3 3` (`#V₁ = 3`) and `verConst3 1` (`#V₂ = 1`) with targets `t₁ = 2, t₂ = 2`, BOTH
individual equalities fail (`3 ≠ 2` and `1 ≠ 2`), yet the naive linear sum cancels to `0`
(`3 + 1 = 4 = 2 + 2`), whereas Ogiwara–Hemachandra's non-negative quadratic sum-of-squares
strictly rejects (`66 ≠ 64`). -/
theorem linear_sum_fails_ceqp_conjunction :
    let V₁ := verConst3 3
    let V₂ := verConst3 1
    let t₁ := 2
    let t₂ := 2
    let c₁ := countWords 3 (lt3Pred 3)
    let c₂ := countWords 3 (lt3Pred 1)
    -- (1) Concrete 3-bit counts verified by `decide`:
    (c₁ = 3 ∧ c₂ = 1) ∧
    -- (2) Both individual `C=P` checks fail:
    (c₁ ≠ t₁ ∧ c₂ ≠ t₂) ∧
    -- (3) Naive linear sum cancels to a false positive (`(3 - 2) + (1 - 2) = 0`, `3 + 1 = 2 + 2`):
    (((c₁ : Int) - t₁) + ((c₂ : Int) - t₂) = 0 ∧ c₁ + c₂ = t₁ + t₂) ∧
    -- (4) Quadratic sum-of-squares strictly detects the failure (`66 ≠ 64`):
    (((c₁ : Int) - t₁) ^ 2 + ((c₂ : Int) - t₂) ^ 2 = 2 ∧
      (c₁ * c₁ + 2 * t₁ * (8 - c₁) + t₁ * t₁) + (c₂ * c₂ + 2 * t₂ * (8 - c₂) + t₂ * t₂) = 66 ∧
      2 * t₁ * 8 + 2 * t₂ * 8 = 64 ∧
      (c₁ * c₁ + 2 * t₁ * (8 - c₁) + t₁ * t₁) + (c₂ * c₂ + 2 * t₂ * (8 - c₂) + t₂ * t₂) ≠
        2 * t₁ * 8 + 2 * t₂ * 8) ∧
    -- (5) Exact `PolyVerifier` witness counts on every input `x`:
    (∀ x : Word,
      witnessCount V₁ x = 3 ∧ witnessCount V₂ x = 1 ∧
      witnessCount (verSum V₁ V₂) x = t₁ + t₂) := by
  refine ⟨by decide, by decide, by decide, by decide, fun x => ?_⟩
  have h1 : witnessCount (verConst3 3) x = 3 := witnessCount_verConst3 (by decide) x
  have h2 : witnessCount (verConst3 1) x = 1 := witnessCount_verConst3 (by decide) x
  rw [witnessCount_verSum, h1, h2]
  exact ⟨rfl, rfl, rfl⟩

/-- First concrete `UP` language: words whose first bit is `true`. -/
def upLangFirstTrue : Language := fun x => x.headD false

/-- Second concrete `UP` language: words whose second bit is `true`. -/
def upLangSecondTrue : Language := fun x => x.tail.headD false

private theorem inP_upLangFirstTrue : InP upLangFirstTrue :=
  (corePolyTimeFn_iff_bmPolyTimeFn _).mp
    ((core_ite core_headBit (core_const [true]) (core_const [false])).of_eq fun x => by
      cases x with | nil => rfl | cons b _ => cases b <;> rfl)

private theorem inP_upLangSecondTrue : InP upLangSecondTrue :=
  (corePolyTimeFn_iff_bmPolyTimeFn _).mp
    ((core_ite (core_comp core_headBit core_tailW)
      (core_const [true]) (core_const [false])).of_eq fun x => by
      cases x with
      | nil => rfl
      | cons _ r => cases r with | nil => rfl | cons b _ => cases b <;> rfl)

/-- Concrete unambiguous `UP` verifier for `upLangFirstTrue`. -/
def verUPFirstTrue : PolyVerifier := verOfP upLangFirstTrue inP_upLangFirstTrue

/-- Concrete unambiguous `UP` verifier for `upLangSecondTrue`. -/
def verUPSecondTrue : PolyVerifier := verOfP upLangSecondTrue inP_upLangSecondTrue

/-- **Flagship Theorem 3B (Non-Disjoint `UP` Union Ambiguity Sharpness):**
(1) General theorem: for ANY two `UP` verifiers `V₁, V₂` recognizing `A, B`, at every overlap
input `x ∈ A ∩ B`, their naive tagged union `verSum V₁ V₂` has exact witness count `2 > 1`,
violating the `UP` uniqueness invariant.
(2) Concrete witness: `verUPFirstTrue` and `verUPSecondTrue` are distinct unambiguous `UP`
verifiers (`∀ x, # ≤ 1`), yet on `x = [true, true] ∈ A ∩ B`, their tagged union `verSum` accepts
TWO distinct length-1 witnesses `[false]` and `[true]` (`count = 2 > 1`, verified by `decide`). -/
theorem overlapping_up_union_breaks_uniqueness :
    -- (1) General overlap blowup for any two `UP` verifiers:
    (∀ (V₁ V₂ : PolyVerifier) (A B : Language),
      (∀ x, A x = true ↔ witnessCount V₁ x = 1) →
      (∀ x, B x = true ↔ witnessCount V₂ x = 1) →
      ∀ x, A x = true → B x = true →
        witnessCount (verSum V₁ V₂) x = 2 ∧ ¬ (witnessCount (verSum V₁ V₂) x ≤ 1)) ∧
    -- (2) Concrete non-disjoint `UP` pair with witness count `2` on `[true, true]`:
    ((∀ x, witnessCount verUPFirstTrue x ≤ 1) ∧
      (∀ x, witnessCount verUPSecondTrue x ≤ 1) ∧
      upLangFirstTrue [true, false] = true ∧ upLangSecondTrue [true, false] = false ∧
      upLangFirstTrue [false, true] = false ∧ upLangSecondTrue [false, true] = true ∧
      witnessCount (verSum verUPFirstTrue verUPSecondTrue) [true, true] = 2 ∧
      (verSum verUPFirstTrue verUPSecondTrue).eval [true, true] [false] = true ∧
      (verSum verUPFirstTrue verUPSecondTrue).eval [true, true] [true] = true ∧
      ([false] : Word) ≠ [true]) := by
  constructor
  · intro V₁ V₂ A B hA hB x hAx hBx
    rw [witnessCount_verSum, (hA x).mp hAx, (hB x).mp hBx]
    decide
  · refine ⟨fun x => ?_, fun x => ?_, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide⟩
    · rw [verUPFirstTrue, witnessCount_verOfP]; cases upLangFirstTrue x <;> decide
    · rw [verUPSecondTrue, witnessCount_verOfP]; cases upLangSecondTrue x <;> decide

/-- Concrete 3-bit single-witness (`UP`) predicate accepting solely `[false, true, false]`. -/
def upUnique3Pred (w : Word) : Bool :=
  w == [false, true, false]

/-- Concrete non-negative sum-of-squares LHS over a list of `(count, target)` pairs on a 3-bit
(`N = 8`) witness space. -/
def sosLHS3 (pairs : List (Nat × Nat)) : Nat :=
  (pairs.map (fun ct => ct.1 * ct.1 + 2 * ct.2 * (8 - ct.1) + ct.2 * ct.2)).sum

/-- Concrete sum-of-squares RHS over a list of `(count, target)` pairs on a 3-bit (`N = 8`) witness
space. -/
def sosRHS3 (pairs : List (Nat × Nat)) : Nat :=
  (pairs.map (fun ct => 2 * ct.2 * 8)).sum

/-- **Flagship Theorem 3C (Kernel-Checked `rfl`/`decide` Witnesses on Concrete 3-Bit Spaces):**
Directly evaluates and certifies by kernel computation (`rfl`/`decide`) on `bitstrings 3`:
1. `⊕P` parity-ring identities (`Compl`, `∩`, `SymDiff`, `∪`) on concrete 3-bit predicates
   `lt3Pred 3` (odd count `3`) and `lt3Pred 2` (even count `2`);
2. `C=P` sum-of-squares 3-conjunction with targets `t = [2, 1, 3]` (`N = 8`):
   - exact match `[2, 1, 3]` yields `sosLHS3 = 96 = sosRHS3`;
   - linear-cancellation false-positive `[3, 0, 3]` (same linear sum `6`) yields
     `sosLHS3 = 98 ≠ 96 = sosRHS3`;
3. `UP ⊆ ⊕P` witness on `bitstrings 3`: `upUnique3Pred` has count `1` (unique and odd), while
   `fun _ => false` has count `0` (empty and even). -/
theorem oh91_kernel_verified_witnesses :
    -- (1) Exact 3-bit base counts & `⊕P` parity-ring identities:
    (countWords 3 (lt3Pred 3) = 3 ∧ countWords 3 (lt3Pred 2) = 2 ∧
      -- `Compl` (`1 + #V` flips parity):
      countWords 4 (fun w => match w with
        | false :: r => r.all (!·)
        | true :: r => lt3Pred 3 r
        | [] => false) = 4 ∧
      countWords 4 (fun w => match w with
        | false :: r => r.all (!·)
        | true :: r => lt3Pred 2 r
        | [] => false) = 3 ∧
      -- `∩` (`#V₁ · #V₂` preserves oddness iff both odd):
      countWords 6 (fun w => lt3Pred 3 (w.take 3) && lt3Pred 3 (w.drop 3)) = 9 ∧
      countWords 6 (fun w => lt3Pred 3 (w.take 3) && lt3Pred 2 (w.drop 3)) = 6 ∧
      -- `SymDiff` (`#V₁ + #V₂` parity = XOR):
      countWords 4 (fun w => match w with
        | false :: r => lt3Pred 3 r
        | true :: r => lt3Pred 3 r
        | [] => false) = 6 ∧
      countWords 4 (fun w => match w with
        | false :: r => lt3Pred 3 r
        | true :: r => lt3Pred 2 r
        | [] => false) = 5 ∧
      -- `∪` (`a + b + a·b mod 2` parity = OR):
      (countWords 3 (lt3Pred 3) + countWords 3 (lt3Pred 2) +
        countWords 3 (lt3Pred 3) * countWords 3 (lt3Pred 2)) % 2 = 1 ∧
      (countWords 3 (lt3Pred 2) + countWords 3 (lt3Pred 2) +
        countWords 3 (lt3Pred 2) * countWords 3 (lt3Pred 2)) % 2 = 0) ∧
    -- (2) `C=P` sum-of-squares 3-conjunction (`t = [2, 1, 3]` on 3-bit space `N = 8`):
    (let cMatch := [countWords 3 (lt3Pred 2), countWords 3 (lt3Pred 1), countWords 3 (lt3Pred 3)]
     let cCancel := [countWords 3 (lt3Pred 3), countWords 3 (lt3Pred 0), countWords 3 (lt3Pred 3)]
     let targets := [2, 1, 3]
     cMatch = targets ∧
     cCancel.sum = targets.sum ∧
     sosLHS3 (cMatch.zip targets) = 96 ∧
     sosRHS3 (cMatch.zip targets) = 96 ∧
     sosLHS3 (cMatch.zip targets) = sosRHS3 (cMatch.zip targets) ∧
     sosLHS3 (cCancel.zip targets) = 98 ∧
     sosLHS3 (cCancel.zip targets) ≠ sosRHS3 (cCancel.zip targets)) ∧
    -- (3) `UP ⊆ ⊕P` concrete 3-bit witness space:
    (countWords 3 upUnique3Pred = 1 ∧ countWords 3 upUnique3Pred % 2 = 1 ∧
      countWords 3 (fun _ => false) = 0 ∧ countWords 3 (fun _ => false) % 2 = 0) := by
  refine ⟨by decide, by decide, by decide⟩

end PNP.OH91ClosureCollapseAndSharpnessTheorem
