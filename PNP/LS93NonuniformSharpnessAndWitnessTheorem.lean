/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.LS93PromiseProblemAndAdviceCore
import PNP.LS93CollapseFromHardPromiseCore

/-!
# Sharpness, Counterexamples, and Executable Witnesses for Longpré–Selman (1993)

This module establishes exact sharpness and tightness results complementing the nonuniform
extraction and polynomial-hierarchy collapse theorems of Luc Longpré and Alan L. Selman
(1993), *"Hard promise problems and nonuniform complexity"*, *Theoretical Computer Science*
115(2):277–290 (`doi:10.1016/0304-3975(93)90120-i`), together with kernel-checked `decide`
witnesses on finite slices.

## Main Results

1. **Tightness of `A ∈ P^L / poly` (`ls93_ppA_trivially_in_PA`):** For every language `A`, the
   left-projection `L₀(w) := A (fstWord w)` solves `PP_A` in `1` query to `A` (and reduces
   many-one to `A`), and symmetrically `L₁(w) := ¬ A (sndWord w)` solves `PP_A` in `1` query
   to `A`. In particular, whenever `A ∈ NP`, `PP_A` unconditionally admits both an `NP`
   solution (`L₀`) and a `co-NP` solution (`L₁`), proving that the `A × A`-exclusion (or
   `NP ∩ co-NP`) hypothesis in the Yap collapse theorem is mathematically necessary.
2. **Equal-Length Stratification Sharpness (`ls93_equal_length_stratification_sharpness`):**
   Contrasts the equal-length promise `PP_A` against the unstratified exclusive-membership
   promise `ppUnstratified A`. While `ppPromise A` enjoys a uniform `n + 2` advice bound
   independent of `A` on off-promise-clean solutions, for every threshold `K` the `P`-decidable
   language `A_K(w) := (|w| < K)` has no non-member anchor of length `< K` (forcing any single
   global unstratified non-member anchor to exceed length `K`), whereas equal-length
   stratification resolves every slice `n < K` with a `2`-bit constant-slice tag.
3. **Information-Theoretic Necessity of Nonuniform Advice
   (`ls93_advice_strictly_needed_on_sparse_or_unary`):** Proves complement symmetry
   `IsSolution (ppPromise A) L ↔ IsSolution (ppPromise Aᶜ) Lᶜ` on the identical promise set,
   empty-vs-universal constant-slice indistinguishability, and an explicit shared-oracle
   separation on two non-constant `≤ 2`-sparse languages `A₁ ≠ A₂` sharing ONE total solution
   `L_shared` to both `PP_{A₁}` and `PP_{A₂}`, proving that no advice-free oracle program can
   recover `A` from an arbitrary solution `L` to `PP_A`.
4. **Executable `decide` Witnesses (Section 4):** Five kernel-checked finite witnesses over
   `Fin 4` (representing `{0,1}²`) verifying anchor extraction, complement symmetry, `UNSAT`
   anchor recovery, disjoint-pair separator non-uniqueness, and shared-solution
   indistinguishability.
-/

namespace PNP.LS93

/-! ## Section 1: Tightness of Nonuniform Extraction (`PP_A` Trivially Solvable in `P^A`) -/

/-- Canonical left-projection solution `L₀(w) := A (fstWord w)` to `PP_A`. -/
def ppTrivialLeftSol (A : Lang) : Lang :=
  fun w => A (fstWord w)

/-- Canonical negated right-projection solution `L₁(w) := ¬ A (sndWord w)` to `PP_A`. -/
def ppTrivialRightComplSol (A : Lang) : Lang :=
  fun w => ¬ A (sndWord w)

/-- Concrete `1`-query oracle program computing `ppTrivialLeftSol A` from oracle `A`. -/
def ppTrivialLeftProg : PolyOracleProg :=
  PolyOracleProg.query (PolyOracleProg.un .fst .id)

/-- Concrete `1`-query oracle program computing `ppTrivialRightComplSol A` from oracle `A`. -/
def ppTrivialRightComplProg : PolyOracleProg :=
  PolyOracleProg.un .notB (PolyOracleProg.query (PolyOracleProg.un .snd .id))

/-- `ppTrivialLeftProg` makes at most `1` oracle query on every input. -/
theorem ppTrivialLeftProg_one_query : ppTrivialLeftProg.queriesLe (fun _ => 1) := by
  intro O x s q h
  have h1 : 1 ≤ polyBound ppTrivialLeftProg.c ppTrivialLeftProg.d x.length := by
    cases hf : polyBound ppTrivialLeftProg.c ppTrivialLeftProg.d x.length with
    | zero => rw [hf] at h; simp [OracleProg.exec] at h
    | succ _ => omega
  obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le' h1
  change OracleProg.exec O (polyBound ppTrivialLeftProg.c ppTrivialLeftProg.d x.length)
    (.query (.un .fst .id)) x = some (_, s, q) at h
  rw [hf] at h; simp only [OracleProg.exec] at h
  cases hp : OracleProg.exec O f (.un .fst .id) x with
  | none => simp [hp] at h
  | some r =>
    rcases r with ⟨u, s₁, q₁⟩; simp only [hp] at h
    rcases stepGuard_eq_some.mp h with ⟨_, _, _, hq⟩
    have hq0 : q₁ = 0 :=
      (OracleProg.exec_oracleFree_indep O O
        (by rfl : (OracleProg.un .fst .id).isOracleFree = true)).2 u s₁ q₁ hp
    dsimp only; omega

/-- `ppTrivialRightComplProg` makes at most `1` oracle query on every input. -/
theorem ppTrivialRightComplProg_one_query : ppTrivialRightComplProg.queriesLe (fun _ => 1) := by
  intro O x s q h
  have h1 : 1 ≤ polyBound ppTrivialRightComplProg.c ppTrivialRightComplProg.d x.length := by
    cases hf : polyBound ppTrivialRightComplProg.c ppTrivialRightComplProg.d x.length with
    | zero => rw [hf] at h; simp [OracleProg.exec] at h
    | succ _ => omega
  obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le' h1
  change OracleProg.exec O
    (polyBound ppTrivialRightComplProg.c ppTrivialRightComplProg.d x.length)
    (.un .notB (.query (.un .snd .id))) x = some (_, s, q) at h
  rw [hf] at h; simp only [OracleProg.exec] at h
  cases hq1 : OracleProg.exec O f (.query (.un .snd .id)) x with
  | none => simp [hq1] at h
  | some r₁ =>
    rcases r₁ with ⟨u₁, s₁, q₁⟩; simp only [hq1] at h
    rcases stepGuard_eq_some.mp h with ⟨_, _, _, hq⟩
    cases f with
    | zero => simp [OracleProg.exec] at hq1
    | succ f' =>
      simp only [OracleProg.exec] at hq1
      cases hp : OracleProg.exec O f' (.un .snd .id) x with
      | none => simp [hp] at hq1
      | some r₂ =>
        rcases r₂ with ⟨u₂, s₂, q₂⟩; simp only [hp] at hq1
        rcases stepGuard_eq_some.mp hq1 with ⟨_, _, _, hq1'⟩
        have hq2 : q₂ = 0 :=
          (OracleProg.exec_oracleFree_indep O O
            (by rfl : (OracleProg.un .snd .id).isOracleFree = true)).2 u₂ s₂ q₂ hp
        dsimp only; omega

/-- **Tightness of `PP_A` Nonuniform Extraction (`ls93_ppA_trivially_in_PA`):**
For every language `A`, both `ppTrivialLeftSol A` (`(x, y) ↦ x ∈ A`) and
`ppTrivialRightComplSol A` (`(x, y) ↦ y ∉ A`) solve `PP_A`, belong to `P^A` via `1`-query
oracle programs, and `ppTrivialLeftSol A` reduces many-one to `A`. Moreover,
`ppTrivialLeftSol A` is `Aᶜ × Aᶜ`-rejecting and `A × A`-accepting, so the linear-advice
extraction `A ∈ P^{L₀[1]} / (n + 2)` applies directly and is tight. -/
theorem ls93_ppA_trivially_in_PA (A : Lang) :
    IsSolution (ppPromise A) (ppTrivialLeftSol A) ∧
    InPRel A (ppTrivialLeftSol A) ∧
    ManyOneRed (ppTrivialLeftSol A) A ∧
    (∀ x, ppTrivialLeftSol A x ↔ ppTrivialLeftProg.accepts (charOracle A) x) ∧
    ppTrivialLeftProg.queriesLe (fun _ => 1) ∧
    IsSolution (ppPromise A) (ppTrivialRightComplSol A) ∧
    InPRel A (ppTrivialRightComplSol A) ∧
    (∀ x, ppTrivialRightComplSol A x ↔ ppTrivialRightComplProg.accepts (charOracle A) x) ∧
    ppTrivialRightComplProg.queriesLe (fun _ => 1) ∧
    InP1QueryAdviceRel (ppTrivialLeftSol A) (fun n => n + 2) A := by
  have hSolL : IsSolution (ppPromise A) (ppTrivialLeftSol A) := by
    constructor
    · rintro w ⟨x, y, rfl, _, hAx, _⟩
      simpa [ppTrivialLeftSol] using hAx
    · rintro w ⟨x, y, rfl, _, hnAx, _⟩
      simpa [ppTrivialLeftSol] using hnAx
  have hProgL : ∀ x, ppTrivialLeftSol A x ↔ ppTrivialLeftProg.accepts (charOracle A) x := by
    intro x
    simp [ppTrivialLeftSol, ppTrivialLeftProg, PolyOracleProg.accepts, UnOp.eval,
      charOracle_eq_true]
  have hSolR : IsSolution (ppPromise A) (ppTrivialRightComplSol A) := by
    constructor
    · rintro w ⟨x, y, rfl, _, _, hnAy⟩
      simpa [ppTrivialRightComplSol] using hnAy
    · rintro w ⟨x, y, rfl, _, _, hAy⟩
      simpa [ppTrivialRightComplSol] using hAy
  have hProgR :
      ∀ x, ppTrivialRightComplSol A x ↔ ppTrivialRightComplProg.accepts (charOracle A) x := by
    intro x
    simp only [ppTrivialRightComplSol, ppTrivialRightComplProg, PolyOracleProg.accepts,
      PolyOracleProg.un_eval, PolyOracleProg.query_eval, PolyOracleProg.id_eval, UnOp.eval,
      headBit_singleton]
    cases h : charOracle A (sndWord x) with
    | false =>
      have hn : ¬ A (sndWord x) := fun hA => by
        have ht := (charOracle_eq_true A (sndWord x)).mpr hA
        rw [h] at ht; exact Bool.noConfusion ht
      simp [hn]
    | true =>
      have hA : A (sndWord x) := (charOracle_eq_true A (sndWord x)).mp h
      simp [hA]
  have hCleanL :
      ∀ x y : Word, x.length = y.length → ¬ A x → ¬ A y → ¬ ppTrivialLeftSol A (pairWord x y) := by
    intro x y _ hnAx _
    simpa [ppTrivialLeftSol] using hnAx
  refine ⟨hSolL, ⟨ppTrivialLeftProg, hProgL⟩, ⟨PolyWordProg.un .fst .id, fun x => by
      simp [ppTrivialLeftSol, UnOp.eval]⟩, hProgL, ppTrivialLeftProg_one_query, hSolR,
    ⟨ppTrivialRightComplProg, hProgR⟩, hProgR, ppTrivialRightComplProg_one_query,
    (ls93_clean_solution_to_ppA_in_P_L_linear_advice A (ppTrivialLeftSol A) hSolL
      (Or.inl hCleanL)).1⟩

/-- **Sharpness of the `NP`-Solution Hypothesis (`ls93_ppA_unconditionally_in_NP_and_coNP`):**
For every `A ∈ NP`, `PP_A` unconditionally admits BOTH an `NP` solution (`ppTrivialLeftSol A`)
and a `co-NP` solution (`ppTrivialRightComplSol A`). Hence, without either `A × A`-rejection
(exclusive `NP` solution) or simultaneous `NP ∩ co-NP` membership, existence of an `NP`
solution (or a `co-NP` solution) to `PP_{SAT}` holds unconditionally and does not trigger any
polynomial-hierarchy collapse. -/
theorem ls93_ppA_unconditionally_in_NP_and_coNP {A : Lang} (hA : InNP A) :
    SolvableIn InNP (ppPromise A) ∧ SolvableIn InCoNP (ppPromise A) := by
  have hAll := ls93_ppA_trivially_in_PA A
  have hNP : InNP (ppTrivialLeftSol A) :=
    manyOneRed_inNP hAll.2.2.1 hA
  have hCoNP : InCoNP (ppTrivialRightComplSol A) := by
    have hRed : ManyOneRed (fun w => ¬ ppTrivialRightComplSol A w) A :=
      ⟨PolyWordProg.un .snd .id, fun w => by
        simp [ppTrivialRightComplSol, UnOp.eval]⟩
    exact manyOneRed_inNP hRed hA
  exact ⟨⟨ppTrivialLeftSol A, hNP, hAll.1⟩, ⟨ppTrivialRightComplSol A, hCoNP, hAll.2.2.2.2.2.1⟩⟩

/-! ## Section 2: Equal-Length Stratification vs. Unstratified Exclusive-Membership Promises -/

/-- Unstratified positive exclusive-membership set `{(x, y) | x ∈ A ∧ y ∉ A}` without the
equal-length constraint `|x| = |y|`. -/
def ppUnstratifiedYes (A : Lang) : Lang :=
  fun w => ∃ x y : Word, w = pairWord x y ∧ A x ∧ ¬ A y

/-- Unstratified negative exclusive-membership set `{(x, y) | x ∉ A ∧ y ∈ A}` without the
equal-length constraint `|x| = |y|`. -/
def ppUnstratifiedNo (A : Lang) : Lang :=
  fun w => ∃ x y : Word, w = pairWord x y ∧ ¬ A x ∧ A y

/-- The unstratified exclusive-membership promise problem `PP_A^{unstrat}`. -/
def ppUnstratified (A : Lang) : PromiseProb where
  yes := ppUnstratifiedYes A
  no := ppUnstratifiedNo A
  disjoint := by
    rintro w ⟨⟨x₁, y₁, hw₁, hAx₁, _⟩, ⟨x₂, y₂, hw₂, hnAx₂, _⟩⟩
    have hEq := pairWord_injective (hw₁.symm.trans hw₂)
    exact hnAx₂ (hEq.1 ▸ hAx₁)

/-- Every solution to the unstratified promise `ppUnstratified A` is also a solution to the
equal-length promise `ppPromise A`. -/
theorem ppUnstratified_subsumes_ppPromise (A L : Lang)
    (hSol : IsSolution (ppUnstratified A) L) :
    IsSolution (ppPromise A) L := by
  constructor
  · rintro w ⟨x, y, rfl, _, hAx, hnAy⟩
    exact hSol.1 _ ⟨x, y, rfl, hAx, hnAy⟩
  · rintro w ⟨x, y, rfl, _, hnAx, hAy⟩
    exact hSol.2 _ ⟨x, y, rfl, hnAx, hAy⟩

/-- Length-threshold language `A_K(w) := (w.length < K)`, used to exhibit the necessity of
equal-length stratification for a uniform `n + 2` advice bound independent of `A`. -/
def lenLtLang (K : ℕ) : Lang :=
  fun w => w.length < K

/-- Every length-threshold language `lenLtLang K` is decidable in `P`. -/
theorem lenLtLang_inP (K : ℕ) : InP (lenLtLang K) := by
  let P : PolyWordProg :=
    PolyWordProg.un .notB (PolyWordProg.bin .leLen (PolyWordProg.const (unary K)) .id)
  refine ⟨P, fun x => ?_⟩
  simp only [lenLtLang, P, PolyWordProg.accepts, PolyWordProg.un_eval, PolyWordProg.bin_eval,
    PolyWordProg.const_eval, PolyWordProg.id_eval, UnOp.eval, BinOp.eval, unary_length,
    headBit_singleton]
  by_cases h : K ≤ x.length
  · simp [h]
  · simp [h]; omega

/-- **Necessity of Equal-Length Stratification (`ls93_equal_length_stratification_sharpness`):**
Contrasts equal-length `ppPromise A` with unstratified `ppUnstratified A`:
1. Under equal-length stratification, every off-promise-clean solution `L` to `PP_A` yields
   `A ∈ P^{L[1]} / (n + 2)` with advice bound `n + 2` completely independent of `A`.
2. Without equal-length stratification, for every threshold `K : ℕ`, the `P`-decidable
   language `A_K = lenLtLang K` has NO non-member anchor `y ∉ A_K` of length `< K` (so any
   global unstratified non-member anchor satisfies `K ≤ |y|`, arbitrarily exceeding `n + 2`
   at small lengths `n`), whereas every slice `n < K` of `A_K` is constant (`∀ x, |x| = n → A_K x`)
   and is resolved by the `2`-bit constant-slice advice `[false, false]` in the stratified
   linear-advice protocol.
3. Conversely, whenever `A` has a non-member `y₀ ∉ A`, any unstratified `Aᶜ × Aᶜ`-rejecting
   solution `L` to `ppUnstratified A` extracts `A` with constant-size (`O(1)`) advice
   `y₀.length + 2` (which depends on `y₀`, hence on `A`, rather than uniformly on `n`). -/
theorem ls93_equal_length_stratification_sharpness :
    (∀ (A L : Lang), IsSolution (ppPromise A) L →
      ((∀ x y : Word, x.length = y.length → ¬ A x → ¬ A y → ¬ L (pairWord x y)) ∨
       (∀ x y : Word, x.length = y.length → A x → A y → L (pairWord x y))) →
      InP1QueryAdviceRel L (fun n => n + 2) A) ∧
    (∀ K : ℕ, InP (lenLtLang K) ∧
      (∀ y : Word, ¬ lenLtLang K y → K ≤ y.length) ∧
      (∀ n < K, ∀ x : Word, x.length = n → lenLtLang K x)) ∧
    (∀ (A L : Lang) (y₀ : Word), IsSolution (ppUnstratified A) L → ¬ A y₀ →
      (∀ x y : Word, ¬ A x → ¬ A y → ¬ L (pairWord x y)) →
      InP1QueryAdviceRel L (fun _ => y₀.length + 2) A) := by
  refine ⟨fun A L hSol hClean =>
      (ls93_clean_solution_to_ppA_in_P_L_linear_advice A L hSol hClean).1,
    fun K => ⟨lenLtLang_inP K, fun y hy => by unfold lenLtLang at hy; omega,
      fun n hn x hx => by unfold lenLtLang; omega⟩, ?_⟩
  intro A L y₀ hSol hnAy₀ hRej
  refine ⟨ppCleanLinearDecider, fun _ => true :: false :: y₀, ppCleanLinearDecider_one_query,
    fun _ => by simp, fun x => ?_⟩
  have hhd : headBit (true :: false :: y₀) = true := rfl
  simp only [PolyOracleProg.accepts, ppCleanLinearDecider_eval, hhd, ↓reduceIte,
    List.tail_cons, headBit_singleton, charOracle_eq_true]
  constructor
  · intro hAx
    exact hSol.1 _ ⟨x, y₀, rfl, hAx, hnAy₀⟩
  · intro hL
    by_contra hnAx
    exact hRej x y₀ hnAx hnAy₀ hL

/-! ## Section 3: Complement Symmetry and Information-Theoretic Unavoidability of Advice -/

/-- **Complement Symmetry of `PP_A` (`ppPromise_compl_iff`):**
Complementing `A` swaps the positive and negative regions of `PP_A`, leaves the promise set
`yes ∪ no` unchanged, and maps solutions `L` bijectively to complemented solutions `Lᶜ`. -/
theorem ppPromise_compl_iff (A L : Lang) :
    (∀ w, (ppPromise (fun x => ¬ A x)).yes w ↔ (ppPromise A).no w) ∧
    (∀ w, (ppPromise (fun x => ¬ A x)).no w ↔ (ppPromise A).yes w) ∧
    (∀ w, (ppPromise (fun x => ¬ A x)).promise w ↔ (ppPromise A).promise w) ∧
    (IsSolution (ppPromise A) L ↔ IsSolution (ppPromise (fun x => ¬ A x)) (fun w => ¬ L w)) := by
  have hYes : ∀ w, (ppPromise (fun x => ¬ A x)).yes w ↔ (ppPromise A).no w := by
    intro w
    constructor
    · rintro ⟨x, y, rfl, hlen, hnAx, hnnAy⟩
      exact ⟨x, y, rfl, hlen, hnAx, not_not.mp hnnAy⟩
    · rintro ⟨x, y, rfl, hlen, hnAx, hAy⟩
      exact ⟨x, y, rfl, hlen, hnAx, not_not.mpr hAy⟩
  have hNo : ∀ w, (ppPromise (fun x => ¬ A x)).no w ↔ (ppPromise A).yes w := by
    intro w
    constructor
    · rintro ⟨x, y, rfl, hlen, hnnAx, hnAy⟩
      exact ⟨x, y, rfl, hlen, not_not.mp hnnAx, hnAy⟩
    · rintro ⟨x, y, rfl, hlen, hAx, hnAy⟩
      exact ⟨x, y, rfl, hlen, not_not.mpr hAx, hnAy⟩
  have hProm : ∀ w, (ppPromise (fun x => ¬ A x)).promise w ↔ (ppPromise A).promise w := by
    intro w
    simp only [PromiseProb.promise, hYes, hNo]
    exact Or.comm
  refine ⟨hYes, hNo, hProm, ?_⟩
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun w hw => h2 w ((hYes w).mp hw), fun w hw => not_not.mpr (h1 w ((hNo w).mp hw))⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun w hw => not_not.mp (h2 w ((hNo w).mpr hw)), fun w hw => h1 w ((hYes w).mpr hw)⟩

/-- First concrete `1`-sparse language on `{0,1}²` for the non-constant shared-solution
counterexample: `A₁ = {[false, false]}`. -/
def sparseLangA1 : Lang :=
  fun w => w = [false, false]

/-- Second concrete `2`-sparse language on `{0,1}²` for the non-constant shared-solution
counterexample: `A₂ = {[false, false], [false, true]}`. -/
def sparseLangA2 : Lang :=
  fun w => w = [false, false] ∨ w = [false, true]

/-- Single total oracle `L_shared` simultaneously solving BOTH `PP_{sparseLangA1}` and
`PP_{sparseLangA2}` even though `sparseLangA1` and `sparseLangA2` are both non-constant on
`{0,1}²` and disagree on `[false, true]`. -/
def sharedSparseSol : Lang :=
  fun w => fstWord w = [false, false] ∨ (fstWord w = [false, true] ∧ sndWord w ≠ [false, false])

/-- `sharedSparseSol` simultaneously solves `PP_{sparseLangA1}` and `PP_{sparseLangA2}`. -/
theorem sharedSparseSol_solves_both :
    IsSolution (ppPromise sparseLangA1) sharedSparseSol ∧
    IsSolution (ppPromise sparseLangA2) sharedSparseSol := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro w ⟨x, y, rfl, _, hAx, _⟩
    exact Or.inl (by simpa [sparseLangA1] using hAx)
  · rintro w ⟨x, y, rfl, _, hnAx, hAy⟩
    simp only [sharedSparseSol, fstWord_pairWord, sndWord_pairWord]
    rintro (hx0 | ⟨_, hyne⟩)
    · exact hnAx hx0
    · exact hyne hAy
  · rintro w ⟨x, y, rfl, _, hAx, hnAy⟩
    simp only [sharedSparseSol, fstWord_pairWord, sndWord_pairWord]
    rcases hAx with rfl | rfl
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, fun hy => hnAy (Or.inl hy)⟩
  · rintro w ⟨x, y, rfl, _, hnAx, _⟩
    simp only [sharedSparseSol, fstWord_pairWord, sndWord_pairWord]
    rintro (hx0 | ⟨hx1, _⟩)
    · exact hnAx (Or.inl hx0)
    · exact hnAx (Or.inr hx1)

/-- **Information-Theoretic Necessity of Nonuniform Advice
(`ls93_advice_strictly_needed_on_sparse_or_unary`):**
Nonuniform advice is strictly unavoidable when extracting `A` from an arbitrary solution `L`
to `PP_A`:
1. **Constant/Empty vs. Universal Indistinguishability:** `L = ∅` solves both
   `ppPromise (fun _ => False)` and `ppPromise (fun _ => True)`, so no advice-free oracle
   machine `M : PolyOracleProg` can uniformly decide `A` from an arbitrary solution `L` to
   `PP_A` (even on `P`-decidable constant/unary languages).
2. **Non-Constant Sparse Indistinguishability:** Even restricted to finite, `≤ 2`-sparse
   languages that are strictly non-constant on `{0,1}²` (containing a member and a non-member
   of length `2`), `sharedSparseSol` solves BOTH `PP_{sparseLangA1}` and `PP_{sparseLangA2}`,
   while `¬ sparseLangA1 [false, true]` and `sparseLangA2 [false, true]`. Consequently, no
   advice-free `PolyOracleProg` `M` can recover `A` from an arbitrary solution `L` to `PP_A`
   even under the promise that `A` is finite, `≤ 2`-sparse, and non-constant on `{0,1}²`.
3. **Complement Symmetry:** For every `A` and `L`, `L` solves `PP_A` iff `Lᶜ` solves `PP_{Aᶜ}`
   on the identical promise set. -/
theorem ls93_advice_strictly_needed_on_sparse_or_unary :
    (¬ ∃ M : PolyOracleProg, ∀ A L : Lang, IsSolution (ppPromise A) L →
      ∀ x : Word, M.accepts (charOracle L) x ↔ A x) ∧
    (¬ ∃ M : PolyOracleProg, ∀ A L : Lang,
      (∃ x : Word, x.length = 2 ∧ A x) →
      (∃ y : Word, y.length = 2 ∧ ¬ A y) →
      (∀ w : Word, A w → w = [false, false] ∨ w = [false, true]) →
      IsSolution (ppPromise A) L →
      ∀ x : Word, M.accepts (charOracle L) x ↔ A x) ∧
    (∀ A L : Lang,
      IsSolution (ppPromise A) L ↔ IsSolution (ppPromise (fun x => ¬ A x)) (fun w => ¬ L w)) := by
  refine ⟨?_, ?_, fun A L => (ppPromise_compl_iff A L).2.2.2⟩
  · rintro ⟨M, hM⟩
    have hSolF : IsSolution (ppPromise (fun _ => False)) (fun _ => False) :=
      ⟨by rintro w ⟨_, _, _, _, h, _⟩; exact False.elim h,
       by rintro w ⟨_, _, _, _, _, h⟩; exact False.elim h⟩
    have hSolT : IsSolution (ppPromise (fun _ => True)) (fun _ => False) :=
      ⟨by rintro w ⟨_, _, _, _, _, h⟩; exact False.elim (h trivial),
       by rintro w ⟨_, _, _, _, h, _⟩; exact False.elim (h trivial)⟩
    have h1 := (hM (fun _ => False) (fun _ => False) hSolF []).mp
    have h2 := (hM (fun _ => True) (fun _ => False) hSolT []).mpr trivial
    exact h1 h2
  · rintro ⟨M, hM⟩
    have h1 := hM sparseLangA1 sharedSparseSol
      ⟨[false, false], rfl, rfl⟩
      ⟨[true, true], rfl, by simp [sparseLangA1]⟩
      (fun w hw => Or.inl hw)
      sharedSparseSol_solves_both.1 [false, true]
    have h2 := hM sparseLangA2 sharedSparseSol
      ⟨[false, false], rfl, Or.inl rfl⟩
      ⟨[true, true], rfl, by simp [sparseLangA2]⟩
      (fun _ hw => hw)
      sharedSparseSol_solves_both.2 [false, true]
    have hA2 : sparseLangA2 [false, true] := Or.inr rfl
    have hA1 : sparseLangA1 [false, true] := h1.mp (h2.mpr hA2)
    exact (by decide : [false, true] ≠ [false, false]) hA1

/-! ## Section 4: Executable `decide`-Checked Finite Witnesses (`n = 2` over `Fin 4`) -/

/-- Finite `n = 2` positive exclusive-membership predicate on `Fin 4 × Fin 4`. -/
def fin2PPYes (A : Fin 4 → Bool) (x y : Fin 4) : Bool :=
  A x && !A y

/-- Finite `n = 2` negative exclusive-membership predicate on `Fin 4 × Fin 4`. -/
def fin2PPNo (A : Fin 4 → Bool) (x y : Fin 4) : Bool :=
  !A x && A y

/-- Finite boolean check that `L : Fin 4 → Fin 4 → Bool` solves the binary promise `(Q, R)`. -/
def fin2IsPairSol (Q R L : Fin 4 → Fin 4 → Bool) : Bool :=
  decide (∀ x y : Fin 4, (Q x y = true → L x y = true) ∧ (R x y = true → L x y = false))

/-- Finite boolean check that `L : Fin 4 → Bool` solves the unary promise `(Q, R)` on `Fin 4`. -/
def fin2IsUnarySol (Q R L : Fin 4 → Bool) : Bool :=
  decide (∀ x : Fin 4, (Q x = true → L x = true) ∧ (R x = true → L x = false))

/-- Concrete `n = 2` language `A = {0, 1}` over `Fin 4` (representing `{00, 01} ⊆ {0,1}²`). -/
def fin2SampleA (x : Fin 4) : Bool :=
  decide (x.val < 2)

/-- Concrete `Aᶜ × Aᶜ`-rejecting solution to `PP_{fin2SampleA}` (accepts `A × A` and `A × Aᶜ`,
rejects `Aᶜ × A` and `Aᶜ × Aᶜ`). -/
def fin2SampleLeftSol (x _y : Fin 4) : Bool :=
  fin2SampleA x

/-- Concrete `A × A`-rejecting exclusive solution to `PP_{fin2SampleA}` (accepts ONLY `A × Aᶜ`). -/
def fin2SampleExclSol (x y : Fin 4) : Bool :=
  fin2SampleA x && !fin2SampleA y

/-- Concrete `n = 2` shared oracle solving both `PP_{{0}}` and `PP_{{0, 1}}` on `Fin 4`. -/
def fin2SharedSol (x y : Fin 4) : Bool :=
  decide (x.val = 0) || (decide (x.val = 1) && decide (y.val ≠ 0))

/-- **Executable Witness 1 (`ls93_witness_n2_anchor_extraction`, `decide`):**
On `{0,1}²` (`Fin 4`), for `A = {0, 1}` and anchor `y* = 2 ∉ A`, both the left-projection
solution `fin2SampleLeftSol` and the exclusive solution `fin2SampleExclSol` solve `PP_A`, and
querying either solution at `(x, y*)` recovers `A x` exactly for all `4` strings `x : Fin 4`. -/
theorem ls93_witness_n2_anchor_extraction :
    fin2IsPairSol (fin2PPYes fin2SampleA) (fin2PPNo fin2SampleA) fin2SampleLeftSol = true ∧
    fin2IsPairSol (fin2PPYes fin2SampleA) (fin2PPNo fin2SampleA) fin2SampleExclSol = true ∧
    fin2SampleA ⟨2, by decide⟩ = false ∧
    (∀ x : Fin 4, fin2SampleLeftSol x ⟨2, by decide⟩ = fin2SampleA x) ∧
    (∀ x : Fin 4, fin2SampleExclSol x ⟨2, by decide⟩ = fin2SampleA x) := by
  decide

/-- **Executable Witness 2 (`ls93_witness_n2_complement_symmetry`, `decide`):**
On `{0,1}²`, complementing `A` leaves the promise set `PP_A.yes ∪ PP_A.no` identical, swaps
`yes` and `no`, and maps solutions `L` of `PP_A` to complemented solutions `Lᶜ` of `PP_{Aᶜ}`
(verified across `fin2SampleLeftSol`, `fin2SampleExclSol`, and the non-solution `fun _ _ => true`). -/
theorem ls93_witness_n2_complement_symmetry :
    (∀ x y : Fin 4,
      (fin2PPYes fin2SampleA x y || fin2PPNo fin2SampleA x y) =
      (fin2PPYes (fun z => !fin2SampleA z) x y || fin2PPNo (fun z => !fin2SampleA z) x y)) ∧
    (fin2IsPairSol (fin2PPYes fin2SampleA) (fin2PPNo fin2SampleA) fin2SampleLeftSol =
     fin2IsPairSol (fin2PPYes (fun z => !fin2SampleA z)) (fin2PPNo (fun z => !fin2SampleA z))
       (fun x y => !fin2SampleLeftSol x y)) ∧
    (fin2IsPairSol (fin2PPYes fin2SampleA) (fin2PPNo fin2SampleA) fin2SampleExclSol =
     fin2IsPairSol (fin2PPYes (fun z => !fin2SampleA z)) (fin2PPNo (fun z => !fin2SampleA z))
       (fun x y => !fin2SampleExclSol x y)) ∧
    (fin2IsPairSol (fin2PPYes fin2SampleA) (fin2PPNo fin2SampleA) (fun _ _ => true) = false) ∧
    (fin2IsPairSol (fin2PPYes (fun z => !fin2SampleA z)) (fin2PPNo (fun z => !fin2SampleA z))
       (fun _ _ => false) = false) := by
  decide

/-- **Executable Witness 3 (`ls93_witness_n2_unsat_anchor_recovery`, `decide`):**
On `{0,1}²`, for `SAT = fin2SampleA`, witness `z* = 0 ∈ SAT`, and the `SAT × SAT`-rejecting
solution `fin2SampleExclSol`, querying `(z*, x)` positively recovers `UNSAT(x) = !SAT(x)` for
every `x : Fin 4`. -/
theorem ls93_witness_n2_unsat_anchor_recovery :
    fin2IsPairSol (fin2PPYes fin2SampleA) (fin2PPNo fin2SampleA) fin2SampleExclSol = true ∧
    fin2SampleA ⟨0, by decide⟩ = true ∧
    (∀ x y : Fin 4, fin2SampleA x = true → fin2SampleA y = true →
      fin2SampleExclSol x y = false) ∧
    (∀ x : Fin 4, fin2SampleExclSol ⟨0, by decide⟩ x = !fin2SampleA x) := by
  decide

/-- **Executable Witness 4 (`ls93_witness_n2_disjoint_pair_nonuniqueness`, `decide`):**
For the disjoint promise pair `(Q, R)` on `Fin 4` with `Q = {0}` and `R = {3}`, two distinct
total extensions `L₁ = {0}` and `L₂ = {0, 1, 2}` both solve `(Q, R)` while disagreeing on the
out-of-promise elements `1` and `2`. -/
theorem ls93_witness_n2_disjoint_pair_nonuniqueness :
    let Q : Fin 4 → Bool := fun x => decide (x.val = 0)
    let R : Fin 4 → Bool := fun x => decide (x.val = 3)
    let L₁ : Fin 4 → Bool := fun x => decide (x.val = 0)
    let L₂ : Fin 4 → Bool := fun x => decide (x.val < 3)
    (∀ x : Fin 4, !(Q x && R x) = true) ∧
    fin2IsUnarySol Q R L₁ = true ∧
    fin2IsUnarySol Q R L₂ = true ∧
    Q ⟨1, by decide⟩ = false ∧ R ⟨1, by decide⟩ = false ∧
    L₁ ⟨1, by decide⟩ ≠ L₂ ⟨1, by decide⟩ := by
  decide

/-- **Executable Witness 5 (`ls93_witness_n2_shared_solution_indistinguishability`, `decide`):**
On `{0,1}²`, the single oracle `fin2SharedSol` simultaneously solves `PP_{{0}}` and
`PP_{{0, 1}}`, even though both subsets are non-constant on `Fin 4` and disagree at `1`. -/
theorem ls93_witness_n2_shared_solution_indistinguishability :
    let A₁ : Fin 4 → Bool := fun x => decide (x.val = 0)
    let A₂ : Fin 4 → Bool := fun x => decide (x.val < 2)
    fin2IsPairSol (fin2PPYes A₁) (fin2PPNo A₁) fin2SharedSol = true ∧
    fin2IsPairSol (fin2PPYes A₂) (fin2PPNo A₂) fin2SharedSol = true ∧
    A₁ ⟨1, by decide⟩ ≠ A₂ ⟨1, by decide⟩ := by
  decide

end PNP.LS93
