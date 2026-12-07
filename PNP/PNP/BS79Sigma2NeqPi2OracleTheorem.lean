/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BS79CountingFoolingLemmaCore

/-!
# Baker & Selman (1979): `∃ A, Σ_2^{P,A} ≠ Π_2^{P,A}`, Relativization Barrier, and Sharpness

This module completes the formalization of Theodore P. Baker and Alan L. Selman,
*"A second step toward the polynomial hierarchy"*, *Theoretical Computer Science* **8**(2):177–187
(1979), `doi:10.1016/0304-3975(79)90043-4`.

## Main Theorems

1. **Interleaved Staged Diagonalization & Explicit Computable Oracle `bs79Oracle` (Section 1–2):**
   Interleaves even stages (diagonalizing every `Σ_2^P` oracle machine `enumWitnessMachine e`
   against `bs79Lang` on disjoint even lengths `2 * n_s` via `findFoolingGrid`) with odd stages
   (diagonalizing every `co-NP^P` oracle machine `enumWitnessMachine e` against `bgsOddLang` on
   disjoint odd lengths `2 * n_s + 1` via `findOddFoolingSlice`).
   - **`baker_selman_1979_sigma2_neq_pi2`:** `∃ A, InPi2P A (bs79Lang A) ∧ ¬InSigma2P A (bs79Lang A)`,
     hence unconditionally `∃ A, {L | InSigma2P A L} ≠ {L | InPi2P A L}`.
   - **`exists_oracle_full_second_level_tower`:** One single computable oracle `bs79Oracle`
     simultaneously witnesses `P^A ⊊ NP^A`, `P^A ⊊ co-NP^A`, `NP^A ≠ co-NP^A`, `NP^A ⊊ Σ_2^{P,A}`,
     `co-NP^A ⊊ Π_2^{P,A}`, and `Σ_2^{P,A} ≠ Π_2^{P,A}`.
2. **Collapsing Oracle `collapseOracle` & Relativization Barrier (Section 3):**
   Constructs a length-stratified universal oracle `collapseOracle` by strong recursion on query
   length together with a concrete linear-overhead `P^{collapseOracle}` simulator program
   `collapseSimProg`, proving `Σ_2^{P,B} = Π_2^{P,B} = P^B` (`collapseOracle_collapse_all`).
   Combined with `bs79Oracle`, this yields the full relativization barrier
   (`sigma2_eq_pi2_relativization_barrier`): `Σ_2^P = Π_2^P` holds relative to `collapseOracle`
   and fails relative to `bs79Oracle`.
3. **Sharpness & Kernel-Checked `decide` Witnesses (Section 4):**
   - **Query-budget sharpness (`exp_query_budget_decides_bs79`):** With `2 ^ n` oracle queries per
     universal branch, a `Σ_2`-style bounded-query verifier (with `0`-bit existential witness)
     decides `bs79SlicePred A n` for every oracle `A` and every `n`.
   - **Witness-length sharpness (`exp_witness_one_query_decides_bs79`):** With an `n * 2^n`-bit
     existential lookup table `f : BitVec n → BitVec n`, just `1` query per universal branch
     decides `bs79SlicePred A n`.
   - **Kernel-checked `decide` witnesses (`n = 2, 3`):** Concrete small-`n` `q`-query verifiers on
     `4 × 4` and `8 × 8` grids with explicit fooling grids verified directly by `decide`.
-/

set_option autoImplicit false

namespace PNP.BS79Sigma2NeqPi2OracleTheorem

open PNP.BS79Sigma2OracleMachineCore
open PNP.BS79CountingFoolingLemmaCore

/-! ## Section 1: Interleaved Staged Diagonalization and Computable Oracle `bs79Oracle` -/

/-- State maintained across stages of the interleaved Baker–Selman diagonalization:
the partially constructed oracle and a cutoff strictly below all future modified slice lengths. -/
structure StageState where
  -- Current finite-support oracle approximation.
  oracle : Oracle
  -- Length cutoff such that all queries and slices committed by completed stages have length `≤ cut`.
  cut : Nat

/-- Choose the slice length `n` for diagonalizing against machine `M` above cutoff `prevCut`.
Guarantees `prevCut + 1 < n`, `2 * stepBudget M.timeBound n ≤ 2 ^ n`, and `M.witBound.eval n < 2 ^ n`. -/
def chooseStageLen (M : WitnessOracleMachine) (prevCut : Nat) : Nat :=
  expDominanceLen (((stepBudgetPoly M.timeBound).scale 2).add M.witBound) (prevCut + 1)

/-- `chooseStageLen M prevCut` strictly exceeds `prevCut + 1`. -/
theorem prevCut_add_one_lt_chooseStageLen (M : WitnessOracleMachine) (prevCut : Nat) :
    prevCut + 1 < chooseStageLen M prevCut :=
  minN_lt_expDominanceLen _ (prevCut + 1)

/-- `chooseStageLen M prevCut` satisfies the Baker–Selman query-budget threshold `2 * q ≤ 2^n`. -/
theorem chooseStageLen_query_threshold (M : WitnessOracleMachine) (prevCut : Nat) :
    2 * stepBudget M.timeBound (chooseStageLen M prevCut) ≤ 2 ^ chooseStageLen M prevCut := by
  set n := chooseStageLen M prevCut
  have hdom := eval_lt_two_pow_expDominanceLen
    (((stepBudgetPoly M.timeBound).scale 2).add M.witBound) (prevCut + 1)
  have hadd := PolyBound.le_eval_add ((stepBudgetPoly M.timeBound).scale 2) M.witBound n
  have hstep := stepBudget_le_poly M.timeBound n
  simp only [PolyBound.eval_scale] at hadd
  change ((stepBudgetPoly M.timeBound).scale 2 |>.add M.witBound).eval n < 2 ^ n at hdom
  omega

/-- `chooseStageLen M prevCut` satisfies the Baker–Selman witness-length threshold `w < 2^n`. -/
theorem chooseStageLen_wit_threshold (M : WitnessOracleMachine) (prevCut : Nat) :
    M.witBound.eval (chooseStageLen M prevCut) < 2 ^ chooseStageLen M prevCut := by
  set n := chooseStageLen M prevCut
  have hdom := eval_lt_two_pow_expDominanceLen
    (((stepBudgetPoly M.timeBound).scale 2).add M.witBound) (prevCut + 1)
  have hadd := PolyBound.le_eval_add ((stepBudgetPoly M.timeBound).scale 2) M.witBound n
  change ((stepBudgetPoly M.timeBound).scale 2 |>.add M.witBound).eval n < 2 ^ n at hdom
  omega

/-- `chooseStageLen M prevCut` also satisfies the BGS odd-slice threshold `q < 2^n`. -/
theorem chooseStageLen_bgs_threshold (M : WitnessOracleMachine) (prevCut : Nat) :
    stepBudget M.timeBound (chooseStageLen M prevCut) < 2 ^ chooseStageLen M prevCut := by
  have hq := chooseStageLen_query_threshold M prevCut
  have hpos : 0 < 2 ^ chooseStageLen M prevCut := Nat.pow_pos (by decide)
  omega

/-- Single diagonalization stage `s`:
- Even stages `s = 2 * e`: fool `Σ_2` machine `enumWitnessMachine e` on even slice `2 * n`.
- Odd stages `s = 2 * e + 1`: fool `co-NP` machine `enumWitnessMachine e` on odd slice `2 * n + 1`. -/
def stageStep (s : Nat) (st : StageState) : StageState :=
  let M := enumWitnessMachine (s / 2)
  let n := chooseStageLen M st.cut
  let newCut := max (2 * n + 1) (stepBudget M.timeBound n)
  if s % 2 = 0 then
    let G := findFoolingGrid M st.oracle n
    { oracle := patchEvenSlice st.oracle n G
      cut := newCut }
  else
    let S := findOddFoolingSlice M st.oracle n
    { oracle := patchOddSlice st.oracle n S
      cut := newCut }

/-- Stage state after `s` diagonalization stages (starting from the all-`false` oracle at cutoff `0`). -/
def stageAt : Nat → StageState
  | 0 => { oracle := fun _ => false, cut := 0 }
  | s + 1 => stageStep s (stageAt s)

/-- The length `n_s` chosen at stage `s`. -/
def stageLen (s : Nat) : Nat :=
  chooseStageLen (enumWitnessMachine (s / 2)) (stageAt s).cut

/-- Stage cutoffs are strictly increasing: `(stageAt s).cut < (stageAt (s + 1)).cut`. -/
theorem stageAt_cut_lt_succ (s : Nat) : (stageAt s).cut < (stageAt (s + 1)).cut := by
  change (stageAt s).cut < (stageStep s (stageAt s)).cut
  unfold stageStep
  have hn := prevCut_add_one_lt_chooseStageLen (enumWitnessMachine (s / 2)) (stageAt s).cut
  split_ifs <;> dsimp only <;> omega

/-- Stage cutoffs satisfy `s ≤ (stageAt s).cut` for every stage `s`. -/
theorem le_stageAt_cut : ∀ s : Nat, s ≤ (stageAt s).cut
  | 0 => Nat.le_refl 0
  | s + 1 => by
      have ih := le_stageAt_cut s
      have hlt := stageAt_cut_lt_succ s
      omega

/-- Stage cutoffs are monotone: `s₁ ≤ s₂ → (stageAt s₁).cut ≤ (stageAt s₂).cut`. -/
theorem stageAt_cut_mono {s₁ s₂ : Nat} (h : s₁ ≤ s₂) :
    (stageAt s₁).cut ≤ (stageAt s₂).cut := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact le_trans ih (Nat.le_of_lt (stageAt_cut_lt_succ _))

/-- Stage `s` never modifies any word of length at most `(stageAt s).cut`. -/
theorem stageAt_succ_eq_of_le_cut (s : Nat) (w : Word) (hw : w.length ≤ (stageAt s).cut) :
    (stageAt (s + 1)).oracle w = (stageAt s).oracle w := by
  change (stageStep s (stageAt s)).oracle w = (stageAt s).oracle w
  unfold stageStep
  have hn := prevCut_add_one_lt_chooseStageLen (enumWitnessMachine (s / 2)) (stageAt s).cut
  split_ifs
  · exact patchEvenSlice_ne_len _ _ _ (by omega)
  · exact patchOddSlice_ne_len _ _ _ (by omega)

/-- For any `s ≤ m`, words of length at most `(stageAt s).cut` have identical oracle answers at
stages `s` and `m`. -/
theorem stageAt_eq_of_le_cut {s m : Nat} (hsm : s ≤ m) (w : Word)
    (hw : w.length ≤ (stageAt s).cut) :
    (stageAt m).oracle w = (stageAt s).oracle w := by
  induction hsm with
  | refl => rfl
  | step hle ih =>
      rename_i k
      have hw' : w.length ≤ (stageAt k).cut := le_trans hw (stageAt_cut_mono hle)
      rw [stageAt_succ_eq_of_le_cut k w hw', ih]

/-- Explicit computable Baker–Selman oracle: evaluate at stage `w.length`, where `w` has already
permanently stabilized. -/
def bs79Oracle : Oracle :=
  fun w => (stageAt w.length).oracle w

/-- **Stabilization Lemma:** For every stage `s` and every word `w` with `w.length ≤ (stageAt s).cut`,
the limit oracle `bs79Oracle` agrees with `(stageAt s).oracle` on `w`. -/
theorem bs79Oracle_eq_stageAt_of_le_cut (s : Nat) (w : Word)
    (hw : w.length ≤ (stageAt s).cut) :
    bs79Oracle w = (stageAt s).oracle w := by
  unfold bs79Oracle
  let m := max s w.length
  have h1 : (stageAt m).oracle w = (stageAt s).oracle w :=
    stageAt_eq_of_le_cut (Nat.le_max_left s w.length) w hw
  have h2 : (stageAt m).oracle w = (stageAt w.length).oracle w :=
    stageAt_eq_of_le_cut (Nat.le_max_right s w.length) w (le_stageAt_cut w.length)
  rw [← h2, h1]

/-! ## Section 2: Flagship Theorem 1 — `∃ A, Σ_2^{P,A} ≠ Π_2^{P,A}` and Full Strict Tower -/

/-- Even stage `2 * e` forces `enumWitnessMachine e` to disagree with `bs79Lang bs79Oracle`
on `unaryWord (stageLen (2 * e))`. -/
theorem even_stage_diagonalizes (e : Nat) :
    evalSigma2Bool (enumWitnessMachine e) bs79Oracle (unaryWord (stageLen (2 * e))) ≠
      bs79Lang bs79Oracle (unaryWord (stageLen (2 * e))) := by
  set s := 2 * e
  have hs_div : s / 2 = e := by omega
  have hs_mod : s % 2 = 0 := by omega
  set M := enumWitnessMachine e
  set n := stageLen s
  have hn_eq : n = chooseStageLen M (stageAt s).cut := by
    simp [n, stageLen, M, hs_div]
  have hstage_eq : (stageAt (s + 1)).oracle =
      patchEvenSlice (stageAt s).oracle n (findFoolingGrid M (stageAt s).oracle n) := by
    change (stageStep s (stageAt s)).oracle = _
    simp only [stageStep, hs_mod, ↓reduceIte]
    have hdiv : enumWitnessMachine (s / 2) = M := by simp [M, hs_div]
    rw [hdiv, ← hn_eq]
  have hcut_eq : (stageAt (s + 1)).cut = max (2 * n + 1) (stepBudget M.timeBound n) := by
    change (stageStep s (stageAt s)).cut = _
    simp only [stageStep, hs_mod, ↓reduceIte]
    have hdiv : enumWitnessMachine (s / 2) = M := by simp [M, hs_div]
    rw [hdiv, ← hn_eq]
  have hagree_M : ∀ w : Word, w.length ≤ stepBudget M.timeBound (unaryWord n).length →
      bs79Oracle w = (stageAt (s + 1)).oracle w := by
    intro w hw
    rw [unaryWord_length] at hw
    exact bs79Oracle_eq_stageAt_of_le_cut (s + 1) w (by rw [hcut_eq]; omega)
  have heval_eq : evalSigma2Bool M bs79Oracle (unaryWord n) =
      evalSigma2Bool M (stageAt (s + 1)).oracle (unaryWord n) :=
    evalSigma2Bool_congr_below M (stageAt (s + 1)).oracle bs79Oracle (unaryWord n) hagree_M
  have hlang_eq : bs79Lang bs79Oracle (unaryWord n) =
      bs79Lang (stageAt (s + 1)).oracle (unaryWord n) := by
    apply Bool.eq_iff_iff.mpr
    rw [bs79Lang_unaryWord_iff, bs79Lang_unaryWord_iff]
    unfold bs79SlicePred
    constructor <;> (intro h y; obtain ⟨z, hz⟩ := h y; refine ⟨z, ?_⟩)
    · have ha := bs79Oracle_eq_stageAt_of_le_cut (s + 1) (encodePair y z)
        (by rw [encodePair_length, hcut_eq]; omega)
      rwa [← ha]
    · have ha := bs79Oracle_eq_stageAt_of_le_cut (s + 1) (encodePair y z)
        (by rw [encodePair_length, hcut_eq]; omega)
      rwa [ha]
  rw [heval_eq, hlang_eq, hstage_eq]
  have hq : 2 * stepBudget M.timeBound n ≤ 2 ^ n := by
    rw [hn_eq]; exact chooseStageLen_query_threshold M (stageAt s).cut
  have hw : M.witBound.eval n < 2 ^ n := by
    rw [hn_eq]; exact chooseStageLen_wit_threshold M (stageAt s).cut
  exact findFoolingGrid_fools M (stageAt s).oracle n hq hw

/-- Odd stage `2 * e + 1` forces `enumWitnessMachine e` (as a `co-NP` machine) to disagree with
`bgsOddLang bs79Oracle` on `unaryWord (stageLen (2 * e + 1))`. -/
theorem odd_stage_diagonalizes (e : Nat) :
    evalCoNPBool (enumWitnessMachine e) bs79Oracle (unaryWord (stageLen (2 * e + 1))) ≠
      bgsOddLang bs79Oracle (unaryWord (stageLen (2 * e + 1))) := by
  set s := 2 * e + 1
  have hs_div : s / 2 = e := by omega
  have hs_mod : s % 2 ≠ 0 := by omega
  set M := enumWitnessMachine e
  set n := stageLen s
  have hn_eq : n = chooseStageLen M (stageAt s).cut := by
    simp [n, stageLen, M, hs_div]
  have hstage_eq : (stageAt (s + 1)).oracle =
      patchOddSlice (stageAt s).oracle n (findOddFoolingSlice M (stageAt s).oracle n) := by
    change (stageStep s (stageAt s)).oracle = _
    simp only [stageStep, hs_mod, ↓reduceIte]
    have hdiv : enumWitnessMachine (s / 2) = M := by simp [M, hs_div]
    rw [hdiv, ← hn_eq]
  have hcut_eq : (stageAt (s + 1)).cut = max (2 * n + 1) (stepBudget M.timeBound n) := by
    change (stageStep s (stageAt s)).cut = _
    simp only [stageStep, hs_mod, ↓reduceIte]
    have hdiv : enumWitnessMachine (s / 2) = M := by simp [M, hs_div]
    rw [hdiv, ← hn_eq]
  have hagree_M : ∀ w : Word, w.length ≤ stepBudget M.timeBound (unaryWord n).length →
      bs79Oracle w = (stageAt (s + 1)).oracle w := by
    intro w hw
    rw [unaryWord_length] at hw
    exact bs79Oracle_eq_stageAt_of_le_cut (s + 1) w (by rw [hcut_eq]; omega)
  have heval_eq : evalCoNPBool M bs79Oracle (unaryWord n) =
      evalCoNPBool M (stageAt (s + 1)).oracle (unaryWord n) :=
    evalCoNPBool_congr_below M (stageAt (s + 1)).oracle bs79Oracle (unaryWord n) hagree_M
  have hlang_eq : bgsOddLang bs79Oracle (unaryWord n) =
      bgsOddLang (stageAt (s + 1)).oracle (unaryWord n) := by
    apply Bool.eq_iff_iff.mpr
    rw [bgsOddLang_eq_true_iff, bgsOddLang_eq_true_iff, unaryWord_length]
    unfold bgsOddSlicePred
    constructor <;> (rintro ⟨hu, y, hy⟩; refine ⟨hu, y, ?_⟩)
    · have ha := bs79Oracle_eq_stageAt_of_le_cut (s + 1) (encodeOdd y)
        (by rw [encodeOdd_length, hcut_eq]; omega)
      rwa [← ha]
    · have ha := bs79Oracle_eq_stageAt_of_le_cut (s + 1) (encodeOdd y)
        (by rw [encodeOdd_length, hcut_eq]; omega)
      rwa [ha]
  rw [heval_eq, hlang_eq, hstage_eq]
  have hq : stepBudget M.timeBound n < 2 ^ n := by
    rw [hn_eq]; exact chooseStageLen_bgs_threshold M (stageAt s).cut
  exact findOddFoolingSlice_fools M (stageAt s).oracle n hq

/-- `bs79Lang bs79Oracle ∉ Σ_2^{P, bs79Oracle}`. -/
theorem bs79Lang_not_inSigma2P : ¬InSigma2P bs79Oracle (bs79Lang bs79Oracle) := by
  rintro ⟨M, hM⟩
  obtain ⟨e, he⟩ := enumWitnessMachine_surjective M
  have hdiag := even_stage_diagonalizes e
  rw [he] at hdiag
  apply hdiag
  apply Bool.eq_iff_iff.mpr
  rw [evalSigma2Bool_eq_true_iff, hM]

/-- `compLang (bs79Lang bs79Oracle) ∉ Π_2^{P, bs79Oracle}`. -/
theorem comp_bs79Lang_not_inPi2P :
    ¬InPi2P bs79Oracle (compLang (bs79Lang bs79Oracle)) := by
  intro hpi
  have hsig := (inSigma2P_iff_inPi2P_comp bs79Oracle (bs79Lang bs79Oracle)).mpr hpi
  exact bs79Lang_not_inSigma2P hsig

/-- `bgsOddLang bs79Oracle ∉ co-NP^{bs79Oracle}`. -/
theorem bgsOddLang_not_inCoNP : ¬InCoNP bs79Oracle (bgsOddLang bs79Oracle) := by
  rintro ⟨M, hM⟩
  obtain ⟨e, he⟩ := enumWitnessMachine_surjective M
  have hdiag := odd_stage_diagonalizes e
  rw [he] at hdiag
  apply hdiag
  apply Bool.eq_iff_iff.mpr
  rw [evalCoNPBool_eq_true_iff, hM]

/-- **Flagship Theorem 1 (Baker & Selman 1979):**
There exists a computable oracle `A` (namely `bs79Oracle`) such that
`bs79Lang A ∈ Π_2^{P,A}` and `bs79Lang A ∉ Σ_2^{P,A}`, and dually
`compLang (bs79Lang A) ∈ Σ_2^{P,A}` and `compLang (bs79Lang A) ∉ Π_2^{P,A}`. -/
theorem baker_selman_1979_sigma2_neq_pi2 :
    ∃ A : Oracle,
      (InPi2P A (bs79Lang A) ∧ ¬InSigma2P A (bs79Lang A)) ∧
      (InSigma2P A (compLang (bs79Lang A)) ∧ ¬InPi2P A (compLang (bs79Lang A))) :=
  ⟨bs79Oracle,
   ⟨bs79Lang_inPi2P bs79Oracle, bs79Lang_not_inSigma2P⟩,
   ⟨comp_bs79Lang_inSigma2P bs79Oracle, comp_bs79Lang_not_inPi2P⟩⟩

/-- Class-level separation: `∃ A, Σ_2^{P,A} ≠ Π_2^{P,A}`. -/
theorem exists_oracle_sigma2_neq_pi2_classes :
    ∃ A : Oracle, {L : Lang | InSigma2P A L} ≠ {L : Lang | InPi2P A L} := by
  refine ⟨bs79Oracle, fun heq => ?_⟩
  have hmem : bs79Lang bs79Oracle ∈ {L : Lang | InPi2P bs79Oracle L} :=
    bs79Lang_inPi2P bs79Oracle
  rw [← heq] at hmem
  exact bs79Lang_not_inSigma2P hmem

/-- **Full Second-Level Strict Tower Theorem (`exists_oracle_full_second_level_tower`):**
The single computable oracle `bs79Oracle` simultaneously witnesses:
1. `P^A ⊊ NP^A` and `P^A ⊊ co-NP^A`,
2. `NP^A ≠ co-NP^A`,
3. `NP^A ⊊ Σ_2^{P,A}` and `co-NP^A ⊊ Π_2^{P,A}`,
4. `Σ_2^{P,A} ≠ Π_2^{P,A}`. -/
theorem exists_oracle_full_second_level_tower :
    ∃ A : Oracle,
      ((∀ L, InP A L → InNP A L) ∧ ∃ L, InNP A L ∧ ¬InP A L) ∧
      ((∀ L, InP A L → InCoNP A L) ∧ ∃ L, InCoNP A L ∧ ¬InP A L) ∧
      ({L : Lang | InNP A L} ≠ {L : Lang | InCoNP A L}) ∧
      ((∀ L, InNP A L → InSigma2P A L) ∧ ∃ L, InSigma2P A L ∧ ¬InNP A L) ∧
      ((∀ L, InCoNP A L → InPi2P A L) ∧ ∃ L, InPi2P A L ∧ ¬InCoNP A L) ∧
      ({L : Lang | InSigma2P A L} ≠ {L : Lang | InPi2P A L}) := by
  refine ⟨bs79Oracle, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ h => inP_subset_inNP h, bgsOddLang bs79Oracle, bgsOddLang_inNP bs79Oracle, ?_⟩
    intro hP
    exact bgsOddLang_not_inCoNP (inP_subset_inCoNP hP)
  · refine ⟨fun _ h => inP_subset_inCoNP h, compLang (bgsOddLang bs79Oracle),
      (inNP_iff_inCoNP_comp bs79Oracle (bgsOddLang bs79Oracle)).mp (bgsOddLang_inNP bs79Oracle), ?_⟩
    intro hP
    have hP' : InP bs79Oracle (bgsOddLang bs79Oracle) := (inP_comp_iff _ _).mp hP
    exact bgsOddLang_not_inCoNP (inP_subset_inCoNP hP')
  · intro heq
    have hmem : bgsOddLang bs79Oracle ∈ {L : Lang | InNP bs79Oracle L} :=
      bgsOddLang_inNP bs79Oracle
    rw [heq] at hmem
    exact bgsOddLang_not_inCoNP hmem
  · refine ⟨fun _ h => inNP_subset_inSigma2P h, compLang (bs79Lang bs79Oracle),
      comp_bs79Lang_inSigma2P bs79Oracle, ?_⟩
    intro hnp
    exact comp_bs79Lang_not_inPi2P (inNP_subset_inPi2P hnp)
  · refine ⟨fun _ h => inCoNP_subset_inPi2P h, bs79Lang bs79Oracle, bs79Lang_inPi2P bs79Oracle, ?_⟩
    intro hco
    exact bs79Lang_not_inSigma2P (inCoNP_subset_inSigma2P hco)
  · intro heq
    have hmem : bs79Lang bs79Oracle ∈ {L : Lang | InPi2P bs79Oracle L} :=
      bs79Lang_inPi2P bs79Oracle
    rw [← heq] at hmem
    exact bs79Lang_not_inSigma2P hmem

/-! ## Section 3: Flagship Theorem 2 — Collapsing Oracle `collapseOracle` & Relativization Barrier -/

/-- Self-delimiting bit doubling: `b ↦ [true, b]`, terminated by a lone `false`. -/
def doubleBits : Word → Word
  | [] => []
  | b :: bs => true :: b :: doubleBits bs

/-- Length of `doubleBits x` is `2 * x.length`. -/
@[simp] theorem doubleBits_length (x : Word) : (doubleBits x).length = 2 * x.length := by
  induction x with
  | nil => rfl
  | cons _ bs ih => simp [doubleBits, ih]; omega

/-- Canonical self-delimiting query tag encoding `(code, x, padLen)` for `collapseOracle`. -/
def collapseTag (code : Nat) (x : Word) (padLen : Nat) : Word :=
  List.replicate code true ++ [false] ++ doubleBits x ++ [false] ++ List.replicate padLen true

/-- Length of `collapseTag code x padLen`. -/
@[simp] theorem collapseTag_length (code : Nat) (x : Word) (padLen : Nat) :
    (collapseTag code x padLen).length = code + 1 + 2 * x.length + 1 + padLen := by
  simp [collapseTag]
  omega

/-- Parse leading unary `true` run terminated by `false`. -/
def parseUnaryTag : Word → Option (Nat × Word)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest =>
      match parseUnaryTag rest with
      | some (k, tl) => some (k + 1, tl)
      | none => none

/-- `parseUnaryTag` recovers `(code, rest)` from `List.replicate code true ++ false :: rest`. -/
theorem parseUnaryTag_replicate (code : Nat) (rest : Word) :
    parseUnaryTag (List.replicate code true ++ false :: rest) = some (code, rest) := by
  induction code with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, parseUnaryTag, ih]

/-- Parse a `doubleBits`-encoded word terminated by `false`. -/
def parseDoubleBits : Word → Option (Word × Word)
  | false :: rest => some ([], rest)
  | true :: b :: rest =>
      match parseDoubleBits rest with
      | some (xs, tl) => some (b :: xs, tl)
      | none => none
  | _ => none

/-- `parseDoubleBits` recovers `(x, rest)` from `doubleBits x ++ false :: rest`. -/
theorem parseDoubleBits_doubleBits (x rest : Word) :
    parseDoubleBits (doubleBits x ++ false :: rest) = some (x, rest) := by
  induction x with
  | nil => rfl
  | cons b bs ih =>
      simp only [doubleBits, List.cons_append, parseDoubleBits, ih]

/-- Exact inverse decoder for `collapseTag`. -/
def decodeCollapseTag (w : Word) : Option (Nat × Word × Nat) :=
  match parseUnaryTag w with
  | none => none
  | some (code, afterCode) =>
      match parseDoubleBits afterCode with
      | none => none
      | some (x, pad) =>
          if isUnary pad then some (code, x, pad.length) else none

/-- `decodeCollapseTag` inverts `collapseTag`. -/
@[simp] theorem decodeCollapseTag_collapseTag (code : Nat) (x : Word) (padLen : Nat) :
    decodeCollapseTag (collapseTag code x padLen) = some (code, x, padLen) := by
  unfold decodeCollapseTag collapseTag
  have h1 : List.replicate code true ++ [false] ++ doubleBits x ++ [false] ++
      List.replicate padLen true =
      List.replicate code true ++ false :: (doubleBits x ++ false :: List.replicate padLen true) := by
    simp [List.append_assoc]
  rw [h1, parseUnaryTag_replicate]
  dsimp only
  rw [parseDoubleBits_doubleBits]
  have hu : isUnary (List.replicate padLen true) = true := isUnary_unaryWord padLen
  simp [hu]

/-- Length-stratified universal `Σ_2`-collapsing oracle defined by structural recursion on the
length upper bound `n`. On a query `q` decoding to `(code, x, padLen)` with
`stepBudget M.timeBound x.length < q.length`, it returns `evalSigma2Bool M collapseOracle x`. -/
def collapseOracleAux : (n : Nat) → (q : Word) → q.length ≤ n → Bool
  | 0, _, _ => false
  | n + 1, q, hq =>
      match decodeCollapseTag q with
      | some (code, x, _) =>
          let M := enumWitnessMachine code
          if stepBudget M.timeBound x.length < q.length then
            let truncO : Oracle := fun w =>
              if hw : w.length < q.length then
                collapseOracleAux n w (by omega)
              else
                false
            evalSigma2Bool M truncO x
          else
            false
      | none => false

/-- `collapseOracleAux` is independent of the chosen length bound `n ≥ q.length`. -/
theorem collapseOracleAux_irrel :
    ∀ (n₁ n₂ : Nat) (q : Word) (h₁ : q.length ≤ n₁) (h₂ : q.length ≤ n₂),
      collapseOracleAux n₁ q h₁ = collapseOracleAux n₂ q h₂
  | 0, 0, _, _, _ => rfl
  | 0, n₂ + 1, q, h₁, h₂ => by
      have hq0 : q.length = 0 := Nat.eq_zero_of_le_zero h₁
      simp only [collapseOracleAux, hq0, Nat.not_lt_zero, ↓reduceIte]
      cases decodeCollapseTag q <;> rfl
  | n₁ + 1, 0, q, h₁, h₂ => by
      have hq0 : q.length = 0 := Nat.eq_zero_of_le_zero h₂
      simp only [collapseOracleAux, hq0, Nat.not_lt_zero, ↓reduceIte]
      cases decodeCollapseTag q <;> rfl
  | n₁ + 1, n₂ + 1, q, h₁, h₂ => by
      simp only [collapseOracleAux]
      cases decodeCollapseTag q with
      | none => rfl
      | some t =>
          rcases t with ⟨code, x, padLen⟩
          dsimp only
          split_ifs with hlt
          · apply evalSigma2Bool_congr_below
            intro w hw
            have hwlt : w.length < q.length := Nat.lt_of_le_of_lt hw hlt
            simp only [hwlt, ↓reduceDIte]
            exact collapseOracleAux_irrel n₁ n₂ w (by omega) (by omega)
          · rfl

/-- The universal collapsing oracle `collapseOracle`. -/
def collapseOracle : Oracle :=
  fun q => collapseOracleAux q.length q (Nat.le_refl _)

/-- On any sufficiently padded tag `collapseTag code x padLen`, `collapseOracle` returns the exact
`Σ_2^{P, collapseOracle}` acceptance bit of `enumWitnessMachine code` on `x`. -/
theorem collapseOracle_collapseTag (code : Nat) (x : Word) (padLen : Nat)
    (hlt : stepBudget (enumWitnessMachine code).timeBound x.length <
      (collapseTag code x padLen).length) :
    collapseOracle (collapseTag code x padLen) =
      evalSigma2Bool (enumWitnessMachine code) collapseOracle x := by
  set q := collapseTag code x padLen
  have hpos : 0 < q.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
  obtain ⟨m, hm⟩ : ∃ m, q.length = m + 1 := ⟨q.length - 1, by omega⟩
  unfold collapseOracle
  rw [collapseOracleAux_irrel q.length (m + 1) q (Nat.le_refl _) (by omega)]
  simp only [collapseOracleAux, q, decodeCollapseTag_collapseTag, hlt, ↓reduceIte]
  apply evalSigma2Bool_congr_below
  intro w hw
  have hwlt : w.length < (collapseTag code x padLen).length := Nat.lt_of_le_of_lt hw hlt
  simp only [hwlt, ↓reduceDIte]
  exact collapseOracleAux_irrel m w.length w (by omega) (Nat.le_refl _)

/-- Build the prefix of `code` `pushQ true` instructions followed by `pushQ false`. -/
def pushCodePrefix (code : Nat) : OracleProgram :=
  (List.range code).map (fun i => OracleInstr.pushQ true (i + 1)) ++
    [OracleInstr.pushQ false (code + 1)]

/-- Length of `pushCodePrefix code` is `code + 1`. -/
@[simp] theorem pushCodePrefix_length (code : Nat) : (pushCodePrefix code).length = code + 1 := by
  simp [pushCodePrefix]

/-- Concrete deterministic `P^{collapseOracle}` simulator program for machine index `code`:
builds `collapseTag code x (clockBuf.length)` on the query tape, queries `collapseOracle`,
and halts with the oracle's answer. -/
def collapseSimProg (code : Nat) : OracleProgram :=
  pushCodePrefix code ++
  [ -- code + 1: read x and append doubleBits x onto qRev
    .readX (code + 2) (code + 4) (code + 6),
    -- code + 2: x-bit = false => push true then false
    .pushQ true (code + 3),
    -- code + 3
    .pushQ false (code + 1),
    -- code + 4: x-bit = true => push true then true
    .pushQ true (code + 5),
    -- code + 5
    .pushQ true (code + 1),
    -- code + 6: separator false after doubleBits x
    .pushQ false (code + 7),
    -- code + 7: drain clockBuf into padding trues on qRev
    .readClock (code + 8) (code + 9),
    -- code + 8
    .pushQ true (code + 7),
    -- code + 9: query collapseOracle
    .queryOracle (code + 11) (code + 10),
    -- code + 10: accept
    .halt true,
    -- code + 11: reject
    .halt false ]

/-- Lookup into `collapseSimProg code` at index `i < code`. -/
private theorem collapseSimProg_get_lt (code i : Nat) (hi : i < code) :
    (collapseSimProg code)[i]? = some (.pushQ true (i + 1)) := by
  unfold collapseSimProg pushCodePrefix
  rw [List.append_assoc, List.getElem?_append_left (by simp; omega)]
  rw [List.getElem?_map, List.getElem?_range hi]
  rfl

/-- Lookup into `collapseSimProg code` at index `code`. -/
private theorem collapseSimProg_get_code (code : Nat) :
    (collapseSimProg code)[code]? = some (.pushQ false (code + 1)) := by
  unfold collapseSimProg pushCodePrefix
  rw [List.append_assoc, List.getElem?_append_right (by simp)]
  simp

/-- Lookup into `collapseSimProg code` at offset `code + 1 + k`. -/
private theorem collapseSimProg_get_tail (code k : Nat) :
    (collapseSimProg code)[code + 1 + k]? =
      ([OracleInstr.readX (code + 2) (code + 4) (code + 6),
        .pushQ true (code + 3), .pushQ false (code + 1),
        .pushQ true (code + 5), .pushQ true (code + 1),
        .pushQ false (code + 7), .readClock (code + 8) (code + 9),
        .pushQ true (code + 7), .queryOracle (code + 11) (code + 10),
        .halt true, .halt false])[k]? := by
  unfold collapseSimProg
  rw [List.getElem?_append_right (by simp)]
  simp

/-- Executing the prefix `i .. code` of `collapseSimProg code` pushes `(code - i)` `true`s and
`false` onto `qRev`, arriving at `pc = code + 1`. -/
private theorem collapseSim_prefix (code : Nat) (A : Oracle) :
    ∀ (rem : Nat) (x clock q : Word) (steps : Nat),
      rem ≤ code → rem + 1 ≤ steps →
      runSteps (collapseSimProg code) A steps ⟨code - rem, x, [], [], clock, q, []⟩ =
        runSteps (collapseSimProg code) A (steps - (rem + 1))
          ⟨code + 1, x, [], [], clock, false :: List.replicate rem true ++ q, []⟩
  | 0, x, clock, q, steps, _, hsteps => by
      obtain ⟨s, rfl⟩ : ∃ s, steps = s + 1 := ⟨steps - 1, by omega⟩
      simp only [Nat.sub_zero, runSteps, collapseSimProg_get_code, Nat.add_sub_cancel,
        List.replicate_zero, List.cons_append, List.nil_append]
  | rem + 1, x, clock, q, steps, hle, hsteps => by
      obtain ⟨s, rfl⟩ : ∃ s, steps = s + 1 := ⟨steps - 1, by omega⟩
      have hlt : code - (rem + 1) < code := by omega
      have hsucc : code - (rem + 1) + 1 = code - rem := by omega
      have hstep : runSteps (collapseSimProg code) A (s + 1)
          ⟨code - (rem + 1), x, [], [], clock, q, []⟩ =
          runSteps (collapseSimProg code) A s ⟨code - rem, x, [], [], clock, true :: q, []⟩ := by
        simp only [runSteps, collapseSimProg_get_lt code _ hlt, hsucc]
      rw [hstep, collapseSim_prefix code A rem x clock (true :: q) s (by omega) (by omega)]
      have hsub : s - (rem + 1) = s + 1 - (rem + 1 + 1) := by omega
      have hrep : false :: List.replicate rem true ++ (true :: q) =
          false :: List.replicate (rem + 1) true ++ q := by
        simp [List.cons_append, List.replicate_succ', List.append_assoc]
      rw [hsub, hrep]

/-- Executing the `x`-doubling loop of `collapseSimProg code` at `pc = code + 1`. -/
private theorem collapseSim_doubleX (code : Nat) (A : Oracle) :
    ∀ (xs clock q : Word) (steps : Nat),
      3 * xs.length + 1 ≤ steps →
      runSteps (collapseSimProg code) A steps ⟨code + 1, xs, [], [], clock, q, []⟩ =
        runSteps (collapseSimProg code) A (steps - (3 * xs.length + 1))
          ⟨code + 6, [], [], [], clock, (doubleBits xs).reverse ++ q, []⟩
  | [], clock, q, steps, hsteps => by
      obtain ⟨s, rfl⟩ : ∃ s, steps = s + 1 := ⟨steps - 1, by omega⟩
      have hget : (collapseSimProg code)[code + 1]? =
          some (.readX (code + 2) (code + 4) (code + 6)) := by
        simpa using collapseSimProg_get_tail code 0
      simp only [runSteps, hget, List.length_nil, Nat.mul_zero, Nat.zero_add, Nat.add_sub_cancel,
        doubleBits, List.reverse_nil, List.nil_append]
  | b :: bs, clock, q, steps, hsteps => by
      obtain ⟨s, rfl⟩ : ∃ s, steps = s + 3 := ⟨steps - 3, by simp at hsteps; omega⟩
      have hget0 : (collapseSimProg code)[code + 1]? =
          some (.readX (code + 2) (code + 4) (code + 6)) := by
        simpa using collapseSimProg_get_tail code 0
      have hget1 : (collapseSimProg code)[code + 2]? = some (.pushQ true (code + 3)) := by
        simpa [Nat.add_assoc] using collapseSimProg_get_tail code 1
      have hget2 : (collapseSimProg code)[code + 3]? = some (.pushQ false (code + 1)) := by
        simpa [Nat.add_assoc] using collapseSimProg_get_tail code 2
      have hget3 : (collapseSimProg code)[code + 4]? = some (.pushQ true (code + 5)) := by
        simpa [Nat.add_assoc] using collapseSimProg_get_tail code 3
      have hget4 : (collapseSimProg code)[code + 5]? = some (.pushQ true (code + 1)) := by
        simpa [Nat.add_assoc] using collapseSimProg_get_tail code 4
      have hstep : runSteps (collapseSimProg code) A (s + 3)
          ⟨code + 1, b :: bs, [], [], clock, q, []⟩ =
          runSteps (collapseSimProg code) A s ⟨code + 1, bs, [], [], clock, b :: true :: q, []⟩ := by
        cases b
        · simp only [runSteps, hget0, hget1, hget2]
        · simp only [runSteps, hget0, hget3, hget4]
      rw [hstep, collapseSim_doubleX code A bs clock (b :: true :: q) s (by simp at hsteps; omega)]
      have hsub : s - (3 * bs.length + 1) = s + 3 - (3 * (b :: bs).length + 1) := by simp; omega
      have hrev : (doubleBits bs).reverse ++ (b :: true :: q) =
          (doubleBits (b :: bs)).reverse ++ q := by
        simp [doubleBits, List.reverse_cons, List.append_assoc]
      rw [hsub, hrev]

/-- Executing the clock-draining loop of `collapseSimProg code` at `pc = code + 7`. -/
private theorem collapseSim_drainClock (code : Nat) (A : Oracle) :
    ∀ (k : Nat) (q : Word) (steps : Nat),
      2 * k + 1 ≤ steps →
      runSteps (collapseSimProg code) A steps
          ⟨code + 7, [], [], [], List.replicate k true, q, []⟩ =
        runSteps (collapseSimProg code) A (steps - (2 * k + 1))
          ⟨code + 9, [], [], [], [], List.replicate k true ++ q, []⟩
  | 0, q, steps, hsteps => by
      obtain ⟨s, rfl⟩ : ∃ s, steps = s + 1 := ⟨steps - 1, by omega⟩
      have hget : (collapseSimProg code)[code + 7]? = some (.readClock (code + 8) (code + 9)) := by
        simpa [Nat.add_assoc] using collapseSimProg_get_tail code 6
      simp only [List.replicate_zero, runSteps, hget, Nat.mul_zero, Nat.zero_add, Nat.add_sub_cancel,
        List.nil_append]
  | k + 1, q, steps, hsteps => by
      obtain ⟨s, rfl⟩ : ∃ s, steps = s + 2 := ⟨steps - 2, by omega⟩
      have hget6 : (collapseSimProg code)[code + 7]? = some (.readClock (code + 8) (code + 9)) := by
        simpa [Nat.add_assoc] using collapseSimProg_get_tail code 6
      have hget7 : (collapseSimProg code)[code + 8]? = some (.pushQ true (code + 7)) := by
        simpa [Nat.add_assoc] using collapseSimProg_get_tail code 7
      have hstep : runSteps (collapseSimProg code) A (s + 2)
          ⟨code + 7, [], [], [], List.replicate (k + 1) true, q, []⟩ =
          runSteps (collapseSimProg code) A s
          ⟨code + 7, [], [], [], List.replicate k true, true :: q, []⟩ := by
        simp only [List.replicate_succ, runSteps, hget6, hget7]
      rw [hstep, collapseSim_drainClock code A k (true :: q) s (by omega)]
      have hsub : s - (2 * k + 1) = s + 2 - (2 * (k + 1) + 1) := by omega
      have hrep : List.replicate k true ++ (true :: q) = List.replicate (k + 1) true ++ q := by
        rw [List.replicate_succ', List.append_assoc, List.singleton_append]
      rw [hsub, hrep]

/-- End-to-end execution of `collapseSimProg code` on any oracle `A`, input `x`, and `clockLen`. -/
theorem runSteps_collapseSimProg (code : Nat) (A : Oracle) (x : Word) (clockLen steps : Nat)
    (hsteps : code + 3 * x.length + 2 * clockLen + 6 ≤ steps) :
    runSteps (collapseSimProg code) A steps (initCfg x [] [] clockLen) =
      A (collapseTag code x clockLen) := by
  unfold initCfg
  have h0 : (0 : Nat) = code - code := (Nat.sub_self code).symm
  rw [h0, collapseSim_prefix code A code x (List.replicate clockLen true) [] steps
    (Nat.le_refl _) (by omega)]
  set s1 := steps - (code + 1)
  have hs1 : 3 * x.length + 2 * clockLen + 5 ≤ s1 := by omega
  rw [collapseSim_doubleX code A x (List.replicate clockLen true)
    (false :: List.replicate code true ++ []) s1 (by omega)]
  set s2 := s1 - (3 * x.length + 1)
  have hs2 : 2 * clockLen + 4 ≤ s2 := by omega
  obtain ⟨s3, hs3⟩ : ∃ s3, s2 = s3 + 1 := ⟨s2 - 1, by omega⟩
  rw [hs3]
  have hget5 : (collapseSimProg code)[code + 6]? = some (.pushQ false (code + 7)) := by
    simpa [Nat.add_assoc] using collapseSimProg_get_tail code 5
  have hstep6 : runSteps (collapseSimProg code) A (s3 + 1)
      ⟨code + 6, [], [], [], List.replicate clockLen true,
        (doubleBits x).reverse ++ (false :: List.replicate code true ++ []), []⟩ =
      runSteps (collapseSimProg code) A s3
      ⟨code + 7, [], [], [], List.replicate clockLen true,
        false :: ((doubleBits x).reverse ++ (false :: List.replicate code true ++ [])), []⟩ := by
    simp only [runSteps, hget5]
  rw [hstep6, collapseSim_drainClock code A clockLen _ s3 (by omega)]
  set s4 := s3 - (2 * clockLen + 1)
  have hs4 : 2 ≤ s4 := by omega
  obtain ⟨s5, hs5⟩ : ∃ s5, s4 = s5 + 2 := ⟨s4 - 2, by omega⟩
  rw [hs5]
  have hget8 : (collapseSimProg code)[code + 9]? = some (.queryOracle (code + 11) (code + 10)) := by
    simpa [Nat.add_assoc] using collapseSimProg_get_tail code 8
  have hget9 : (collapseSimProg code)[code + 10]? = some (.halt true) := by
    simpa [Nat.add_assoc] using collapseSimProg_get_tail code 9
  have hget10 : (collapseSimProg code)[code + 11]? = some (.halt false) := by
    simpa [Nat.add_assoc] using collapseSimProg_get_tail code 10
  have hrev :
      (List.replicate clockLen true ++
        (false :: ((doubleBits x).reverse ++ (false :: List.replicate code true ++ [])))).reverse =
      collapseTag code x clockLen := by
    simp [collapseTag, List.reverse_append, List.reverse_replicate, List.append_assoc]
  simp only [runSteps, hget8, hrev]
  cases A (collapseTag code x clockLen)
  · simp [hget10]
  · simp [hget9]

/-- Polynomial time bound for the `P^{collapseOracle}` simulator of machine `code`. -/
def collapseSimTimeBound (code : Nat) : PolyBound :=
  ((stepBudgetPoly (enumWitnessMachine code).timeBound).add (PolyBound.linear 3)).add
    (PolyBound.const (code + 10))

/-- Concrete `P^{collapseOracle}` machine simulating `enumWitnessMachine code`. -/
def collapseSimMachine (code : Nat) : DetOracleMachine :=
  { prog := collapseSimProg code
    timeBound := collapseSimTimeBound code
    flip := false }

/-- `collapseSimMachine code` decides the exact `Σ_2^{P, collapseOracle}` language of
`enumWitnessMachine code` in deterministic polynomial time with `collapseOracle`. -/
theorem evalDet_collapseSimMachine (code : Nat) (x : Word) :
    evalDet (collapseSimMachine code) collapseOracle x =
      evalSigma2Bool (enumWitnessMachine code) collapseOracle x := by
  unfold evalDet collapseSimMachine
  simp only [Bool.false_xor]
  set L := (collapseSimTimeBound code).eval x.length
  have hL_ge : stepBudget (enumWitnessMachine code).timeBound x.length +
      3 * x.length + code + 10 ≤ L := by
    have h1 := PolyBound.le_eval_add
      ((stepBudgetPoly (enumWitnessMachine code).timeBound).add (PolyBound.linear 3))
      (PolyBound.const (code + 10)) x.length
    have h2 := PolyBound.le_eval_add
      (stepBudgetPoly (enumWitnessMachine code).timeBound) (PolyBound.linear 3) x.length
    have h3 := stepBudget_le_poly (enumWitnessMachine code).timeBound x.length
    simp only [PolyBound.eval_const, PolyBound.eval_linear] at h1 h2
    have hLdef : (((stepBudgetPoly (enumWitnessMachine code).timeBound).add
        (PolyBound.linear 3)).add (PolyBound.const (code + 10))).eval x.length = L := rfl
    omega
  have hsteps : code + 3 * x.length + 2 * L + 6 ≤ stepBudget (collapseSimTimeBound code) x.length := by
    unfold stepBudget
    change code + 3 * x.length + 2 * L + 6 ≤ 3 * L + 16
    omega
  rw [runSteps_collapseSimProg code collapseOracle x L _ hsteps]
  apply collapseOracle_collapseTag
  rw [collapseTag_length]
  omega

/-- Every language in `Σ_2^{P, collapseOracle}` lies in `P^{collapseOracle}`. -/
theorem collapseOracle_sigma2_subset_p {L : Lang} (h : InSigma2P collapseOracle L) :
    InP collapseOracle L := by
  rcases h with ⟨M, hM⟩
  obtain ⟨code, hcode⟩ := enumWitnessMachine_surjective M
  refine ⟨collapseSimMachine code, fun x => ?_⟩
  rw [evalDet_collapseSimMachine, hcode]
  apply Bool.eq_iff_iff.mpr
  rw [evalSigma2Bool_eq_true_iff, hM x]

/-- Every language in `Π_2^{P, collapseOracle}` lies in `P^{collapseOracle}`. -/
theorem collapseOracle_pi2_subset_p {L : Lang} (h : InPi2P collapseOracle L) :
    InP collapseOracle L := by
  have hsig : InSigma2P collapseOracle (compLang L) :=
    (inPi2P_iff_inSigma2P_comp collapseOracle L).mp h
  have hpc : InP collapseOracle (compLang L) := collapseOracle_sigma2_subset_p hsig
  exact (inP_comp_iff collapseOracle L).mp hpc

/-- **Total Collapse Relative to `collapseOracle`:**
`P^B = NP^B = co-NP^B = Σ_2^{P,B} = Π_2^{P,B}` for `B = collapseOracle`. -/
theorem collapseOracle_collapse_all :
    (∀ L : Lang, InSigma2P collapseOracle L ↔ InP collapseOracle L) ∧
    (∀ L : Lang, InPi2P collapseOracle L ↔ InP collapseOracle L) ∧
    ({L : Lang | InSigma2P collapseOracle L} = {L : Lang | InPi2P collapseOracle L}) ∧
    ({L : Lang | InSigma2P collapseOracle L} = {L : Lang | InP collapseOracle L}) := by
  have hsp : ∀ L : Lang, InSigma2P collapseOracle L ↔ InP collapseOracle L :=
    fun L => ⟨collapseOracle_sigma2_subset_p, fun h => inNP_subset_inSigma2P (inP_subset_inNP h)⟩
  have hpp : ∀ L : Lang, InPi2P collapseOracle L ↔ InP collapseOracle L :=
    fun L => ⟨collapseOracle_pi2_subset_p, fun h => inNP_subset_inPi2P (inP_subset_inNP h)⟩
  refine ⟨hsp, hpp, ?_, ?_⟩
  · ext L; exact (hsp L).trans (hpp L).symm
  · ext L; exact hsp L

/-- **Flagship Theorem 2 (Relativization Barrier for `Σ_2^P =? Π_2^P`):**
There exist explicit computable oracles `A` (`bs79Oracle`) and `B` (`collapseOracle`) such that
`Σ_2^{P,A} ≠ Π_2^{P,A}` while `Σ_2^{P,B} = Π_2^{P,B} = P^B`. Hence `Σ_2^P =? Π_2^P` cannot be
settled by any relativizing proof technique. -/
theorem sigma2_eq_pi2_relativization_barrier :
    ∃ A B : Oracle,
      ({L : Lang | InSigma2P A L} ≠ {L : Lang | InPi2P A L}) ∧
      ({L : Lang | InSigma2P B L} = {L : Lang | InPi2P B L} ∧
       {L : Lang | InSigma2P B L} = {L : Lang | InP B L}) :=
  ⟨bs79Oracle, collapseOracle,
   by
     intro heq
     have hmem : bs79Lang bs79Oracle ∈ {L : Lang | InPi2P bs79Oracle L} :=
       bs79Lang_inPi2P bs79Oracle
     rw [← heq] at hmem
     exact bs79Lang_not_inSigma2P hmem,
   ⟨collapseOracle_collapse_all.2.2.1, collapseOracle_collapse_all.2.2.2⟩⟩

/-! ## Section 4: Flagship Theorem 3 — Sharpness and Kernel-Checked `decide` Witnesses -/

/-- An explicit `2^n`-query universal branch verifier checking row `y` by querying `encodePair y z`
for all `z ∈ allBitVecs n`. -/
def expQueryRowCheck (A : Oracle) (n : Nat) (y : BitVec n) : Bool :=
  (allBitVecs n).any fun z => A (encodePair y z)

/-- The list of `2^n` oracle queries made by `expQueryRowCheck A n y`. -/
def expQueryTrace (n : Nat) (y : BitVec n) : List Word :=
  (allBitVecs n).map fun z => encodePair y z

/-- `expQueryTrace n y` makes exactly `2 ^ n` oracle queries. -/
theorem expQueryTrace_length (n : Nat) (y : BitVec n) :
    (expQueryTrace n y).length = 2 ^ n := by
  simp [expQueryTrace, allBitVecs]

/-- **Flagship Theorem 3a (Query-Budget Sharpness at `q = 2^n`):**
When the per-branch query budget reaches `2 ^ n`, a `Σ_2`-style verifier with `0`-bit existential
witness (`Unit`) and `n`-bit universal challenge `y : BitVec n` decides `bs79SlicePred A n`
exactly for every oracle `A` and every `n`. Thus the sub-exponential query bound `2 * q ≤ 2^n`
in Baker–Selman's counting lemma is strictly necessary. -/
theorem exp_query_budget_decides_bs79 (A : Oracle) (n : Nat) :
    ((∃ _u : Unit, ∀ y : BitVec n, expQueryRowCheck A n y = true) ↔ bs79SlicePred A n) ∧
    (∀ y : BitVec n, (expQueryTrace n y).length = 2 ^ n) := by
  refine ⟨?_, expQueryTrace_length n⟩
  simp only [expQueryRowCheck, List.any_eq_true, bs79SlicePred]
  constructor
  · rintro ⟨_, hall⟩ y
    obtain ⟨z, _, hz⟩ := hall y
    exact ⟨z, hz⟩
  · intro hall
    refine ⟨(), fun y => ?_⟩
    obtain ⟨z, hz⟩ := hall y
    exact ⟨z, mem_allBitVecs z, hz⟩

/-- **Flagship Theorem 3b (Witness-Length Sharpness at `w = n * 2^n` with `q = 1`):**
When the existential witness is allowed to encode an entire function `f : BitVec n → BitVec n`
(`n * 2^n` bits), a single-query (`q = 1`) universal verifier decides `bs79SlicePred A n`
for every oracle `A` and every `n`. Thus the polynomial witness-length bound `w < 2^n` is also
strictly necessary. -/
theorem exp_witness_one_query_decides_bs79 (A : Oracle) (n : Nat) :
    (∃ f : BitVec n → BitVec n, ∀ y : BitVec n, A (encodePair y (f y)) = true) ↔
      bs79SlicePred A n := by
  unfold bs79SlicePred
  constructor
  · rintro ⟨f, hf⟩ y
    exact ⟨f y, hf y⟩
  · intro h
    exact ⟨fun y => Classical.choose (h y), fun y => Classical.choose_spec (h y)⟩

/-! ### Kernel-Checked Concrete Small-`n` `decide` Witnesses (`n = 2` and `n = 3`) -/

/-- A concrete `2`-query `Σ_2`-style verifier on a `4 × 4` (`n = 2`) grid: guesses `u : Fin 2`
and universally checks whether row `y` has a `true` entry in columns `{2u, 2u + 1}` (2 queries/row). -/
def concreteVerifierN2 (G : Grid 4) : Bool :=
  (List.finRange 2).any fun u =>
    (List.finRange 4).all fun y =>
      G (y, ⟨2 * u.val, by omega⟩) || G (y, ⟨2 * u.val + 1, by omega⟩)

/-- Concrete fooling `4 × 4` grid for `concreteVerifierN2`: rows `{0, 1}` have a `true` only in
column `2`, while rows `{2, 3}` have a `true` only in column `0`. Every row is covered, yet
neither column pair `{0, 1}` nor `{2, 3}` covers all 4 rows. -/
def foolGridN2 : Grid 4 :=
  fun p => if p.1.val < 2 then decide (p.2.val = 2) else decide (p.2.val = 0)

/-- Concrete `4`-query `Σ_2`-style verifier on an `8 × 8` (`n = 3`) grid: guesses `u : Fin 2`
and checks columns `{4u, 4u + 1, 4u + 2, 4u + 3}` (4 queries/row). -/
def concreteVerifierN3 (G : Grid 8) : Bool :=
  (List.finRange 2).any fun u =>
    (List.finRange 8).all fun y =>
      G (y, ⟨4 * u.val, by omega⟩) || G (y, ⟨4 * u.val + 1, by omega⟩) ||
      G (y, ⟨4 * u.val + 2, by omega⟩) || G (y, ⟨4 * u.val + 3, by omega⟩)

/-- Concrete fooling `8 × 8` grid for `concreteVerifierN3`: rows `0..3` place their `true` in
column `4`, while rows `4..7` place their `true` in column `0`. -/
def foolGridN3 : Grid 8 :=
  fun p => if p.1.val < 4 then decide (p.2.val = 4) else decide (p.2.val = 0)

/-- Concrete unsound `1`-query verifier on `4 × 4` that only inspects rows `0..2` (missing row `3`). -/
def unsoundVerifierN2 (G : Grid 4) : Bool :=
  (List.finRange 3).all fun y => G (⟨y.val, by omega⟩, ⟨0, by omega⟩)

/-- Concrete empty-row `4 × 4` grid (row `3` is all `false`, rows `0..2` have column `0` `true`)
fooling `unsoundVerifierN2`. -/
def emptyRowFoolGridN2 : Grid 4 :=
  fun p => decide (p.1.val < 3 ∧ p.2.val = 0)

/-- **Kernel-Checked `n = 2` `decide` Witness:**
1. `concreteVerifierN2` rejects `foolGridN2` while `bs79SliceBool` accepts it (`n = 2`, `4 × 4`).
2. `unsoundVerifierN2` accepts `emptyRowFoolGridN2` while `bs79SliceBool` rejects it.
3. Quantitative threshold check: `2 ^ 3 * 2 ^ 4 < 4 ^ 4` (`128 < 256`). -/
theorem kernel_checked_witness_n2 :
    concreteVerifierN2 foolGridN2 = false ∧
    bs79SliceBool (patchEvenSlice (fun _ => false) 2 foolGridN2) 2 = true ∧
    unsoundVerifierN2 emptyRowFoolGridN2 = true ∧
    bs79SliceBool (patchEvenSlice (fun _ => false) 2 emptyRowFoolGridN2) 2 = false ∧
    2 ^ 3 * 2 ^ 4 < 4 ^ 4 := by
  decide

/-- **Kernel-Checked `n = 3` `decide` Witness:**
1. `concreteVerifierN3` rejects `foolGridN3` while `bs79SliceBool` accepts it (`n = 3`, `8 × 8`).
2. Quantitative threshold check: `2 ^ 7 * 4 ^ 8 < 8 ^ 8` (`8388608 < 16777216`). -/
theorem kernel_checked_witness_n3 :
    concreteVerifierN3 foolGridN3 = false ∧
    bs79SliceBool (patchEvenSlice (fun _ => false) 3 foolGridN3) 3 = true ∧
    2 ^ 7 * 4 ^ 8 < 8 ^ 8 := by
  decide

end PNP.BS79Sigma2NeqPi2OracleTheorem
