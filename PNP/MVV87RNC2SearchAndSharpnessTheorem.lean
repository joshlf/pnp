/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MVV87IsolationLemmaCore
import PNP.MVV87EdmondsTutteAdjugateCore
import PNP.BerkowitzNC2DeterminantCore
import PNP.Cook85DETInNC2AndTaxonomyTheorem

/-!
# Explicit `RNC²` Parallel Matching Search, Min-Weight Reduction, Sharpness, & Witnesses (MVV 1987)

Combines `MVV87IsolationLemmaCore` and `MVV87EdmondsTutteAdjugateCore` with
`PNP.BerkowitzNC2DeterminantCore` and `PNP.Cook85DETInNC2AndTaxonomyTheorem` to complete the
formalization of Ketan Mulmuley, Umesh V. Vazirani, and Vijay V. Vazirani,
*"Matching is as easy as matrix inversion"*, *Combinatorica* **7**(1):105–113 (1987),
`doi:10.1007/bf02579206` (*19th ACM STOC '87*, `doi:10.1145/28395.383347`):

1. **Computable Parallel Edge-Recovery Procedures (`Section 1`):**
   Defines `bipartiteRecoverEdge` and `generalRecoverEdge` via `det`, `adjugate`, and `twoValNat`,
   proves exact recovery whenever the weight assignment isolates a unique minimum-weight matching
   (`bipartiteRecoverEdge_correct`, `generalRecoverEdge_correct`), and proves zero false positives
   whenever no perfect matching exists.

2. **Bit-Length Bounds, Berkowitz Circuits, Cook `MATINV ∈ NC²` Padding, & Flagship Theorem 3
   (`Section 2`):**
   - Proves polynomial `O(n^3)` bit-length bounds on all entries, determinants, and adjugates of
     `edmondsMat` and `tutteMat` under MVV weights `< 2 * n ^ 2`.
   - Instantiates `berkowitzDetCirc ℤ n` and `berkowitzAdjCirc ℤ n j i` directly on both matrices
     (`mvv87_berkowitz_det_and_adjugate_circuits`).
   - Pads any `n × n` matrix to a block-diagonal `mvvPadDim n = 2 * n ^ 2 + n + 2` matrix preserving
     `det` and top-left `adjugate` (`padBlockDiagId_det`, `padBlockDiagId_adjugate`), proving that
     a SINGLE evaluation of Cook's `matInvProblem` (`InDET` and `InNC2`) returns the exact
     `(adjugate, det)` of both `edmondsMat` and `tutteMat` (`mvv87_edmonds_matInv_exact`,
     `mvv87_tutte_matInv_exact`).
   - Proves **Flagship Theorem 3 (`mvv87_bipartite_and_general_matching_rnc2`)**: exact one-sided
     `RNC²` / `R·DET` parallel matching search with success probability `≥ 1/2` (amplifiable to
     `≥ 1 - 2 ^ (-t)`) for both bipartite and general graphs.

3. **Minimum-Weight Perfect Matching Reduction & Parallel Search-to-Decision (`Section 3`):**
   Proves the MVV perturbation `w_comb e := (m * W + 1) * c e + r e` isolates a unique
   minimum-original-weight set with probability `≥ 1 - m / W` (`mvv87_min_weight_isolation`,
   `mvv87_min_weight_bipartite_matching`), and formalizes parallel search-to-decision
   (`mvv87_parallel_search_to_decision`).

4. **Sharpness, Counterexamples, and Kernel-Checked `decide` Witnesses (`Section 4`):**
   - Proves tightness of the Isolation Lemma `1 - m / W` bound (`mvv87_isolation_bound_tight`) and
     `0%` isolation at `W = 1` (`mvv87_isolation_zero_at_W_one`).
   - Proves the unweighted Edmonds cancellation trap on `K_{2,2}`
     (`unweighted_edmonds_det_zero_with_matchings`) and odd-order Tutte vanishing on `K_3`
     (`odd_vertex_tutte_det_zero_k3`).
   - Provides kernel-checked `decide` witnesses for a `3 × 3` bipartite graph and the `4`-vertex
     complete graph `K_4` verifying exact isolation, `det`, `2`-adic valuation, and parallel
     adjugate recovery of every edge.
-/

namespace PNP.MVV87RNC2SearchAndSharpness

open scoped BigOperators Matrix
open PNP.MVV87IsolationLemma
open PNP.MVV87EdmondsTutteAdjugate
open PNP.BerkowitzNC2Determinant
open PNP.Cook85NC1Reducibility
open PNP.Cook85DETEquivalenceWeb
open PNP.Cook85DETInNC2AndTaxonomy

/-! ## Section 1: Computable Parallel Edge-Recovery Procedures -/

/-- Parallel edge-recovery test for bipartite perfect matching: given `(G, w)`, checks whether
`(i, j)` is an edge, `det(edmondsMat G w) ≠ 0`, and
`v₂(2 ^ (w i j) * adjugate(edmondsMat G w)_{j, i}) = v₂(det(edmondsMat G w))`. -/
def bipartiteRecoverEdge {n : ℕ} (G : Fin n → Fin n → Bool) (w : Fin n → Fin n → ℕ)
    (i j : Fin n) : Bool :=
  let B := edmondsMat G w
  let d := B.det
  let a := B.adjugate j i
  G i j && decide (d ≠ 0) && decide (a ≠ 0) &&
    decide (twoValNat (((2 : ℤ) ^ (w i j) * a).natAbs) = twoValNat d.natAbs)

/-- **Exactness of `bipartiteRecoverEdge` (`bipartiteRecoverEdge_correct`):**
Whenever `π*` is the unique minimum-weight bipartite perfect matching of `G` under `w`,
`bipartiteRecoverEdge G w i j` returns `true` if and only if `π* i = j`. -/
theorem bipartiteRecoverEdge_correct {n : ℕ} {G : Fin n → Fin n → Bool}
    {w : Fin n → Fin n → ℕ} {πstar : Equiv.Perm (Fin n)}
    (huniq : IsUniqueMinBipMatching G w πstar) (i j : Fin n) :
    bipartiteRecoverEdge G w i j = decide (πstar i = j) := by
  have hdet := mvv87_bipartite_det_valuation huniq
  have hdet_val : twoValNat (edmondsMat G w).det.natAbs = bipMatchWeight w πstar :=
    (hasExactTwoPowDiv_iff_twoValNat hdet.2).mp hdet.1
  unfold bipartiteRecoverEdge
  by_cases hij : G i j = true
  · simp only [hij, hdet.2, ne_eq, not_false_eq_true, decide_true, Bool.true_and, hdet_val]
    have hrec := (mvv87_bipartite_edge_recovery_iff huniq hij).1
    by_cases hEq : πstar i = j
    · simp only [hEq, decide_true]
      have hval := hrec.mp hEq
      have hprod_ne : (2 : ℤ) ^ (w i j) * (edmondsMat G w).adjugate j i ≠ 0 :=
        hasExactTwoPowDiv_ne_zero hval
      have ha_ne : (edmondsMat G w).adjugate j i ≠ 0 := by
        intro ha0; apply hprod_ne; simp [ha0]
      have htv : twoValNat (((2 : ℤ) ^ (w i j) * (edmondsMat G w).adjugate j i).natAbs) =
          bipMatchWeight w πstar := (hasExactTwoPowDiv_iff_twoValNat hprod_ne).mp hval
      simp [ha_ne, htv]
    · simp only [hEq, decide_false]
      by_cases ha0 : (edmondsMat G w).adjugate j i = 0
      · simp [ha0]
      · have hprod_ne : (2 : ℤ) ^ (w i j) * (edmondsMat G w).adjugate j i ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ (by norm_num)) ha0
        have hnot : twoValNat (((2 : ℤ) ^ (w i j) * (edmondsMat G w).adjugate j i).natAbs) ≠
            bipMatchWeight w πstar := by
          intro htv
          exact hEq (hrec.mpr ((hasExactTwoPowDiv_iff_twoValNat hprod_ne).mpr htv))
        simp [ha0, hnot]
  · have hfalse : G i j = false := Bool.eq_false_iff.mpr hij
    have hne : πstar i ≠ j := by
      intro hEq
      have h1 := huniq.1 i
      rw [hEq, hfalse] at h1
      exact Bool.false_ne_true h1
    simp [hfalse, hne]

/-- Zero false positives for `bipartiteRecoverEdge`: if `G` has no bipartite perfect matching,
`bipartiteRecoverEdge G w i j = false` for all `w, i, j`. -/
theorem bipartiteRecoverEdge_false_of_no_matching {n : ℕ} {G : Fin n → Fin n → Bool}
    (hno : bipPerfMatchings G = ∅) (w : Fin n → Fin n → ℕ) (i j : Fin n) :
    bipartiteRecoverEdge G w i j = false := by
  simp [bipartiteRecoverEdge, edmondsMat_det_eq_zero_of_no_matching G w hno]

/-- Parallel edge-recovery test for general-graph perfect matching: given `(G, w)`, checks whether
`(u, v)` is an edge, `det(tutteMat G w) ≠ 0`, and
`v₂(2 ^ (w u v) * adjugate(tutteMat G w)_{v, u}) = v₂(det(tutteMat G w))`. -/
def generalRecoverEdge {n : ℕ} (G : Fin n → Fin n → Bool) (w : Fin n → Fin n → ℕ)
    (u v : Fin n) : Bool :=
  let T := tutteMat G w
  let d := T.det
  let a := T.adjugate v u
  G u v && decide (d ≠ 0) && decide (a ≠ 0) &&
    decide (twoValNat (((2 : ℤ) ^ (w u v) * a).natAbs) = twoValNat d.natAbs)

/-- **Exactness of `generalRecoverEdge` (`generalRecoverEdge_correct`):**
For any even-order simple graph `G` with symmetric weights `w`, whenever `M*` is the unique
minimum-weight general-graph perfect matching of `G` under `w`, `generalRecoverEdge G w u v`
returns `true` if and only if `M* u = v`. -/
theorem generalRecoverEdge_correct {n : ℕ} {G : Fin n → Fin n → Bool}
    {w : Fin n → Fin n → ℕ} (hG : IsSimpleGraph G) (hw : IsSymWeight w)
    (heven : Even n) {Mstar : Equiv.Perm (Fin n)}
    (huniq : IsUniqueMinGenMatching G w Mstar) (u v : Fin n) :
    generalRecoverEdge G w u v = decide (Mstar u = v) := by
  have hdet := mvv87_tutte_det_valuation hG hw huniq
  have hdet_val : twoValNat (tutteMat G w).det.natAbs = 2 * genMatchWeight w Mstar :=
    (hasExactTwoPowDiv_iff_twoValNat hdet.2).mp hdet.1
  unfold generalRecoverEdge
  by_cases huv : G u v = true
  · simp only [huv, hdet.2, ne_eq, not_false_eq_true, decide_true, Bool.true_and, hdet_val]
    have hrec := (mvv87_tutte_edge_recovery_iff hG hw heven huniq huv).1
    by_cases hEq : Mstar u = v
    · simp only [hEq, decide_true]
      have hval := hrec.mp hEq
      have hprod_ne : (2 : ℤ) ^ (w u v) * (tutteMat G w).adjugate v u ≠ 0 :=
        hasExactTwoPowDiv_ne_zero hval
      have ha_ne : (tutteMat G w).adjugate v u ≠ 0 := by
        intro ha0; apply hprod_ne; simp [ha0]
      have htv : twoValNat (((2 : ℤ) ^ (w u v) * (tutteMat G w).adjugate v u).natAbs) =
          2 * genMatchWeight w Mstar := (hasExactTwoPowDiv_iff_twoValNat hprod_ne).mp hval
      simp [ha_ne, htv]
    · simp only [hEq, decide_false]
      by_cases ha0 : (tutteMat G w).adjugate v u = 0
      · simp [ha0]
      · have hprod_ne : (2 : ℤ) ^ (w u v) * (tutteMat G w).adjugate v u ≠ 0 :=
          mul_ne_zero (pow_ne_zero _ (by norm_num)) ha0
        have hnot : twoValNat (((2 : ℤ) ^ (w u v) * (tutteMat G w).adjugate v u).natAbs) ≠
            2 * genMatchWeight w Mstar := by
          intro htv
          exact hEq (hrec.mpr ((hasExactTwoPowDiv_iff_twoValNat hprod_ne).mpr htv))
        simp [ha0, hnot]
  · have hfalse : G u v = false := Bool.eq_false_iff.mpr huv
    have hne : Mstar u ≠ v := by
      intro hEq
      have h1 := huniq.1.2.2 u
      rw [hEq, hfalse] at h1
      exact Bool.false_ne_true h1
    simp [hfalse, hne]

/-- Zero false positives for `generalRecoverEdge`: if `G` has no general-graph perfect matching,
`generalRecoverEdge G w u v = false` for all `w, u, v`. -/
theorem generalRecoverEdge_false_of_no_matching {n : ℕ} {G : Fin n → Fin n → Bool}
    {w : Fin n → Fin n → ℕ} (hG : IsSimpleGraph G) (hw : IsSymWeight w)
    (hno : genPerfMatchings G = ∅) (u v : Fin n) :
    generalRecoverEdge G w u v = false := by
  simp [generalRecoverEdge, tutteMat_det_eq_zero_of_no_matching hG hw hno]

/-! ## Section 2: Bit-Length Bounds, Berkowitz Circuits, Cook `MATINV` Padding, & Flagship Theorem 3 -/

/-- Entry magnitude bound for `edmondsMat G w`: if `w i j ≤ B`, then `|edmondsMat G w i j| ≤ 2 ^ B`. -/
theorem edmondsMat_entry_abs_le {n : ℕ} (G : Fin n → Fin n → Bool) {w : Fin n → Fin n → ℕ}
    {B : ℕ} (hw : ∀ i j, w i j ≤ B) (i j : Fin n) :
    |edmondsMat G w i j| ≤ (2 : ℤ) ^ B := by
  unfold edmondsMat
  simp only [Matrix.of_apply]
  split_ifs
  · rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) (hw i j)
  · simp

/-- Entry magnitude bound for `tutteMat G w`: if `w u v ≤ B`, then `|tutteMat G w u v| ≤ 2 ^ B`. -/
theorem tutteMat_entry_abs_le {n : ℕ} (G : Fin n → Fin n → Bool) {w : Fin n → Fin n → ℕ}
    {B : ℕ} (hw : ∀ u v, w u v ≤ B) (u v : Fin n) :
    |tutteMat G w u v| ≤ (2 : ℤ) ^ B := by
  unfold tutteMat
  simp only [Matrix.of_apply]
  split_ifs
  · rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) (hw u v)
  · rw [abs_neg, abs_of_nonneg (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) (hw u v)
  · simp

/-- Polynomial bit-length bound on `det` and all `adjugate` entries of any integer matrix whose
entries satisfy `|A i j| ≤ 2 ^ B`: both `|A.det|` and `|A.adjugate j i|` are bounded by
`2 ^ (n * B + n * n)`. -/
theorem det_and_adjugate_abs_le_pow2 {n B : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i j, |A i j| ≤ (2 : ℤ) ^ B) :
    |A.det| ≤ (2 : ℤ) ^ (n * B + n * n) ∧
      ∀ i j, |A.adjugate j i| ≤ (2 : ℤ) ^ (n * B + n * n) := by
  have hbound : ∀ M : Matrix (Fin n) (Fin n) ℤ, (∀ r c, |M r c| ≤ (2 : ℤ) ^ B) →
      |M.det| ≤ (2 : ℤ) ^ (n * B + n * n) := by
    intro M hM
    have h1 := abs_det_le_factorial_mul_pow M ((2 : ℤ) ^ B) (by positivity) hM
    have hfac : (n.factorial : ℤ) ≤ (2 : ℤ) ^ (n * n) := by
      exact_mod_cast factorial_le_two_pow_sq n
    have hpow : ((2 : ℤ) ^ B) ^ n = (2 : ℤ) ^ (n * B) := by
      rw [← pow_mul, mul_comm]
    calc |M.det| ≤ (n.factorial : ℤ) * ((2 : ℤ) ^ B) ^ n := h1
      _ ≤ (2 : ℤ) ^ (n * n) * (2 : ℤ) ^ (n * B) := by
          rw [hpow]; exact mul_le_mul_of_nonneg_right hfac (by positivity)
      _ = (2 : ℤ) ^ (n * B + n * n) := by rw [← pow_add, add_comm]
  refine ⟨hbound A hA, fun i j => ?_⟩
  rw [Matrix.adjugate_apply]
  apply hbound
  intro r c
  by_cases hr : r = i
  · subst hr
    simp only [Matrix.updateRow_self, Pi.single_apply]
    split_ifs
    · have h1 : (1 : ℤ) ≤ (2 : ℤ) ^ B := one_le_pow₀ (by norm_num)
      simpa using h1
    · simp
  · rw [Matrix.updateRow_ne hr]
    exact hA r c

/-- Concrete `O(n ^ 3)` bit-length specialization for MVV weights `< 2 * n ^ 2`: both
`edmondsMat` and `tutteMat` have determinant and all adjugate entries bounded in magnitude by
`2 ^ (2 * n ^ 3 + n ^ 2)`. -/
theorem mvv87_poly_bitlength_bound {n : ℕ} (G : Fin n → Fin n → Bool)
    {w : Fin n → Fin n → ℕ} (hw : ∀ i j, w i j ≤ 2 * (n * n)) :
    (|(edmondsMat G w).det| ≤ (2 : ℤ) ^ (2 * n ^ 3 + n ^ 2) ∧
      ∀ i j, |(edmondsMat G w).adjugate j i| ≤ (2 : ℤ) ^ (2 * n ^ 3 + n ^ 2)) ∧
    (|(tutteMat G w).det| ≤ (2 : ℤ) ^ (2 * n ^ 3 + n ^ 2) ∧
      ∀ i j, |(tutteMat G w).adjugate j i| ≤ (2 : ℤ) ^ (2 * n ^ 3 + n ^ 2)) := by
  have hexp : n * (2 * (n * n)) + n * n = 2 * n ^ 3 + n ^ 2 := by ring
  have hE := det_and_adjugate_abs_le_pow2 (edmondsMat G w) (edmondsMat_entry_abs_le G hw)
  have hT := det_and_adjugate_abs_le_pow2 (tutteMat G w) (tutteMat_entry_abs_le G hw)
  rw [hexp] at hE hT
  exact ⟨hE, hT⟩

/-- Flatten an `n × n` integer matrix into the `Fin (n * n) → ℤ` input vector expected by
`berkowitzDetCirc` and `berkowitzAdjCirc`. -/
def flattenMat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Fin (n * n) → ℤ :=
  fun idx =>
    if hn : n = 0 then 0
    else A ⟨idx.val / n, (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hn)).mpr idx.isLt⟩
           ⟨idx.val % n, Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩

/-- Reconstructing a matrix from `flattenMat A` via `flatMatIdx` recovers `A` identically. -/
theorem of_flattenMat_flatMatIdx {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    (Matrix.of fun r c : Fin n => flattenMat A (PNP.AlgebraicNaturalProofsCore.flatMatIdx r c)) = A := by
  ext r c
  have hn : n ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) r.isLt)
  have hpos : 0 < n := Nat.pos_of_ne_zero hn
  simp only [Matrix.of_apply, flattenMat, hn, ↓reduceDIte, PNP.AlgebraicNaturalProofsCore.flatMatIdx]
  have hdiv : (r.val * n + c.val) / n = r.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt c.isLt, add_zero]
  have hmod : (r.val * n + c.val) % n = c.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt c.isLt]
  congr 1
  · exact Fin.ext hdiv
  · exact Fin.ext hmod

/-- **Berkowitz `O(log² n)`-Depth Exact Evaluation for MVV Matrices
(`mvv87_berkowitz_det_and_adjugate_circuits`):**
The division-free Samuelson–Berkowitz circuits `berkowitzDetCirc ℤ n` and `berkowitzAdjCirc ℤ n j i`
compute the exact integer determinant and every adjugate entry of ANY `n × n` integer matrix
(in particular `edmondsMat G w` and `tutteMat G w`) in size `≤ 29 * (n + 2) ^ 5` and depth
`≤ 12 * (Nat.log2 (n + 2) + 1) ^ 2`. -/
theorem mvv87_berkowitz_det_and_adjugate_circuits (n : ℕ) :
    (berkowitzDetCirc ℤ n).size ≤ 18 * (n + 2) ^ 5 ∧
    (berkowitzDetCirc ℤ n).depth ≤ 10 * (Nat.log2 (n + 2) + 1) ^ 2 ∧
    (∀ A : Matrix (Fin n) (Fin n) ℤ,
      (berkowitzDetCirc ℤ n).evalHom (RingHom.id ℤ) (flattenMat A) = A.det) ∧
    (∀ i j : Fin n,
      (berkowitzAdjCirc ℤ n j i).size ≤ 29 * (n + 2) ^ 5 ∧
      (berkowitzAdjCirc ℤ n j i).depth ≤ 12 * (Nat.log2 (n + 2) + 1) ^ 2 ∧
      ∀ A : Matrix (Fin n) (Fin n) ℤ,
        (berkowitzAdjCirc ℤ n j i).evalHom (RingHom.id ℤ) (flattenMat A) = A.adjugate j i) := by
  have hd := berkowitzDetCirc_computes_det ℤ n
  refine ⟨hd.1, hd.2.1, fun A => ?_, fun i j => ?_⟩
  · have h := hd.2.2.2 (RingHom.id ℤ) (flattenMat A)
    simpa [PNP.MultilinearCircuitVsFormulaAtlas.detFamily, of_flattenMat_flatMatIdx] using h
  · have ha := berkowitzAdjCirc_computes_adj ℤ n j i
    refine ⟨ha.1, ha.2.1, fun A => ?_⟩
    have h := ha.2.2.2 (RingHom.id ℤ) (flattenMat A)
    simpa [of_flattenMat_flatMatIdx] using h

/-- Polynomial padded matrix dimension `mvvPadDim n := 2 * n * n + n + 2` for embedding
`n × n` MVV Edmonds/Tutte matrices (whose entries have magnitude `≤ 2 ^ (2 * n * n)`) into
Cook's `N × N` `N`-bit signed `matInvProblem`. -/
def mvvPadDim (n : ℕ) : ℕ := 2 * n * n + n + 2

/-- `n ≤ mvvPadDim n` for every `n`. -/
theorem le_mvvPadDim (n : ℕ) : n ≤ mvvPadDim n := by
  unfold mvvPadDim; omega

/-- Block-diagonal identity padding `diag(A, I_{N - n})` of an `n × n` integer matrix `A` to
an `N × N` integer matrix (`n ≤ N`). -/
def padBlockDiagId {n N : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin N) (Fin N) ℤ :=
  Matrix.of fun r c =>
    if hr : r.val < n then
      if hc : c.val < n then A ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0
    else if r = c then 1 else 0

/-- Equivalence splitting `Fin N` into `Fin n ⊕ Fin (N - n)` when `n ≤ N`. -/
def splitPadEquiv {n N : ℕ} (h : n ≤ N) : Fin n ⊕ Fin (N - n) ≃ Fin N where
  toFun
    | Sum.inl i => ⟨i.val, lt_of_lt_of_le i.isLt h⟩
    | Sum.inr k => ⟨n + k.val, by omega⟩
  invFun r :=
    if hr : r.val < n then Sum.inl ⟨r.val, hr⟩
    else Sum.inr ⟨r.val - n, by omega⟩
  left_inv
    | Sum.inl i => by simp [i.isLt]
    | Sum.inr k => by
        have hnot : ¬ (n + k.val < n) := by omega
        simp [hnot]
  right_inv r := by
    by_cases hr : r.val < n
    · simp [hr]
    · simp [hr, Nat.add_sub_of_le (Nat.le_of_not_lt hr)]

/-- `padBlockDiagId A` has the exact same determinant as `A`. -/
theorem padBlockDiagId_det {n N : ℕ} (h : n ≤ N) (A : Matrix (Fin n) (Fin n) ℤ) :
    (padBlockDiagId (N := N) A).det = A.det := by
  let e := splitPadEquiv h
  rw [← Matrix.det_submatrix_equiv_self e (padBlockDiagId (N := N) A)]
  have hblock : (padBlockDiagId (N := N) A).submatrix e e =
      Matrix.fromBlocks A 0 0 (1 : Matrix (Fin (N - n)) (Fin (N - n)) ℤ) := by
    ext x y
    cases x with
    | inl i =>
      cases y with
      | inl j => simp [padBlockDiagId, e, splitPadEquiv, i.isLt, j.isLt]
      | inr k =>
        have hnot : ¬ (n + k.val < n) := by omega
        simp [padBlockDiagId, e, splitPadEquiv, i.isLt, hnot]
    | inr k =>
      cases y with
      | inl j =>
        have hnot : ¬ (n + k.val < n) := by omega
        have hne : (⟨n + k.val, by omega⟩ : Fin N) ≠ ⟨j.val, lt_of_lt_of_le j.isLt h⟩ := by
          intro hEq
          have hv := congrArg Fin.val hEq
          dsimp only at hv
          have := j.isLt
          omega
        simp [padBlockDiagId, e, splitPadEquiv, hnot, hne]
      | inr l =>
        have hnot : ¬ (n + k.val < n) := by omega
        have hk := k.isLt; have hl := l.isLt
        have hiff : (⟨n + k.val, by omega⟩ : Fin N) = ⟨n + l.val, by omega⟩ ↔ k = l := by
          constructor
          · intro hEq; apply Fin.ext; have hv := congrArg Fin.val hEq; dsimp only at hv; omega
          · intro hEq; subst hEq; rfl
        simp [padBlockDiagId, e, splitPadEquiv, hnot, Matrix.one_apply, hiff]
  rw [hblock, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]

/-- The top-left `n × n` block of `(padBlockDiagId A).adjugate` equals `A.adjugate`. -/
theorem padBlockDiagId_adjugate {n N : ℕ} (h : n ≤ N) (A : Matrix (Fin n) (Fin n) ℤ)
    (i j : Fin n) :
    (padBlockDiagId (N := N) A).adjugate
      ⟨j.val, lt_of_lt_of_le j.isLt h⟩ ⟨i.val, lt_of_lt_of_le i.isLt h⟩ =
      A.adjugate j i := by
  rw [Matrix.adjugate_apply, Matrix.adjugate_apply]
  have hupd : (padBlockDiagId (N := N) A).updateRow ⟨i.val, lt_of_lt_of_le i.isLt h⟩
      (Pi.single ⟨j.val, lt_of_lt_of_le j.isLt h⟩ 1) =
      padBlockDiagId (N := N) (A.updateRow i (Pi.single j 1)) := by
    ext r c
    by_cases hr : r = ⟨i.val, lt_of_lt_of_le i.isLt h⟩
    · subst hr
      simp only [Matrix.updateRow_self, Pi.single_apply, padBlockDiagId, Matrix.of_apply,
        i.isLt, ↓reduceDIte]
      by_cases hc : c.val < n
      · simp only [hc, ↓reduceDIte]
        have hiff : c = ⟨j.val, lt_of_lt_of_le j.isLt h⟩ ↔ (⟨c.val, hc⟩ : Fin n) = j := by
          constructor
          · intro hEq; apply Fin.ext; exact (by simpa using congrArg Fin.val hEq)
          · intro hEq; apply Fin.ext; exact (by simpa using congrArg Fin.val hEq)
        simp [hiff]
      · simp only [hc, ↓reduceDIte]
        have hne : c ≠ ⟨j.val, lt_of_lt_of_le j.isLt h⟩ := by
          intro hEq; apply hc; rw [hEq]; exact j.isLt
        simp [hne]
    · rw [Matrix.updateRow_ne hr]
      unfold padBlockDiagId
      simp only [Matrix.of_apply]
      by_cases hrn : r.val < n
      · simp only [hrn, ↓reduceDIte]
        by_cases hcn : c.val < n
        · simp only [hcn, ↓reduceDIte]
          have hr' : (⟨r.val, hrn⟩ : Fin n) ≠ i := fun hEq =>
            hr (Fin.ext (by simpa using congrArg Fin.val hEq))
          rw [Matrix.updateRow_ne hr']
        · simp [hcn]
      · simp [hrn]
  rw [hupd, padBlockDiagId_det h]

/-- Roundtrip identity `decodeIntMat N W (encodeIntMat N W M) = M` whenever `1 ≤ W` and every
entry of `M` fits in `W`-bit signed two's complement (`-(2 ^ (W - 1)) ≤ M i j < 2 ^ (W - 1)`). -/
theorem decodeIntMat_encodeIntMat {N W : ℕ} (hW : 1 ≤ W) (M : Matrix (Fin N) (Fin N) ℤ)
    (hfit : ∀ i j : Fin N, -(2 ^ (W - 1) : ℤ) ≤ M i j ∧ M i j < (2 ^ (W - 1) : ℤ)) :
    decodeIntMat N W (encodeIntMat N W M) = M := by
  ext i j
  have hN : N ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  have hWne : W ≠ 0 := by omega
  have hWpos : 0 < W := by omega
  unfold decodeIntMat
  simp only [Matrix.of_apply]
  have hfun : (fun t : Fin W => encodeIntMat N W M ⟨(i.val * N + j.val) * W + t.val, by
      have hi := i.isLt; have hj := j.isLt; have ht := t.isLt
      have h1 : i.val * N + j.val < N * N := by nlinarith
      nlinarith⟩) = intToBits W (M i j) := by
    ext t
    unfold encodeIntMat
    simp only [hWne, hN, ↓reduceDIte]
    have hdivW : ((i.val * N + j.val) * W + t.val) / W = i.val * N + j.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hWpos, Nat.div_eq_of_lt t.isLt, add_zero]
    have hmodW : ((i.val * N + j.val) * W + t.val) % W = t.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt t.isLt]
    have hdivN : (i.val * N + j.val) / N = i.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hNpos, Nat.div_eq_of_lt j.isLt, add_zero]
    have hmodN : (i.val * N + j.val) % N = j.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    have hi_eq : (⟨((i.val * N + j.val) * W + t.val) / W / N, by
        have h1 : ((i.val * N + j.val) * W + t.val) / W < N * N :=
          (Nat.div_lt_iff_lt_mul hWpos).mpr (by
            have hi := i.isLt; have hj := j.isLt; have ht := t.isLt
            have hc : i.val * N + j.val < N * N := by nlinarith
            nlinarith)
        exact (Nat.div_lt_iff_lt_mul hNpos).mpr h1⟩ : Fin N) = i := by
      apply Fin.ext
      change ((i.val * N + j.val) * W + t.val) / W / N = i.val
      rw [hdivW, hdivN]
    have hj_eq : (⟨((i.val * N + j.val) * W + t.val) / W % N,
        Nat.mod_lt _ hNpos⟩ : Fin N) = j := by
      apply Fin.ext
      change ((i.val * N + j.val) * W + t.val) / W % N = j.val
      rw [hdivW, hmodN]
    have ht_eq : (⟨((i.val * N + j.val) * W + t.val) % W,
        Nat.mod_lt _ hWpos⟩ : Fin W) = t := by
      apply Fin.ext
      change ((i.val * N + j.val) * W + t.val) % W = t.val
      exact hmodW
    rw [hi_eq, hj_eq, ht_eq]
  rw [hfun]
  exact bitsToInt_intToBits hW (hfit i j).1 (hfit i j).2

/-- Decode the `(j, i)` adjugate entry and exact determinant from the output bit-vector of
Cook's `matInvProblem` at padded dimension `N`. -/
def decodeMatInvOutput (N : ℕ) (out : Fin (matInvProblem.outLen N) → Bool) :
    Matrix (Fin N) (Fin N) ℤ × ℤ :=
  (decodeIntMat N (detOutBits N) (fun idx => out ⟨idx.val, by
      have h := idx.isLt
      change idx.val < N * N * detOutBits N + detOutBits N
      omega⟩),
   bitsToInt (fun t : Fin (detOutBits N) => out ⟨N * N * detOutBits N + t.val, by
      have h := t.isLt
      change N * N * detOutBits N + t.val < N * N * detOutBits N + detOutBits N
      omega⟩))

/-- **Exact Single-Call Cook `MATINV ∈ DET ⊆ NC²` Recovery Theorem
(`mvv87_padded_matInv_exact`):**
For ANY `n × n` integer matrix `A` whose entries satisfy `|A i j| ≤ 2 ^ (2 * n * n)` (including
both `edmondsMat G w` and `tutteMat G w` under MVV weights `< 2 * n ^ 2`), encoding the padded
block-diagonal matrix `padBlockDiagId A` at polynomial dimension `N = mvvPadDim n = 2 n² + n + 2`
and invoking Cook's `matInvProblem` ONCE returns the EXACT integer `A.det` and EVERY entry
`A.adjugate j i`! -/
theorem mvv87_padded_matInv_exact {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : ∀ i j : Fin n, |A i j| ≤ (2 : ℤ) ^ (2 * (n * n))) :
    let N := mvvPadDim n
    let enc := encodeIntMat N N (padBlockDiagId (N := N) A)
    let res := decodeMatInvOutput N (matInvProblem.eval N enc)
    res.2 = A.det ∧
      ∀ i j : Fin n,
        res.1 ⟨j.val, lt_of_lt_of_le j.isLt (le_mvvPadDim n)⟩
              ⟨i.val, lt_of_lt_of_le i.isLt (le_mvvPadDim n)⟩ = A.adjugate j i := by
  intro N enc res
  have hN1 : 1 ≤ N := by dsimp only [N, mvvPadDim]; omega
  have hN_sub : 2 * (n * n) + 1 ≤ N - 1 := by
    dsimp only [N, mvvPadDim]
    have hmul : 2 * (n * n) = 2 * n * n := by ring
    omega
  have hpad_fit : ∀ r c : Fin N,
      -(2 ^ (N - 1) : ℤ) ≤ padBlockDiagId (N := N) A r c ∧
        padBlockDiagId (N := N) A r c < (2 ^ (N - 1) : ℤ) := by
    intro r c
    have hpow_lt : (2 : ℤ) ^ (2 * (n * n)) < (2 : ℤ) ^ (N - 1) := by
      have hlt : 2 * (n * n) < N - 1 := by omega
      exact pow_lt_pow_right₀ (by norm_num) hlt
    have habs : |padBlockDiagId (N := N) A r c| ≤ (2 : ℤ) ^ (2 * (n * n)) := by
      unfold padBlockDiagId
      simp only [Matrix.of_apply]
      split_ifs
      · exact hA _ _
      · simp
      · have h1 : (1 : ℤ) ≤ (2 : ℤ) ^ (2 * (n * n)) := one_le_pow₀ (by norm_num)
        simpa using h1
      · simp
    have hlt : |padBlockDiagId (N := N) A r c| < (2 : ℤ) ^ (N - 1) := lt_of_le_of_lt habs hpow_lt
    have h2 := abs_lt.mp hlt
    exact ⟨le_of_lt h2.1, h2.2⟩
  have hdec_in : decodeIntMat N N enc = padBlockDiagId (N := N) A :=
    decodeIntMat_encodeIntMat hN1 _ hpad_fit
  have hpad_abs_N : ∀ r c : Fin N, |padBlockDiagId (N := N) A r c| ≤ (2 : ℤ) ^ N := by
    intro r c
    have h1 := hpad_fit r c
    have hpow : (2 : ℤ) ^ (N - 1) ≤ (2 : ℤ) ^ N := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [abs_le]
    constructor <;> linarith
  have hdet_fits := int_det_fits_detOutBits (padBlockDiagId (N := N) A) hpad_abs_N
  have hadj_fits : ∀ r c : Fin N,
      -(2 ^ (detOutBits N - 1) : ℤ) ≤ (padBlockDiagId (N := N) A).adjugate r c ∧
        (padBlockDiagId (N := N) A).adjugate r c < (2 ^ (detOutBits N - 1) : ℤ) := by
    intro r c
    rw [Matrix.adjugate_apply]
    apply int_det_fits_detOutBits
    intro p q
    by_cases hp : p = c
    · subst hp
      simp only [Matrix.updateRow_self, Pi.single_apply]
      split_ifs
      · have h1 : (1 : ℤ) ≤ (2 : ℤ) ^ N := one_le_pow₀ (by norm_num)
        simpa using h1
      · simp
    · rw [Matrix.updateRow_ne hp]
      exact hpad_abs_N p q
  have hWout : 1 ≤ detOutBits N := by unfold detOutBits; omega
  constructor
  · -- Determinant recovery
    dsimp only [res, decodeMatInvOutput, matInvProblem]
    have hfun : (fun t : Fin (detOutBits N) =>
        if h : N * N * detOutBits N + t.val < N * N * detOutBits N then
          encodeIntMat N (detOutBits N) (decodeIntMat N N enc).adjugate ⟨N * N * detOutBits N + t.val, h⟩
        else intToBits (detOutBits N) (decodeIntMat N N enc).det
          ⟨N * N * detOutBits N + t.val - N * N * detOutBits N, by omega⟩) =
        intToBits (detOutBits N) (padBlockDiagId (N := N) A).det := by
      ext t
      have hnot : ¬ (N * N * detOutBits N + t.val < N * N * detOutBits N) := by omega
      simp only [hnot, ↓reduceDIte, hdec_in]
      congr 1
      apply Fin.ext
      dsimp only
      omega
    rw [hfun, bitsToInt_intToBits hWout hdet_fits.1 hdet_fits.2, padBlockDiagId_det (le_mvvPadDim n)]
  · -- Adjugate recovery
    intro i j
    have hmat_eq : res.1 = (padBlockDiagId (N := N) A).adjugate := by
      dsimp only [res, decodeMatInvOutput, matInvProblem]
      have hfun : (fun idx : Fin (N * N * detOutBits N) =>
          if h : idx.val < N * N * detOutBits N then
            encodeIntMat N (detOutBits N) (decodeIntMat N N enc).adjugate ⟨idx.val, h⟩
          else intToBits (detOutBits N) (decodeIntMat N N enc).det
            ⟨idx.val - N * N * detOutBits N, by omega⟩) =
          encodeIntMat N (detOutBits N) (padBlockDiagId (N := N) A).adjugate := by
        ext idx
        simp only [idx.isLt, ↓reduceDIte, hdec_in]
      rw [hfun]
      exact decodeIntMat_encodeIntMat hWout _ hadj_fits
    rw [hmat_eq]
    exact padBlockDiagId_adjugate (le_mvvPadDim n) A i j

/-- **Flagship Theorem 3 — Mulmuley–Vazirani–Vazirani (1987) `Matching ∈ RNC²` (`R·DET`)
(`mvv87_bipartite_and_general_matching_rnc2`):**
Unites exact finite randomized isolation (`≥ 1/2` over `Fin (2 * n²)`, amplifiable to
`≥ 1 - 2 ^ (-t)` over `t` parallel trials), zero false positives when no matching exists,
Berkowitz `O(log² n)`-depth circuits, and a SINGLE call to Cook's `matInvProblem ∈ DET ⊆ NC²`
at polynomial dimension `mvvPadDim n = 2 n² + n + 2` for BOTH Bipartite Perfect Matching Search
and General-Graph Perfect Matching Search. -/
theorem mvv87_bipartite_and_general_matching_rnc2 :
    -- (1) Exact matrix inversion lies in `DET` and `NC²` (Cook 1985):
    (InDET matInvProblem ∧ InNC2 matInvProblem) ∧
    -- (2) Single-call `matInvProblem` recovers exact `(adjugate, det)` for both `edmondsMat` and
    --     `tutteMat` under any bounded MVV weights `wf : Fin (n * n) → Fin (2 * (n * n))`:
    (∀ {n : ℕ} (G : Fin n → Fin n → Bool) (wf : Fin (n * n) → Fin (2 * (n * n))),
      let N := mvvPadDim n
      let B := edmondsMat G (unflatWeight (valWeight wf))
      let resB := decodeMatInvOutput N (matInvProblem.eval N (encodeIntMat N N (padBlockDiagId (N := N) B)))
      let T := tutteMat G (symUnflatWeight (valWeight wf))
      let resT := decodeMatInvOutput N (matInvProblem.eval N (encodeIntMat N N (padBlockDiagId (N := N) T)))
      resB.2 = B.det ∧
      (∀ i j : Fin n, resB.1 ⟨j.val, lt_of_lt_of_le j.isLt (le_mvvPadDim n)⟩
        ⟨i.val, lt_of_lt_of_le i.isLt (le_mvvPadDim n)⟩ = B.adjugate j i) ∧
      resT.2 = T.det ∧
      (∀ u v : Fin n, resT.1 ⟨v.val, lt_of_lt_of_le v.isLt (le_mvvPadDim n)⟩
        ⟨u.val, lt_of_lt_of_le u.isLt (le_mvvPadDim n)⟩ = T.adjugate v u)) ∧
    -- (3) Bipartite Perfect Matching Search succeeds on ≥ 1/2 of random weights (and has 0 false
    --     positives when no matching exists):
    (∀ {n : ℕ} (G : Fin n → Fin n → Bool),
      ((bipPerfMatchings G).Nonempty →
        (2 * (n * n)) ^ (n * n) ≤
          2 * (Finset.univ.filter (fun wf : Fin (n * n) → Fin (2 * (n * n)) =>
            ∃ πstar : Equiv.Perm (Fin n), IsBipPerfectMatching G πstar ∧
              ∀ i j : Fin n, bipartiteRecoverEdge G (unflatWeight (valWeight wf)) i j =
                decide (πstar i = j))).card) ∧
      (bipPerfMatchings G = ∅ →
        ∀ (wf : Fin (n * n) → Fin (2 * (n * n))) (i j : Fin n),
          bipartiteRecoverEdge G (unflatWeight (valWeight wf)) i j = false)) ∧
    -- (4) General-Graph Perfect Matching Search (even `n`, simple `G`) succeeds on ≥ 1/2 of random
    --     weights (and has 0 false positives when no matching exists):
    (∀ {n : ℕ} (G : Fin n → Fin n → Bool), IsSimpleGraph G → Even n →
      ((genPerfMatchings G).Nonempty →
        (2 * (n * n)) ^ (n * n) ≤
          2 * (Finset.univ.filter (fun wf : Fin (n * n) → Fin (2 * (n * n)) =>
            ∃ Mstar : Equiv.Perm (Fin n), IsGenPerfectMatching G Mstar ∧
              ∀ u v : Fin n, generalRecoverEdge G (symUnflatWeight (valWeight wf)) u v =
                decide (Mstar u = v))).card) ∧
      (genPerfMatchings G = ∅ →
        ∀ (wf : Fin (n * n) → Fin (2 * (n * n))) (u v : Fin n),
          generalRecoverEdge G (symUnflatWeight (valWeight wf)) u v = false)) ∧
    -- (5) Parallel `t`-trial error amplification `≤ 2 ^ (-t)`:
    (∀ {m : ℕ} (ℱ : Finset (Finset (Fin m))), ℱ.Nonempty → ∀ t : ℕ,
      2 ^ t * (allNonIsolatedTrials ℱ (2 * m) t).card ≤ (2 * m) ^ (m * t)) := by
  refine ⟨⟨matInv_nc1Reduces_intDet, cook85_det_in_nc2 matInv_nc1Reduces_intDet⟩, ?_, ?_, ?_, ?_⟩
  · intro n G wf
    have hwB : ∀ i j : Fin n, unflatWeight (valWeight wf) i j ≤ 2 * (n * n) := fun i j =>
      le_of_lt (wf (bipEdgeIdx i j)).isLt
    have hwT : ∀ u v : Fin n, symUnflatWeight (valWeight wf) u v ≤ 2 * (n * n) := by
      intro u v
      unfold symUnflatWeight valWeight
      split_ifs
      · exact le_of_lt (wf (bipEdgeIdx u v)).isLt
      · exact le_of_lt (wf (bipEdgeIdx v u)).isLt
    have hB := mvv87_padded_matInv_exact (edmondsMat G (unflatWeight (valWeight wf)))
      (edmondsMat_entry_abs_le G hwB)
    have hT := mvv87_padded_matInv_exact (tutteMat G (symUnflatWeight (valWeight wf)))
      (tutteMat_entry_abs_le G hwT)
    exact ⟨hB.1, hB.2, hT.1, hT.2⟩
  · intro n G
    refine ⟨fun hG => ?_, fun hno wf i j => bipartiteRecoverEdge_false_of_no_matching hno _ i j⟩
    have hisol := mvv87_bipartite_isolation_count G hG
    have hsub : (Finset.univ.filter (fun wf : Fin (n * n) → Fin (2 * (n * n)) =>
        ∃ πstar, IsUniqueMinBipMatching G (unflatWeight (valWeight wf)) πstar)).card ≤
      (Finset.univ.filter (fun wf : Fin (n * n) → Fin (2 * (n * n)) =>
        ∃ πstar : Equiv.Perm (Fin n), IsBipPerfectMatching G πstar ∧
          ∀ i j : Fin n, bipartiteRecoverEdge G (unflatWeight (valWeight wf)) i j =
            decide (πstar i = j))).card := by
      refine Finset.card_le_card fun wf hwf => ?_
      rcases (Finset.mem_filter.mp hwf).2 with ⟨πstar, huniq⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ wf, πstar, huniq.1, fun i j => ?_⟩
      exact bipartiteRecoverEdge_correct huniq i j
    omega
  · intro n G hG heven
    refine ⟨fun hne => ?_, fun hno wf u v =>
      generalRecoverEdge_false_of_no_matching hG (symUnflatWeight_isSym _) hno u v⟩
    have hisol := mvv87_general_isolation_count G hne
    have hsub : (Finset.univ.filter (fun wf : Fin (n * n) → Fin (2 * (n * n)) =>
        ∃ Mstar, IsUniqueMinGenMatching G (symUnflatWeight (valWeight wf)) Mstar)).card ≤
      (Finset.univ.filter (fun wf : Fin (n * n) → Fin (2 * (n * n)) =>
        ∃ Mstar : Equiv.Perm (Fin n), IsGenPerfectMatching G Mstar ∧
          ∀ u v : Fin n, generalRecoverEdge G (symUnflatWeight (valWeight wf)) u v =
            decide (Mstar u = v))).card := by
      refine Finset.card_le_card fun wf hwf => ?_
      rcases (Finset.mem_filter.mp hwf).2 with ⟨Mstar, huniq⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ wf, Mstar, huniq.1, fun u v => ?_⟩
      exact generalRecoverEdge_correct hG (symUnflatWeight_isSym _) heven huniq u v
    omega
  · intro m ℱ hℱ t
    exact mvv87_isolation_amplification_half ℱ hℱ t

/-! ## Section 3: Minimum-Weight Matching Reduction & Parallel Search-to-Decision -/

/-- MVV lexical perturbation weight combining original weights `c : Fin m → ℕ` with bounded random
tie-breaking weights `r : Fin m → Fin W`: `perturbedWeight c r e := (m * W + 1) * c e + r e`. -/
def perturbedWeight {m W : ℕ} (c : Fin m → ℕ) (r : Fin m → Fin W) : Fin m → ℕ :=
  fun e => (m * W + 1) * c e + (r e).val

/-- Linearity of `setWeightNat` on `perturbedWeight`. -/
theorem setWeightNat_perturbedWeight {m W : ℕ} (c : Fin m → ℕ) (r : Fin m → Fin W)
    (S : Finset (Fin m)) :
    setWeightNat (perturbedWeight c r) S =
      (m * W + 1) * setWeightNat c S + setWeightNat (valWeight r) S := by
  unfold setWeightNat perturbedWeight valWeight
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]

/-- Strict upper bound `setWeightNat (valWeight r) S < m * W + 1` for every subset `S ⊆ Fin m`. -/
theorem setWeightNat_valWeight_lt {m W : ℕ} (r : Fin m → Fin W) (S : Finset (Fin m)) :
    setWeightNat (valWeight r) S < m * W + 1 := by
  have hle : setWeightNat (valWeight r) S ≤ m * W :=
    setWeightNat_le_m_mul (fun e => le_of_lt (r e).isLt) S
  omega

/-- **Minimum-Weight Set Preservation (`isMinSet_perturbedWeight_iff`):**
A set `S` is a minimum-weight set of `ℱ` under `perturbedWeight c r` if and only if `S` is a
minimum-weight set of `minSetFamily ℱ c` under `valWeight r` (in particular, `S` minimizes the
original weight `c` over `ℱ`!). -/
theorem isMinSet_perturbedWeight_iff {m W : ℕ} (ℱ : Finset (Finset (Fin m)))
    (c : Fin m → ℕ) (r : Fin m → Fin W) (S : Finset (Fin m)) :
    IsMinSet ℱ (perturbedWeight c r) S ↔ IsMinSet (minSetFamily ℱ c) (valWeight r) S := by
  constructor
  · rintro ⟨hSℱ, hmin⟩
    have hSc : IsMinSet ℱ c S := by
      refine ⟨hSℱ, fun T hT => ?_⟩
      have hle := hmin T hT
      rw [setWeightNat_perturbedWeight, setWeightNat_perturbedWeight] at hle
      have hltS := setWeightNat_valWeight_lt r S
      have hltT := setWeightNat_valWeight_lt r T
      by_contra hgt
      push Not at hgt
      have h1 : setWeightNat c T + 1 ≤ setWeightNat c S := hgt
      have h2 : (m * W + 1) * (setWeightNat c T + 1) ≤ (m * W + 1) * setWeightNat c S :=
        Nat.mul_le_mul_left _ h1
      nlinarith
    refine ⟨(mem_minSetFamily_iff ℱ c S).mpr hSc, fun T hT => ?_⟩
    have hTc : IsMinSet ℱ c T := (mem_minSetFamily_iff ℱ c T).mp hT
    have hEqc : setWeightNat c S = setWeightNat c T := isMinSet_weight_eq hSc hTc
    have hle := hmin T hTc.1
    rw [setWeightNat_perturbedWeight, setWeightNat_perturbedWeight, hEqc] at hle
    omega
  · rintro ⟨hSm, hmin⟩
    have hSc : IsMinSet ℱ c S := (mem_minSetFamily_iff ℱ c S).mp hSm
    refine ⟨hSc.1, fun T hT => ?_⟩
    rw [setWeightNat_perturbedWeight, setWeightNat_perturbedWeight]
    have hle_c : setWeightNat c S ≤ setWeightNat c T := hSc.2 T hT
    rcases Nat.lt_or_eq_of_le hle_c with hlt_c | hEq_c
    · have hltS := setWeightNat_valWeight_lt r S
      have h1 : setWeightNat c S + 1 ≤ setWeightNat c T := hlt_c
      have h2 : (m * W + 1) * (setWeightNat c S + 1) ≤ (m * W + 1) * setWeightNat c T :=
        Nat.mul_le_mul_left _ h1
      nlinarith
    · have hTc : IsMinSet ℱ c T := ⟨hT, fun U hU => by rw [← hEq_c]; exact hSc.2 U hU⟩
      have hle_r := hmin T ((mem_minSetFamily_iff ℱ c T).mpr hTc)
      rw [hEq_c]
      omega

/-- **MVV Minimum-Weight Isolation Theorem (`mvv87_min_weight_isolation`):**
For any non-empty family `ℱ` and arbitrary original weights `c : Fin m → ℕ`, perturbing by
`r : Fin m → Fin (2 * m)` isolates a unique **minimum-original-weight** set in `ℱ` on at least
half of all `(2 * m) ^ m` random tie-breakers `r`. -/
theorem mvv87_min_weight_isolation {m : ℕ} (ℱ : Finset (Finset (Fin m))) (hℱ : ℱ.Nonempty)
    (c : Fin m → ℕ) :
    (∀ r : Fin m → Fin (2 * m),
      HasUniqueMin ℱ (perturbedWeight c r) ↔ HasUniqueMinFin (minSetFamily ℱ c) r) ∧
    (2 * m) ^ m ≤
      2 * (Finset.univ.filter (fun r : Fin m → Fin (2 * m) =>
        ∃ Sstar, IsMinSet ℱ c Sstar ∧
          IsMinSet ℱ (perturbedWeight c r) Sstar ∧
          ∀ T, IsMinSet ℱ (perturbedWeight c r) T → T = Sstar)).card := by
  have hiff : ∀ r : Fin m → Fin (2 * m),
      HasUniqueMin ℱ (perturbedWeight c r) ↔ HasUniqueMinFin (minSetFamily ℱ c) r := by
    intro r
    unfold HasUniqueMin HasUniqueMinFin
    constructor
    · rintro ⟨S, hS, huniq⟩
      exact ⟨S, (isMinSet_perturbedWeight_iff ℱ c r S).mp hS,
        fun T hT => huniq T ((isMinSet_perturbedWeight_iff ℱ c r T).mpr hT)⟩
    · rintro ⟨S, hS, huniq⟩
      exact ⟨S, (isMinSet_perturbedWeight_iff ℱ c r S).mpr hS,
        fun T hT => huniq T ((isMinSet_perturbedWeight_iff ℱ c r T).mp hT)⟩
  refine ⟨hiff, ?_⟩
  have hne : (minSetFamily ℱ c).Nonempty := minSetFamily_nonempty hℱ c
  have hhalf := mvv87_isolation_half_prob (minSetFamily ℱ c) hne
  have hsub : (isolatedSet (minSetFamily ℱ c) (2 * m)).card ≤
      (Finset.univ.filter (fun r : Fin m → Fin (2 * m) =>
        ∃ Sstar, IsMinSet ℱ c Sstar ∧
          IsMinSet ℱ (perturbedWeight c r) Sstar ∧
          ∀ T, IsMinSet ℱ (perturbedWeight c r) T → T = Sstar)).card := by
    refine Finset.card_le_card fun r hr => ?_
    have hu : HasUniqueMin ℱ (perturbedWeight c r) := (hiff r).mpr (Finset.mem_filter.mp hr).2
    rcases hu with ⟨Sstar, hSstar, huniq⟩
    have hSc : IsMinSet ℱ c Sstar :=
      (mem_minSetFamily_iff ℱ c Sstar).mp ((isMinSet_perturbedWeight_iff ℱ c r Sstar).mp hSstar).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, Sstar, hSc, hSstar, huniq⟩
  omega

/-- **Minimum-Weight Bipartite Perfect Matching Recovery (`mvv87_min_weight_bipartite_matching`):**
Given a bipartite graph `G` with at least one perfect matching and arbitrary integer edge costs
`c : Fin (n * n) → ℕ`, at least half of all tie-breaking vectors `r : Fin (n * n) → Fin (2 * n²)`
cause `bipartiteRecoverEdge` on `perturbedWeight c r` to recover an EXACT minimum-`c`-cost
perfect matching `π*` of `G` in a single parallel adjugate call. -/
theorem mvv87_min_weight_bipartite_matching {n : ℕ} (G : Fin n → Fin n → Bool)
    (hG : (bipPerfMatchings G).Nonempty) (c : Fin (n * n) → ℕ) :
    (2 * (n * n)) ^ (n * n) ≤
      2 * (Finset.univ.filter (fun r : Fin (n * n) → Fin (2 * (n * n)) =>
        ∃ πstar : Equiv.Perm (Fin n),
          IsBipPerfectMatching G πstar ∧
          (∀ π, IsBipPerfectMatching G π →
            bipMatchWeight (unflatWeight c) πstar ≤ bipMatchWeight (unflatWeight c) π) ∧
          ∀ i j : Fin n,
            bipartiteRecoverEdge G (unflatWeight (perturbedWeight c r)) i j =
              decide (πstar i = j))).card := by
  have hF : (bipPerfMatchFamily G).Nonempty := (bipPerfMatchFamily_nonempty_iff G).mpr hG
  have hm := (mvv87_min_weight_isolation (bipPerfMatchFamily G) hF c).2
  have hsub :
      (Finset.univ.filter (fun r : Fin (n * n) → Fin (2 * (n * n)) =>
        ∃ Sstar, IsMinSet (bipPerfMatchFamily G) c Sstar ∧
          IsMinSet (bipPerfMatchFamily G) (perturbedWeight c r) Sstar ∧
          ∀ T, IsMinSet (bipPerfMatchFamily G) (perturbedWeight c r) T → T = Sstar)).card ≤
      (Finset.univ.filter (fun r : Fin (n * n) → Fin (2 * (n * n)) =>
        ∃ πstar : Equiv.Perm (Fin n),
          IsBipPerfectMatching G πstar ∧
          (∀ π, IsBipPerfectMatching G π →
            bipMatchWeight (unflatWeight c) πstar ≤ bipMatchWeight (unflatWeight c) π) ∧
          ∀ i j : Fin n,
            bipartiteRecoverEdge G (unflatWeight (perturbedWeight c r)) i j =
              decide (πstar i = j))).card := by
    refine Finset.card_le_card fun r hr => ?_
    rcases (Finset.mem_filter.mp hr).2 with ⟨Sstar, hSc, hSp, huniqS⟩
    rcases Finset.mem_image.mp hSc.1 with ⟨πstar, hπstar, rfl⟩
    have hpm : IsBipPerfectMatching G πstar := (mem_bipPerfMatchings_iff G πstar).mp hπstar
    have hmin_c : ∀ π, IsBipPerfectMatching G π →
        bipMatchWeight (unflatWeight c) πstar ≤ bipMatchWeight (unflatWeight c) π := by
      intro π hπ
      have hmem : bipMatchToEdgeSet π ∈ bipPerfMatchFamily G :=
        Finset.mem_image_of_mem _ ((mem_bipPerfMatchings_iff G π).mpr hπ)
      have hle := hSc.2 _ hmem
      rwa [setWeightNat_bipMatchToEdgeSet, setWeightNat_bipMatchToEdgeSet] at hle
    have huniq_bip : IsUniqueMinBipMatching G (unflatWeight (perturbedWeight c r)) πstar := by
      refine ⟨hpm, fun π hπ hne => ?_⟩
      have hmem : bipMatchToEdgeSet π ∈ bipPerfMatchFamily G :=
        Finset.mem_image_of_mem _ ((mem_bipPerfMatchings_iff G π).mpr hπ)
      have hSne : bipMatchToEdgeSet π ≠ bipMatchToEdgeSet πstar :=
        fun h => hne (bipMatchToEdgeSet_injective h)
      have hlt := lt_weight_of_unique_min hSp huniqS hmem hSne
      rwa [setWeightNat_bipMatchToEdgeSet, setWeightNat_bipMatchToEdgeSet] at hlt
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, πstar, hpm, hmin_c,
      fun i j => bipartiteRecoverEdge_correct huniq_bip i j⟩
  omega

/-- **MVV Parallel Search-to-Decision Theorem (`mvv87_parallel_search_to_decision`):**
Under any isolating weight function `w`:
1. In bipartite graphs, decision (`(edmondsMat G w).det ≠ 0`) and full parallel edge recovery
   (`bipartiteRecoverEdge`) both follow from the same `2`-adic determinant/adjugate valuations;
   moreover each edge `(i, j)` can also be tested independently in parallel by the single deleted-row
   determinant `((edmondsMat G w).updateRow i (Pi.single j 1)).det`.
2. In even-order simple general graphs, decision (`(tutteMat G w).det ≠ 0`) and full parallel edge
   recovery (`generalRecoverEdge`) both follow from `(tutteMat G w).det` and `(tutteMat G w).adjugate`,
   and each edge `{u, v}` is equivalently decided in parallel by the deleted-vertex determinant
   `(tutteSubmatrix G w u v).det`. -/
theorem mvv87_parallel_search_to_decision :
    (∀ {n : ℕ} {G : Fin n → Fin n → Bool} {w : Fin n → Fin n → ℕ} {πstar : Equiv.Perm (Fin n)},
      IsUniqueMinBipMatching G w πstar →
      (edmondsMat G w).det ≠ 0 ∧
      (∀ i j : Fin n, bipartiteRecoverEdge G w i j = decide (πstar i = j)) ∧
      (∀ i j : Fin n, G i j = true →
        (πstar i = j ↔ hasExactTwoPowDiv (bipMatchWeight w πstar)
          ((2 : ℤ) ^ (w i j) * ((edmondsMat G w).updateRow i (Pi.single j 1)).det)))) ∧
    (∀ {n : ℕ} {G : Fin n → Fin n → Bool} {w : Fin n → Fin n → ℕ},
      IsSimpleGraph G → IsSymWeight w → Even n →
      ∀ {Mstar : Equiv.Perm (Fin n)}, IsUniqueMinGenMatching G w Mstar →
      (tutteMat G w).det ≠ 0 ∧
      (∀ u v : Fin n, generalRecoverEdge G w u v = decide (Mstar u = v)) ∧
      (∀ u v : Fin n, u ≠ v → G u v = true →
        (Mstar u = v ↔ hasExactTwoPowDiv (2 * genMatchWeight w Mstar)
          ((2 : ℤ) ^ (2 * w u v) * (tutteSubmatrix G w u v).det)))) := by
  refine ⟨fun huniq => ⟨(mvv87_bipartite_det_valuation huniq).2,
    bipartiteRecoverEdge_correct huniq,
    fun i j hij => by
      simpa [Matrix.adjugate_apply] using (mvv87_bipartite_edge_recovery_iff huniq hij).1⟩,
    fun hG hw heven Mstar huniq => ⟨(mvv87_tutte_det_valuation hG hw huniq).2,
      generalRecoverEdge_correct hG hw heven huniq,
      fun u v huv hGuv => mvv87_tutte_minor_edge_recovery_iff hG hw huniq huv hGuv⟩⟩

/-! ## Section 4: Sharpness, Counterexamples, and Kernel-Checked `decide` Witnesses -/

/-- **Sharpness 1 — Exact Tightness of the MVV `1 - m / W` Bound (`mvv87_isolation_bound_tight`):**
On `m = 1` with `ℱ = {∅, {0}}`, for every `W ≥ 1`, a weight assignment `w : Fin 1 → Fin W` fails
isolation if and only if `w 0 = 0`, so `(nonIsolatedSet ℱ W).card = 1` and
`W * (nonIsolatedSet ℱ W).card = 1 * W ^ 1` (attaining exact equality in `mvv87_isolation_lemma`!). -/
theorem mvv87_isolation_bound_tight (W : ℕ) (hW : 1 ≤ W) :
    let ℱ : Finset (Finset (Fin 1)) := {∅, {0}}
    ℱ.Nonempty ∧
      (nonIsolatedSet ℱ W).card = 1 ∧
      W * (nonIsolatedSet ℱ W).card = 1 * W ^ 1 := by
  intro ℱ
  have hne : ℱ.Nonempty := ⟨∅, by simp [ℱ]⟩
  let w0 : Fin 1 → Fin W := fun _ => ⟨0, by omega⟩
  have hset : nonIsolatedSet ℱ W = {w0} := by
    ext w
    simp only [nonIsolatedSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    have hmem0 : (∅ : Finset (Fin 1)) ∈ ℱ := by simp [ℱ]
    have hmem1 : ({0} : Finset (Fin 1)) ∈ ℱ := by simp [ℱ]
    have hwt0 : setWeightNat (valWeight w) ∅ = 0 := by simp [setWeightNat]
    have hwt1 : setWeightNat (valWeight w) {0} = (w 0).val := by simp [setWeightNat, valWeight]
    constructor
    · intro hamb
      funext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      apply Fin.ext
      change (w 0).val = 0
      by_contra hpos
      apply hamb
      refine ⟨∅, ⟨hmem0, fun T hT => ?_⟩, fun T hT => ?_⟩
      · rw [hwt0]; exact Nat.zero_le _
      · rcases Finset.mem_insert.mp hT.1 with rfl | hT1
        · rfl
        · have hEq : T = {0} := Finset.mem_singleton.mp hT1
          subst hEq
          have hle := hT.2 ∅ hmem0
          rw [hwt1, hwt0] at hle
          omega
    · intro hEq
      subst hEq
      rintro ⟨S, _, huniq⟩
      have hmin0 : IsMinSet ℱ (valWeight w0) ∅ := by
        refine ⟨hmem0, fun T hT => ?_⟩
        rw [show setWeightNat (valWeight w0) ∅ = 0 by simp [setWeightNat]]
        exact Nat.zero_le _
      have hmin1 : IsMinSet ℱ (valWeight w0) {0} := by
        refine ⟨hmem1, fun T hT => ?_⟩
        rw [show setWeightNat (valWeight w0) {0} = 0 by simp [setWeightNat, valWeight, w0]]
        exact Nat.zero_le _
      have h0S : (∅ : Finset (Fin 1)) = S := huniq ∅ hmin0
      have h1S : ({0} : Finset (Fin 1)) = S := huniq {0} hmin1
      have h01 : (∅ : Finset (Fin 1)) = {0} := h0S.trans h1S.symm
      have hmem : (0 : Fin 1) ∈ (∅ : Finset (Fin 1)) := h01 ▸ Finset.mem_singleton_self 0
      exact Finset.notMem_empty 0 hmem
  rw [hset, Finset.card_singleton]
  exact ⟨hne, rfl, by ring⟩

/-- **Sharpness 1b — Zero Isolation at `W = 1` (`mvv87_isolation_zero_at_W_one`):**
When `W = 1` (all weights forced to `0`), ANY family `ℱ` of size `≥ 2` has `0` isolating weight
assignments (`(isolatedSet ℱ 1).card = 0`). -/
theorem mvv87_isolation_zero_at_W_one {m : ℕ} (ℱ : Finset (Finset (Fin m)))
    (hcard : 2 ≤ ℱ.card) : (isolatedSet ℱ 1).card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw
  rcases Finset.one_lt_card.mp (by omega : 1 < ℱ.card) with ⟨S₁, hS₁, S₂, hS₂, hne⟩
  rcases (Finset.mem_filter.mp hw).2 with ⟨S, _, huniq⟩
  have hwt : ∀ T, setWeightNat (valWeight w) T = 0 := fun T => by
    unfold setWeightNat valWeight
    refine Finset.sum_eq_zero fun e _ => ?_
    have := (w e).isLt
    omega
  have hmin₁ : IsMinSet ℱ (valWeight w) S₁ := ⟨hS₁, fun T _ => by rw [hwt S₁, hwt T]⟩
  have hmin₂ : IsMinSet ℱ (valWeight w) S₂ := ⟨hS₂, fun T _ => by rw [hwt S₂, hwt T]⟩
  exact hne ((huniq S₁ hmin₁).trans (huniq S₂ hmin₂).symm)

/-- Complete `2 × 2` bipartite graph `K_{2,2}`. -/
def k22Graph : Fin 2 → Fin 2 → Bool := fun _ _ => true

/-- **Sharpness 2 — Unweighted Edmonds Algebraic Cancellation Trap
(`unweighted_edmonds_det_zero_with_matchings`):**
On `K_{2,2}` with all-zero edge weights, there are `2` distinct bipartite perfect matchings (`id`
and `swap 0 1`), yet `(edmondsMat k22Graph (fun _ _ => 0)).det = 0` (`+1 - 1 = 0`), proving random
weighting / isolation is essential to prevent sign cancellation. -/
theorem unweighted_edmonds_det_zero_with_matchings :
    (bipPerfMatchings k22Graph).card = 2 ∧
      (edmondsMat k22Graph (fun _ _ => 0)).det = 0 := by
  constructor
  · have hEq : bipPerfMatchings k22Graph = Finset.univ := by
      ext π; simp [bipPerfMatchings, IsBipPerfectMatching, k22Graph]
    rw [hEq, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    decide
  · rw [Matrix.det_fin_two]
    simp [edmondsMat, k22Graph]

/-- Complete `3`-vertex simple graph `K_3`. -/
def k3Graph : Fin 3 → Fin 3 → Bool := fun u v => decide (u ≠ v)

/-- **Sharpness 3 — Odd-Order Tutte Determinant Vanishing (`odd_vertex_tutte_det_zero_k3`):**
On `K_3`, `(tutteMat k3Graph w).det = 0` for EVERY symmetric weight assignment `w`. -/
theorem odd_vertex_tutte_det_zero_k3 (w : Fin 3 → Fin 3 → ℕ) (hw : IsSymWeight w) :
    (tutteMat k3Graph w).det = 0 := by
  have hG : IsSimpleGraph k3Graph :=
    ⟨fun u v => by simp [k3Graph, ne_comm], fun u => by simp [k3Graph]⟩
  exact tutteMat_det_eq_zero_of_odd hG hw (by decide : Odd 3)

/-- Concrete `3 × 3` bipartite witness graph with 3 distinct perfect matchings. -/
def bipWitness3G : Fin 3 → Fin 3 → Bool
  | 0, 0 => true | 0, 1 => true | 0, 2 => false
  | 1, 0 => true | 1, 1 => true | 1, 2 => true
  | 2, 0 => false | 2, 1 => true | 2, 2 => true

/-- Concrete isolating edge weights for `bipWitness3G` isolating the diagonal matching `id`
(weight `0 + 0 + 1 = 1`; other matchings have weights `2 + 1 + 1 = 4` and `0 + 2 + 2 = 4`). -/
def bipWitness3W : Fin 3 → Fin 3 → ℕ
  | 0, 0 => 0 | 0, 1 => 2 | 0, 2 => 0
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 2
  | 2, 0 => 0 | 2, 1 => 2 | 2, 2 => 1

/-- **Kernel-Checked `decide` Witness 1 — `3 × 3` Bipartite Edmonds Isolation & Parallel Recovery
(`mvv87_bipartite_3x3_decide_witness`):**
Verifies on `bipWitness3G` / `bipWitness3W` that:
1. `id` is the unique minimum-weight bipartite perfect matching (weight `1`), while `G` has `3`
   perfect matchings in total (`decide`);
2. `(edmondsMat bipWitness3G bipWitness3W).det = -30` (`2 - 16 - 16`), with exact `2`-adic
   valuation `1` (`decide`);
3. Every adjugate entry satisfies the exact `2`-adic edge-recovery criterion (`decide`) and
   `bipartiteRecoverEdge bipWitness3G bipWitness3W i j = decide (i = j)` for all `i, j : Fin 3`. -/
theorem mvv87_bipartite_3x3_decide_witness :
    (bipPerfMatchings bipWitness3G).card = 3 ∧
    IsUniqueMinBipMatching bipWitness3G bipWitness3W (1 : Equiv.Perm (Fin 3)) ∧
    bipMatchWeight bipWitness3W (1 : Equiv.Perm (Fin 3)) = 1 ∧
    (edmondsMat bipWitness3G bipWitness3W).det = -30 ∧
    hasExactTwoPowDiv 1 (edmondsMat bipWitness3G bipWitness3W).det ∧
    (∀ i j : Fin 3,
      (bipWitness3G i j = true ∧
        hasExactTwoPowDiv 1 ((2 : ℤ) ^ (bipWitness3W i j) *
          (edmondsMat bipWitness3G bipWitness3W).adjugate j i)) ↔ i = j) ∧
    ∀ i j : Fin 3, bipartiteRecoverEdge bipWitness3G bipWitness3W i j = decide (i = j) := by
  have hdec :
      (bipPerfMatchings bipWitness3G).card = 3 ∧
      IsUniqueMinBipMatching bipWitness3G bipWitness3W (1 : Equiv.Perm (Fin 3)) ∧
      bipMatchWeight bipWitness3W (1 : Equiv.Perm (Fin 3)) = 1 ∧
      (edmondsMat bipWitness3G bipWitness3W).det = -30 ∧
      hasExactTwoPowDiv 1 (edmondsMat bipWitness3G bipWitness3W).det ∧
      (∀ i j : Fin 3,
        (bipWitness3G i j = true ∧
          hasExactTwoPowDiv 1 ((2 : ℤ) ^ (bipWitness3W i j) *
            (edmondsMat bipWitness3G bipWitness3W).adjugate j i)) ↔ i = j) := by
    decide
  exact ⟨hdec.1, hdec.2.1, hdec.2.2.1, hdec.2.2.2.1, hdec.2.2.2.2.1, hdec.2.2.2.2.2,
    fun i j => bipartiteRecoverEdge_correct hdec.2.1 i j⟩

/-- Complete `4`-vertex simple graph `K_4`. -/
def k4Graph : Fin 4 → Fin 4 → Bool := fun u v => decide (u ≠ v)

/-- Concrete symmetric isolating weights on `K_4` isolating the matching `M* = (0 1)(2 3)` of
weight `0 + 1 = 1` (the other two matchings `(0 2)(1 3)` and `(0 3)(1 2)` have weights `2 + 1 = 3`
and `3 + 2 = 5`). -/
def k4WitnessW : Fin 4 → Fin 4 → ℕ
  | 0, 1 => 0 | 1, 0 => 0
  | 2, 3 => 1 | 3, 2 => 1
  | 0, 2 => 2 | 2, 0 => 2
  | 1, 3 => 1 | 3, 1 => 1
  | 0, 3 => 3 | 3, 0 => 3
  | 1, 2 => 2 | 2, 1 => 2
  | _, _ => 0

/-- The unique minimum-weight matching `(0 1)(2 3)` on `K_4`. -/
def k4TargetMatch : Equiv.Perm (Fin 4) :=
  Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3

/-- **Kernel-Checked `decide` Witness 2 — `K_4` Skew-Symmetric Tutte Isolation & Parallel Recovery
(`mvv87_tutte_k4_decide_witness`):**
Verifies on `K_4` with `k4WitnessW` that:
1. `K_4` has all `3` general-graph perfect matchings and `k4TargetMatch = (0 1)(2 3)` is the unique
   minimum-weight matching (weight `W* = 1`, `decide`);
2. `(tutteMat k4Graph k4WitnessW).det = 676` (`(2^1 - 2^3 + 2^5)^2 = 26^2`), with exact `2`-adic
   valuation `2 * W* = 2` (`decide`);
3. Every adjugate entry satisfies the exact `2`-adic Tutte edge-recovery criterion (`decide`) and
   `generalRecoverEdge k4Graph k4WitnessW u v = decide (k4TargetMatch u = v)` for all `u, v : Fin 4`. -/
theorem mvv87_tutte_k4_decide_witness :
    (genPerfMatchings k4Graph).card = 3 ∧
    IsUniqueMinGenMatching k4Graph k4WitnessW k4TargetMatch ∧
    genMatchWeight k4WitnessW k4TargetMatch = 1 ∧
    (tutteMat k4Graph k4WitnessW).det = 676 ∧
    hasExactTwoPowDiv 2 (tutteMat k4Graph k4WitnessW).det ∧
    (∀ u v : Fin 4,
      (k4Graph u v = true ∧
        hasExactTwoPowDiv 2 ((2 : ℤ) ^ (k4WitnessW u v) *
          (tutteMat k4Graph k4WitnessW).adjugate v u)) ↔ k4TargetMatch u = v) ∧
    ∀ u v : Fin 4, generalRecoverEdge k4Graph k4WitnessW u v = decide (k4TargetMatch u = v) := by
  have hdec :
      (genPerfMatchings k4Graph).card = 3 ∧
      IsUniqueMinGenMatching k4Graph k4WitnessW k4TargetMatch ∧
      genMatchWeight k4WitnessW k4TargetMatch = 1 ∧
      (tutteMat k4Graph k4WitnessW).det = 676 ∧
      hasExactTwoPowDiv 2 (tutteMat k4Graph k4WitnessW).det ∧
      (∀ u v : Fin 4,
        (k4Graph u v = true ∧
          hasExactTwoPowDiv 2 ((2 : ℤ) ^ (k4WitnessW u v) *
            (tutteMat k4Graph k4WitnessW).adjugate v u)) ↔ k4TargetMatch u = v) := by
    decide
  have hG : IsSimpleGraph k4Graph :=
    ⟨fun u v => by simp [k4Graph, ne_comm], fun u => by simp [k4Graph]⟩
  have hw : IsSymWeight k4WitnessW := fun u v => by revert u v; decide
  exact ⟨hdec.1, hdec.2.1, hdec.2.2.1, hdec.2.2.2.1, hdec.2.2.2.2.1, hdec.2.2.2.2.2,
    fun u v => generalRecoverEdge_correct hG hw (by decide : Even 4) hdec.2.1 u v⟩

end PNP.MVV87RNC2SearchAndSharpness
