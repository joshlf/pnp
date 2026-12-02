/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.Adjugate
import PNP.CuttingPlanesFixedDivisorCore
import PNP.BussCloteCPDivisorEquiv
import PNP.STConnMonotoneKWGameCore
import PNP.TC0FregeSimulations

/-!
# Buss–Clote Coefficient Normal Form, Undirected `s-t` Connectivity, & Threshold Logic Bridge

This module completes the main constructive theorems of Buss & Clote (*Cutting Planes,
Connectivity, and Threshold Logic*, *Arch. Math. Logic* **35(1)**:33–62, 1996,
`doi:10.1007/bf01845704`) and Cook, Coullard,
& Turán (*On the Complexity of Cutting-Plane Proofs*, *Discrete Appl. Math.* 18(1):25–38, 1987):

1. **Unconditional Coefficient-Size Normal Form (`cp_coeff_normal_form`, Section 1):**
   - Proves elementary rational vertex reduction on the unit hypercube `[0, 1]^m`
     (`rational_box_vertex_reduction`) and nonnegative cone `ℚ_{\ge 0}^m`
     (`rational_cone_vertex_reduction`), Schur-complement invertible `k × k` submatrix extraction
     (`exists_nonzero_det_submatrix`), and Leibniz determinant / adjugate bounds over `ℤ`.
   - Re-expresses every `L`-line Cutting Planes refutation `π : CPProof cnf` (with arbitrarily large
     coefficients or divisors) as a valid `CPProof cnf` of `≤ 4 * (L + cnfSize cnf + n + 2)^2`
     lines and binary bit-size `≤ 200 * (L + cnfSize cnf + n + 2)^6`.
   - Deduces unconditional polynomial equivalence between binary bit-size and line-count Cutting
     Planes (`cp_p_equiv_bitCP`) and, composing with `PNP.BussCloteCPDivisorEquiv`, unconditional
     pure line-count fixed-divisor equivalence `CP_q ≡_p CP` (`cp_p_equiv_cpFixedDiv_line`,
     `cp2_p_equiv_cp_line`, `cpFixedDivLine_all_divisor_collapse`) for every fixed integer `q ≥ 2`.

2. **Polynomial-Size `CP` & `CP_2` Refutations of Undirected `s-t` Connectivity (Section 2):**
   - Defines the propositional path–cut separation family `undirSTConnPathCutCNF n L hn` on
     `n^2 + (L + 1) * n + n` variables directly aligned with `STConnMonotoneKWGameCore.stEdgeIdx`
     and `STConnMonotoneKWGameCore.undirSTConnFn`.
   - Proves the exact semantic bridge (`undirSTConnPathCutCNF_path_sat_of_conn`,
     `undirSTConnPathCutCNF_cut_sat_of_not_conn`): every `n`-vertex undirected graph `z` satisfies
     the path half when `undirSTConnFn n hn z = true` and the cut half when
     `undirSTConnFn n hn z = false`.
   - Constructs an explicit `O(n^3)`-line, `O(n)`-max-coefficient `CP` refutation
     (`cp_undirected_stconn_poly_ub`) and compiles it via `cp_to_cpFixedDiv` into explicit
     polynomial-size `CP_q` and `CP_2` refutations (`cpFixedDiv_undirected_stconn_poly_ub`,
     `cp2_undirected_stconn_poly_ub`).

3. **Propositional Threshold Logic `PTK` Completeness & `CPLE⁺` Bridge (Section 3):**
   - Proves constructive, choice-free completeness of DPLL (`dpll_complete`), Tree-Resolution
     (`treeRes_complete`), and Propositional Threshold Logic `PTK` (`ptk_complete`).
   - Proves exact Boolean gate semantics for the `CPLE⁺` Tseitin threshold definitions
     (`cplePlus_gate_not_sound`, `cplePlus_gate_and_sound`, `cplePlus_gate_or_sound`) and
     assembles the unified simulation hierarchy (`buss_clote_threshold_hierarchy`):
     `CP*_q ≡_p CP* ≤_p TC⁰-Frege_1 ≤_p PTK`, `TC⁰-Frege_d ≤_p Frege`, and
     `CP_q ≡_p CP ≡_p Bit-CP ≤_p CPLE⁺`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BussCloteCPConnectivityAndNormForm

open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP (cnfSize PSimulates pkFregeSystem)
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons)
open PNP.MonotoneNCHierarchyCore (MonoBP)
open PNP.StabbingPlanes (natBitLen lineqBitSize spBoxNonneg spBoxUpper cplineq_ext)
open PNP.DisjunctiveCuttingPlanes
  (bitCuttingPlanesSystem unaryCPWeightSystem cpStepBitSize cpStepsBitSizeAux cpProofBitSize
   cpStepUnarySize cpStepsUnarySizeAux cpProofUnaryWeightSize cplineqUnaryWeight)
open PNP.TC0Frege
  (PKTFormula PKTSequent PKTRefutation tc0PKFregeSystem
   tc0_frege_p_simulates_treeRes frege_p_simulates_tc0_frege)
open PNP.STConnMonotoneKWGameCore
  (stEdgeIdx stEdgeSrc stEdgeDst stEdgeSrc_stEdgeIdx stEdgeDst_stEdgeIdx stEdgeIdx_inj
   stSource stSink stConnBP stConnFn symAssign symAssign_stEdgeIdx undirSTConnFn
   stConnBP_reachWithin_of_walk monoBP_reachWithin_step_mono)
open PNP.CuttingPlanesFixedDivisorCore
open PNP.BussCloteCPDivisorEquiv

/-! ## Section 1: Elementary Rational Vertex Reduction, Cramer Bounds, & Coefficient Normal Form -/

private theorem int_det_natAbs_le {k : Nat} (B : Matrix (Fin k) (Fin k) Int) (M : Nat)
    (hB : ∀ i j : Fin k, (B i j).natAbs ≤ M) :
    B.det.natAbs ≤ Nat.factorial k * M ^ k := by
  rw [Matrix.det_apply]
  have htri : ∀ (s : Finset (Equiv.Perm (Fin k))) (g : Equiv.Perm (Fin k) → Int),
      (∑ σ ∈ s, g σ).natAbs ≤ ∑ σ ∈ s, (g σ).natAbs := by
    intro s g; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add_left ih _)
  have hprod : ∀ (σ : Equiv.Perm (Fin k)),
      (Equiv.Perm.sign σ • ∏ i : Fin k, B (σ i) i).natAbs ≤ M ^ k := by
    intro σ
    have hsign_abs : (Equiv.Perm.sign σ • ∏ i : Fin k, B (σ i) i).natAbs =
        (∏ i : Fin k, B (σ i) i).natAbs := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;>
        simp [h1, Units.smul_def, zsmul_eq_mul]
    rw [hsign_abs]
    have hfp : ∀ (t : Finset (Fin k)) (f : Fin k → Int),
        (∀ i ∈ t, (f i).natAbs ≤ M) → (∏ i ∈ t, f i).natAbs ≤ M ^ t.card := by
      intro t f hf; classical
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
          rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.pow_succ', Int.natAbs_mul]
          exact Nat.mul_le_mul (hf a (Finset.mem_insert_self a t))
            (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))
    simpa [Fintype.card_fin] using hfp Finset.univ (fun i => B (σ i) i) (fun i _ => hB (σ i) i)
  calc (∑ σ : Equiv.Perm (Fin k), Equiv.Perm.sign σ • ∏ i : Fin k, B (σ i) i).natAbs
      ≤ ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ • ∏ i : Fin k, B (σ i) i).natAbs := htri Finset.univ _
    _ ≤ ∑ _σ : Equiv.Perm (Fin k), M ^ k := Finset.sum_le_sum (fun σ _ => hprod σ)
    _ = Nat.factorial k * M ^ k := by simp [Finset.sum_const, Fintype.card_perm, Fintype.card_fin]

private theorem int_adjugate_natAbs_le {k : Nat} (B : Matrix (Fin k) (Fin k) Int) (M : Nat)
    (hM : 1 ≤ M) (hB : ∀ i j : Fin k, (B i j).natAbs ≤ M) (i j : Fin k) :
    (B.adjugate i j).natAbs ≤ Nat.factorial k * M ^ k := by
  rw [Matrix.adjugate_apply]
  apply int_det_natAbs_le
  intro r c
  by_cases hr : r = j
  · subst hr; rw [Matrix.updateRow_self]
    by_cases hc : c = i
    · subst hc; simp [Pi.single_eq_same]; omega
    · simp [Pi.single_eq_of_ne hc]
  · rw [Matrix.updateRow_ne hr]; exact hB r c

private theorem factorial_le_pow (k : Nat) : Nat.factorial k ≤ (k + 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.factorial_succ, Nat.pow_succ']
      exact Nat.mul_le_mul (by omega) (Nat.le_trans ih (Nat.pow_le_pow_left (by omega) k))

/-- **Elementary Schur-Complement Full-Rank Submatrix Extraction (`exists_nonzero_det_submatrix`):**
Every `n × k` matrix `A` over `ℚ` with trivial column kernel (`A.mulVec x = 0 → x = 0`) admits a
row selector `row : Fin k → Fin n` whose `k × k` submatrix `A.submatrix row id` has nonzero
determinant (and hence `k ≤ n`). -/
theorem exists_nonzero_det_submatrix :
    ∀ {n k : Nat} (A : Matrix (Fin n) (Fin k) ℚ),
      (∀ x : Fin k → ℚ, A.mulVec x = 0 → x = 0) →
      ∃ row : Fin k → Fin n, (A.submatrix row id).det ≠ 0 ∧ k ≤ n := by
  intro n k; induction k with
  | zero => intro _ _; exact ⟨Fin.elim0, by simp, Nat.zero_le n⟩
  | succ k ih =>
      intro A hinj
      have hcol0_ne : ∃ r₀ : Fin n, A r₀ 0 ≠ 0 := by
        by_contra hno; push Not at hno
        have hzero : A.mulVec (Pi.single (0 : Fin (k + 1)) (1 : ℚ)) = 0 := by
          funext r; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
          rw [Finset.sum_eq_single (0 : Fin (k + 1))]
          · simp [hno r]
          · intro j _ hj; simp [Pi.single_eq_of_ne hj]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        have h10 := congrFun (hinj _ hzero) 0; simp at h10
      obtain ⟨r₀, hr₀⟩ := hcol0_ne
      let A' : Matrix (Fin n) (Fin k) ℚ := fun r j => A r j.succ - (A r 0 / A r₀ 0) * A r₀ j.succ
      have hinj' : ∀ y : Fin k → ℚ, A'.mulVec y = 0 → y = 0 := by
        intro y hy
        let x : Fin (k + 1) → ℚ := Fin.cons (-(∑ j : Fin k, A r₀ j.succ * y j) / A r₀ 0) y
        have hAx : A.mulVec x = 0 := by
          funext r
          have hyr := congrFun hy r
          simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, A'] at hyr ⊢
          rw [Fin.sum_univ_succ]; simp only [x, Fin.cons_zero, Fin.cons_succ]
          have hsub : ∑ j : Fin k, (A r j.succ - A r 0 / A r₀ 0 * A r₀ j.succ) * y j =
              (∑ j : Fin k, A r j.succ * y j) - (A r 0 / A r₀ 0) * (∑ j : Fin k, A r₀ j.succ * y j) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun j _ => by ring
          rw [hsub] at hyr
          have hmul : A r 0 * (-(∑ j : Fin k, A r₀ j.succ * y j) / A r₀ 0) =
              -(A r 0 / A r₀ 0 * ∑ j : Fin k, A r₀ j.succ * y j) := by field_simp [hr₀]
          rw [hmul]; linarith
        have hx0 := hinj x hAx
        funext j; simpa [x] using congrFun hx0 j.succ
      obtain ⟨row', hdet', _⟩ := ih A' hinj'
      let row : Fin (k + 1) → Fin n := Fin.cons r₀ row'
      let B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ := A.submatrix row id
      let E : Matrix (Fin (k + 1)) (Fin (k + 1)) ℚ :=
        fun i l => if i = l then 1 else if l = 0 then -(A (row i) 0 / A r₀ 0) else 0
      have hE_tri : E.IsLowerTriangular := by
        intro i l hil
        have hne : i ≠ l := ne_of_lt hil
        have hl0 : l ≠ 0 := by intro h0; subst h0; exact Nat.not_lt_zero i.val hil
        simp [E, hne, hl0]
      have hE_det : E.det = 1 := by
        rw [Matrix.det_of_isLowerTriangular E hE_tri]
        have hdiag : ∀ i : Fin (k + 1), E i i = 1 := fun i => by simp [E]
        simp [hdiag]
      have hEB_col0 : ∀ i : Fin k, (E * B) i.succ 0 = 0 := by
        intro i; rw [Matrix.mul_apply, Fin.sum_univ_succ]
        have h0ne : i.succ ≠ 0 := Fin.succ_ne_zero i
        simp only [E, B, Matrix.submatrix_apply, id_eq, h0ne, ↓reduceIte, row, Fin.cons_zero, Fin.cons_succ]
        have htail : ∑ x : Fin k, (if i.succ = x.succ then (1 : ℚ)
              else if x.succ = 0 then -(A (row' i) 0 / A r₀ 0) else 0) * A (row' x) 0 = A (row' i) 0 := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro x _ hxi
            have hne : i.succ ≠ x.succ := fun h => hxi (Fin.succ_injective _ h).symm
            simp [hne, Fin.succ_ne_zero x]
          · intro hmem; exact absurd (Finset.mem_univ i) hmem
        rw [htail]; field_simp [hr₀]; ring
      have hEB_00 : (E * B) 0 0 = A r₀ 0 := by
        rw [Matrix.mul_apply, Fin.sum_univ_succ]
        simp only [E, B, Matrix.submatrix_apply, id_eq]
        have htail : ∑ x : Fin k, (if (0 : Fin (k + 1)) = x.succ then (1 : ℚ)
              else if x.succ = 0 then -(A (row 0) 0 / A r₀ 0) else 0) *
              A (row x.succ) 0 = 0 :=
          Finset.sum_eq_zero fun x _ => by simp [(Fin.succ_ne_zero x).symm, Fin.succ_ne_zero x]
        rw [htail]; simp [row]
      have hEB_sub : (E * B).submatrix Fin.succ Fin.succ = A'.submatrix row' id := by
        ext i j; simp only [Matrix.submatrix_apply, id_eq]; rw [Matrix.mul_apply, Fin.sum_univ_succ]
        have h0ne : i.succ ≠ 0 := Fin.succ_ne_zero i
        simp only [E, B, Matrix.submatrix_apply, id_eq, h0ne, ↓reduceIte, row, Fin.cons_zero, Fin.cons_succ, A']
        have htail : ∑ x : Fin k, (if i.succ = x.succ then (1 : ℚ)
              else if x.succ = 0 then -(A (row' i) 0 / A r₀ 0) else 0) * A (row' x) j.succ =
              A (row' i) j.succ := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro x _ hxi
            have hne : i.succ ≠ x.succ := fun h => hxi (Fin.succ_injective _ h).symm
            simp [hne, Fin.succ_ne_zero x]
          · intro hmem; exact absurd (Finset.mem_univ i) hmem
        rw [htail]; ring
      have hB_det : B.det ≠ 0 := by
        have hmul : (E * B).det = B.det := by rw [Matrix.det_mul, hE_det, one_mul]
        rw [← hmul, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
        have htail : ∑ i : Fin k, (-1 : ℚ) ^ (i.succ : Nat) * (E * B) i.succ 0 *
            ((E * B).submatrix i.succ.succAbove Fin.succ).det = 0 :=
          Finset.sum_eq_zero fun i _ => by rw [hEB_col0 i, mul_zero, zero_mul]
        rw [htail, add_zero]
        have hsub0 : (E * B).submatrix (0 : Fin (k + 1)).succAbove Fin.succ =
            (E * B).submatrix Fin.succ Fin.succ := by ext i j; simp [Fin.succAbove_zero]
        rw [hsub0, hEB_sub, hEB_00]; simp [hr₀, hdet']
      have hrow_inj : Function.Injective row := fun i j hij => by
        by_contra hne
        exact hB_det (Matrix.det_zero_of_row_eq hne (funext fun c => by simp [B, hij]))
      exact ⟨row, hB_det, by simpa [Fintype.card_fin] using Fintype.card_le_of_injective row hrow_inj⟩

private theorem frac_box_step {m n : Nat} (c : Fin m → Fin n → ℚ) (b : Fin m → ℚ)
    (f : Fin m → ℚ) (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1)
    (δ : Fin m → ℚ) (hsupp : ∀ r, δ r ≠ 0 → 0 < f r ∧ f r < 1)
    (hne : ∃ r, δ r ≠ 0) (hker : ∀ v, ∑ r, δ r * c r v = 0) :
    ∃ f' : Fin m → ℚ,
      (∀ r, 0 ≤ f' r ∧ f' r ≤ 1) ∧
      (∀ v, ∑ r, f' r * c r v = ∑ r, f r * c r v) ∧
      (∑ r, f r * b r ≤ ∑ r, f' r * b r) ∧
      (Finset.univ.filter (fun r => 0 < f' r ∧ f' r < 1)).card <
        (Finset.univ.filter (fun r => 0 < f r ∧ f r < 1)).card := by
  classical
  let d : Fin m → ℚ := if 0 ≤ ∑ r, δ r * b r then δ else fun r => -δ r
  have hd_supp : ∀ r, d r ≠ 0 → 0 < f r ∧ f r < 1 := fun r hr => by
    apply hsupp r; dsimp only [d] at hr; split_ifs at hr; exact hr; exact neg_ne_zero.mp hr
  have hd_ne : ∃ r, d r ≠ 0 := by
    obtain ⟨r, hr⟩ := hne; refine ⟨r, ?_⟩; dsimp only [d]; split_ifs; exact hr; exact neg_ne_zero.mpr hr
  have hd_ker : ∀ v, ∑ r, d r * c r v = 0 := fun v => by
    dsimp only [d]; split_ifs; exact hker v; simp [neg_mul, Finset.sum_neg_distrib, hker v]
  have hd_obj : 0 ≤ ∑ r, d r * b r := by
    dsimp only [d]; split_ifs with h; exact h; simp only [neg_mul, Finset.sum_neg_distrib]; linarith
  let S : Finset (Fin m) := Finset.univ.filter (fun r => d r ≠ 0)
  have hS_ne : S.Nonempty := let ⟨r, hr⟩ := hd_ne; ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
  let stepLen : Fin m → ℚ := fun r => if 0 < d r then (1 - f r) / d r else f r / (-d r)
  obtain ⟨r₀, hr₀S, hr₀_min⟩ := Finset.exists_min_image S stepLen hS_ne
  let t : ℚ := stepLen r₀
  have hr₀_ne : d r₀ ≠ 0 := (Finset.mem_filter.mp hr₀S).2
  have hr₀_frac : 0 < f r₀ ∧ f r₀ < 1 := hd_supp r₀ hr₀_ne
  have ht_pos : 0 < t := by
    dsimp only [t, stepLen]; split_ifs with hpos
    · exact div_pos (by linarith) hpos
    · have : d r₀ < 0 := lt_of_le_of_ne (not_lt.mp hpos) hr₀_ne; exact div_pos hr₀_frac.1 (by linarith)
  let f' : Fin m → ℚ := fun r => f r + t * d r
  have hf'_box : ∀ r, 0 ≤ f' r ∧ f' r ≤ 1 := fun r => by
    dsimp only [f']
    by_cases hdr : d r = 0
    · rw [hdr, mul_zero, add_zero]; exact hf r
    · have htle : t ≤ stepLen r := hr₀_min r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hdr⟩)
      have hfr := hd_supp r hdr; dsimp only [stepLen] at htle; split_ifs at htle with hpos
      · have := (le_div_iff₀ hpos).mp htle; exact ⟨by nlinarith, by linarith⟩
      · have hneg : d r < 0 := lt_of_le_of_ne (not_lt.mp hpos) hdr
        have := (le_div_iff₀ (show 0 < -d r by linarith)).mp htle; exact ⟨by linarith, by nlinarith⟩
  have hf'_eq : ∀ v, ∑ r, f' r * c r v = ∑ r, f r * c r v := fun v => by
    have h1 : ∑ r, f' r * c r v = (∑ r, f r * c r v) + t * (∑ r, d r * c r v) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by dsimp only [f']; ring
    rw [h1, hd_ker v, mul_zero, add_zero]
  have hf'_obj : ∑ r, f r * b r ≤ ∑ r, f' r * b r := by
    have h1 : ∑ r, f' r * b r = (∑ r, f r * b r) + t * (∑ r, d r * b r) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by dsimp only [f']; ring
    rw [h1]; nlinarith
  have hr₀_hit : ¬ (0 < f' r₀ ∧ f' r₀ < 1) := by
    dsimp only [f', t, stepLen]; split_ifs with hpos
    · rw [div_mul_cancel₀ _ (ne_of_gt hpos)]; intro h; linarith
    · have : f r₀ / (-d r₀) * d r₀ = -f r₀ := by field_simp [hr₀_ne]
      rw [this]; intro h; linarith
  have hsub : Finset.univ.filter (fun r => 0 < f' r ∧ f' r < 1) ⊂
      Finset.univ.filter (fun r => 0 < f r ∧ f r < 1) := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hr₀_frac⟩,
        fun h => hr₀_hit (Finset.mem_filter.mp h).2⟩
    · intro r hr
      have hfr' := (Finset.mem_filter.mp hr).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩
      by_cases hdr : d r = 0
      · dsimp only [f'] at hfr'; rw [hdr, mul_zero, add_zero] at hfr'; exact hfr'
      · exact hd_supp r hdr
  exact ⟨f', hf'_box, hf'_eq, hf'_obj, Finset.card_lt_card hsub⟩

/-- **Rational Unit-Hypercube Vertex Reduction (`rational_box_vertex_reduction`):**
Given `f ∈ [0, 1]^m`, there exists `f* ∈ [0, 1]^m` preserving `∑ r, f* r * c r v = ∑ r, f r * c r v`,
never decreasing the linear objective `∑ r, f r * b r ≤ ∑ r, f* r * b r`, and whose fractional
columns `{c r | 0 < f* r < 1}` have trivial linear kernel over `ℚ`. -/
theorem rational_box_vertex_reduction {m n : Nat} (c : Fin m → Fin n → ℚ) (b : Fin m → ℚ)
    (f : Fin m → ℚ) (hf : ∀ r, 0 ≤ f r ∧ f r ≤ 1) :
    ∃ f' : Fin m → ℚ,
      (∀ r, 0 ≤ f' r ∧ f' r ≤ 1) ∧
      (∀ v, ∑ r, f' r * c r v = ∑ r, f r * c r v) ∧
      (∑ r, f r * b r ≤ ∑ r, f' r * b r) ∧
      (∀ δ : Fin m → ℚ, (∀ r, δ r ≠ 0 → 0 < f' r ∧ f' r < 1) →
        (∀ v, ∑ r, δ r * c r v = 0) → ∀ r, δ r = 0) := by
  classical
  let fracCard : (Fin m → ℚ) → Nat := fun g => (Finset.univ.filter (fun r => 0 < g r ∧ g r < 1)).card
  suffices h : ∀ (K : Nat) (g : Fin m → ℚ), fracCard g ≤ K → (∀ r, 0 ≤ g r ∧ g r ≤ 1) →
      ∃ f' : Fin m → ℚ, (∀ r, 0 ≤ f' r ∧ f' r ≤ 1) ∧
        (∀ v, ∑ r, f' r * c r v = ∑ r, g r * c r v) ∧ (∑ r, g r * b r ≤ ∑ r, f' r * b r) ∧
        (∀ δ : Fin m → ℚ, (∀ r, δ r ≠ 0 → 0 < f' r ∧ f' r < 1) →
          (∀ v, ∑ r, δ r * c r v = 0) → ∀ r, δ r = 0) from h (fracCard f) f (Nat.le_refl _) hf
  intro K; induction K with
  | zero =>
      intro g hK hg; refine ⟨g, hg, fun _ => rfl, le_refl _, fun δ hsupp _ r => ?_⟩
      by_contra hdr
      have hpos : 0 < fracCard g := Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hsupp r hdr⟩⟩
      omega
  | succ K ih =>
      intro g hK hg
      by_cases hind : ∀ δ : Fin m → ℚ, (∀ r, δ r ≠ 0 → 0 < g r ∧ g r < 1) →
          (∀ v, ∑ r, δ r * c r v = 0) → ∀ r, δ r = 0
      · exact ⟨g, hg, fun _ => rfl, le_refl _, hind⟩
      · push Not at hind
        obtain ⟨δ, hsupp, hker, r₀, hr₀⟩ := hind
        obtain ⟨g₁, hg₁, heq₁, hobj₁, hlt⟩ := frac_box_step c b g hg δ hsupp ⟨r₀, hr₀⟩ hker
        obtain ⟨f', hf', heq₂, hobj₂, hind'⟩ := ih g₁ (by dsimp only [fracCard] at hK ⊢; omega) hg₁
        exact ⟨f', hf', fun v => (heq₂ v).trans (heq₁ v), le_trans hobj₁ hobj₂, hind'⟩

private theorem cone_step {m n : Nat} (w : Fin m → Fin (n + 1) → ℚ)
    (y : Fin m → ℚ) (hy : ∀ r, 0 ≤ y r)
    (δ : Fin m → ℚ) (hsupp : ∀ r, δ r ≠ 0 → 0 < y r)
    (hne : ∃ r, δ r ≠ 0) (hker : ∀ v, ∑ r, δ r * w r v = 0) :
    ∃ y' : Fin m → ℚ,
      (∀ r, 0 ≤ y' r) ∧
      (∀ v, ∑ r, y' r * w r v = ∑ r, y r * w r v) ∧
      (Finset.univ.filter (fun r => 0 < y' r)).card < (Finset.univ.filter (fun r => 0 < y r)).card := by
  classical
  let d : Fin m → ℚ := if ∃ r, δ r < 0 then δ else fun r => -δ r
  have hd_supp : ∀ r, d r ≠ 0 → 0 < y r := fun r hr => by
    apply hsupp r; dsimp only [d] at hr; split_ifs at hr; exact hr; exact neg_ne_zero.mp hr
  have hd_neg : ∃ r, d r < 0 := by
    dsimp only [d]; split_ifs with h; exact h
    obtain ⟨r, hr⟩ := hne
    have hpos : 0 < δ r := lt_of_le_of_ne (not_lt.mp (fun hlt => h ⟨r, hlt⟩)) (Ne.symm hr)
    exact ⟨r, by linarith⟩
  have hd_ker : ∀ v, ∑ r, d r * w r v = 0 := fun v => by
    dsimp only [d]; split_ifs; exact hker v; simp [neg_mul, Finset.sum_neg_distrib, hker v]
  let S : Finset (Fin m) := Finset.univ.filter (fun r => d r < 0)
  have hS_ne : S.Nonempty := let ⟨r, hr⟩ := hd_neg; ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
  obtain ⟨r₀, hr₀S, hr₀_min⟩ := Finset.exists_min_image S (fun r => y r / (-d r)) hS_ne
  let t : ℚ := y r₀ / (-d r₀)
  have hr₀_neg : d r₀ < 0 := (Finset.mem_filter.mp hr₀S).2
  have hr₀_pos : 0 < y r₀ := hd_supp r₀ (ne_of_lt hr₀_neg)
  have ht_pos : 0 < t := div_pos hr₀_pos (by linarith)
  let y' : Fin m → ℚ := fun r => y r + t * d r
  have hy'_nonneg : ∀ r, 0 ≤ y' r := fun r => by
    dsimp only [y']; by_cases hneg : d r < 0
    · have htd : t * (-d r) ≤ y r := (le_div_iff₀ (show 0 < -d r by linarith)).mp
        (hr₀_min r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hneg⟩))
      linarith
    · have : 0 ≤ d r := not_lt.mp hneg; have := hy r; nlinarith
  have hy'_eq : ∀ v, ∑ r, y' r * w r v = ∑ r, y r * w r v := fun v => by
    have h1 : ∑ r, y' r * w r v = (∑ r, y r * w r v) + t * (∑ r, d r * w r v) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by dsimp only [y']; ring
    rw [h1, hd_ker v, mul_zero, add_zero]
  have hr₀_zero : y' r₀ = 0 := by
    dsimp only [y', t]; have hne0 : d r₀ ≠ 0 := ne_of_lt hr₀_neg; field_simp [hne0]; ring
  have hsub : Finset.univ.filter (fun r => 0 < y' r) ⊂ Finset.univ.filter (fun r => 0 < y r) := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ r₀, hr₀_pos⟩,
        fun h => by have := (Finset.mem_filter.mp h).2; linarith⟩
    · intro r hr
      have hyr' := (Finset.mem_filter.mp hr).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩
      by_cases hdr : d r = 0
      · dsimp only [y'] at hyr'; rw [hdr, mul_zero, add_zero] at hyr'; exact hyr'
      · exact hd_supp r hdr
  exact ⟨y', hy'_nonneg, hy'_eq, Finset.card_lt_card hsub⟩

/-- **Rational Nonnegative-Cone Vertex Reduction (Carathéodory Basic Feasible Solution):**
Every nonnegative vector `y ∈ ℚ_{\ge 0}^m` reduces to `y' ∈ ℚ_{\ge 0}^m` with the exact same
image `∑ r, y' r * w r v = ∑ r, y r * w r v` whose positive-support columns are linearly
independent over `ℚ`. -/
theorem rational_cone_vertex_reduction {m n : Nat} (w : Fin m → Fin (n + 1) → ℚ)
    (y : Fin m → ℚ) (hy : ∀ r, 0 ≤ y r) :
    ∃ y' : Fin m → ℚ,
      (∀ r, 0 ≤ y' r) ∧
      (∀ v, ∑ r, y' r * w r v = ∑ r, y r * w r v) ∧
      (∀ δ : Fin m → ℚ, (∀ r, δ r ≠ 0 → 0 < y' r) →
        (∀ v, ∑ r, δ r * w r v = 0) → ∀ r, δ r = 0) := by
  classical
  let posCard : (Fin m → ℚ) → Nat := fun g => (Finset.univ.filter (fun r => 0 < g r)).card
  suffices h : ∀ (K : Nat) (g : Fin m → ℚ), posCard g ≤ K → (∀ r, 0 ≤ g r) →
      ∃ y' : Fin m → ℚ, (∀ r, 0 ≤ y' r) ∧ (∀ v, ∑ r, y' r * w r v = ∑ r, g r * w r v) ∧
        (∀ δ : Fin m → ℚ, (∀ r, δ r ≠ 0 → 0 < y' r) →
          (∀ v, ∑ r, δ r * w r v = 0) → ∀ r, δ r = 0) from h (posCard y) y (Nat.le_refl _) hy
  intro K; induction K with
  | zero =>
      intro g hK hg; refine ⟨g, hg, fun _ => rfl, fun δ hsupp _ r => ?_⟩
      by_contra hdr
      have hpos : 0 < posCard g := Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hsupp r hdr⟩⟩
      omega
  | succ K ih =>
      intro g hK hg
      by_cases hind : ∀ δ : Fin m → ℚ, (∀ r, δ r ≠ 0 → 0 < g r) →
          (∀ v, ∑ r, δ r * w r v = 0) → ∀ r, δ r = 0
      · exact ⟨g, hg, fun _ => rfl, hind⟩
      · push Not at hind
        obtain ⟨δ, hsupp, hker, r₀, hr₀⟩ := hind
        obtain ⟨g₁, hg₁, heq₁, hlt⟩ := cone_step w g hg δ hsupp ⟨r₀, hr₀⟩ hker
        obtain ⟨y', hy', heq₂, hind'⟩ := ih g₁ (by dsimp only [posCard] at hK ⊢; omega) hg₁
        exact ⟨y', hy', fun v => (heq₂ v).trans (heq₁ v), hind'⟩

/-- Shared Cramer-scale extraction: given a subset `F ⊆ Fin m` on which `W : Fin m → Fin p → Int`
has linearly independent columns and `∑ r ∈ F, f r * W r v = yInt v`, extracts an invertible
`k × k` integer submatrix `Bint` (`k = F.card ≤ p`) scaling every `f r` (`r ∈ F`) into an exact
integer `sgn * (Bint.adjugate.mulVec (yInt ∘ row) j)` with positive determinant `D = |det Bint|`. -/
private theorem cramer_submatrix_scale {m p : Nat} (W : Fin m → Fin p → Int)
    (F : Finset (Fin m)) (f : Fin m → ℚ) (yInt : Fin p → Int)
    (hlin_all : ∀ v : Fin p, ∑ r ∈ F, f r * (W r v : ℚ) = (yInt v : ℚ))
    (hind : ∀ δ : Fin m → ℚ, (∀ r, δ r ≠ 0 → r ∈ F) →
      (∀ v, ∑ r, δ r * (W r v : ℚ) = 0) → ∀ r, δ r = 0) :
    ∃ (k : Nat) (colEquiv : Fin k ≃ { r : Fin m // r ∈ F }) (row : Fin k → Fin p),
      let Bint : Matrix (Fin k) (Fin k) Int := fun i j => W (colEquiv j).val (row i)
      let D : Nat := Bint.det.natAbs
      let sgn : Int := if 0 ≤ Bint.det then 1 else -1
      k ≤ p ∧ 1 ≤ D ∧ Function.Injective row ∧
      (∀ j : Fin k, ((D : Int) : ℚ) * f (colEquiv j).val =
        ((sgn * Bint.adjugate.mulVec (fun i => yInt (row i)) j : Int) : ℚ)) := by
  classical
  let k : Nat := F.card
  let colEquiv : Fin k ≃ { r : Fin m // r ∈ F } := F.equivFin.symm
  let col : Fin k → Fin m := fun j => (colEquiv j).val
  let A : Matrix (Fin p) (Fin k) ℚ := fun v j => (W (col j) v : ℚ)
  have hsum_F : ∀ (g : Fin m → ℚ), ∑ r ∈ F, g r = ∑ j : Fin k, g (col j) := fun g => by
    rw [← Finset.sum_attach F g]
    exact (Fintype.sum_equiv colEquiv (fun j => g (col j)) (fun r => g r.val) (fun _ => rfl)).symm
  have hA_inj : ∀ x : Fin k → ℚ, A.mulVec x = 0 → x = 0 := by
    intro x hx
    let δ : Fin m → ℚ := fun r => if hr : r ∈ F then x (colEquiv.symm ⟨r, hr⟩) else 0
    have hδ_supp : ∀ r, δ r ≠ 0 → r ∈ F := fun r hr => by
      by_cases hmem : r ∈ F; exact hmem; simp [δ, hmem] at hr
    have hδ_ker : ∀ v, ∑ r : Fin m, δ r * (W r v : ℚ) = 0 := fun v => by
      have hxv := congrFun hx v
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, A] at hxv
      have hfilt : ∑ r : Fin m, δ r * (W r v : ℚ) = ∑ r ∈ F, δ r * (W r v : ℚ) := by
        rw [← Finset.sum_subset (Finset.subset_univ F)]
        intro r _ hnot; simp [δ, hnot]
      rw [hfilt, hsum_F]
      have hcongr : ∑ j : Fin k, δ (col j) * (W (col j) v : ℚ) = ∑ j : Fin k, (W (col j) v : ℚ) * x j :=
        Finset.sum_congr rfl fun j _ => by
          have hm : col j ∈ F := (colEquiv j).property
          simp only [δ, hm, ↓reduceDIte]
          have heq : colEquiv.symm ⟨col j, hm⟩ = j := colEquiv.symm_apply_apply j
          rw [heq, mul_comm]
      rw [hcongr]; exact hxv
    have hδ0 := hind δ hδ_supp hδ_ker
    funext j
    have h0 := hδ0 (col j)
    have hm : col j ∈ F := (colEquiv j).property
    simp only [δ, hm, ↓reduceDIte] at h0
    rwa [show colEquiv.symm ⟨col j, hm⟩ = j from colEquiv.symm_apply_apply j] at h0
  obtain ⟨row, hdetQ_ne, hkp⟩ := exists_nonzero_det_submatrix A hA_inj
  let Bint : Matrix (Fin k) (Fin k) Int := fun i j => W (col j) (row i)
  have hBint_cast : (Int.castRingHom ℚ).mapMatrix Bint = A.submatrix row id := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, id_eq, Bint, A]
    rfl
  have hdet_cast : ((Bint.det : Int) : ℚ) = (A.submatrix row id).det := by
    rw [← hBint_cast, ← RingHom.map_det]; rfl
  have hdet_ne : Bint.det ≠ 0 := fun h0 => hdetQ_ne (by rw [← hdet_cast, h0, Int.cast_zero])
  let D : Nat := Bint.det.natAbs
  let sgn : Int := if 0 ≤ Bint.det then 1 else -1
  have hD_pos : 1 ≤ D := by have := Int.natAbs_pos.mpr hdet_ne; omega
  have hrow_inj : Function.Injective row := fun i j hij => by
    by_contra hne
    exact hdetQ_ne (Matrix.det_zero_of_row_eq hne (funext fun c => by simp [hij]))
  have hsgn_mul : sgn * Bint.det = (D : Int) := by
    dsimp only [sgn, D]; split_ifs with hpos
    · simp [Int.natAbs_of_nonneg hpos]
    · have := Int.ofNat_natAbs_of_nonpos (le_of_lt (not_le.mp hpos)); omega
  have hlin : (A.submatrix row id).mulVec (fun j => f (col j)) = fun i => (yInt (row i) : ℚ) := by
    funext i; simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, A]
    have h := hlin_all (row i)
    rw [hsum_F] at h
    exact (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans h
  refine ⟨k, colEquiv, row, hkp, hD_pos, hrow_inj, fun j => ?_⟩
  have hadj := Matrix.adjugate_mul (A.submatrix row id)
  have hvec := congrFun (congrArg (fun M => M.mulVec (fun j => f (col j))) hadj) j
  rw [← Matrix.mulVec_mulVec, hlin, Matrix.smul_mulVec, Matrix.one_mulVec] at hvec
  simp only [Pi.smul_apply, smul_eq_mul, ← hdet_cast] at hvec
  have hmap : (A.submatrix row id).adjugate.mulVec (fun i => (yInt (row i) : ℚ)) j =
      ((Bint.adjugate.mulVec (fun i => yInt (row i)) j : Int) : ℚ) := by
    rw [← hBint_cast, ← RingHom.map_adjugate]
    simp [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [hmap] at hvec
  have hsgnQ : (sgn : ℚ) * ((Bint.det : Int) : ℚ) = ((D : Int) : ℚ) := by exact_mod_cast hsgn_mul
  change ((D : Int) : ℚ) * f (col j) = ((sgn * Bint.adjugate.mulVec (fun i => yInt (row i)) j : Int) : ℚ)
  rw [Int.cast_mul, hvec, ← mul_assoc, hsgnQ]

/-- **Cramer-Bounded Integral Rounding Step (`cramer_small_div_multipliers`):**
Given `m` base inequalities `(c_r, b_r)` with entries in `[-M, M]` (`1 ≤ M`), a divisor `d ≥ 1`,
and remainders `rem : Fin m → Nat` (`rem r < d`) such that `d ∣ ∑ r, rem r * c r v`, there exist
an integer divisor `1 ≤ D ≤ (n + 1)^n * M^n` and multipliers `p : Fin m → Nat` (`p r ≤ D`) that
derive the exact same rounded coefficients `a_new v = (∑ rem r * c r v) / d` and a right-hand side
at least as strong as `ceilDiv (∑ rem r * b r) d`. -/
theorem cramer_small_div_multipliers {m n : Nat}
    (c : Fin m → Fin n → Int) (b : Fin m → Int) (M : Nat) (hM : 1 ≤ M)
    (hcM : ∀ r v, (c r v).natAbs ≤ M)
    (d : Nat) (hd : 1 ≤ d) (rem : Fin m → Nat) (hrem : ∀ r, rem r < d)
    (hdvd : ∀ v, (d : Int) ∣ ∑ r : Fin m, (rem r : Int) * c r v) :
    ∃ (D : Nat) (p : Fin m → Nat),
      1 ≤ D ∧ D ≤ (n + 1) ^ n * M ^ n ∧ (∀ r, p r ≤ D) ∧
      (∀ v, ∑ r : Fin m, (p r : Int) * c r v =
        (D : Int) * ((∑ r : Fin m, (rem r : Int) * c r v) / (d : Int))) ∧
      ceilDiv (∑ r : Fin m, (rem r : Int) * b r) d ≤
        ceilDiv (∑ r : Fin m, (p r : Int) * b r) D := by
  classical
  let aNew : Fin n → Int := fun v => (∑ r : Fin m, (rem r : Int) * c r v) / (d : Int)
  let bTgt : Int := ceilDiv (∑ r : Fin m, (rem r : Int) * b r) d
  let cQ : Fin m → Fin n → ℚ := fun r v => (c r v : ℚ)
  let bQ : Fin m → ℚ := fun r => (b r : ℚ)
  let f₀ : Fin m → ℚ := fun r => (rem r : ℚ) / (d : ℚ)
  have hdQ_pos : (0 : ℚ) < (d : ℚ) := Nat.cast_pos.mpr (by omega)
  have hsum_div : ∀ (g : Fin m → ℚ), ∑ r : Fin m, f₀ r * g r = (∑ r : Fin m, (rem r : ℚ) * g r) / (d : ℚ) := by
    intro g; rw [div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun r _ => by dsimp only [f₀]; ring
  have hf₀_box : ∀ r, 0 ≤ f₀ r ∧ f₀ r ≤ 1 := fun r =>
    ⟨div_nonneg (Nat.cast_nonneg _) (le_of_lt hdQ_pos),
     (div_le_one hdQ_pos).mpr (Nat.cast_le.mpr (Nat.le_of_lt (hrem r)))⟩
  have hf₀_eq : ∀ v, ∑ r : Fin m, f₀ r * cQ r v = (aNew v : ℚ) := fun v => by
    have hmulQ : (d : ℚ) * (aNew v : ℚ) = ∑ r : Fin m, (rem r : ℚ) * (c r v : ℚ) := by
      have h := congrArg (Int.cast : Int → ℚ) (Int.mul_ediv_cancel' (hdvd v)); push_cast at h; exact h
    rw [hsum_div, ← hmulQ]; field_simp [ne_of_gt hdQ_pos]
  have hf₀_obj : ((bTgt - 1 : Int) : ℚ) < ∑ r : Fin m, f₀ r * bQ r := by
    have hceil : (d : Int) * (bTgt - 1) < ∑ r : Fin m, (rem r : Int) * b r :=
      ((eq_ceilDiv_iff (b := ∑ r : Fin m, (rem r : Int) * b r) (k := bTgt) (by omega)).mp rfl).1
    have hq : (d : ℚ) * ((bTgt : ℚ) - 1) < ∑ r : Fin m, (rem r : ℚ) * (b r : ℚ) := by
      have h : (((d : Int) * (bTgt - 1) : Int) : ℚ) < ((∑ r : Fin m, (rem r : Int) * b r : Int) : ℚ) := by
        exact_mod_cast hceil
      push_cast at h; exact h
    rw [hsum_div, lt_div_iff₀ hdQ_pos, mul_comm]; push_cast; exact hq
  obtain ⟨f, hf_box, hf_eq, hf_obj, hf_ind⟩ := rational_box_vertex_reduction cQ bQ f₀ hf₀_box
  let F : Finset (Fin m) := Finset.univ.filter (fun r => 0 < f r ∧ f r < 1)
  let intPart : Fin m → Nat := fun r => if f r = 1 then 1 else 0
  have hint_eq : ∀ r, r ∉ F → f r = (intPart r : ℚ) := fun r hr => by
    have hbox := hf_box r
    have hnot : ¬ (0 < f r ∧ f r < 1) := fun h => hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩)
    dsimp only [intPart]; by_cases h1 : f r = 1
    · simp [h1]
    · have h0 : f r = 0 := by
        have : f r ≤ 0 := not_lt.mp (fun hp => hnot ⟨hp, lt_of_le_of_ne hbox.2 h1⟩); linarith
      simp [h1, h0]
  let yInt : Fin n → Int := fun v =>
    aNew v - ∑ r ∈ Finset.univ.filter (fun r => r ∉ F), (intPart r : Int) * c r v
  have hlin_all : ∀ v : Fin n, ∑ r ∈ F, f r * (c r v : ℚ) = (yInt v : ℚ) := fun v => by
    have htot := (hf_eq v).trans (hf₀_eq v)
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r => r ∈ F)] at htot
    have hF : Finset.univ.filter (fun r => r ∈ F) = F := by ext r; simp
    have hnotF : ∑ r ∈ Finset.univ.filter (fun r => r ∉ F), f r * cQ r v =
        ∑ r ∈ Finset.univ.filter (fun r => r ∉ F), (intPart r : ℚ) * (c r v : ℚ) :=
      Finset.sum_congr rfl fun r hr => by rw [hint_eq r (Finset.mem_filter.mp hr).2]
    rw [hF, hnotF] at htot; dsimp only [yInt, cQ] at htot ⊢; push_cast; linarith
  obtain ⟨k, colEquiv, row, hkn, hD_pos, _, hcramer⟩ :=
    cramer_submatrix_scale c F f yInt hlin_all
      (fun δ hsupp hker => hf_ind δ (fun r hr => (Finset.mem_filter.mp (hsupp r hr)).2) hker)
  let Bint : Matrix (Fin k) (Fin k) Int := fun i j => c (colEquiv j).val (row i)
  let D : Nat := Bint.det.natAbs
  let sgn : Int := if 0 ≤ Bint.det then 1 else -1
  have hD_pos' : 1 ≤ D := hD_pos
  have hD_le : D ≤ (n + 1) ^ n * M ^ n :=
    Nat.le_trans (int_det_natAbs_le Bint M (fun i j => hcM (colEquiv j).val (row i)))
      (Nat.mul_le_mul
        (Nat.le_trans (factorial_le_pow k)
          (Nat.le_trans (Nat.pow_le_pow_left (by omega) k) (Nat.pow_le_pow_right (by omega) hkn)))
        (Nat.pow_le_pow_right hM hkn))
  let pInt : Fin m → Int := fun r =>
    if hr : r ∈ F then sgn * Bint.adjugate.mulVec (fun i => yInt (row i)) (colEquiv.symm ⟨r, hr⟩)
    else (D : Int) * (intPart r : Int)
  have hpInt_eq : ∀ r : Fin m, (pInt r : ℚ) = (D : ℚ) * f r := fun r => by
    dsimp only [pInt]
    by_cases hr : r ∈ F
    · simp only [hr, ↓reduceDIte]
      have h := hcramer (colEquiv.symm ⟨r, hr⟩)
      have heq : (colEquiv (colEquiv.symm ⟨r, hr⟩)).val = r := by simp
      rw [heq] at h
      have h' : ((D : Int) : ℚ) * f r =
          ((sgn * Bint.adjugate.mulVec (fun i => yInt (row i)) (colEquiv.symm ⟨r, hr⟩) : Int) : ℚ) := h
      simpa using h'.symm
    · simp only [hr, ↓reduceDIte, hint_eq r hr]; push_cast; rfl
  have hpInt_bounds : ∀ r : Fin m, 0 ≤ pInt r ∧ pInt r ≤ (D : Int) := fun r => by
    have hbox := hf_box r; have heq := hpInt_eq r; have hD0 : (0 : ℚ) ≤ (D : ℚ) := Nat.cast_nonneg D
    exact ⟨by exact_mod_cast (show (0 : ℚ) ≤ (pInt r : ℚ) by rw [heq]; nlinarith),
           by exact_mod_cast (show (pInt r : ℚ) ≤ (D : ℚ) by rw [heq]; nlinarith)⟩
  let p : Fin m → Nat := fun r => (pInt r).toNat
  have hp_cast : ∀ r, (p r : Int) = pInt r := fun r => Int.toNat_of_nonneg (hpInt_bounds r).1
  refine ⟨D, p, hD_pos', hD_le, fun r => by have := (hpInt_bounds r).2; have := hp_cast r; omega, ?_, ?_⟩
  · intro v; apply Int.cast_injective (α := ℚ); push_cast
    have h1 : ∑ r : Fin m, (p r : ℚ) * (c r v : ℚ) = (D : ℚ) * ∑ r : Fin m, f r * cQ r v := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
      have hpr : (p r : ℚ) = (pInt r : ℚ) := by exact_mod_cast hp_cast r
      rw [hpr, hpInt_eq r]; dsimp only [cQ]; ring
    rw [h1, hf_eq v, hf₀_eq v]
  · rw [le_ceilDiv_iff (by omega : 0 < D)]
    have hltQ : ((D : Int) * (bTgt - 1) : ℚ) < ((∑ r : Fin m, (p r : Int) * b r : Int) : ℚ) := by
      have h1 : ((∑ r : Fin m, (p r : Int) * b r : Int) : ℚ) = (D : ℚ) * ∑ r : Fin m, f r * bQ r := by
        push_cast; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
        have hpr : (p r : ℚ) = (pInt r : ℚ) := by exact_mod_cast hp_cast r
        rw [hpr, hpInt_eq r]; dsimp only [bQ]; ring
      rw [h1]; have hDposQ : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr (by omega)
      have hobj := lt_of_lt_of_le hf₀_obj hf_obj; push_cast at hobj ⊢; nlinarith
    exact Int.cast_lt.mp (by exact_mod_cast hltQ)

/-- **Cramer-Bounded Integral Contradiction Certificate (`cramer_small_contra_multipliers`):**
Given `m` base inequalities `(c_r, b_r)` with entries in `[-M, M]` (`1 ≤ M`) and nonnegative
integer multipliers `μ : Fin m → Nat` certifying `∑ μ_r c_r = 0` and `1 ≤ ∑ μ_r b_r`, there exist
small nonnegative integer multipliers `p : Fin m → Nat` with
`p r ≤ (n + 2)^(n + 1) * M^(n + 1)` certifying `∑ p_r c_r = 0` and `1 ≤ ∑ p_r b_r`. -/
theorem cramer_small_contra_multipliers {m n : Nat}
    (c : Fin m → Fin n → Int) (b : Fin m → Int) (M : Nat) (hM : 1 ≤ M)
    (hcM : ∀ r v, (c r v).natAbs ≤ M) (hbM : ∀ r, (b r).natAbs ≤ M)
    (μ : Fin m → Nat)
    (hzero : ∀ v, ∑ r : Fin m, (μ r : Int) * c r v = 0)
    (hpos : 1 ≤ ∑ r : Fin m, (μ r : Int) * b r) :
    ∃ p : Fin m → Nat,
      (∀ r, p r ≤ (n + 2) ^ (n + 1) * M ^ (n + 1)) ∧
      (∀ v, ∑ r : Fin m, (p r : Int) * c r v = 0) ∧
      1 ≤ ∑ r : Fin m, (p r : Int) * b r := by
  classical
  let S : Int := ∑ r : Fin m, (μ r : Int) * b r
  have hS_pos : (0 : ℚ) < (S : ℚ) := by exact_mod_cast (show (0 : Int) < S by omega)
  let wInt : Fin m → Fin (n + 1) → Int := fun r => Fin.snoc (c r) (b r)
  let wQ : Fin m → Fin (n + 1) → ℚ := fun r u => (wInt r u : ℚ)
  have hwM : ∀ r u, (wInt r u).natAbs ≤ M := fun r u =>
    Fin.lastCases (by simpa [wInt] using hbM r) (fun v => by simpa [wInt] using hcM r v) u
  let y₀ : Fin m → ℚ := fun r => (μ r : ℚ) / (S : ℚ)
  have hy₀_nn : ∀ r, 0 ≤ y₀ r := fun r => div_nonneg (Nat.cast_nonneg _) (le_of_lt hS_pos)
  have hy₀_eq : ∀ u : Fin (n + 1), ∑ r : Fin m, y₀ r * wQ r u = if u = Fin.last n then 1 else 0 := fun u => by
    have hsum : ∑ r : Fin m, y₀ r * wQ r u = (∑ r : Fin m, (μ r : ℚ) * (wInt r u : ℚ)) / (S : ℚ) := by
      rw [div_eq_mul_inv, Finset.sum_mul]; exact Finset.sum_congr rfl fun r _ => by dsimp only [y₀, wQ]; ring
    rw [hsum]
    refine Fin.lastCases ?_ (fun v => ?_) u
    · simp only [↓reduceIte, wInt, Fin.snoc_last]
      rw [show (∑ r : Fin m, (μ r : ℚ) * (b r : ℚ)) = (S : ℚ) by dsimp only [S]; push_cast; rfl,
        div_self (ne_of_gt hS_pos)]
    · simp only [Fin.castSucc_ne_last v, ↓reduceIte, wInt, Fin.snoc_castSucc]
      have hzQ : ∑ r : Fin m, (μ r : ℚ) * (c r v : ℚ) = 0 := by
        have h := congrArg (Int.cast : Int → ℚ) (hzero v); push_cast at h; exact h
      rw [hzQ, zero_div]
  obtain ⟨y, hy_nn, hy_eq, hy_ind⟩ := rational_cone_vertex_reduction wQ y₀ hy₀_nn
  let F : Finset (Fin m) := Finset.univ.filter (fun r => 0 < y r)
  let eInt : Fin (n + 1) → Int := fun u => if u = Fin.last n then 1 else 0
  have hlin_all : ∀ u : Fin (n + 1), ∑ r ∈ F, y r * (wInt r u : ℚ) = (eInt u : ℚ) := fun u => by
    have htot := (hy_eq u).trans (hy₀_eq u)
    have hfilt : ∑ r : Fin m, y r * wQ r u = ∑ r ∈ F, y r * wQ r u := by
      rw [← Finset.sum_subset (Finset.subset_univ F)]
      intro r _ hnot
      have h0 : y r = 0 := by
        have : y r ≤ 0 := not_lt.mp (fun hp => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hp⟩))
        linarith [hy_nn r]
      simp [h0]
    rw [hfilt] at htot; dsimp only [eInt, wQ] at htot ⊢; rw [htot]; split_ifs <;> simp
  obtain ⟨k, colEquiv, row, hkn, hD_pos, hrow_inj, hcramer⟩ :=
    cramer_submatrix_scale wInt F y eInt hlin_all
      (fun δ hsupp hker => hy_ind δ (fun r hr => (Finset.mem_filter.mp (hsupp r hr)).2) hker)
  let Bint : Matrix (Fin k) (Fin k) Int := fun i j => wInt (colEquiv j).val (row i)
  let D : Nat := Bint.det.natAbs
  let sgn : Int := if 0 ≤ Bint.det then 1 else -1
  have hD_pos' : 1 ≤ D := hD_pos
  have hadj_vec_le : ∀ j : Fin k,
      (Bint.adjugate.mulVec (fun i => eInt (row i)) j).natAbs ≤ (n + 2) ^ (n + 1) * M ^ (n + 1) := fun j => by
    have hbound : (Bint.adjugate.mulVec (fun i => eInt (row i)) j).natAbs ≤ Nat.factorial k * M ^ k := by
      simp only [Matrix.mulVec, dotProduct, eInt]
      by_cases hex : ∃ i₀ : Fin k, row i₀ = Fin.last n
      · obtain ⟨i₀, hi₀⟩ := hex
        rw [Finset.sum_eq_single i₀]
        · simp only [hi₀, ↓reduceIte, mul_one]
          exact int_adjugate_natAbs_le Bint M hM (fun i l => hwM (colEquiv l).val (row i)) j i₀
        · intro i _ hne
          simp [show row i ≠ Fin.last n from fun h => hne (hrow_inj (h.trans hi₀.symm))]
        · intro hm; exact absurd (Finset.mem_univ i₀) hm
      · push Not at hex
        rw [Finset.sum_eq_zero fun i _ => by simp [hex i]]; simp
    exact Nat.le_trans hbound (Nat.mul_le_mul
      (Nat.le_trans (factorial_le_pow k)
        (Nat.le_trans (Nat.pow_le_pow_left (by omega) k) (Nat.pow_le_pow_right (by omega) hkn)))
      (Nat.pow_le_pow_right hM hkn))
  let pInt : Fin m → Int := fun r =>
    if hr : r ∈ F then sgn * Bint.adjugate.mulVec (fun i => eInt (row i)) (colEquiv.symm ⟨r, hr⟩) else 0
  have hpInt_eq : ∀ r : Fin m, (pInt r : ℚ) = (D : ℚ) * y r := fun r => by
    dsimp only [pInt]
    by_cases hr : r ∈ F
    · simp only [hr, ↓reduceDIte]
      have h := hcramer (colEquiv.symm ⟨r, hr⟩)
      have heq : (colEquiv (colEquiv.symm ⟨r, hr⟩)).val = r := by simp
      rw [heq] at h
      have h' : ((D : Int) : ℚ) * y r =
          ((sgn * Bint.adjugate.mulVec (fun i => eInt (row i)) (colEquiv.symm ⟨r, hr⟩) : Int) : ℚ) := h
      simpa using h'.symm
    · simp only [hr, ↓reduceDIte]
      have h0 : y r = 0 := by
        have : y r ≤ 0 := not_lt.mp (fun hp => hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hp⟩))
        linarith [hy_nn r]
      simp [h0]
  have hpInt_nn : ∀ r : Fin m, 0 ≤ pInt r := fun r => by
    exact_mod_cast (show (0 : ℚ) ≤ (pInt r : ℚ) by rw [hpInt_eq r]; exact mul_nonneg (Nat.cast_nonneg D) (hy_nn r))
  let p : Fin m → Nat := fun r => (pInt r).toNat
  have hp_cast : ∀ r, (p r : Int) = pInt r := fun r => Int.toNat_of_nonneg (hpInt_nn r)
  have hp_le : ∀ r, p r ≤ (n + 2) ^ (n + 1) * M ^ (n + 1) := fun r => by
    rw [show p r = (pInt r).natAbs by have := hp_cast r; omega]
    dsimp only [pInt]; split_ifs with hr
    · rw [Int.natAbs_mul, show sgn.natAbs = 1 by dsimp only [sgn]; split_ifs <;> decide, Nat.one_mul]
      exact hadj_vec_le _
    · simp
  refine ⟨p, hp_le, ?_, ?_⟩
  · intro v; apply Int.cast_injective (α := ℚ); push_cast
    have h1 : ∑ r : Fin m, (p r : ℚ) * (c r v : ℚ) = (D : ℚ) * ∑ r : Fin m, y r * wQ r v.castSucc := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
      have hpr : (p r : ℚ) = (pInt r : ℚ) := by exact_mod_cast hp_cast r
      rw [hpr, hpInt_eq r]; simp [wQ, wInt]; ring
    rw [h1, hy_eq v.castSucc, hy₀_eq v.castSucc]; simp [Fin.castSucc_ne_last v]
  · have hsum_eq : ∑ r : Fin m, (p r : Int) * b r = (D : Int) := by
      apply Int.cast_injective (α := ℚ); push_cast
      have h1 : ∑ r : Fin m, (p r : ℚ) * (b r : ℚ) = (D : ℚ) * ∑ r : Fin m, y r * wQ r (Fin.last n) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
        have hpr : (p r : ℚ) = (pInt r : ℚ) := by exact_mod_cast hp_cast r
        rw [hpr, hpInt_eq r]; simp [wQ, wInt]; ring
      rw [h1, hy_eq (Fin.last n), hy₀_eq (Fin.last n)]; simp
    rw [hsum_eq]; omega

/-! ### Helper Lemmas for Building Bounded-Coefficient `CP` Traces -/

private def lineqMaxAbs {n : Nat} (l : CPLineq n) (K : Nat) : Prop :=
  (∀ v : Fin n, (l.coeffs v).natAbs ≤ K) ∧ l.rhs.natAbs ≤ K

private theorem lineqBitSize_le_of_maxAbs {n : Nat} {l : CPLineq n} {K : Nat}
    (h : lineqMaxAbs l K) : lineqBitSize l ≤ (n + 1) * natBitLen K := by
  dsimp only [lineqBitSize]
  have hgen : ∀ (vs : List (Fin n)) (init : Nat),
      vs.foldl (fun acc v => acc + natBitLen (l.coeffs v).natAbs) init ≤
        init + vs.length * natBitLen K := by
    intro vs; induction vs with
    | nil => intro init; simp
    | cons v vs ih =>
        intro init; simp only [List.foldl_cons, List.length_cons, Nat.succ_mul]
        have := natBitLen_mono (h.1 v); have := ih (init + natBitLen (l.coeffs v).natAbs); omega
  have hrhs := natBitLen_mono h.2
  have hfin := hgen (List.finRange n) (natBitLen l.rhs.natAbs)
  rw [List.length_finRange] at hfin; rw [Nat.succ_mul]; omega

private def cpStepParamLe {n : Nat} (K : Nat) : CPStep n → Prop
  | .scale k _ => k ≤ K
  | .div d _ => d ≤ K
  | _ => True

private theorem cpStepBitSize_le_of_bound {n : Nat} (prev : List (CPLineq n)) (s : CPStep n)
    (K : Nat) (hprev : ∀ i, i < prev.length → lineqMaxAbs (prev.getD i (.zero n)) K)
    (hout : lineqMaxAbs (CPStep.ineq prev s) K)
    (hparam : cpStepParamLe K s) :
    cpStepBitSize prev s ≤ 3 * (n + 2) * (natBitLen K + 1) := by
  have h0 : lineqMaxAbs (.zero n) K := ⟨fun _ => by simp [CPLineq.zero], by simp [CPLineq.zero]⟩
  have hget : ∀ i, lineqBitSize (prev.getD i (.zero n)) ≤ (n + 1) * natBitLen K := fun i => by
    by_cases hi : i < prev.length
    · exact lineqBitSize_le_of_maxAbs (hprev i hi)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact lineqBitSize_le_of_maxAbs h0
  have hout_le : lineqBitSize (CPStep.ineq prev s) ≤ (n + 1) * natBitLen K := lineqBitSize_le_of_maxAbs hout
  have hB : 1 ≤ natBitLen K := natBitLen_pos K
  have hlog : ∀ x, x ≤ K → Nat.log2 (x + 1) ≤ natBitLen K + 2 := fun x hx => by
    have h1 := log2_le_natBitLen x
    have h2 := natBitLen_mono hx
    omega
  have hmul : 3 * (n + 2) * (natBitLen K + 1) =
      3 * ((n + 1) * natBitLen K) + 3 * (n + 1) + 3 * natBitLen K + 3 := by ring
  cases s with
  | axiomNonneg v =>
      dsimp only [cpStepBitSize, CPStep.ineq] at hout_le ⊢
      have hbox : lineqBitSize (spBoxNonneg v) ≤ (n + 1) * natBitLen K := by
        simpa only [spBoxNonneg] using hout_le
      omega
  | axiomUpper v =>
      dsimp only [cpStepBitSize, CPStep.ineq] at hout_le ⊢
      have hbox : lineqBitSize (spBoxUpper v) ≤ (n + 1) * natBitLen K := by
        simpa only [spBoxUpper] using hout_le
      omega
  | axiomClause c =>
      dsimp only [cpStepBitSize, CPStep.ineq] at hout_le ⊢; omega
  | add i j =>
      dsimp only [cpStepBitSize, CPStep.ineq] at hout_le ⊢; have := hget i; have := hget j; omega
  | scale k i =>
      dsimp only [cpStepBitSize, CPStep.ineq, cpStepParamLe] at hout_le hparam ⊢
      have := hget i; have := hlog k hparam; omega
  | div d i =>
      dsimp only [cpStepBitSize, CPStep.ineq, cpStepParamLe] at hout_le hparam ⊢
      have := hget i; have := hlog d hparam; omega

private theorem cpStepsBitSizeAux_le_of_bound {n : Nat} (K : Nat) :
    ∀ (ss : List (CPStep n)) (prev : List (CPLineq n)),
      (∀ i, i < (cpRun prev ss).length → lineqMaxAbs ((cpRun prev ss).getD i (.zero n)) K) →
      (∀ s ∈ ss, cpStepParamLe K s) →
      cpStepsBitSizeAux prev ss ≤ ss.length * (3 * (n + 2) * (natBitLen K + 1)) := by
  intro ss; induction ss with
  | nil => intro _ _ _; simp [cpStepsBitSizeAux]
  | cons s ss ih =>
      intro prev htr hpar
      simp only [cpStepsBitSizeAux, List.length_cons]
      rw [Nat.succ_mul]
      have hprev_sub : ∀ i, i < prev.length → lineqMaxAbs (prev.getD i (.zero n)) K := fun i hi => by
        have hlen : prev.length ≤ (cpRun prev (s :: ss)).length := by rw [cpRun_length]; omega
        have hget := htr i (Nat.lt_of_lt_of_le hi hlen)
        rwa [cpRun_prefix_getD prev (s :: ss) hi] at hget
      have hout : lineqMaxAbs (CPStep.ineq prev s) K := by
        have hlt : prev.length < (prev ++ [CPStep.ineq prev s]).length := by simp
        have hlen : (prev ++ [CPStep.ineq prev s]).length ≤
            (cpRun (prev ++ [CPStep.ineq prev s]) ss).length := by rw [cpRun_length]; omega
        have hget := htr prev.length (Nat.lt_of_lt_of_le hlt hlen)
        change lineqMaxAbs ((cpRun (prev ++ [CPStep.ineq prev s]) ss).getD prev.length (.zero n)) K at hget
        rw [cpRun_prefix_getD (prev ++ [CPStep.ineq prev s]) ss hlt] at hget
        simpa [List.getD_eq_getElem?_getD] using hget
      have hs_le := cpStepBitSize_le_of_bound prev s K hprev_sub hout (hpar s List.mem_cons_self)
      have hrec := ih (prev ++ [CPStep.ineq prev s]) htr (fun s' hs' => hpar s' (List.mem_cons_of_mem s hs'))
      omega

private theorem clauseToCPLineq_maxAbs {n : Nat} (c : Clause n) :
    lineqMaxAbs (clauseToCPLineq c) (c.length + 1) := by
  have hint : ∀ (lits : List (Lit n)) (f : Lit n → Int),
      (∀ l, (f l).natAbs ≤ 1) → (intSum lits f).natAbs ≤ lits.length := by
    intro lits f hf; induction lits with
    | nil => simp [intSum_nil]
    | cons l rest ih =>
        rw [intSum_cons, List.length_cons]
        have h1 := Int.natAbs_add_le (f l) (intSum rest f)
        have h2 := hf l
        omega
  refine ⟨fun v => ?_, ?_⟩
  · dsimp only [clauseToCPLineq]
    have h := hint c (fun l => if l.var == v then (if l.sign then 1 else -1) else 0)
      (fun l => by split_ifs <;> decide)
    omega
  · dsimp only [clauseToCPLineq]
    have h := hint c (fun l => if l.sign then 0 else 1) (fun l => by split_ifs <;> decide)
    omega

private theorem length_lt_cnfSize_aux {n : Nat} {c : Clause n} {cnf : CNF n} (hc : c ∈ cnf) :
    c.length < cnfSize cnf := by
  induction cnf with
  | nil => cases hc
  | cons c' rest ih =>
      simp only [cnfSize]; rcases List.mem_cons.mp hc with rfl | hrest
      · omega
      · have := ih hrest; omega

private def emitLinCombAux {n : Nat} (baseIdx : Nat → Nat) (p : Nat → Nat) :
    Nat → Nat → List (CPStep n) × Nat
  | 0, len => ([.scale 0 (baseIdx 0)], len)
  | r + 1, len =>
      let (ss, accIdx) := emitLinCombAux baseIdx p r len
      let len' := len + ss.length
      (ss ++ [.scale (p r) (baseIdx r), .add accIdx len'], len' + 1)

private theorem emitLinCombAux_spec {n : Nat} (cnf : CNF n) (B : List (CPLineq n))
    (baseIdx : Nat → Nat) (p : Nat → Nat) (M P : Nat)
    (hB_nonempty : 0 < B.length)
    (hB_bound : ∀ r, r < B.length → lineqMaxAbs (B.getD r (.zero n)) M)
    (hp_bound : ∀ r, r < B.length → p r ≤ P)
    (prev : List (CPLineq n))
    (hidx : ∀ r, r < B.length →
      baseIdx r < prev.length ∧ prev.getD (baseIdx r) (.zero n) = B.getD r (.zero n)) :
    ∀ (k : Nat), k ≤ B.length →
      let res := emitLinCombAux (n := n) baseIdx p k prev.length
      let tr := cpRun prev res.1
      cpStepsValid cnf prev res.1 = true ∧
      res.1.length = 2 * k + 1 ∧ res.2 = prev.length + res.1.length - 1 ∧ res.2 < tr.length ∧
      (∀ v : Fin n, (tr.getD res.2 (.zero n)).coeffs v =
        ∑ r : Fin k, (p r.val : Int) * (B.getD r.val (.zero n)).coeffs v) ∧
      (tr.getD res.2 (.zero n)).rhs =
        ∑ r : Fin k, (p r.val : Int) * (B.getD r.val (.zero n)).rhs ∧
      (∀ j, prev.length ≤ j → j < tr.length → lineqMaxAbs (tr.getD j (.zero n)) (max 1 k * P * M)) ∧
      (∀ s ∈ res.1, cpStepParamLe (P) s) := by
  intro k; induction k with
  | zero =>
      intro _; dsimp only [emitLinCombAux]
      obtain ⟨h0lt, _⟩ := hidx 0 hB_nonempty
      have htr_eq : cpRun prev [.scale 0 (baseIdx 0)] = prev ++ [(prev.getD (baseIdx 0) (.zero n)).scale 0] := rfl
      refine ⟨by simp [cpStepsValid, CPStep.isValid, h0lt], rfl, by simp, by rw [htr_eq]; simp,
        fun v => by rw [htr_eq]; simp [List.getD_eq_getElem?_getD, CPLineq.scale],
        by rw [htr_eq]; simp [List.getD_eq_getElem?_getD, CPLineq.scale], ?_,
        fun s hs => by rcases List.mem_singleton.mp hs with rfl; exact Nat.zero_le P⟩
      intro j hj1 hj2; rw [htr_eq] at hj2 ⊢; simp only [List.length_append, List.length_singleton] at hj2
      have : j = prev.length := by omega
      subst this; simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      exact ⟨fun _ => by simp [CPLineq.scale], by simp [CPLineq.scale]⟩
  | succ k ih =>
      intro hk
      have ihk := ih (Nat.le_of_succ_le hk); dsimp only [emitLinCombAux] at ihk ⊢
      set res0 := emitLinCombAux (n := n) baseIdx p k prev.length
      obtain ⟨hval0, hlen0, hacc_eq, hacc_lt, hcoeff0, hrhs0, hmax0, hpar0⟩ := ihk
      set tr0 := cpRun prev res0.1
      have htr0_len : tr0.length = prev.length + res0.1.length := cpRun_length prev res0.1
      obtain ⟨hk_idx, hk_get⟩ := hidx k hk
      have hk_tr0_get : tr0.getD (baseIdx k) (.zero n) = B.getD k (.zero n) := by
        rw [cpRun_prefix_getD prev res0.1 hk_idx, hk_get]
      let lScale : CPLineq n := (B.getD k (.zero n)).scale (p k)
      let lAcc : CPLineq n := tr0.getD res0.2 (.zero n)
      let lSum : CPLineq n := lAcc.add lScale
      let tail2 : List (CPStep n) := [.scale (p k) (baseIdx k), .add res0.2 (prev.length + res0.1.length)]
      have htr_eq : cpRun prev (res0.1 ++ tail2) = tr0 ++ [lScale, lSum] := by
        rw [cpRun_append]; change cpRun tr0 tail2 = _
        simp only [tail2, cpRun, CPStep.ineq, hk_tr0_get]
        have h1 : (tr0 ++ [lScale]).getD res0.2 (.zero n) = lAcc := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hacc_lt]; rfl
        have h2 : (tr0 ++ [lScale]).getD (prev.length + res0.1.length) (.zero n) = lScale := by
          rw [← htr0_len, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
        rw [h1, h2, List.append_assoc]; rfl
      have hval_new : cpStepsValid cnf prev (res0.1 ++ tail2) = true := by
        rw [cpStepsValid_append, hval0, Bool.true_and]
        simp only [tail2, cpStepsValid, CPStep.isValid, tr0, htr0_len, List.length_append,
          List.length_singleton, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq]
        exact ⟨by omega, by omega, by omega⟩
      have hlen_new : (res0.1 ++ tail2).length = 2 * (k + 1) + 1 := by simp [tail2, hlen0]; omega
      have hget_last : (tr0 ++ [lScale, lSum]).getD (prev.length + res0.1.length + 1) (.zero n) = lSum := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
          show prev.length + res0.1.length + 1 - tr0.length = 1 by omega]; rfl
      have hget_scale : (tr0 ++ [lScale, lSum]).getD tr0.length (.zero n) = lScale := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
      have hpk_le : p k ≤ P := hp_bound k hk
      have hBk_max : lineqMaxAbs (B.getD k (.zero n)) M := hB_bound k hk
      have hlScale_max : lineqMaxAbs lScale (P * M) :=
        ⟨fun v => by dsimp only [lScale, CPLineq.scale]; rw [Int.natAbs_mul, Int.natAbs_natCast]
                     exact Nat.mul_le_mul hpk_le (hBk_max.1 v),
         by dsimp only [lScale, CPLineq.scale]; rw [Int.natAbs_mul, Int.natAbs_natCast]
            exact Nat.mul_le_mul hpk_le hBk_max.2⟩
      have hlSum_max : lineqMaxAbs lSum ((k + 1) * P * M) := by
        have hsum_abs : ∀ (f : Fin (k + 1) → Int), (∀ r, (f r).natAbs ≤ P * M) →
            (∑ r : Fin (k + 1), f r).natAbs ≤ (k + 1) * (P * M) := fun f hf => by
          have hgen : ∀ (s : Finset (Fin (k + 1))), (∑ r ∈ s, f r).natAbs ≤ s.card * (P * M) := by
            intro s
            classical
            induction s using Finset.induction_on with
            | empty => simp
            | insert a s ha ihs =>
                rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.succ_mul]
                have := Int.natAbs_add_le (f a) (∑ r ∈ s, f r); have := hf a; omega
          simpa [Fintype.card_fin] using hgen Finset.univ
        refine ⟨fun v => ?_, ?_⟩
        · have hc : lSum.coeffs v = ∑ r : Fin (k + 1), (p r.val : Int) * (B.getD r.val (.zero n)).coeffs v := by
            rw [Fin.sum_univ_castSucc]; dsimp only [lSum, CPLineq.add, lAcc, lScale, CPLineq.scale]; rw [hcoeff0 v]; rfl
          rw [hc, Nat.mul_assoc]
          exact hsum_abs _ fun r => by
            rw [Int.natAbs_mul, Int.natAbs_natCast]
            exact Nat.mul_le_mul (hp_bound r.val (Nat.lt_of_lt_of_le r.isLt hk))
              ((hB_bound r.val (Nat.lt_of_lt_of_le r.isLt hk)).1 v)
        · have hr : lSum.rhs = ∑ r : Fin (k + 1), (p r.val : Int) * (B.getD r.val (.zero n)).rhs := by
            rw [Fin.sum_univ_castSucc]; dsimp only [lSum, CPLineq.add, lAcc, lScale, CPLineq.scale]; rw [hrhs0]; rfl
          rw [hr, Nat.mul_assoc]
          exact hsum_abs _ fun r => by
            rw [Int.natAbs_mul, Int.natAbs_natCast]
            exact Nat.mul_le_mul (hp_bound r.val (Nat.lt_of_lt_of_le r.isLt hk))
              ((hB_bound r.val (Nat.lt_of_lt_of_le r.isLt hk)).2)
      refine ⟨hval_new, hlen_new, by simp [tail2, hlen0]; omega, by rw [htr_eq]; simp [htr0_len],
        fun v => by rw [htr_eq, hget_last, Fin.sum_univ_castSucc]
                    dsimp only [lSum, CPLineq.add, lAcc, lScale, CPLineq.scale]; rw [hcoeff0 v]; rfl,
        by rw [htr_eq, hget_last, Fin.sum_univ_castSucc]
           dsimp only [lSum, CPLineq.add, lAcc, lScale, CPLineq.scale]; rw [hrhs0]; rfl, ?_, ?_⟩
      · intro j hj1 hj2; rw [htr_eq] at hj2 ⊢; simp only [List.length_append, List.length_cons, List.length_nil] at hj2
        rw [Nat.max_eq_right (by omega : 1 ≤ k + 1)]
        by_cases hlt0 : j < tr0.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt0]
          have hm := hmax0 j hj1 hlt0
          have hmono : max 1 k * P * M ≤ (k + 1) * P * M := Nat.mul_le_mul_right M (Nat.mul_le_mul_right P (by omega))
          exact ⟨fun v => Nat.le_trans (hm.1 v) hmono, Nat.le_trans hm.2 hmono⟩
        · by_cases hj_sc : j = tr0.length
          · subst hj_sc; rw [hget_scale]
            have hge1 : P * M ≤ (k + 1) * P * M := by
              simpa [Nat.one_mul] using Nat.mul_le_mul_right M (Nat.mul_le_mul_right P (show 1 ≤ k + 1 by omega))
            exact ⟨fun v => Nat.le_trans (hlScale_max.1 v) hge1, Nat.le_trans hlScale_max.2 hge1⟩
          · rw [show j = prev.length + res0.1.length + 1 by omega, hget_last]; exact hlSum_max
      · intro s hs; rcases List.mem_append.mp hs with hs0 | hs1
        · exact hpar0 s hs0
        · simp only [tail2, List.mem_cons, List.not_mem_nil, or_false] at hs1
          rcases hs1 with rfl | rfl; exact hpk_le; trivial

private theorem ceilDiv_natAbs_le_of_mul {S : Int} {K D : Nat} (hD : 1 ≤ D)
    (hS : S.natAbs ≤ K * D) : (ceilDiv S D).natAbs ≤ K := by
  have h1 : -(K : Int) ≤ ceilDiv S D := by
    rw [← ceilDiv_mul_left (-(K : Int)) (by omega : 0 < D)]
    exact ceilDiv_mono (by omega : 0 < D) (by
      have : (D : Int) * (-(K : Int)) = -((K : Int) * (D : Int)) := by ring
      omega)
  have h2 : ceilDiv S D ≤ (K : Int) := by
    rw [← ceilDiv_mul_left (K : Int) (by omega : 0 < D)]
    exact ceilDiv_mono (by omega : 0 < D) (by
      have : (D : Int) * (K : Int) = (K : Int) * (D : Int) := by ring
      omega)
  omega

private theorem sum_fin_append_split {n : Nat} (B : List (CPLineq n)) (J : CPLineq n)
    (w : Nat → Nat) (f : CPLineq n → Int) :
    ∑ r : Fin (B ++ [J]).length, (w r.val : Int) * f ((B ++ [J]).getD r.val (.zero n)) =
    (∑ r : Fin B.length, (w r.val : Int) * f (B.getD r.val (.zero n))) + (w B.length : Int) * f J := by
  let e : Fin (B.length + 1) ≃ Fin (B ++ [J]).length := finCongr (by simp)
  rw [← Equiv.sum_comp e, Fin.sum_univ_castSucc]
  have hlast : (e (Fin.last B.length)).val = B.length := rfl
  rw [hlast, show (B ++ [J]).getD B.length (.zero n) = J by simp [List.getD_eq_getElem?_getD]]
  congr 1; refine Finset.sum_congr rfl fun r _ => ?_
  have hr : (e r.castSucc).val = r.val := rfl
  rw [hr, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left r.isLt]

/-- **Cook–Coullard–Turán (1987) / Buss–Clote (1996) Coefficient-Size Normal Form Theorem
(`cp_coeff_normal_form`):**
Every Cutting Planes refutation `π : CPProof cnf` of `L` lines over `n` variables—regardless of how
large its intermediate coefficients, scalars, or divisors are—compiles unconditionally into a valid
Cutting Planes refutation `π' : CPProof cnf` with:
- line count `π'.steps.length ≤ 4 * (L + cnfSize cnf + n + 2) ^ 2`, and
- binary bit-size `cpProofBitSize π' ≤ 200 * (L + cnfSize cnf + n + 2) ^ 6`. -/
theorem cp_coeff_normal_form {n : Nat} {cnf : CNF n} (π : CPProof cnf) :
    ∃ π' : CPProof cnf,
      π'.steps.length ≤ 4 * (π.steps.length + cnfSize cnf + n + 2) ^ 2 ∧
      cpProofBitSize π' ≤ 200 * (π.steps.length + cnfSize cnf + n + 2) ^ 6 := by
  classical
  let L : Nat := π.steps.length
  let M₀ : Nat := cnfSize cnf + 2
  have hM₀ : 1 ≤ M₀ := by dsimp only [M₀]; omega
  let Z : Nat := L + cnfSize cnf + n + 2
  have hZ : 2 ≤ Z := by dsimp only [Z]; omega
  let Mmax : Nat := (L + 1) ^ L * M₀
  have hMmax_pos : 1 ≤ Mmax := Nat.mul_pos (Nat.pow_pos (by omega)) hM₀
  let Dmax : Nat := (n + 2) ^ (n + 1) * Mmax ^ (n + 1)
  have hDmax_pos : 1 ≤ Dmax := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos hMmax_pos)
  let Kall : Nat := (L + 1) * Dmax * Mmax
  have hstep_ind : ∀ (ss : List (CPStep n)) (origPrev : List (CPLineq n)) (t : Nat),
      t + ss.length ≤ L → cpStepsValid cnf origPrev ss = true →
      ∀ (newSteps : List (CPStep n)) (B : List (CPLineq n)) (baseIdx : Nat → Nat) (μ : Nat → Nat → Nat),
        cpStepsValid cnf [] newSteps = true → newSteps.length ≤ (2 * L + 2) * t → B.length ≤ t →
        (0 < origPrev.length → 0 < B.length) →
        (∀ r, r < B.length → baseIdx r < (cpRun [] newSteps).length ∧
          (cpRun [] newSteps).getD (baseIdx r) (.zero n) = B.getD r (.zero n) ∧
          lineqMaxAbs (B.getD r (.zero n)) ((L + 1) ^ t * M₀)) →
        (∀ j, j < (cpRun [] newSteps).length → lineqMaxAbs ((cpRun [] newSteps).getD j (.zero n)) Kall) →
        (∀ s ∈ newSteps, cpStepParamLe (Dmax) s) →
        (∀ i, i < origPrev.length →
          (∀ v : Fin n, (origPrev.getD i (.zero n)).coeffs v =
            ∑ r : Fin B.length, (μ i r.val : Int) * (B.getD r.val (.zero n)).coeffs v) ∧
          (origPrev.getD i (.zero n)).rhs ≤
            ∑ r : Fin B.length, (μ i r.val : Int) * (B.getD r.val (.zero n)).rhs) →
        ∃ (newSteps' : List (CPStep n)) (B' : List (CPLineq n)) (baseIdx' : Nat → Nat) (μ' : Nat → Nat → Nat),
          cpStepsValid cnf [] newSteps' = true ∧ newSteps'.length ≤ (2 * L + 2) * (t + ss.length) ∧
          B'.length ≤ t + ss.length ∧ (0 < (cpRun origPrev ss).length → 0 < B'.length) ∧
          (∀ r, r < B'.length → baseIdx' r < (cpRun [] newSteps').length ∧
            (cpRun [] newSteps').getD (baseIdx' r) (.zero n) = B'.getD r (.zero n) ∧
            lineqMaxAbs (B'.getD r (.zero n)) ((L + 1) ^ (t + ss.length) * M₀)) ∧
          (∀ j, j < (cpRun [] newSteps').length → lineqMaxAbs ((cpRun [] newSteps').getD j (.zero n)) Kall) ∧
          (∀ s ∈ newSteps', cpStepParamLe (Dmax) s) ∧
          (∀ i, i < (cpRun origPrev ss).length →
            (∀ v : Fin n, ((cpRun origPrev ss).getD i (.zero n)).coeffs v =
              ∑ r : Fin B'.length, (μ' i r.val : Int) * (B'.getD r.val (.zero n)).coeffs v) ∧
            ((cpRun origPrev ss).getD i (.zero n)).rhs ≤
              ∑ r : Fin B'.length, (μ' i r.val : Int) * (B'.getD r.val (.zero n)).rhs) := by
    intro ss; induction ss with
    | nil =>
        intro origPrev t _ _ newSteps B baseIdx μ hval hlen hBlen hBne hB hK hpar hrep
        exact ⟨newSteps, B, baseIdx, μ, hval, by simpa using hlen, by simpa using hBlen,
          hBne, by simpa using hB, hK, hpar, hrep⟩
    | cons s rest ih =>
        intro origPrev t htL hv newSteps B baseIdx μ hval hlen hBlen hBne hB hK hpar hrep
        simp only [cpStepsValid, Bool.and_eq_true] at hv; obtain ⟨hsv, hv_rest⟩ := hv
        simp only [List.length_cons] at htL
        have ht1 : t + 1 ≤ L := by omega
        let Mt : Nat := (L + 1) ^ t * M₀
        let Mt1 : Nat := (L + 1) ^ (t + 1) * M₀
        have hMt_pos : 1 ≤ Mt := Nat.mul_pos (Nat.pow_pos (by omega)) hM₀
        have hMt_le_Mt1 : Mt ≤ Mt1 := Nat.mul_le_mul_right M₀ (Nat.pow_le_pow_right (by omega) (Nat.le_succ t))
        have hMt1_le_Mmax : Mt1 ≤ Mmax := Nat.mul_le_mul_right M₀ (Nat.pow_le_pow_right (by omega) ht1)
        have hM₀_le_Mt1 : M₀ ≤ Mt1 := by
          simpa using Nat.mul_le_mul_right M₀ (Nat.pow_pos (a := L + 1) (n := t + 1) (by omega))
        have hMt1_le_Kall : Mt1 ≤ Kall := by
          simpa using Nat.mul_le_mul (Nat.mul_le_mul (show 1 ≤ L + 1 by omega) hDmax_pos) hMt1_le_Mmax
        let StepRes : Prop :=
          ∃ (newSteps₁ : List (CPStep n)) (B₁ : List (CPLineq n)) (baseIdx₁ : Nat → Nat) (μ₁ : Nat → Nat → Nat),
            cpStepsValid cnf [] newSteps₁ = true ∧ newSteps₁.length ≤ (2 * L + 2) * (t + 1) ∧
            B₁.length ≤ t + 1 ∧ 0 < B₁.length ∧
            (∀ r, r < B₁.length → baseIdx₁ r < (cpRun [] newSteps₁).length ∧
              (cpRun [] newSteps₁).getD (baseIdx₁ r) (.zero n) = B₁.getD r (.zero n) ∧
              lineqMaxAbs (B₁.getD r (.zero n)) Mt1) ∧
            (∀ j, j < (cpRun [] newSteps₁).length → lineqMaxAbs ((cpRun [] newSteps₁).getD j (.zero n)) Kall) ∧
            (∀ s' ∈ newSteps₁, cpStepParamLe Dmax s') ∧
            (∀ i, i < (origPrev ++ [CPStep.ineq origPrev s]).length →
              (∀ v : Fin n, ((origPrev ++ [CPStep.ineq origPrev s]).getD i (.zero n)).coeffs v =
                ∑ r : Fin B₁.length, (μ₁ i r.val : Int) * (B₁.getD r.val (.zero n)).coeffs v) ∧
              ((origPrev ++ [CPStep.ineq origPrev s]).getD i (.zero n)).rhs ≤
                ∑ r : Fin B₁.length, (μ₁ i r.val : Int) * (B₁.getD r.val (.zero n)).rhs)
        have hone : StepRes := by
          have haxiom : ∀ (J : CPLineq n), CPStep.ineq origPrev s = J → CPStep.ineq (cpRun [] newSteps) s = J →
              CPStep.isValid cnf (cpRun [] newSteps) s = true → lineqMaxAbs J M₀ →
              cpStepParamLe Dmax s → StepRes :=
              fun J hJ1 hJ2 hsvJ hJM₀ hsp => by
            let tr := cpRun [] newSteps
            let B₁ := B ++ [J]
            let baseIdx₁ : Nat → Nat := fun r => if r < B.length then baseIdx r else tr.length
            let μ₁ : Nat → Nat → Nat := fun i r =>
              if i < origPrev.length then (if r < B.length then μ i r else 0) else (if r = B.length then 1 else 0)
            have htr1 : cpRun [] (newSteps ++ [s]) = tr ++ [J] := by rw [cpRun_append]; simp [cpRun, hJ2, tr]
            refine ⟨newSteps ++ [s], B₁, baseIdx₁, μ₁,
              by rw [cpStepsValid_append, hval, Bool.true_and]; simp [cpStepsValid, hsvJ],
              by simp only [List.length_append, List.length_singleton, Nat.mul_succ]; omega,
              by simp only [B₁, List.length_append, List.length_singleton]; omega, by simp [B₁], ?_, ?_, ?_, ?_⟩
            · intro r hr; simp only [B₁, List.length_append, List.length_singleton] at hr; rw [htr1]
              by_cases hlt : r < B.length
              · obtain ⟨hbi, hbg, hbm⟩ := hB r hlt
                have hbi' : baseIdx r < tr.length := hbi
                have hbg' : tr.getD (baseIdx r) (.zero n) = B.getD r (.zero n) := hbg
                refine ⟨by simp [baseIdx₁, hlt]; omega, ?_, ?_⟩
                · simp only [baseIdx₁, hlt, ↓reduceIte, B₁, List.getD_eq_getElem?_getD,
                    List.getElem?_append_left hbi', List.getElem?_append_left hlt]
                  simpa only [List.getD_eq_getElem?_getD] using hbg'
                · simp only [B₁, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
                  have hbm' : lineqMaxAbs (B[r]?.getD (.zero n)) Mt := by
                    simpa only [List.getD_eq_getElem?_getD] using hbm
                  exact ⟨fun v => Nat.le_trans (hbm'.1 v) hMt_le_Mt1, Nat.le_trans hbm'.2 hMt_le_Mt1⟩
              · have hEq : r = B.length := (by omega); subst hEq
                simp only [baseIdx₁, Nat.lt_irrefl, ↓reduceIte, B₁, List.length_append, List.length_singleton]
                refine ⟨by omega, by simp [List.getD_eq_getElem?_getD], ?_⟩
                simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
                  Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
                exact ⟨fun v => Nat.le_trans (hJM₀.1 v) hM₀_le_Mt1, Nat.le_trans hJM₀.2 hM₀_le_Mt1⟩
            · intro j hj; rw [htr1] at hj ⊢; simp only [List.length_append, List.length_singleton] at hj
              by_cases hlt : j < tr.length
              · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
                simpa only [List.getD_eq_getElem?_getD] using hK j hlt
              · have hEq : j = tr.length := (by omega); subst hEq
                simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
                  Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
                exact ⟨fun v => Nat.le_trans (Nat.le_trans (hJM₀.1 v) hM₀_le_Mt1) hMt1_le_Kall,
                  Nat.le_trans (Nat.le_trans hJM₀.2 hM₀_le_Mt1) hMt1_le_Kall⟩
            · intro s' hs'; rcases List.mem_append.mp hs' with h1 | h2
              · exact hpar s' h1
              · rcases List.mem_singleton.mp h2 with rfl; exact hsp
            · intro i hi; simp only [List.length_append, List.length_singleton] at hi
              by_cases hlt : i < origPrev.length
              · obtain ⟨hrc, hrr⟩ := hrep i hlt
                rw [show (origPrev ++ [CPStep.ineq origPrev s]).getD i (.zero n) = origPrev.getD i (.zero n) by
                  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]]
                have hs : ∀ f : CPLineq n → Int,
                    ∑ r : Fin B₁.length, (μ₁ i r.val : Int) * f (B₁.getD r.val (.zero n)) =
                    ∑ r : Fin B.length, (μ i r.val : Int) * f (B.getD r.val (.zero n)) := fun f => by
                  rw [sum_fin_append_split B J (μ₁ i) f]
                  simp only [μ₁, hlt, Nat.lt_irrefl, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero]
                  exact Finset.sum_congr rfl fun r _ => by simp [r.isLt]
                exact ⟨fun v => (hrc v).trans (hs (fun l => l.coeffs v)).symm,
                  le_trans hrr (le_of_eq (hs (fun l => l.rhs)).symm)⟩
              · have hEq : i = origPrev.length := (by omega); subst hEq
                rw [show (origPrev ++ [CPStep.ineq origPrev s]).getD origPrev.length (.zero n) = J by
                  simp [List.getD_eq_getElem?_getD, hJ1]]
                have hs : ∀ f : CPLineq n → Int,
                    ∑ r : Fin B₁.length,
                      (μ₁ origPrev.length r.val : Int) * f (B₁.getD r.val (.zero n)) = f J := fun f => by
                  rw [sum_fin_append_split B J (μ₁ origPrev.length) f]
                  rw [Finset.sum_eq_zero (fun r _ => by simp [μ₁, ne_of_lt r.isLt]), zero_add]; simp [μ₁]
                exact ⟨fun v => (hs (fun l => l.coeffs v)).symm, le_of_eq (hs (fun l => l.rhs)).symm⟩
          cases s with
          | axiomNonneg v =>
              exact haxiom (spBoxNonneg v) rfl rfl rfl
                ⟨fun u => by dsimp only [spBoxNonneg]; split_ifs <;> omega, by simp [spBoxNonneg]⟩ trivial
          | axiomUpper v =>
              exact haxiom (spBoxUpper v) rfl rfl rfl
                ⟨fun u => by dsimp only [spBoxUpper]; split_ifs <;> omega, by simp [spBoxUpper]; omega⟩ trivial
          | axiomClause c =>
              have hcl := length_lt_cnfSize_aux (of_decide_eq_true hsv)
              have hcm := clauseToCPLineq_maxAbs c
              exact haxiom (clauseToCPLineq c) rfl rfl hsv
                ⟨fun u => Nat.le_trans (hcm.1 u) (by dsimp only [M₀]; omega),
                 Nat.le_trans hcm.2 (by dsimp only [M₀]; omega)⟩ trivial
          | add i j =>
              simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
              obtain ⟨hi, hj⟩ := hsv
              let μ₁ : Nat → Nat → Nat := fun idx r => if idx < origPrev.length then μ idx r else μ i r + μ j r
              refine ⟨newSteps, B, baseIdx, μ₁, hval,
                Nat.le_trans hlen (Nat.mul_le_mul_left _ (Nat.le_succ t)),
                Nat.le_trans hBlen (Nat.le_succ t), hBne (by omega),
                fun r hr => let ⟨h1, h2, h3⟩ := hB r hr;
                  ⟨h1, h2, ⟨fun v => Nat.le_trans (h3.1 v) hMt_le_Mt1, Nat.le_trans h3.2 hMt_le_Mt1⟩⟩,
                hK, hpar, fun idx hidx => ?_⟩
              simp only [List.length_append, List.length_singleton] at hidx
              by_cases hlt : idx < origPrev.length
              · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
                obtain ⟨hrc, hrr⟩ := hrep idx hlt
                exact ⟨fun v => by simpa only [μ₁, hlt, ↓reduceIte, List.getD_eq_getElem?_getD] using hrc v,
                  by simpa only [μ₁, hlt, ↓reduceIte, List.getD_eq_getElem?_getD] using hrr⟩
              · have hEq : idx = origPrev.length := (by omega); subst hEq
                obtain ⟨hci, hri⟩ := hrep i hi; obtain ⟨hcj, hrj⟩ := hrep j hj
                rw [show (origPrev ++ [CPStep.ineq origPrev (.add i j)]).getD origPrev.length (.zero n) =
                  (origPrev.getD i (.zero n)).add (origPrev.getD j (.zero n)) by
                    simp [List.getD_eq_getElem?_getD, CPStep.ineq]]
                refine ⟨fun v => ?_, ?_⟩
                · dsimp only [CPLineq.add]; rw [hci v, hcj v, ← Finset.sum_add_distrib]
                  exact Finset.sum_congr rfl fun r _ => by simp only [μ₁, Nat.lt_irrefl, ↓reduceIte]; push_cast; ring
                · dsimp only [CPLineq.add]
                  calc (origPrev.getD i (.zero n)).rhs + (origPrev.getD j (.zero n)).rhs
                      ≤ (∑ r : Fin B.length, (μ i r.val : Int) * (B.getD r.val (.zero n)).rhs) +
                        (∑ r : Fin B.length, (μ j r.val : Int) * (B.getD r.val (.zero n)).rhs) := Int.add_le_add hri hrj
                    _ = ∑ r : Fin B.length, (μ₁ origPrev.length r.val : Int) * (B.getD r.val (.zero n)).rhs := by
                        rw [← Finset.sum_add_distrib]
                        exact Finset.sum_congr rfl fun r _ => by
                          simp only [μ₁, Nat.lt_irrefl, ↓reduceIte]; push_cast; ring
          | scale c i =>
              have hi : i < origPrev.length := of_decide_eq_true hsv
              let μ₁ : Nat → Nat → Nat := fun idx r => if idx < origPrev.length then μ idx r else c * μ i r
              refine ⟨newSteps, B, baseIdx, μ₁, hval,
                Nat.le_trans hlen (Nat.mul_le_mul_left _ (Nat.le_succ t)),
                Nat.le_trans hBlen (Nat.le_succ t), hBne (by omega),
                fun r hr => let ⟨h1, h2, h3⟩ := hB r hr;
                  ⟨h1, h2, ⟨fun v => Nat.le_trans (h3.1 v) hMt_le_Mt1, Nat.le_trans h3.2 hMt_le_Mt1⟩⟩,
                hK, hpar, fun idx hidx => ?_⟩
              simp only [List.length_append, List.length_singleton] at hidx
              by_cases hlt : idx < origPrev.length
              · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
                obtain ⟨hrc, hrr⟩ := hrep idx hlt
                exact ⟨fun v => by simpa only [μ₁, hlt, ↓reduceIte, List.getD_eq_getElem?_getD] using hrc v,
                  by simpa only [μ₁, hlt, ↓reduceIte, List.getD_eq_getElem?_getD] using hrr⟩
              · have hEq : idx = origPrev.length := (by omega); subst hEq
                obtain ⟨hci, hri⟩ := hrep i hi
                rw [show (origPrev ++ [CPStep.ineq origPrev (.scale c i)]).getD origPrev.length (.zero n) =
                  (origPrev.getD i (.zero n)).scale c by simp [List.getD_eq_getElem?_getD, CPStep.ineq]]
                refine ⟨fun v => ?_, ?_⟩
                · dsimp only [CPLineq.scale]; rw [hci v, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun r _ => by simp only [μ₁, Nat.lt_irrefl, ↓reduceIte]; push_cast; ring
                · dsimp only [CPLineq.scale]
                  calc (c : Int) * (origPrev.getD i (.zero n)).rhs
                      ≤ (c : Int) * ∑ r : Fin B.length, (μ i r.val : Int) * (B.getD r.val (.zero n)).rhs :=
                        Int.mul_le_mul_of_nonneg_left hri (Int.natCast_nonneg c)
                    _ = ∑ r : Fin B.length, (μ₁ origPrev.length r.val : Int) * (B.getD r.val (.zero n)).rhs := by
                        rw [Finset.mul_sum]
                        exact Finset.sum_congr rfl fun r _ => by
                          simp only [μ₁, Nat.lt_irrefl, ↓reduceIte]; push_cast; ring
          | div d i =>
              simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hsv
              obtain ⟨⟨hi, hd_pos⟩, hdvd_all⟩ := hsv
              have hBpos : 0 < B.length := hBne (by omega)
              obtain ⟨hci, hri⟩ := hrep i hi
              let qMul : Fin B.length → Nat := fun r => μ i r.val / d
              let rem : Fin B.length → Nat := fun r => μ i r.val % d
              have hsplit : ∀ r : Fin B.length, (μ i r.val : Int) = (d : Int) * (qMul r : Int) + (rem r : Int) :=
                fun r => by
                  have hdm : d * qMul r + rem r = μ i r.val := Nat.div_add_mod (μ i r.val) d
                  omega
              let cMat : Fin B.length → Fin n → Int := fun r v => (B.getD r.val (.zero n)).coeffs v
              let bVec : Fin B.length → Int := fun r => (B.getD r.val (.zero n)).rhs
              have hdvd_rem : ∀ v : Fin n, (d : Int) ∣ ∑ r : Fin B.length, (rem r : Int) * cMat r v := fun v => by
                have hd1 : (d : Int) ∣ (origPrev.getD i (.zero n)).coeffs v :=
                  Int.dvd_of_emod_eq_zero (hdvd_all v (List.mem_finRange v))
                have hdeq : (origPrev.getD i (.zero n)).coeffs v =
                    (d : Int) * (∑ r : Fin B.length, (qMul r : Int) * cMat r v) +
                      (∑ r : Fin B.length, (rem r : Int) * cMat r v) := by
                  rw [hci v, Finset.mul_sum, ← Finset.sum_add_distrib]
                  exact Finset.sum_congr rfl fun r _ => by rw [hsplit r]; dsimp only [cMat]; ring
                rw [hdeq] at hd1; exact (Int.dvd_add_right (dvd_mul_right _ _)).mp hd1
              obtain ⟨D, pFin, hD_pos, hD_le, hp_le, hp_coeff, hp_rhs⟩ :=
                cramer_small_div_multipliers cMat bVec Mt hMt_pos (fun r v => (hB r.val r.isLt).2.2.1 v)
                  d hd_pos rem (fun r => Nat.mod_lt _ hd_pos) hdvd_rem
              have hD_le_Dmax : D ≤ Dmax := Nat.le_trans hD_le (Nat.mul_le_mul
                (Nat.le_trans (Nat.pow_le_pow_left (by omega) n) (Nat.pow_le_pow_right (by omega) (Nat.le_succ n)))
                (Nat.le_trans (Nat.pow_le_pow_left (Nat.le_trans hMt_le_Mt1 hMt1_le_Mmax) n)
                  (Nat.pow_le_pow_right hMmax_pos (Nat.le_succ n))))
              let pNat : Nat → Nat := fun r => if hr : r < B.length then pFin ⟨r, hr⟩ else 0
              let tr := cpRun [] newSteps
              let comb := emitLinCombAux (n := n) baseIdx pNat B.length tr.length
              have hcomb := emitLinCombAux_spec cnf B baseIdx pNat Mt D hBpos
                (fun r hr => (hB r hr).2.2) (fun r hr => by simpa only [pNat, hr, ↓reduceDIte] using hp_le ⟨r, hr⟩)
                tr (fun r hr => ⟨(hB r hr).1, (hB r hr).2.1⟩) B.length (Nat.le_refl _)
              dsimp only at hcomb
              obtain ⟨hval_c, hlen_c, hacc_eq, hacc_lt, hcoeff_c, hrhs_c, hmax_c, hpar_c⟩ := hcomb
              let trC := cpRun tr comb.1
              let lComb : CPLineq n := trC.getD comb.2 (.zero n)
              let Jnew : CPLineq n := lComb.div D
              let newSteps₁ := newSteps ++ comb.1 ++ [.div D comb.2]
              have hcomb_coeff_eq : ∀ v : Fin n,
                  lComb.coeffs v =
                    (D : Int) * ((∑ r : Fin B.length, (rem r : Int) * cMat r v) / (d : Int)) := fun v => by
                have heq : ∑ r : Fin B.length, (pNat r.val : Int) * (B.getD r.val (.zero n)).coeffs v =
                    ∑ r : Fin B.length, (pFin r : Int) * cMat r v :=
                  Finset.sum_congr rfl fun r _ => by simp [pNat, r.isLt, cMat]
                rw [hcoeff_c v, heq, hp_coeff v]
              have hcomb_rhs_eq : lComb.rhs = ∑ r : Fin B.length, (pFin r : Int) * bVec r :=
                (hrhs_c).trans (Finset.sum_congr rfl fun r _ => by simp [pNat, r.isLt, bVec])
              have hJnew_coeffs : ∀ v : Fin n,
                  Jnew.coeffs v = (∑ r : Fin B.length, (rem r : Int) * cMat r v) / (d : Int) :=
                fun v => by dsimp only [Jnew, CPLineq.div]; rw [hcomb_coeff_eq v, Int.mul_ediv_cancel_left _ (by omega)]
              have hJnew_rhs : ceilDiv (∑ r : Fin B.length, (rem r : Int) * bVec r) d ≤ Jnew.rhs := by
                dsimp only [Jnew, CPLineq.div]; rw [hcomb_rhs_eq]; exact hp_rhs
              have hJnew_max : lineqMaxAbs Jnew Mt1 := by
                have hBDM : max 1 B.length * D * Mt ≤ (L + 1) * Mt * D := by
                  calc max 1 B.length * D * Mt = max 1 B.length * Mt * D := by ring
                    _ ≤ (L + 1) * Mt * D := Nat.mul_le_mul_right D (Nat.mul_le_mul_right Mt (by omega))
                have hcomb_m := hmax_c comb.2 (by rw [hacc_eq, hlen_c]; omega) hacc_lt
                have hMt1_eq : Mt1 = (L + 1) * Mt := by dsimp only [Mt1, Mt]; rw [Nat.pow_succ', Nat.mul_assoc]
                refine ⟨fun v => ?_, ?_⟩
                · have h1 := hcomb_m.1 v; rw [hcomb_coeff_eq v, Int.natAbs_mul, Int.natAbs_natCast] at h1
                  have h2 : D * (Jnew.coeffs v).natAbs ≤ D * Mt1 := by
                    rw [hJnew_coeffs v, hMt1_eq]
                    calc D * ((∑ r : Fin B.length, (rem r : Int) * cMat r v) / (d : Int)).natAbs
                        ≤ max 1 B.length * D * Mt := h1
                      _ ≤ (L + 1) * Mt * D := hBDM
                      _ = D * ((L + 1) * Mt) := by ring
                  exact Nat.le_of_mul_le_mul_left h2 (by omega)
                · dsimp only [Jnew, CPLineq.div]; rw [hMt1_eq]
                  exact ceilDiv_natAbs_le_of_mul hD_pos (Nat.le_trans hcomb_m.2 hBDM)
              have htr1 : cpRun [] newSteps₁ = trC ++ [Jnew] := by
                dsimp only [newSteps₁]; rw [cpRun_append, cpRun_append]; rfl
              have hval1 : cpStepsValid cnf [] newSteps₁ = true := by
                dsimp only [newSteps₁]; rw [cpStepsValid_append, cpStepsValid_append, hval, Bool.true_and]
                rw [show cpRun [] (newSteps ++ comb.1) = trC by rw [cpRun_append], hval_c, Bool.true_and]
                simp only [cpStepsValid, CPStep.isValid, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq,
                  List.all_eq_true, beq_iff_eq]
                refine ⟨⟨hacc_lt, by omega⟩, fun v _ => ?_⟩
                change lComb.coeffs v % (D : Int) = 0; rw [hcomb_coeff_eq v, Int.mul_emod_right]
              let B₁ := B ++ [Jnew]
              let baseIdx₁ : Nat → Nat := fun r => if r < B.length then baseIdx r else trC.length
              let μ₁ : Nat → Nat → Nat := fun idx r =>
                if idx < origPrev.length then (if r < B.length then μ idx r else 0)
                else (if hr : r < B.length then qMul ⟨r, hr⟩ else if r = B.length then 1 else 0)
              have hlen_ns1 : newSteps₁.length ≤ (2 * L + 2) * (t + 1) := by
                dsimp only [newSteps₁]
                rw [List.length_append, List.length_append, List.length_singleton, hlen_c, Nat.mul_succ]; omega
              refine ⟨newSteps₁, B₁, baseIdx₁, μ₁, hval1, hlen_ns1,
                by simp only [B₁, List.length_append, List.length_singleton]; omega, by simp [B₁], ?_, ?_, ?_, ?_⟩
              · intro r hr; simp only [B₁, List.length_append, List.length_singleton] at hr; rw [htr1]
                by_cases hlt : r < B.length
                · obtain ⟨hbi, hbg, hbm⟩ := hB r hlt
                  have hbi' : baseIdx r < tr.length := hbi
                  have htrC_len : trC.length = tr.length + comb.1.length := cpRun_length tr comb.1
                  have hbiC : baseIdx r < trC.length := by omega
                  refine ⟨by simp [baseIdx₁, hlt]; omega, ?_, ?_⟩
                  · simp only [baseIdx₁, hlt, ↓reduceIte, B₁, List.getD_eq_getElem?_getD,
                      List.getElem?_append_left hbiC, List.getElem?_append_left hlt]
                    have hpre : trC.getD (baseIdx r) (.zero n) = B.getD r (.zero n) :=
                      (cpRun_prefix_getD tr comb.1 hbi').trans hbg
                    simpa only [List.getD_eq_getElem?_getD] using hpre
                  · simp only [B₁, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
                    have hbm' : lineqMaxAbs (B[r]?.getD (.zero n)) Mt := by
                      simpa only [List.getD_eq_getElem?_getD] using hbm
                    exact ⟨fun v => Nat.le_trans (hbm'.1 v) hMt_le_Mt1, Nat.le_trans hbm'.2 hMt_le_Mt1⟩
                · have hEq : r = B.length := (by omega); subst hEq
                  simp only [baseIdx₁, Nat.lt_irrefl, ↓reduceIte, B₁, List.length_append, List.length_singleton]
                  refine ⟨by omega, by simp [List.getD_eq_getElem?_getD], ?_⟩
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
                    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]; exact hJnew_max
              · intro j hj; rw [htr1] at hj ⊢; simp only [List.length_append, List.length_singleton] at hj
                by_cases hlt : j < trC.length
                · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
                  by_cases hlt0 : j < tr.length
                  · have hkj : lineqMaxAbs (trC.getD j (.zero n)) Kall := by
                      rw [cpRun_prefix_getD tr comb.1 hlt0]; exact hK j hlt0
                    simpa only [List.getD_eq_getElem?_getD] using hkj
                  · have hm := hmax_c j (by omega) hlt
                    have hleK : max 1 B.length * D * Mt ≤ Kall := Nat.mul_le_mul
                      (Nat.mul_le_mul (by omega) hD_le_Dmax) (Nat.le_trans hMt_le_Mt1 hMt1_le_Mmax)
                    have hm' : lineqMaxAbs (trC[j]?.getD (.zero n)) (max 1 B.length * D * Mt) := by
                      simpa only [List.getD_eq_getElem?_getD] using hm
                    exact ⟨fun v => Nat.le_trans (hm'.1 v) hleK, Nat.le_trans hm'.2 hleK⟩
                · have hEq : j = trC.length := (by omega); subst hEq
                  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
                    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
                  exact ⟨fun v => Nat.le_trans (hJnew_max.1 v) hMt1_le_Kall, Nat.le_trans hJnew_max.2 hMt1_le_Kall⟩
              · intro s' hs'; dsimp only [newSteps₁] at hs'
                rcases List.mem_append.mp hs' with h12 | h3
                · rcases List.mem_append.mp h12 with h1 | h2
                  · exact hpar s' h1
                  · have hpc := hpar_c s' h2
                    cases s' with
                    | scale c _ => exact Nat.le_trans hpc hD_le_Dmax
                    | div d' _ => exact Nat.le_trans hpc hD_le_Dmax
                    | _ => trivial
                · rcases List.mem_singleton.mp h3 with rfl; exact hD_le_Dmax
              · intro idx hidx; simp only [List.length_append, List.length_singleton] at hidx
                by_cases hlt : idx < origPrev.length
                · obtain ⟨hrc, hrr⟩ := hrep idx hlt
                  rw [show (origPrev ++ [CPStep.ineq origPrev (.div d i)]).getD idx (.zero n) =
                    origPrev.getD idx (.zero n) by
                    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]]
                  have hs : ∀ f : CPLineq n → Int,
                      ∑ r : Fin B₁.length, (μ₁ idx r.val : Int) * f (B₁.getD r.val (.zero n)) =
                      ∑ r : Fin B.length, (μ idx r.val : Int) * f (B.getD r.val (.zero n)) := fun f => by
                    rw [sum_fin_append_split B Jnew (μ₁ idx) f]
                    simp only [μ₁, hlt, Nat.lt_irrefl, ↓reduceIte, Nat.cast_zero, zero_mul, add_zero]
                    exact Finset.sum_congr rfl fun r _ => by simp [r.isLt]
                  exact ⟨fun v => (hrc v).trans (hs (fun l => l.coeffs v)).symm,
                    le_trans hrr (le_of_eq (hs (fun l => l.rhs)).symm)⟩
                · have hEq : idx = origPrev.length := (by omega); subst hEq
                  rw [show (origPrev ++ [CPStep.ineq origPrev (.div d i)]).getD origPrev.length (.zero n) =
                    (origPrev.getD i (.zero n)).div d by simp [List.getD_eq_getElem?_getD, CPStep.ineq]]
                  have hs : ∀ f : CPLineq n → Int,
                      ∑ r : Fin B₁.length, (μ₁ origPrev.length r.val : Int) * f (B₁.getD r.val (.zero n)) =
                      (∑ r : Fin B.length, (qMul r : Int) * f (B.getD r.val (.zero n))) + f Jnew := fun f => by
                    rw [sum_fin_append_split B Jnew (μ₁ origPrev.length) f]
                    simp only [μ₁, Nat.lt_irrefl, ↓reduceIte, ↓reduceDIte, Nat.cast_one, one_mul]
                    congr 1; exact Finset.sum_congr rfl fun r _ => by simp [r.isLt]
                  refine ⟨fun v => ?_, ?_⟩
                  · rw [hs (fun l => l.coeffs v), hJnew_coeffs v]; dsimp only [CPLineq.div]
                    have hdeq : (origPrev.getD i (.zero n)).coeffs v =
                        (d : Int) * (∑ r : Fin B.length, (qMul r : Int) * cMat r v) +
                          (∑ r : Fin B.length, (rem r : Int) * cMat r v) := by
                      rw [hci v, Finset.mul_sum, ← Finset.sum_add_distrib]
                      exact Finset.sum_congr rfl fun r _ => by rw [hsplit r]; dsimp only [cMat]; ring
                    rw [hdeq, Int.mul_add_ediv_left _ _ (by omega)]
                  · rw [hs (fun l => l.rhs)]; dsimp only [CPLineq.div]
                    have hle_rhs : (origPrev.getD i (.zero n)).rhs ≤
                        (d : Int) * (∑ r : Fin B.length, (qMul r : Int) * bVec r) +
                          (∑ r : Fin B.length, (rem r : Int) * bVec r) :=
                      le_trans hri (le_of_eq (by
                        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                        exact Finset.sum_congr rfl fun r _ => by rw [hsplit r]; ring))
                    calc ceilDiv (origPrev.getD i (.zero n)).rhs d
                        ≤ ceilDiv ((d : Int) * (∑ r : Fin B.length, (qMul r : Int) * bVec r) +
                            (∑ r : Fin B.length, (rem r : Int) * bVec r)) d := ceilDiv_mono hd_pos hle_rhs
                      _ = (∑ r : Fin B.length, (qMul r : Int) * bVec r) +
                            ceilDiv (∑ r : Fin B.length, (rem r : Int) * bVec r) d :=
                          ceilDiv_mul_add_left _ _ hd_pos
                      _ ≤ (∑ r : Fin B.length, (qMul r : Int) * bVec r) + Jnew.rhs :=
                          Int.add_le_add_left hJnew_rhs _
        obtain ⟨newSteps₁, B₁, baseIdx₁, μ₁, hval₁, hlen₁, hBlen₁, hBne₁, hB₁, hK₁, hpar₁, hrep₁⟩ := hone
        have hrec := ih (origPrev ++ [CPStep.ineq origPrev s]) (t + 1) (by omega) hv_rest
          newSteps₁ B₁ baseIdx₁ μ₁ hval₁ hlen₁ hBlen₁ (fun _ => hBne₁) hB₁ hK₁ hpar₁ hrep₁
        rwa [show t + 1 + rest.length = t + (rest.length + 1) by omega] at hrec
  obtain ⟨newSteps, B, baseIdx, μ, hval, hlen, hBlen, hBne, hB, hK, hpar, hrep⟩ :=
    hstep_ind π.steps [] 0 (by simp [L]) π.valid [] [] (fun _ => 0) (fun _ _ => 0)
      rfl (by simp) (by simp) (by simp) (fun _ h => by cases h) (fun _ h => by cases h)
      (fun _ h => by cases h) (fun _ h => by cases h)
  have hrun_len : (cpRun [] π.steps).length = L := by rw [cpRun_length]; simp [L]
  have hL_pos : 0 < L := by cases hne : π.steps with | nil => exact absurd hne π.nonempty | cons _ _ => simp [L, hne]
  have hBpos : 0 < B.length := hBne (by omega)
  let lastIdx : Nat := L - 1
  obtain ⟨hlast_c, hlast_r⟩ := hrep lastIdx (by omega)
  have hcontra := π.last_contra
  simp only [CPLineq.isContradiction, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at hcontra
  obtain ⟨hcz, hr1⟩ := hcontra
  have hzero_sum : ∀ v : Fin n,
      ∑ r : Fin B.length, (μ lastIdx r.val : Int) * (B.getD r.val (.zero n)).coeffs v = 0 := fun v => by
    rw [← hlast_c v]; exact hcz v (List.mem_finRange v)
  have hpos_sum : 1 ≤ ∑ r : Fin B.length, (μ lastIdx r.val : Int) * (B.getD r.val (.zero n)).rhs :=
    le_trans hr1 hlast_r
  obtain ⟨pFin, hp_le, hp_zero, hp_pos⟩ :=
    cramer_small_contra_multipliers
      (fun (r : Fin B.length) v => (B.getD r.val (.zero n)).coeffs v)
      (fun (r : Fin B.length) => (B.getD r.val (.zero n)).rhs) Mmax hMmax_pos
      (fun r v => by simpa only [Nat.zero_add, Mmax] using (hB r.val r.isLt).2.2.1 v)
      (fun r => by simpa only [Nat.zero_add, Mmax] using (hB r.val r.isLt).2.2.2)
      (fun r => μ lastIdx r.val) hzero_sum hpos_sum
  let pNat : Nat → Nat := fun r => if hr : r < B.length then pFin ⟨r, hr⟩ else 0
  let tr := cpRun [] newSteps
  let finalComb := emitLinCombAux (n := n) baseIdx pNat B.length tr.length
  have hfc := emitLinCombAux_spec cnf B baseIdx pNat Mmax Dmax hBpos
    (fun r hr => by simpa only [Nat.zero_add, Mmax] using (hB r hr).2.2)
    (fun r hr => by simpa only [pNat, hr, ↓reduceDIte] using hp_le ⟨r, hr⟩)
    tr (fun r hr => ⟨(hB r hr).1, (hB r hr).2.1⟩) B.length (Nat.le_refl _)
  dsimp only at hfc
  obtain ⟨hval_f, hlen_f, hacc_f, _, hcoeff_f, hrhs_f, hmax_f, hpar_f⟩ := hfc
  let finalSteps := newSteps ++ finalComb.1
  have htrF_eq : cpRun [] finalSteps = cpRun tr finalComb.1 := by dsimp only [finalSteps, tr]; rw [cpRun_append]
  have htrF_len : (cpRun [] finalSteps).length = tr.length + finalComb.1.length := by rw [htrF_eq, cpRun_length]
  have hfinal_contra :
      ((cpRun [] finalSteps).getD (finalSteps.length - 1) (.zero n)).isContradiction = true := by
    have htr_l : tr.length = newSteps.length := by dsimp only [tr]; rw [cpRun_length]; simp
    have hidx_eq : finalSteps.length - 1 = finalComb.2 := by
      dsimp only [finalSteps, finalComb]; rw [List.length_append, hacc_f]; omega
    rw [hidx_eq, htrF_eq]
    simp only [CPLineq.isContradiction, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨fun v _ => ?_, ?_⟩
    · have heq : ∑ r : Fin B.length, (pNat r.val : Int) * (B.getD r.val (.zero n)).coeffs v =
          ∑ r : Fin B.length, (pFin r : Int) * (B.getD r.val (.zero n)).coeffs v :=
        Finset.sum_congr rfl fun r _ => by simp [pNat, r.isLt]
      rw [hcoeff_f v, heq]; exact hp_zero v
    · have heq : ∑ r : Fin B.length, (pNat r.val : Int) * (B.getD r.val (.zero n)).rhs =
          ∑ r : Fin B.length, (pFin r : Int) * (B.getD r.val (.zero n)).rhs :=
        Finset.sum_congr rfl fun r _ => by simp [pNat, r.isLt]
      rw [hrhs_f, heq]; exact hp_pos
  have hne_final : finalSteps ≠ [] := by
    intro h; have := congrArg List.length h
    dsimp only [finalSteps, finalComb] at this
    rw [List.length_append, hlen_f] at this
    simp only [List.length_nil] at this; omega
  let π' : CPProof cnf := ⟨finalSteps, by rw [cpStepsValid_append, hval, Bool.true_and]; exact hval_f,
    hne_final, hfinal_contra⟩
  have hlen_π' : π'.steps.length ≤ 4 * Z ^ 2 := by
    have hlen' : newSteps.length ≤ (2 * L + 2) * L := by simpa only [Nat.zero_add] using hlen
    have hBlen' : B.length ≤ L := by simpa only [Nat.zero_add] using hBlen
    have h1 : finalSteps.length ≤ (2 * L + 2) * L + (2 * L + 1) := by
      dsimp only [finalSteps]; rw [List.length_append, hlen_f]; omega
    have hLZ : L + 1 ≤ Z := by dsimp only [Z]; omega
    calc finalSteps.length ≤ (2 * L + 2) * L + (2 * L + 1) := h1
      _ ≤ 4 * (L + 1) ^ 2 := by rw [Nat.pow_two]; nlinarith
      _ ≤ 4 * Z ^ 2 := Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hLZ 2)
  have htrF_max : ∀ j, j < (cpRun [] finalSteps).length →
      lineqMaxAbs ((cpRun [] finalSteps).getD j (.zero n)) Kall := fun j hj => by
    rw [htrF_eq] at hj ⊢
    by_cases hlt : j < tr.length
    · rw [cpRun_prefix_getD tr finalComb.1 hlt]; exact hK j hlt
    · have hm := hmax_f j (by omega) hj
      have hBlen' : B.length ≤ L := by simpa only [Nat.zero_add] using hBlen
      have hleK : max 1 B.length * Dmax * Mmax ≤ Kall :=
        Nat.mul_le_mul_right Mmax (Nat.mul_le_mul_right Dmax (by omega))
      exact ⟨fun v => Nat.le_trans (hm.1 v) hleK, Nat.le_trans hm.2 hleK⟩
  have hparF : ∀ s ∈ finalSteps, cpStepParamLe (Kall) s := by
    have hDleK : Dmax ≤ Kall := by
      simpa using Nat.mul_le_mul (Nat.mul_le_mul_right Dmax (show 1 ≤ L + 1 by omega)) hMmax_pos
    intro s hs; rcases List.mem_append.mp hs with h1 | h2
    · have hp := hpar s h1
      cases s with
      | scale _ _ => exact Nat.le_trans hp hDleK
      | div _ _ => exact Nat.le_trans hp hDleK
      | _ => trivial
    · have hp := hpar_f s h2
      cases s with
      | scale _ _ => exact Nat.le_trans hp hDleK
      | div _ _ => exact Nat.le_trans hp hDleK
      | _ => trivial
  have hbit_bound : cpProofBitSize π' ≤ 200 * Z ^ 6 := by
    have hstep_b := cpStepsBitSizeAux_le_of_bound Kall finalSteps [] htrF_max hparF
    have hZ2_ge4 : 4 ≤ Z ^ 2 := Nat.pow_le_pow_left hZ 2
    have hZ3_ge8 : 8 ≤ Z ^ 3 := Nat.pow_le_pow_left hZ 3
    have hZ_le_Z2 : Z ≤ Z ^ 2 :=
      Nat.le_trans (by rw [Nat.pow_one]) (Nat.pow_le_pow_right (by omega) (by decide : 1 ≤ 2))
    have hZ2_le_Z3 : Z ^ 2 ≤ Z ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
    have hbl_Mmax : natBitLen Mmax ≤ 4 * Z ^ 2 := by
      have h1 : natBitLen Mmax ≤ natBitLen ((L + 1) ^ L) + natBitLen M₀ := natBitLen_mul_le ((L + 1) ^ L) M₀
      have h2 := natBitLen_pow_le (L + 1) L
      have h3 : natBitLen (L + 1) ≤ Z := Nat.le_trans (natBitLen_le_succ (L + 1)) (by dsimp only [Z]; omega)
      have h4 : natBitLen M₀ ≤ Z + 1 := Nat.le_trans (natBitLen_le_succ M₀) (by dsimp only [M₀, Z]; omega)
      have h5 : L * natBitLen (L + 1) ≤ Z ^ 2 := by
        calc L * natBitLen (L + 1) ≤ Z * Z := Nat.mul_le_mul (by dsimp only [Z]; omega) h3
          _ = Z ^ 2 := (Nat.pow_two Z).symm
      omega
    have hbl_Dmax : natBitLen Dmax ≤ 8 * Z ^ 3 := by
      have h1 : natBitLen Dmax ≤ natBitLen ((n + 2) ^ (n + 1)) + natBitLen (Mmax ^ (n + 1)) :=
        natBitLen_mul_le ((n + 2) ^ (n + 1)) (Mmax ^ (n + 1))
      have h2 := natBitLen_pow_le (n + 2) (n + 1); have h3 := natBitLen_pow_le Mmax (n + 1)
      have hn1 : n + 1 ≤ Z := by dsimp only [Z]; omega
      have hbl_n2 : natBitLen (n + 2) ≤ Z + 1 := Nat.le_trans (natBitLen_le_succ (n + 2)) (by dsimp only [Z]; omega)
      have h4 : (n + 1) * natBitLen (n + 2) ≤ 2 * Z ^ 2 := by
        calc (n + 1) * natBitLen (n + 2) ≤ Z * (2 * Z) := Nat.mul_le_mul hn1 (by omega)
          _ = 2 * Z ^ 2 := by rw [Nat.pow_two]; ring
      have h5 : (n + 1) * natBitLen Mmax ≤ 4 * Z ^ 3 := by
        calc (n + 1) * natBitLen Mmax ≤ Z * (4 * Z ^ 2) := Nat.mul_le_mul hn1 hbl_Mmax
          _ = 4 * Z ^ 3 := by rw [show (3 : Nat) = 2 + 1 from rfl, Nat.pow_succ']; ring
      omega
    have hbl_Kall : natBitLen Kall + 1 ≤ 15 * Z ^ 3 := by
      have h1 : natBitLen Kall ≤ natBitLen ((L + 1) * Dmax) + natBitLen Mmax :=
        natBitLen_mul_le ((L + 1) * Dmax) Mmax
      have h2 := natBitLen_mul_le (L + 1) Dmax
      have h3 : natBitLen (L + 1) ≤ Z := Nat.le_trans (natBitLen_le_succ (L + 1)) (by dsimp only [Z]; omega)
      omega
    calc cpProofBitSize π'
        ≤ finalSteps.length * (3 * (n + 2) * (natBitLen Kall + 1)) := hstep_b
      _ ≤ (4 * Z ^ 2) * (3 * Z * (15 * Z ^ 3)) :=
          Nat.mul_le_mul hlen_π' (Nat.mul_le_mul (Nat.mul_le_mul_left 3 (by dsimp only [Z]; omega)) hbl_Kall)
      _ = 180 * Z ^ 6 := by
          have : Z ^ 2 * (Z * Z ^ 3) = Z ^ 6 := by rw [← Nat.pow_succ', ← Nat.pow_add]
          calc (4 * Z ^ 2) * (3 * Z * (15 * Z ^ 3)) = 180 * (Z ^ 2 * (Z * Z ^ 3)) := by ring
            _ = 180 * Z ^ 6 := by rw [this]
      _ ≤ 200 * Z ^ 6 := Nat.mul_le_mul_right (Z ^ 6) (by decide)
  exact ⟨π', hlen_π', hbit_bound⟩

/-- **Unconditional Bit-Size `p`-Simulation of Line-Count Cutting Planes
(`cpBit_p_simulates_cpLine`):**
Binary bit-size Cutting Planes polynomially simulates pure line-count Cutting Planes via
`cp_coeff_normal_form`. -/
theorem cpBit_p_simulates_cpLine : PSimulates bitCuttingPlanesSystem cuttingPlanesSystem := by
  refine ⟨200, 6, fun {n cnf} π => ?_⟩
  obtain ⟨π', _, hbit⟩ := cp_coeff_normal_form π; exact ⟨π', hbit⟩

/-- **Unconditional Polynomial Equivalence Between Line-Count and Binary Bit-Size Cutting Planes
(`cp_p_equiv_bitCP`):** `Bit-CP ≡_p Line-CP`. -/
theorem cp_p_equiv_bitCP :
    PSimulates bitCuttingPlanesSystem cuttingPlanesSystem ∧
    PSimulates cuttingPlanesSystem bitCuttingPlanesSystem := by
  refine ⟨cpBit_p_simulates_cpLine, ⟨1, 1, fun {n cnf} π => ⟨π, ?_⟩⟩⟩
  have hle : π.steps.length ≤ cpProofBitSize π := by
    have hgen : ∀ (ss : List (CPStep n)) (prev : List (CPLineq n)), ss.length ≤ cpStepsBitSizeAux prev ss := by
      intro ss; induction ss with
      | nil => intro _; simp [cpStepsBitSizeAux]
      | cons s ss ih =>
          intro prev; simp only [List.length_cons, cpStepsBitSizeAux]
          have h1 : 1 ≤ cpStepBitSize prev s := by cases s <;> simp only [cpStepBitSize] <;> omega
          have h2 := ih (prev ++ [CPStep.ineq prev s]); omega
    exact hgen π.steps []
  show π.steps.length ≤ 1 * (cpProofBitSize π + cnfSize cnf + n + 2) ^ 1
  rw [Nat.one_mul, Nat.pow_one]; omega

/-- **Unconditional Pure Line-Count Fixed-Divisor `p`-Simulation (`cpFixedDivLine_p_simulates_cpLine`):**
For every fixed integer `q ≥ 2`, `CP_q` polynomially simulates full arbitrary-divisor `CP` in
**pure line count** (composing `cp_coeff_normal_form` with `cpFixedDivLine_p_simulates_cpBit`). -/
theorem cpFixedDivLine_p_simulates_cpLine {q : Nat} (hq : 2 ≤ q) :
    PSimulates (cpFixedDivLineSystem q) cuttingPlanesSystem :=
  PNP.TC0Frege.PSimulates.trans (cpFixedDivLine_p_simulates_cpBit hq) cpBit_p_simulates_cpLine

/-- **Unconditional Pure Line-Count Fixed-Divisor Equivalence (`cp_p_equiv_cpFixedDiv_line`):**
For every fixed integer `q ≥ 2`, `CP_q ≡_p CP` in pure line count. -/
theorem cp_p_equiv_cpFixedDiv_line {q : Nat} (hq : 2 ≤ q) :
    PSimulates (cpFixedDivLineSystem q) cuttingPlanesSystem ∧
    PSimulates cuttingPlanesSystem (cpFixedDivLineSystem q) :=
  ⟨cpFixedDivLine_p_simulates_cpLine hq, cpLine_p_simulates_cpFixedDivLine q⟩

/-- **Unconditional Pure Line-Count Binary-Division Equivalence (`cp2_p_equiv_cp_line`):**
`CP_2 ≡_p CP` in pure line count. -/
theorem cp2_p_equiv_cp_line :
    PSimulates cp2LineSystem cuttingPlanesSystem ∧
    PSimulates cuttingPlanesSystem cp2LineSystem :=
  cp_p_equiv_cpFixedDiv_line (by decide : 2 ≤ 2)

/-- **Unconditional Line-Count All-Divisor Collapse (`cpFixedDivLine_all_divisor_collapse`):**
For all fixed integers `q₁, q₂ ≥ 2`, `CP_{q₁} ≡_p CP_{q₂}` in pure line count. -/
theorem cpFixedDivLine_all_divisor_collapse {q₁ q₂ : Nat} (hq₁ : 2 ≤ q₁) (hq₂ : 2 ≤ q₂) :
    PSimulates (cpFixedDivLineSystem q₁) (cpFixedDivLineSystem q₂) ∧
    PSimulates (cpFixedDivLineSystem q₂) (cpFixedDivLineSystem q₁) :=
  ⟨PNP.TC0Frege.PSimulates.trans (cpFixedDivLine_p_simulates_cpLine hq₁) (cpLine_p_simulates_cpFixedDivLine q₂),
   PNP.TC0Frege.PSimulates.trans (cpFixedDivLine_p_simulates_cpLine hq₂) (cpLine_p_simulates_cpFixedDivLine q₁)⟩

/-! ## Section 2: Polynomial-Size `CP` & `CP_2` Proofs of Undirected `s-t` Connectivity -/

/-- Total number of propositional variables in `undirSTConnPathCutCNF n L`:
`n²` edge variables, `(L + 1) * n` path-position variables, and `n` cut-membership variables. -/
def stVarCount (n L : Nat) : Nat := n * n + (L + 1) * n + n

/-- Edge variable `e(u, v) : Fin (stVarCount n L)` aligned with `STConnMonotoneKWGameCore.stEdgeIdx`. -/
def stEdgeVar (n L : Nat) (u v : Fin n) : Fin (stVarCount n L) :=
  ⟨(stEdgeIdx n u v).val, by
    have h := (stEdgeIdx n u v).isLt
    dsimp only [stVarCount]; omega⟩

/-- Path-position variable `p(k, v) : Fin (stVarCount n L)` asserting the walk is at vertex `v` at
step `k`. -/
def stPathVar (n L : Nat) (k : Fin (L + 1)) (v : Fin n) : Fin (stVarCount n L) :=
  ⟨n * n + k.val * n + v.val, by
    have hk : k.val * n + v.val < (k.val + 1) * n := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have hk2 : (k.val + 1) * n ≤ (L + 1) * n := Nat.mul_le_mul_right n k.isLt
    dsimp only [stVarCount]; omega⟩

/-- Cut-membership variable `c(v) : Fin (stVarCount n L)` asserting vertex `v` lies on the `s`-side
of an `s-t` cut. -/
def stCutVar (n L : Nat) (v : Fin n) : Fin (stVarCount n L) :=
  ⟨n * n + (L + 1) * n + v.val, by dsimp only [stVarCount]; omega⟩

private theorem stEdgeVar_ne_stPathVar {n L : Nat} (u v w : Fin n) (k : Fin (L + 1)) :
    stEdgeVar n L u v ≠ stPathVar n L k w := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [stEdgeVar, stPathVar] at hv
  have hlt := (stEdgeIdx n u v).isLt
  omega

private theorem stEdgeVar_ne_stCutVar {n L : Nat} (u v w : Fin n) :
    stEdgeVar n L u v ≠ stCutVar n L w := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [stEdgeVar, stCutVar] at hv
  have hlt := (stEdgeIdx n u v).isLt
  omega

private theorem stPathVar_ne_stCutVar {n L : Nat} (k : Fin (L + 1)) (u v : Fin n) :
    stPathVar n L k u ≠ stCutVar n L v := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [stPathVar, stCutVar] at hv
  have hk : k.val * n + u.val < (k.val + 1) * n := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hk2 : (k.val + 1) * n ≤ (L + 1) * n := Nat.mul_le_mul_right n k.isLt
  omega

private theorem stEdgeVar_inj {n L : Nat} {u₁ v₁ u₂ v₂ : Fin n}
    (h : stEdgeVar n L u₁ v₁ = stEdgeVar n L u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  have hv : (stEdgeIdx n u₁ v₁).val = (stEdgeIdx n u₂ v₂).val := by
    have hval := congrArg Fin.val h; simpa only [stEdgeVar] using hval
  exact stEdgeIdx_inj (Fin.ext hv)

private theorem stPathVar_inj {n L : Nat} {k₁ k₂ : Fin (L + 1)} {u₁ u₂ : Fin n}
    (h : stPathVar n L k₁ u₁ = stPathVar n L k₂ u₂) : k₁ = k₂ ∧ u₁ = u₂ := by
  have hv := congrArg Fin.val h
  dsimp only [stPathVar] at hv
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) u₁.isLt
  have hsum : k₁.val * n + u₁.val = k₂.val * n + u₂.val := by omega
  have h1 : (k₁.val * n + u₁.val) / n = k₁.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt u₁.isLt, Nat.add_zero]
  have h2 : (k₂.val * n + u₂.val) / n = k₂.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt u₂.isLt, Nat.add_zero]
  have hk : k₁.val = k₂.val := by rw [← h1, hsum, h2]
  have hu : u₁.val = u₂.val := by rw [hk] at hsum; omega
  exact ⟨Fin.ext hk, Fin.ext hu⟩

private theorem stCutVar_inj {n L : Nat} {u v : Fin n}
    (h : stCutVar n L u = stCutVar n L v) : u = v := by
  have hv := congrArg Fin.val h
  dsimp only [stCutVar] at hv
  exact Fin.ext (by omega)

/-- Start-of-path clause `p(0, s)`. -/
def clPathStart (n L : Nat) (hn : 2 ≤ n) : Clause (stVarCount n L) :=
  [⟨stPathVar n L ⟨0, Nat.zero_lt_succ L⟩ (stSource n hn), true⟩]

/-- End-of-path clause `p(L, t)`. -/
def clPathEnd (n L : Nat) (hn : 2 ≤ n) : Clause (stVarCount n L) :=
  [⟨stPathVar n L ⟨L, Nat.lt_succ_self L⟩ (stSink n hn), true⟩]

/-- Initial uniqueness clause `¬p(0, s) ∨ ¬p(0, v)` for `v ≠ s`. -/
def clPathUnique0 (n L : Nat) (hn : 2 ≤ n) (v : Fin n) : Clause (stVarCount n L) :=
  [⟨stPathVar n L ⟨0, Nat.zero_lt_succ L⟩ (stSource n hn), false⟩,
   ⟨stPathVar n L ⟨0, Nat.zero_lt_succ L⟩ v, false⟩]

/-- Step-existence clause `⋁_v p(k, v)` asserting the walk occupies at least one vertex at step `k`. -/
def clPathExist (n L : Nat) (k : Fin (L + 1)) : Clause (stVarCount n L) :=
  (List.finRange n).map (fun v => ⟨stPathVar n L k v, true⟩)

/-- Undirected transition clause `¬p(k, u) ∨ ¬p(k + 1, v) ∨ e(u, v) ∨ e(v, u)` (`u ≠ v`). -/
def clPathEdge (n L : Nat) (k : Fin L) (u v : Fin n) : Clause (stVarCount n L) :=
  [⟨stPathVar n L k.castSucc u, false⟩,
   ⟨stPathVar n L k.succ v, false⟩,
   ⟨stEdgeVar n L u v, true⟩,
   ⟨stEdgeVar n L v u, true⟩]

/-- Cut source clause `c(s)`. -/
def clCutStart (n L : Nat) (hn : 2 ≤ n) : Clause (stVarCount n L) :=
  [⟨stCutVar n L (stSource n hn), true⟩]

/-- Cut sink clause `¬c(t)`. -/
def clCutEnd (n L : Nat) (hn : 2 ≤ n) : Clause (stVarCount n L) :=
  [⟨stCutVar n L (stSink n hn), false⟩]

/-- Forward cut-edge clause `¬c(u) ∨ c(v) ∨ ¬e(u, v)`. -/
def clCutEdgeFwd (n L : Nat) (u v : Fin n) : Clause (stVarCount n L) :=
  [⟨stCutVar n L u, false⟩, ⟨stCutVar n L v, true⟩, ⟨stEdgeVar n L u v, false⟩]

/-- Reverse cut-edge clause `¬c(u) ∨ c(v) ∨ ¬e(v, u)`. -/
def clCutEdgeRev (n L : Nat) (u v : Fin n) : Clause (stVarCount n L) :=
  [⟨stCutVar n L u, false⟩, ⟨stCutVar n L v, true⟩, ⟨stEdgeVar n L v u, false⟩]

/-- Path-witness half of the undirected `s-t` connectivity path–cut CNF. -/
def undirSTConnPathClauses (n L : Nat) (hn : 2 ≤ n) : CNF (stVarCount n L) :=
  [clPathStart n L hn, clPathEnd n L hn] ++
  ((List.finRange n).filter (fun v => decide (v ≠ stSource n hn))).map (clPathUnique0 n L hn) ++
  (List.finRange (L + 1)).map (clPathExist n L) ++
  (List.finRange L).flatMap (fun k =>
    (List.finRange n).flatMap (fun u =>
      ((List.finRange n).filter (fun v => decide (u ≠ v))).map (clPathEdge n L k u)))

/-- Cut-witness half of the undirected `s-t` connectivity path–cut CNF. -/
def undirSTConnCutClauses (n L : Nat) (hn : 2 ≤ n) : CNF (stVarCount n L) :=
  [clCutStart n L hn, clCutEnd n L hn] ++
  (List.finRange n).flatMap (fun u =>
    ((List.finRange n).filter (fun v => decide (u ≠ v))).map (clCutEdgeFwd n L u)) ++
  (List.finRange n).flatMap (fun u =>
    ((List.finRange n).filter (fun v => decide (u ≠ v))).map (clCutEdgeRev n L u))

/-- **Undirected `s-t` Connectivity Path–Cut Contradiction CNF (`undirSTConnPathCutCNF n L hn`):**
Conjoins the length-`L` undirected `s-t` path clauses with the undirected `s-t` cut clauses on the
shared edge variables `e(u, v)`. -/
def undirSTConnPathCutCNF (n L : Nat) (hn : 2 ≤ n) : CNF (stVarCount n L) :=
  undirSTConnPathClauses n L hn ++ undirSTConnCutClauses n L hn

private theorem mem_undirSTConnPathCutCNF_start {n L : Nat} (hn : 2 ≤ n) :
    clPathStart n L hn ∈ undirSTConnPathCutCNF n L hn := by
  simp [undirSTConnPathCutCNF, undirSTConnPathClauses]

private theorem mem_undirSTConnPathCutCNF_end {n L : Nat} (hn : 2 ≤ n) :
    clPathEnd n L hn ∈ undirSTConnPathCutCNF n L hn := by
  simp [undirSTConnPathCutCNF, undirSTConnPathClauses]

private theorem mem_undirSTConnPathCutCNF_unique0 {n L : Nat} (hn : 2 ≤ n) {v : Fin n}
    (hv : v ≠ stSource n hn) :
    clPathUnique0 n L hn v ∈ undirSTConnPathCutCNF n L hn := by
  simp only [undirSTConnPathCutCNF, undirSTConnPathClauses, List.mem_append, List.mem_map,
    List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and]
  exact Or.inl (Or.inl (Or.inl (Or.inr ⟨v, hv, rfl⟩)))

private theorem mem_undirSTConnPathCutCNF_exist {n L : Nat} (hn : 2 ≤ n) (k : Fin (L + 1)) :
    clPathExist n L k ∈ undirSTConnPathCutCNF n L hn := by
  simp only [undirSTConnPathCutCNF, undirSTConnPathClauses, List.mem_append, List.mem_map,
    List.mem_finRange, true_and]
  exact Or.inl (Or.inl (Or.inr ⟨k, rfl⟩))

private theorem mem_undirSTConnPathCutCNF_edge {n L : Nat} (hn : 2 ≤ n) (k : Fin L)
    {u v : Fin n} (huv : u ≠ v) :
    clPathEdge n L k u v ∈ undirSTConnPathCutCNF n L hn := by
  simp only [undirSTConnPathCutCNF, undirSTConnPathClauses, List.mem_append, List.mem_flatMap,
    List.mem_map, List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and]
  exact Or.inl (Or.inr ⟨k, u, v, huv, rfl⟩)

private theorem mem_undirSTConnPathCutCNF_cutStart {n L : Nat} (hn : 2 ≤ n) :
    clCutStart n L hn ∈ undirSTConnPathCutCNF n L hn := by
  simp [undirSTConnPathCutCNF, undirSTConnCutClauses]

private theorem mem_undirSTConnPathCutCNF_cutEnd {n L : Nat} (hn : 2 ≤ n) :
    clCutEnd n L hn ∈ undirSTConnPathCutCNF n L hn := by
  simp [undirSTConnPathCutCNF, undirSTConnCutClauses]

private theorem mem_undirSTConnPathCutCNF_cutFwd {n L : Nat} (hn : 2 ≤ n)
    {u v : Fin n} (huv : u ≠ v) :
    clCutEdgeFwd n L u v ∈ undirSTConnPathCutCNF n L hn := by
  simp only [undirSTConnPathCutCNF, undirSTConnCutClauses, List.mem_append, List.mem_flatMap,
    List.mem_map, List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and]
  exact Or.inr (Or.inl (Or.inr ⟨u, v, huv, rfl⟩))

private theorem mem_undirSTConnPathCutCNF_cutRev {n L : Nat} (hn : 2 ≤ n)
    {u v : Fin n} (huv : u ≠ v) :
    clCutEdgeRev n L u v ∈ undirSTConnPathCutCNF n L hn := by
  simp only [undirSTConnPathCutCNF, undirSTConnCutClauses, List.mem_append, List.mem_flatMap,
    List.mem_map, List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and]
  exact Or.inr (Or.inr ⟨u, v, huv, rfl⟩)

/-! ### Exact Semantic Bridge Between `undirSTConnPathCutCNF` and `undirSTConnFn` -/

private theorem walk_of_stConnBP_reachWithin {n : Nat} (hn : 2 ≤ n) (z : Assignment (n * n)) :
    ∀ (k : Nat) (u v : Fin n),
      (stConnBP n hn).reachWithin z k u v = true →
      ∃ p : Fin (k + 1) → Fin n,
        p ⟨0, Nat.zero_lt_succ k⟩ = u ∧
        p ⟨k, Nat.lt_succ_self k⟩ = v ∧
        ∀ i : Fin k, p i.castSucc = p i.succ ∨ z (stEdgeIdx n (p i.castSucc) (p i.succ)) = true := by
  intro k
  induction k with
  | zero =>
      intro u v hr
      dsimp only [MonoBP.reachWithin] at hr
      have heq : u = v := of_decide_eq_true hr
      subst heq
      exact ⟨fun _ => u, rfl, rfl, fun i => Fin.elim0 i⟩
  | succ k ih =>
      intro u v hr
      dsimp only [MonoBP.reachWithin] at hr
      rcases Bool.or_eq_true_iff.mp hr with hprev | hstep
      · obtain ⟨p, hp0, hpk, hpstep⟩ := ih u v hprev
        let p' : Fin (k + 2) → Fin n := Fin.snoc p v
        refine ⟨p', ?_, ?_, ?_⟩
        · have : (⟨0, Nat.zero_lt_succ (k + 1)⟩ : Fin (k + 2)) =
              (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)).castSucc := rfl
          rw [this]; simpa [p'] using hp0
        · exact Fin.snoc_last (α := fun _ => Fin n) v p
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · left
            have h1 : (Fin.last k).castSucc = (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).castSucc := rfl
            have h2 : (Fin.last k).succ = Fin.last (k + 1) := rfl
            rw [h1, h2]
            simp only [p', Fin.snoc_castSucc, Fin.snoc_last, hpk]
          · intro j
            have h2 : j.castSucc.succ = j.succ.castSucc := rfl
            rw [h2]
            simpa only [p', Fin.snoc_castSucc] using hpstep j
      · obtain ⟨w, _, hpair⟩ := List.any_eq_true.mp hstep
        obtain ⟨hruw, hedge⟩ := Bool.and_eq_true_iff.mp hpair
        obtain ⟨p, hp0, hpk, hpstep⟩ := ih u w hruw
        let p' : Fin (k + 2) → Fin n := Fin.snoc p v
        refine ⟨p', ?_, ?_, ?_⟩
        · have : (⟨0, Nat.zero_lt_succ (k + 1)⟩ : Fin (k + 2)) =
              (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)).castSucc := rfl
          rw [this]; simpa [p'] using hp0
        · exact Fin.snoc_last (α := fun _ => Fin n) v p
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · right
            have h1 : (Fin.last k).castSucc = (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)).castSucc := rfl
            have h2 : (Fin.last k).succ = Fin.last (k + 1) := rfl
            rw [h1, h2]
            simp only [p', Fin.snoc_castSucc, Fin.snoc_last, hpk]
            exact hedge
          · intro j
            have h2 : j.castSucc.succ = j.succ.castSucc := rfl
            rw [h2]
            simpa only [p', Fin.snoc_castSucc] using hpstep j

private theorem stConnBP_reachWithin_of_stutter_walk {n : Nat} (hn : 2 ≤ n) (z : Assignment (n * n)) :
    ∀ (k : Nat) (p : Fin (k + 1) → Fin n),
      (∀ i : Fin k, p i.castSucc = p i.succ ∨ z (stEdgeIdx n (p i.castSucc) (p i.succ)) = true) →
      (stConnBP n hn).reachWithin z k (p ⟨0, Nat.zero_lt_succ k⟩) (p ⟨k, Nat.lt_succ_self k⟩) = true := by
  intro k
  induction k with
  | zero =>
      intro p _
      simp only [MonoBP.reachWithin, decide_eq_true_eq]
      exact congrArg p (Fin.ext rfl)
  | succ k ih =>
      intro p hp
      let p' : Fin (k + 1) → Fin n := fun j => p j.castSucc
      have hrec := ih p' (fun i => hp i.castSucc)
      have hlast := hp ⟨k, Nat.lt_succ_self k⟩
      dsimp only [MonoBP.reachWithin]
      rcases hlast with heq | hedge
      · refine Bool.or_eq_true_iff.mpr (Or.inl ?_)
        have heq' : p' ⟨k, Nat.lt_succ_self k⟩ = p ⟨k + 1, Nat.lt_succ_self _⟩ := heq
        rw [← heq']; exact hrec
      · refine Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr
          ⟨p' ⟨k, Nat.lt_succ_self k⟩, List.mem_finRange _, Bool.and_eq_true_iff.mpr ⟨hrec, hedge⟩⟩))

private theorem stConnBP_reachWithin_succ_eq {n : Nat} (hn : 2 ≤ n) (z : Assignment (n * n))
    (u v : Fin n) (h : (stConnBP n hn).reachWithin z (n + 1) u v = true) :
    (stConnBP n hn).reachWithin z n u v = true := by
  -- Any length-(n + 1) stutter walk visits n + 2 indices in Fin n, so two indices repeat;
  -- splicing out the cycle strictly shortens the walk to length ≤ n.
  suffices hgen : ∀ (k : Nat) (u v : Fin n),
      (stConnBP n hn).reachWithin z k u v = true →
      (stConnBP n hn).reachWithin z n u v = true from hgen (n + 1) u v h
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro u v hr
      by_cases hk : k ≤ n
      · exact monoBP_reachWithin_step_mono (stConnBP n hn) z hk u v hr
      · obtain ⟨p, hp0, hpk, hpstep⟩ := walk_of_stConnBP_reachWithin hn z k u v hr
        have hcard : Fintype.card (Fin n) < Fintype.card (Fin (k + 1)) := by
          simp [Fintype.card_fin]; omega
        obtain ⟨a, b, hab_ne, hpab⟩ := Fintype.exists_ne_map_eq_of_card_lt p hcard
        have hab_lt : a.val < b.val ∨ b.val < a.val := by
          rcases Nat.lt_or_gt_of_ne (fun h => hab_ne (Fin.ext h)) with h1 | h2
          · exact Or.inl h1
          · exact Or.inr h2
        have hshort : ∀ (i j : Fin (k + 1)), i.val < j.val → p i = p j →
            (stConnBP n hn).reachWithin z n u v = true := by
          intro i j hij hpij
          let k' : Nat := k - (j.val - i.val)
          have hk'_lt : k' < k := by omega
          let q : Fin (k' + 1) → Fin n := fun t =>
            if ht : t.val ≤ i.val then p ⟨t.val, by omega⟩
            else p ⟨t.val + (j.val - i.val), by omega⟩
          have hq0 : q ⟨0, Nat.zero_lt_succ k'⟩ = u := by
            simp only [q, Nat.zero_le, ↓reduceDIte]; exact hp0
          have hqk' : q ⟨k', Nat.lt_succ_self k'⟩ = v := by
            dsimp only [q]
            split_ifs with hle
            · have heq_ij : k' = i.val ∧ j.val = k := by omega
              have hi_eq : (⟨k', by omega⟩ : Fin (k + 1)) = i := Fin.ext heq_ij.1
              have hj_eq : j = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext heq_ij.2
              rw [hi_eq, hpij, hj_eq, hpk]
            · have heq : k' + (j.val - i.val) = k := by omega
              have hfin : (⟨k' + (j.val - i.val), by omega⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ :=
                Fin.ext heq
              rw [hfin, hpk]
          have hqstep : ∀ t : Fin k',
              q t.castSucc = q t.succ ∨ z (stEdgeIdx n (q t.castSucc) (q t.succ)) = true := by
            intro t
            have htlt : t.val < k' := t.isLt
            dsimp only [q]
            by_cases h1 : t.val + 1 ≤ i.val
            · have h0 : t.val ≤ i.val := by omega
              simp only [Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceDIte]
              exact hpstep ⟨t.val, by omega⟩
            · by_cases h0 : t.val ≤ i.val
              · have hti : t.val = i.val := by omega
                simp only [Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceDIte]
                have hfin1 : (⟨t.val, by omega⟩ : Fin (k + 1)) = i := Fin.ext hti
                have hfin2 : (⟨t.val + 1 + (j.val - i.val), by omega⟩ : Fin (k + 1)) =
                    (⟨j.val, by omega⟩ : Fin k).succ := Fin.ext (by simp; omega)
                rw [hfin1, hpij, hfin2]
                exact hpstep ⟨j.val, by omega⟩
              · simp only [Fin.val_castSucc, Fin.val_succ, h0, h1, ↓reduceDIte]
                have hstep := hpstep ⟨t.val + (j.val - i.val), by omega⟩
                have hfin1 : (⟨t.val + (j.val - i.val), by omega⟩ : Fin k).castSucc =
                    ⟨t.val + (j.val - i.val), by omega⟩ := rfl
                have hfin2 : (⟨t.val + (j.val - i.val), by omega⟩ : Fin k).succ =
                    ⟨t.val + 1 + (j.val - i.val), by omega⟩ := Fin.ext (by simp; omega)
                rw [hfin1, hfin2] at hstep
                exact hstep
          have hr' := stConnBP_reachWithin_of_stutter_walk hn z k' q hqstep
          rw [hq0, hqk'] at hr'
          exact ih k' hk'_lt u v hr'
        rcases hab_lt with h1 | h2
        · exact hshort a b h1 hpab
        · exact hshort b a h2 hpab.symm

/-- **Semantic Bridge (Connected Case):** Whenever `undirSTConnFn n hn z = true`, the path half
`undirSTConnPathClauses n n hn` is satisfied by a total extension of `z` on the edge variables. -/
theorem undirSTConnPathCutCNF_path_sat_of_conn {n : Nat} (hn : 2 ≤ n) (z : Assignment (n * n))
    (hconn : undirSTConnFn n hn z = true) :
    ∃ a : Assignment (stVarCount n n),
      (∀ u v : Fin n, a (stEdgeVar n n u v) = z (stEdgeIdx n u v)) ∧
      CNF.eval (undirSTConnPathClauses n n hn) a = true := by
  obtain ⟨p, hp0, hpn, hpstep⟩ :=
    walk_of_stConnBP_reachWithin hn (symAssign n z) n (stSource n hn) (stSink n hn) hconn
  let a : Assignment (stVarCount n n) := fun idx =>
    if h1 : idx.val < n * n then z ⟨idx.val, h1⟩
    else if h2 : idx.val < n * n + (n + 1) * n then
      let off := idx.val - n * n
      let k : Fin (n + 1) := ⟨off / n, by
        have hpos : 0 < n := by omega
        exact (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)⟩
      decide ((p k).val = off % n)
    else false
  have ha_edge : ∀ u v : Fin n, a (stEdgeVar n n u v) = z (stEdgeIdx n u v) := by
    intro u v
    dsimp only [a, stEdgeVar]
    simp only [(stEdgeIdx n u v).isLt, ↓reduceDIte, Fin.eta]
  have ha_path : ∀ (k : Fin (n + 1)) (v : Fin n),
      a (stPathVar n n k v) = decide (p k = v) := by
    intro k v
    have hn_pos : 0 < n := by omega
    have hlt1 : ¬ (n * n + k.val * n + v.val < n * n) := by omega
    have hlt2 : n * n + k.val * n + v.val < n * n + (n + 1) * n := by
      have hk : k.val * n + v.val < (k.val + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; omega
      have hk2 : (k.val + 1) * n ≤ (n + 1) * n := Nat.mul_le_mul_right n k.isLt
      omega
    dsimp only [a, stPathVar]
    simp only [hlt1, hlt2, ↓reduceDIte]
    have hoff : n * n + k.val * n + v.val - n * n = k.val * n + v.val := by omega
    have hdiv : (k.val * n + v.val) / n = k.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt v.isLt, Nat.add_zero]
    have hmod : (k.val * n + v.val) % n = v.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
    simp only [hoff, hdiv, hmod, Fin.eta]
    by_cases h : p k = v
    · simp [h]
    · have hval : (p k).val ≠ v.val := fun hv => h (Fin.ext hv)
      simp [h, hval]
  refine ⟨a, ha_edge, (CNF.eval_eq_true_iff _ a).mpr fun c hc => ?_⟩
  simp only [undirSTConnPathClauses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_filter, List.mem_finRange, List.mem_flatMap, decide_eq_true_eq,
    true_and] at hc
  rcases hc with ((hse | ⟨v, hv, rfl⟩) | ⟨k, rfl⟩) | ⟨k, u, v, huv, rfl⟩
  · rcases hse with rfl | rfl
    · exact (Clause.eval_eq_true_iff _ a).mpr ⟨_, List.mem_cons_self, by
        have hp0' : p 0 = stSource n hn := hp0
        simp [Lit.eval, ha_path, hp0']⟩
    · exact (Clause.eval_eq_true_iff _ a).mpr ⟨_, List.mem_cons_self, by
        simp [Lit.eval, ha_path, hpn]⟩
  · refine (Clause.eval_eq_true_iff _ a).mpr ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
    have hne : p 0 ≠ v := by
      have hp0' : p 0 = stSource n hn := hp0
      rw [hp0']; exact hv.symm
    simp [Lit.eval, ha_path, hne]
  · refine (Clause.eval_eq_true_iff _ a).mpr ⟨⟨stPathVar n n k (p k), true⟩, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨p k, List.mem_finRange _, rfl⟩
    · simp [Lit.eval, ha_path]
  · by_cases hu : p k.castSucc = u
    · by_cases hv : p k.succ = v
      · rcases hpstep k with heq | hedge
        · exfalso; exact huv (hu.symm.trans (heq.trans hv))
        · rw [hu, hv, symAssign_stEdgeIdx] at hedge
          rcases Bool.or_eq_true_iff.mp hedge with h1 | h2
          · refine (Clause.eval_eq_true_iff _ a).mpr ⟨⟨stEdgeVar n n u v, true⟩, by simp [clPathEdge], ?_⟩
            simp [Lit.eval, ha_edge, h1]
          · refine (Clause.eval_eq_true_iff _ a).mpr ⟨⟨stEdgeVar n n v u, true⟩, by simp [clPathEdge], ?_⟩
            simp [Lit.eval, ha_edge, h2]
      · refine (Clause.eval_eq_true_iff _ a).mpr ⟨⟨stPathVar n n k.succ v, false⟩, by simp [clPathEdge], ?_⟩
        simp [Lit.eval, ha_path, hv]
    · refine (Clause.eval_eq_true_iff _ a).mpr ⟨⟨stPathVar n n k.castSucc u, false⟩, by simp [clPathEdge], ?_⟩
      simp [Lit.eval, ha_path, hu]

/-- **Semantic Bridge (Disconnected Case):** Whenever `undirSTConnFn n hn z = false`, the cut half
`undirSTConnCutClauses n L hn` is satisfied by a total extension of `z` on the edge variables. -/
theorem undirSTConnPathCutCNF_cut_sat_of_not_conn {n L : Nat} (hn : 2 ≤ n) (z : Assignment (n * n))
    (hdisc : undirSTConnFn n hn z = false) :
    ∃ a : Assignment (stVarCount n L),
      (∀ u v : Fin n, a (stEdgeVar n L u v) = z (stEdgeIdx n u v)) ∧
      CNF.eval (undirSTConnCutClauses n L hn) a = true := by
  let cut : Fin n → Bool := fun v =>
    (stConnBP n hn).reachWithin (symAssign n z) n (stSource n hn) v
  have hcut_s : cut (stSource n hn) = true := by
    have h0 : (stConnBP n hn).reachWithin (symAssign n z) 0 (stSource n hn) (stSource n hn) = true := by
      dsimp only [MonoBP.reachWithin, stConnBP]; exact decide_eq_true rfl
    exact monoBP_reachWithin_step_mono (stConnBP n hn) (symAssign n z) (Nat.zero_le n) _ _ h0
  have hcut_t : cut (stSink n hn) = false := hdisc
  have hcut_closed : ∀ u v : Fin n, symAssign n z (stEdgeIdx n u v) = true →
      cut u = true → cut v = true := by
    intro u v hedge hu
    apply stConnBP_reachWithin_succ_eq hn (symAssign n z) (stSource n hn) v
    dsimp only [MonoBP.reachWithin]
    exact Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr
      ⟨u, List.mem_finRange _, Bool.and_eq_true_iff.mpr ⟨hu, hedge⟩⟩))
  let a : Assignment (stVarCount n L) := fun idx =>
    if h1 : idx.val < n * n then z ⟨idx.val, h1⟩
    else if h2 : n * n + (L + 1) * n ≤ idx.val then
      cut ⟨idx.val - (n * n + (L + 1) * n), by
        have hlt := idx.isLt; dsimp only [stVarCount] at hlt; omega⟩
    else false
  have ha_edge : ∀ u v : Fin n, a (stEdgeVar n L u v) = z (stEdgeIdx n u v) := by
    intro u v
    dsimp only [a, stEdgeVar]
    simp only [(stEdgeIdx n u v).isLt, ↓reduceDIte, Fin.eta]
  have ha_cut : ∀ v : Fin n, a (stCutVar n L v) = cut v := by
    intro v
    dsimp only [a, stCutVar]
    have h1 : ¬ (n * n + (L + 1) * n + v.val < n * n) := by omega
    have h2 : n * n + (L + 1) * n ≤ n * n + (L + 1) * n + v.val := by omega
    simp only [h1, h2, ↓reduceDIte]
    congr 1; apply Fin.ext; simp
  refine ⟨a, ha_edge, (CNF.eval_eq_true_iff _ a).mpr fun c hc => ?_⟩
  simp only [undirSTConnCutClauses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange, decide_eq_true_eq,
    true_and] at hc
  rcases hc with (hse | ⟨u, v, _, rfl⟩) | ⟨u, v, _, rfl⟩
  · rcases hse with rfl | rfl
    · exact (Clause.eval_eq_true_iff _ a).mpr ⟨_, List.mem_cons_self, by
        simp [Lit.eval, ha_cut, hcut_s]⟩
    · exact (Clause.eval_eq_true_iff _ a).mpr ⟨_, List.mem_cons_self, by
        simp [Lit.eval, ha_cut, hcut_t]⟩
  · cases hcu : cut u with
    | false =>
        exact (Clause.eval_eq_true_iff _ a).mpr ⟨_, List.mem_cons_self, by
          simp [Lit.eval, ha_cut, hcu]⟩
    | true =>
        cases he : z (stEdgeIdx n u v) with
        | false =>
            exact (Clause.eval_eq_true_iff _ a).mpr ⟨⟨stEdgeVar n L u v, false⟩,
              by simp [clCutEdgeFwd], by simp [Lit.eval, ha_edge, he]⟩
        | true =>
            have hsym : symAssign n z (stEdgeIdx n u v) = true := by
              rw [symAssign_stEdgeIdx, he]; rfl
            have hcv := hcut_closed u v hsym hcu
            exact (Clause.eval_eq_true_iff _ a).mpr ⟨⟨stCutVar n L v, true⟩,
              by simp [clCutEdgeFwd], by simp [Lit.eval, ha_cut, hcv]⟩
  · cases hcu : cut u with
    | false =>
        exact (Clause.eval_eq_true_iff _ a).mpr ⟨_, List.mem_cons_self, by
          simp [Lit.eval, ha_cut, hcu]⟩
    | true =>
        cases he : z (stEdgeIdx n v u) with
        | false =>
            exact (Clause.eval_eq_true_iff _ a).mpr ⟨⟨stEdgeVar n L v u, false⟩,
              by simp [clCutEdgeRev], by simp [Lit.eval, ha_edge, he]⟩
        | true =>
            have hsym : symAssign n z (stEdgeIdx n u v) = true := by
              rw [symAssign_stEdgeIdx, he, Bool.or_true]
            have hcv := hcut_closed u v hsym hcu
            exact (Clause.eval_eq_true_iff _ a).mpr ⟨⟨stCutVar n L v, true⟩,
              by simp [clCutEdgeRev], by simp [Lit.eval, ha_cut, hcv]⟩

/-! ### Explicit `O(L * n²)` Cutting Planes Refutation of `undirSTConnPathCutCNF n L hn` -/

private def stIHIneq (n L : Nat) (k : Fin (L + 1)) (v : Fin n) : CPLineq (stVarCount n L) where
  coeffs := fun x =>
    (if x = stCutVar n L v then 1 else 0) + (if x = stPathVar n L k v then -1 else 0)
  rhs := 0

private def stPairIneq (n L : Nat) (k : Fin L) (u v : Fin n) : CPLineq (stVarCount n L) where
  coeffs := fun x =>
    (if x = stCutVar n L v then 1 else 0) +
    (if x = stPathVar n L k.castSucc u then -1 else 0) +
    (if x = stPathVar n L k.succ v then -1 else 0)
  rhs := -1

private theorem cpStep_ineq_axiomNonneg {N : Nat} (prev : List (CPLineq N)) (v : Fin N) :
    CPStep.ineq prev (.axiomNonneg v) = spBoxNonneg v := by
  apply cplineq_ext
  · intro x; simp only [CPStep.ineq, spBoxNonneg, beq_iff_eq]
  · rfl

private theorem cpStep_ineq_axiomUpper {N : Nat} (prev : List (CPLineq N)) (v : Fin N) :
    CPStep.ineq prev (.axiomUpper v) = spBoxUpper v := by
  apply cplineq_ext
  · intro x; simp only [CPStep.ineq, spBoxUpper, beq_iff_eq]
  · rfl

private theorem lineqMaxAbs_spBoxNonneg {N : Nat} (v : Fin N) :
    lineqMaxAbs (spBoxNonneg v) 1 :=
  ⟨fun x => by dsimp only [spBoxNonneg]; split_ifs <;> decide, by dsimp only [spBoxNonneg]; decide⟩

private theorem lineqMaxAbs_spBoxUpper {N : Nat} (v : Fin N) :
    lineqMaxAbs (spBoxUpper v) 1 :=
  ⟨fun x => by dsimp only [spBoxUpper]; split_ifs <;> decide, by dsimp only [spBoxUpper]; decide⟩

private theorem clauseToCPLineq_single_pos {N : Nat} (v : Fin N) :
    clauseToCPLineq [⟨v, true⟩] = ⟨fun x => if x = v then 1 else 0, 1⟩ := by
  apply cplineq_ext
  · intro x; simp only [clauseToCPLineq, intSum_cons, intSum_nil, add_zero, beq_iff_eq]
    by_cases h : x = v
    · subst h; simp
    · simp [h, Ne.symm h]
  · simp [clauseToCPLineq, intSum_cons, intSum_nil]

private theorem clauseToCPLineq_single_neg {N : Nat} (v : Fin N) :
    clauseToCPLineq [⟨v, false⟩] = ⟨fun x => if x = v then -1 else 0, 0⟩ := by
  apply cplineq_ext
  · intro x; simp only [clauseToCPLineq, intSum_cons, intSum_nil, add_zero, beq_iff_eq]
    by_cases h : x = v
    · subst h; simp
    · simp [h, Ne.symm h]
  · simp [clauseToCPLineq, intSum_cons, intSum_nil]

private theorem clauseToCPLineq_pair_neg {N : Nat} (u v : Fin N) :
    clauseToCPLineq [⟨u, false⟩, ⟨v, false⟩] =
      ⟨fun x => (if x = u then -1 else 0) + (if x = v then -1 else 0), -1⟩ := by
  apply cplineq_ext
  · intro x; simp only [clauseToCPLineq, intSum_cons, intSum_nil, add_zero, beq_iff_eq]
    by_cases h1 : x = u
    · subst h1; by_cases h2 : x = v
      · subst h2; simp
      · simp [h2, Ne.symm h2]
    · by_cases h2 : x = v
      · subst h2; simp [h1, Ne.symm h1]
      · simp [h1, h2, Ne.symm h1, Ne.symm h2]
  · simp [clauseToCPLineq, intSum_cons, intSum_nil]

private theorem clauseToCPLineq_cutEdge {N : Nat} (cu cv e : Fin N) :
    clauseToCPLineq [⟨cu, false⟩, ⟨cv, true⟩, ⟨e, false⟩] =
      ⟨fun x => (if x = cu then -1 else 0) + (if x = cv then 1 else 0) +
        (if x = e then -1 else 0), -1⟩ := by
  apply cplineq_ext
  · intro x; simp only [clauseToCPLineq, intSum_cons, intSum_nil, add_zero, beq_iff_eq]
    by_cases h1 : x = cu <;> by_cases h2 : x = cv <;> by_cases h3 : x = e <;>
      simp [h1, h2, h3, eq_comm] <;> omega
  · simp [clauseToCPLineq, intSum_cons, intSum_nil]

private theorem clauseToCPLineq_pathEdge {N : Nat} (p q e1 e2 : Fin N) :
    clauseToCPLineq [⟨p, false⟩, ⟨q, false⟩, ⟨e1, true⟩, ⟨e2, true⟩] =
      ⟨fun x => (if x = p then -1 else 0) + (if x = q then -1 else 0) +
        (if x = e1 then 1 else 0) + (if x = e2 then 1 else 0), -1⟩ := by
  apply cplineq_ext
  · intro x; simp only [clauseToCPLineq, intSum_cons, intSum_nil, add_zero, beq_iff_eq]
    by_cases h1 : x = p <;> by_cases h2 : x = q <;> by_cases h3 : x = e1 <;>
      by_cases h4 : x = e2 <;> simp [h1, h2, h3, h4, eq_comm] <;> omega
  · simp [clauseToCPLineq, intSum_cons, intSum_nil]

private theorem clauseToCPLineq_pos_list {N : Nat} (vs : List (Fin N)) :
    clauseToCPLineq (vs.map (fun v => ⟨v, true⟩)) =
      ⟨fun x => (vs.map (fun v => if x = v then (1 : Int) else 0)).sum, 1⟩ := by
  induction vs with
  | nil =>
      apply cplineq_ext
      · intro x; simp [clauseToCPLineq, intSum_nil]
      · simp [clauseToCPLineq, intSum_nil]
  | cons v rest ih =>
      apply cplineq_ext
      · intro x
        simp only [List.map_cons, clauseToCPLineq, intSum_cons, List.sum_cons, beq_iff_eq]
        have h := congrFun (congrArg CPLineq.coeffs ih) x
        simp only [clauseToCPLineq, beq_iff_eq] at h
        rw [h]
        by_cases hxv : x = v
        · subst hxv; simp
        · simp [hxv, Ne.symm hxv]
      · simp only [List.map_cons, clauseToCPLineq, intSum_cons]
        have h := congrArg CPLineq.rhs ih
        dsimp only [clauseToCPLineq] at h
        simp only [↓reduceIte, Int.zero_add]; exact h

private theorem lineqMaxAbs_mono {N K₁ K₂ : Nat} {l : CPLineq N}
    (h : lineqMaxAbs l K₁) (hle : K₁ ≤ K₂) : lineqMaxAbs l K₂ :=
  ⟨fun x => Nat.le_trans (h.1 x) hle, Nat.le_trans h.2 hle⟩

private theorem lineqMaxAbs_add {N K₁ K₂ : Nat} {l₁ l₂ : CPLineq N}
    (h₁ : lineqMaxAbs l₁ K₁) (h₂ : lineqMaxAbs l₂ K₂) : lineqMaxAbs (l₁.add l₂) (K₁ + K₂) :=
  ⟨fun x => Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add (h₁.1 x) (h₂.1 x)),
   Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add h₁.2 h₂.2)⟩

private theorem lineqMaxAbs_scale {N K c : Nat} {l : CPLineq N}
    (h : lineqMaxAbs l K) : lineqMaxAbs (l.scale c) (c * K) :=
  ⟨fun x => by dsimp only [CPLineq.scale]; rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul_left c (h.1 x),
   by dsimp only [CPLineq.scale]; rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul_left c h.2⟩

private theorem stIHIneq_maxAbs {n L : Nat} (k : Fin (L + 1)) (v : Fin n) :
    lineqMaxAbs (stIHIneq n L k v) 1 := by
  refine ⟨fun x => ?_, by dsimp only [stIHIneq]; decide⟩
  dsimp only [stIHIneq]
  have hne := stPathVar_ne_stCutVar (L := L) k v v
  by_cases hc : x = stCutVar n L v
  · subst hc; simp [hne.symm]
  · simp [hc]; split_ifs <;> decide

private theorem stPairIneq_maxAbs {n L : Nat} (k : Fin L) (u v : Fin n) :
    lineqMaxAbs (stPairIneq n L k u v) 1 := by
  refine ⟨fun x => ?_, by dsimp only [stPairIneq]; decide⟩
  dsimp only [stPairIneq]
  have h1 := stPathVar_ne_stCutVar (L := L) k.castSucc u v
  have h2 := stPathVar_ne_stCutVar (L := L) k.succ v v
  have hpk : stPathVar n L k.castSucc u ≠ stPathVar n L k.succ v := fun h => by
    have := congrArg Fin.val (stPathVar_inj h).1; simp at this
  by_cases hc : x = stCutVar n L v
  · subst hc; simp [h1.symm, h2.symm]
  · by_cases hp : x = stPathVar n L k.castSucc u
    · subst hp; simp [hc, hpk]
    · simp [hc, hp]; split_ifs <;> decide

private theorem cp_stconn_base_step {n L : Nat} (hn : 2 ≤ n) (prev : List (CPLineq (stVarCount n L)))
    (v : Fin n) :
    ∃ (ss : List (CPStep (stVarCount n L))),
      cpStepsValid (undirSTConnPathCutCNF n L hn) prev ss = true ∧
      1 ≤ ss.length ∧ ss.length ≤ 5 ∧
      (cpRun prev ss).getD (prev.length + ss.length - 1) (.zero _) =
        stIHIneq n L ⟨0, Nat.zero_lt_succ L⟩ v ∧
      (∀ j, prev.length ≤ j → j < (cpRun prev ss).length →
        lineqMaxAbs ((cpRun prev ss).getD j (.zero _)) 1) ∧
      (∀ s ∈ ss, cpStepParamLe (1) s) := by
  let k0 : Fin (L + 1) := ⟨0, Nat.zero_lt_succ L⟩
  let m := prev.length
  have hget : ∀ (xs : List (CPLineq (stVarCount n L))) (i : Nat),
      (prev ++ xs).getD (m + i) (.zero _) = xs.getD i (.zero _) := fun xs i => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    have : m + i - prev.length = i := by omega
    rw [this, List.getD_eq_getElem?_getD]
  have hget0 : ∀ (xs : List (CPLineq (stVarCount n L))),
      (prev ++ xs).getD m (.zero _) = xs.getD 0 (.zero _) := fun xs => by
    simpa only [Nat.add_zero] using hget xs 0
  by_cases hvs : v = stSource n hn
  · subst hvs
    let ss : List (CPStep (stVarCount n L)) :=
      [.axiomClause (clCutStart n L hn), .axiomUpper (stPathVar n L k0 (stSource n hn)), .add m (m + 1)]
    have hadd : (clauseToCPLineq (clCutStart n L hn)).add (spBoxUpper (stPathVar n L k0 (stSource n hn))) =
        stIHIneq n L k0 (stSource n hn) := by
      apply cplineq_ext
      · intro x; simp only [CPLineq.add, clCutStart, clauseToCPLineq_single_pos, spBoxUpper, stIHIneq, beq_iff_eq]
      · simp [CPLineq.add, clCutStart, clauseToCPLineq_single_pos, spBoxUpper, stIHIneq]
    have htr : cpRun prev ss =
        prev ++ [clauseToCPLineq (clCutStart n L hn),
                 spBoxUpper (stPathVar n L k0 (stSource n hn)),
                 stIHIneq n L k0 (stSource n hn)] := by
      simp only [ss, cpRun, cpStep_ineq_axiomUpper, CPStep.ineq, List.append_assoc, List.cons_append, List.nil_append]
      rw [hget0, hget _ 1]
      change prev ++ [clauseToCPLineq (clCutStart n L hn),
        spBoxUpper (stPathVar n L k0 (stSource n hn)),
        (clauseToCPLineq (clCutStart n L hn)).add (spBoxUpper (stPathVar n L k0 (stSource n hn)))] = _
      rw [hadd]
    refine ⟨ss, ?_, by simp [ss], by simp [ss], ?_, ?_, ?_⟩
    · simp only [ss, cpStepsValid, CPStep.isValid, Bool.and_eq_true, Bool.and_true, Bool.true_and,
        decide_eq_true_eq, List.length_append, List.length_singleton, m]
      exact ⟨mem_undirSTConnPathCutCNF_cutStart hn, by omega, by omega⟩
    · rw [htr, show prev.length + ss.length - 1 = m + 2 by simp [ss, m], hget _ 2]; rfl
    · intro j hj1 hj2
      rw [htr] at hj2 ⊢
      simp only [List.length_append, List.length_cons, List.length_nil] at hj2
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hj1]
      rcases (show j - prev.length = 0 ∨ j - prev.length = 1 ∨ j - prev.length = 2 by omega) with h0 | h1 | h2
      · rw [h0]; simp only [List.getElem?_cons_zero, Option.getD_some, clCutStart, clauseToCPLineq_single_pos]
        exact ⟨fun x => by dsimp only; split_ifs <;> decide, by dsimp only; decide⟩
      · rw [h1]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
        exact lineqMaxAbs_spBoxUpper _
      · rw [h2]; exact stIHIneq_maxAbs k0 (stSource n hn)
    · intro s hs; simp only [ss, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> trivial
  · let ss : List (CPStep (stVarCount n L)) :=
      [.axiomClause (clPathStart n L hn), .axiomClause (clPathUnique0 n L hn v), .add m (m + 1),
       .axiomNonneg (stCutVar n L v), .add (m + 2) (m + 3)]
    let l1 := clauseToCPLineq (clPathStart n L hn)
    let l2 := clauseToCPLineq (clPathUnique0 n L hn v)
    let l3 : CPLineq (stVarCount n L) := ⟨fun x => if x = stPathVar n L k0 v then -1 else 0, 0⟩
    let l4 := spBoxNonneg (stCutVar n L v)
    have hl12 : l1.add l2 = l3 := by
      apply cplineq_ext
      · intro x; dsimp only [l1, l2, l3, CPLineq.add, clPathStart, clPathUnique0]
        rw [clauseToCPLineq_single_pos, clauseToCPLineq_pair_neg]; dsimp only; split_ifs <;> omega
      · dsimp only [l1, l2, l3, CPLineq.add, clPathStart, clPathUnique0]
        rw [clauseToCPLineq_single_pos, clauseToCPLineq_pair_neg]; simp
    have hl34 : l3.add l4 = stIHIneq n L k0 v := by
      apply cplineq_ext
      · intro x; simp only [l3, l4, CPLineq.add, spBoxNonneg, stIHIneq, beq_iff_eq]; split_ifs <;> omega
      · simp [l3, l4, CPLineq.add, spBoxNonneg, stIHIneq]
    have htr : cpRun prev ss = prev ++ [l1, l2, l3, l4, stIHIneq n L k0 v] := by
      simp only [ss, cpRun, cpStep_ineq_axiomNonneg, CPStep.ineq, List.append_assoc, List.cons_append, List.nil_append]
      rw [hget0, hget _ 1]
      change prev ++ [l1, l2, l1.add l2, l4,
        (prev ++ [l1, l2, l1.add l2, l4]).getD (m + 2) (.zero _) |>.add
          ((prev ++ [l1, l2, l1.add l2, l4]).getD (m + 3) (.zero _))] = _
      rw [hl12, hget _ 2, hget _ 3]
      change prev ++ [l1, l2, l3, l4, l3.add l4] = _; rw [hl34]
    refine ⟨ss, ?_, by simp [ss], by simp [ss], ?_, ?_, ?_⟩
    · simp only [ss, cpStepsValid, CPStep.isValid, Bool.and_eq_true, Bool.and_true, Bool.true_and,
        decide_eq_true_eq, List.length_append, List.length_singleton, m]
      exact ⟨mem_undirSTConnPathCutCNF_start hn, mem_undirSTConnPathCutCNF_unique0 hn hvs,
        ⟨by omega, by omega⟩, by omega, by omega⟩
    · rw [htr, show prev.length + ss.length - 1 = m + 4 by simp [ss, m], hget _ 4]; rfl
    · intro j hj1 hj2
      rw [htr] at hj2 ⊢
      simp only [List.length_append, List.length_cons, List.length_nil] at hj2
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hj1]
      rcases (show j - prev.length = 0 ∨ j - prev.length = 1 ∨ j - prev.length = 2 ∨
          j - prev.length = 3 ∨ j - prev.length = 4 by omega) with h0 | h1 | h2 | h3 | h4
      · rw [h0]; simp only [List.getElem?_cons_zero, Option.getD_some, l1, clPathStart, clauseToCPLineq_single_pos]
        exact ⟨fun x => by dsimp only; split_ifs <;> decide, by dsimp only; decide⟩
      · rw [h1]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, l2,
          clPathUnique0, clauseToCPLineq_pair_neg]
        refine ⟨fun x => ?_, by dsimp only; decide⟩
        dsimp only
        have hk0 : (⟨0, Nat.zero_lt_succ L⟩ : Fin (L + 1)) = 0 := rfl
        have hne : stPathVar n L 0 (stSource n hn) ≠ stPathVar n L 0 v := fun h => hvs (stPathVar_inj h).2.symm
        by_cases hxs : x = stPathVar n L 0 (stSource n hn)
        · subst hxs; simp [hne]
        · by_cases hxv : x = stPathVar n L 0 v <;> simp [hxs, hxv, hne.symm]
      · rw [h2]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, l3]
        exact ⟨fun x => by dsimp only; split_ifs <;> decide, by dsimp only; decide⟩
      · rw [h3]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
        exact lineqMaxAbs_spBoxNonneg _
      · rw [h4]; exact stIHIneq_maxAbs k0 v
    · intro s hs; simp only [ss, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl <;> trivial

private theorem cp_stconn_pair_step {n L : Nat} (hn : 2 ≤ n) (k : Fin L) (u v : Fin n)
    (prev : List (CPLineq (stVarCount n L))) (ihIdx : Nat)
    (hih_lt : ihIdx < prev.length)
    (hih_eq : prev.getD ihIdx (.zero _) = stIHIneq n L k.castSucc u) :
    ∃ (ss : List (CPStep (stVarCount n L))),
      cpStepsValid (undirSTConnPathCutCNF n L hn) prev ss = true ∧
      1 ≤ ss.length ∧ ss.length ≤ 13 ∧
      (cpRun prev ss).getD (prev.length + ss.length - 1) (.zero _) = stPairIneq n L k u v ∧
      (∀ j, prev.length ≤ j → j < (cpRun prev ss).length →
        lineqMaxAbs ((cpRun prev ss).getD j (.zero _)) 8) ∧
      (∀ s ∈ ss, cpStepParamLe (3) s) := by
  let m := prev.length
  have hget : ∀ (xs : List (CPLineq (stVarCount n L))) (i : Nat),
      (prev ++ xs).getD (m + i) (.zero _) = xs.getD i (.zero _) := fun xs i => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
    have : m + i - prev.length = i := by omega
    rw [this, List.getD_eq_getElem?_getD]
  have hget0 : ∀ (xs : List (CPLineq (stVarCount n L))),
      (prev ++ xs).getD m (.zero _) = xs.getD 0 (.zero _) := fun xs => by
    simpa only [Nat.add_zero] using hget xs 0
  have hget_ih : ∀ (xs : List (CPLineq (stVarCount n L))),
      (prev ++ xs).getD ihIdx (.zero _) = stIHIneq n L k.castSucc u := fun xs => by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hih_lt]
    simpa only [List.getD_eq_getElem?_getD] using hih_eq
  by_cases huv : u = v
  · subst huv
    let ss : List (CPStep (stVarCount n L)) := [.axiomUpper (stPathVar n L k.succ u), .add ihIdx m]
    have hadd : (stIHIneq n L k.castSucc u).add (spBoxUpper (stPathVar n L k.succ u)) =
        stPairIneq n L k u u := by
      apply cplineq_ext
      · intro x; simp [CPLineq.add, stIHIneq, spBoxUpper, stPairIneq, beq_iff_eq]
      · simp [CPLineq.add, stIHIneq, spBoxUpper, stPairIneq]
    have htr : cpRun prev ss = prev ++ [spBoxUpper (stPathVar n L k.succ u), stPairIneq n L k u u] := by
      simp only [ss, cpRun, cpStep_ineq_axiomUpper, CPStep.ineq, List.append_assoc, List.cons_append, List.nil_append]
      rw [hget_ih, hget0]
      change prev ++ [spBoxUpper (stPathVar n L k.succ u),
        (stIHIneq n L k.castSucc u).add (spBoxUpper (stPathVar n L k.succ u))] = _
      rw [hadd]
    refine ⟨ss, ?_, by simp [ss], by simp [ss], ?_, ?_, ?_⟩
    · simp only [ss, cpStepsValid, CPStep.isValid, Bool.and_eq_true, Bool.and_true, Bool.true_and,
        decide_eq_true_eq, List.length_append, List.length_singleton, m]
      exact ⟨by omega, by omega⟩
    · rw [htr, show prev.length + ss.length - 1 = m + 1 by simp [ss, m], hget _ 1]; rfl
    · intro j hj1 hj2
      rw [htr] at hj2 ⊢; simp only [List.length_append, List.length_cons, List.length_nil] at hj2
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hj1]
      rcases (show j - prev.length = 0 ∨ j - prev.length = 1 by omega) with h0 | h1
      · rw [h0]; simp only [List.getElem?_cons_zero, Option.getD_some]
        exact lineqMaxAbs_mono (lineqMaxAbs_spBoxUpper _) (by decide)
      · rw [h1]; exact lineqMaxAbs_mono (stPairIneq_maxAbs k u u) (by decide)
    · intro s hs; simp only [ss, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl <;> trivial
  · let l0 := clauseToCPLineq (clPathEdge n L k u v)
    let l1 := clauseToCPLineq (clCutEdgeFwd n L u v)
    let l2 := clauseToCPLineq (clCutEdgeRev n L u v)
    let l3 := (stIHIneq n L k.castSucc u).scale 2
    let l4 := spBoxNonneg (stCutVar n L v)
    let l5 := spBoxUpper (stPathVar n L k.succ v)
    let l6 := l5.scale 2
    let s1 := l0.add l1
    let s2 := s1.add l2
    let s3 := s2.add l3
    let s4 := s3.add l4
    let s5 := s4.add l6
    let ss : List (CPStep (stVarCount n L)) :=
      [.axiomClause (clPathEdge n L k u v), .axiomClause (clCutEdgeFwd n L u v),
       .axiomClause (clCutEdgeRev n L u v), .scale 2 ihIdx, .axiomNonneg (stCutVar n L v),
       .axiomUpper (stPathVar n L k.succ v), .scale 2 (m + 5), .add m (m + 1),
       .add (m + 7) (m + 2), .add (m + 8) (m + 3), .add (m + 9) (m + 4),
       .add (m + 10) (m + 6), .div 3 (m + 11)]
    have hs5_eq : s5 = ⟨fun x => 3 * (stPairIneq n L k u v).coeffs x, -5⟩ := by
      apply cplineq_ext
      · intro x
        simp only [s5, s4, s3, s2, s1, l0, l1, l2, l3, l4, l5, l6, CPLineq.add, CPLineq.scale,
          clPathEdge, clCutEdgeFwd, clCutEdgeRev, stIHIneq, spBoxNonneg, spBoxUpper, stPairIneq,
          clauseToCPLineq_pathEdge, clauseToCPLineq_cutEdge, beq_iff_eq]
        split_ifs <;> omega
      · simp only [s5, s4, s3, s2, s1, l0, l1, l2, l3, l4, l5, l6, CPLineq.add, CPLineq.scale,
          clPathEdge, clCutEdgeFwd, clCutEdgeRev, stIHIneq, spBoxNonneg, spBoxUpper,
          clauseToCPLineq_pathEdge, clauseToCPLineq_cutEdge]
        decide
    have hdiv3 : s5.div 3 = stPairIneq n L k u v := by
      apply cplineq_ext
      · intro x; rw [hs5_eq]; dsimp only [CPLineq.div]; exact Int.mul_ediv_cancel_left _ (by decide)
      · rw [hs5_eq]; dsimp only [CPLineq.div, stPairIneq]
        exact (eq_ceilDiv_iff (b := -5) (k := -1) (by decide : 0 < 3)).mpr ⟨by decide, by decide⟩
    have htr : cpRun prev ss = prev ++ [l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, s4, s5, stPairIneq n L k u v] := by
      simp only [ss, cpRun, cpStep_ineq_axiomNonneg, cpStep_ineq_axiomUpper, CPStep.ineq,
        List.append_assoc, List.cons_append, List.nil_append]
      rw [hget_ih]; simp only [hget, hget0, List.getD_cons_zero, List.getD_cons_succ]
      change prev ++ [l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, s4, s5, s5.div 3] = _
      rw [hdiv3]
    refine ⟨ss, ?_, by simp [ss], by simp [ss], ?_, ?_, ?_⟩
    · have hrun12 : cpRun prev (ss.take 12) = prev ++ [l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, s4, s5] := by
        simp only [ss, List.take, cpRun, cpStep_ineq_axiomNonneg, cpStep_ineq_axiomUpper, CPStep.ineq,
          List.append_assoc, List.cons_append, List.nil_append]
        rw [hget_ih]; simp only [hget, hget0, List.getD_cons_zero, List.getD_cons_succ]; rfl
      rw [show ss = ss.take 12 ++ [.div 3 (m + 11)] from rfl, cpStepsValid_append, hrun12]
      have h12 : cpStepsValid (undirSTConnPathCutCNF n L hn) prev (ss.take 12) = true := by
        simp only [ss, List.take, cpStepsValid, CPStep.isValid, Bool.and_eq_true, Bool.and_true,
          Bool.true_and, decide_eq_true_eq, List.length_append, List.length_singleton, m]
        exact ⟨mem_undirSTConnPathCutCNF_edge hn k huv, mem_undirSTConnPathCutCNF_cutFwd hn huv,
          mem_undirSTConnPathCutCNF_cutRev hn huv, by omega, by omega,
          ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
          ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      rw [h12, Bool.true_and]
      simp only [cpStepsValid, CPStep.isValid, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq,
        List.all_eq_true, beq_iff_eq, List.length_append, List.length_cons, List.length_nil, m]
      refine ⟨⟨by omega, by decide⟩, fun x _ => ?_⟩
      rw [hget _ 11]; change s5.coeffs x % 3 = 0; rw [hs5_eq]; exact Int.mul_emod_right 3 _
    · rw [htr, show prev.length + ss.length - 1 = m + 12 by simp [ss, m], hget _ 12]; rfl
    · intro j hj1 hj2
      rw [htr] at hj2 ⊢; simp only [List.length_append, List.length_cons, List.length_nil] at hj2
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hj1]
      have hl0 : lineqMaxAbs l0 1 := by
        dsimp only [l0, clPathEdge]; rw [clauseToCPLineq_pathEdge]
        refine ⟨fun x => ?_, by dsimp only; decide⟩
        dsimp only
        have h1 := stEdgeVar_ne_stPathVar (L := L) u v u k.castSucc
        have h2 := stEdgeVar_ne_stPathVar (L := L) u v v k.succ
        have h3 := stEdgeVar_ne_stPathVar (L := L) v u u k.castSucc
        have h4 := stEdgeVar_ne_stPathVar (L := L) v u v k.succ
        have hpk : stPathVar n L k.castSucc u ≠ stPathVar n L k.succ v := fun h => by
          have := congrArg Fin.val (stPathVar_inj h).1; simp at this
        have he : stEdgeVar n L u v ≠ stEdgeVar n L v u := fun h => huv (stEdgeVar_inj h).1
        by_cases hx1 : x = stPathVar n L k.castSucc u
        · subst hx1; simp [hpk, h1.symm, h3.symm]
        · by_cases hx2 : x = stPathVar n L k.succ v
          · subst hx2; simp [hx1, h2.symm, h4.symm]
          · by_cases hx3 : x = stEdgeVar n L u v
            · subst hx3; simp [hx1, hx2, he]
            · simp only [hx1, hx2, hx3, ↓reduceIte, add_zero, zero_add]; split_ifs <;> decide
      have hl1 : lineqMaxAbs l1 1 := by
        dsimp only [l1, clCutEdgeFwd]; rw [clauseToCPLineq_cutEdge]
        refine ⟨fun x => ?_, by dsimp only; decide⟩
        dsimp only
        have h1 := stEdgeVar_ne_stCutVar (L := L) u v u
        have h2 := stEdgeVar_ne_stCutVar (L := L) u v v
        have hc : stCutVar n L u ≠ stCutVar n L v := fun h => huv (stCutVar_inj h)
        by_cases hx1 : x = stCutVar n L u
        · subst hx1; simp [hc, h1.symm]
        · by_cases hx2 : x = stCutVar n L v
          · subst hx2; simp [hx1, h2.symm]
          · simp only [hx1, hx2, ↓reduceIte, zero_add]; split_ifs <;> decide
      have hl2 : lineqMaxAbs l2 1 := by
        dsimp only [l2, clCutEdgeRev]; rw [clauseToCPLineq_cutEdge]
        refine ⟨fun x => ?_, by dsimp only; decide⟩
        dsimp only
        have h1 := stEdgeVar_ne_stCutVar (L := L) v u u
        have h2 := stEdgeVar_ne_stCutVar (L := L) v u v
        have hc : stCutVar n L u ≠ stCutVar n L v := fun h => huv (stCutVar_inj h)
        by_cases hx1 : x = stCutVar n L u
        · subst hx1; simp [hc, h1.symm]
        · by_cases hx2 : x = stCutVar n L v
          · subst hx2; simp [hx1, h2.symm]
          · simp only [hx1, hx2, ↓reduceIte, zero_add]; split_ifs <;> decide
      have hl3 : lineqMaxAbs l3 2 := lineqMaxAbs_scale (stIHIneq_maxAbs k.castSucc u)
      have hl4 : lineqMaxAbs l4 1 := lineqMaxAbs_spBoxNonneg _
      have hl5 : lineqMaxAbs l5 1 := lineqMaxAbs_spBoxUpper _
      have hl6 : lineqMaxAbs l6 2 := lineqMaxAbs_scale hl5
      have hs1 : lineqMaxAbs s1 2 := lineqMaxAbs_add hl0 hl1
      have hs2 : lineqMaxAbs s2 3 := lineqMaxAbs_add hs1 hl2
      have hs3 : lineqMaxAbs s3 5 := lineqMaxAbs_add hs2 hl3
      have hs4 : lineqMaxAbs s4 6 := lineqMaxAbs_add hs3 hl4
      have hs5 : lineqMaxAbs s5 8 := lineqMaxAbs_add hs4 hl6
      have hlt13 : j - prev.length <
          [l0, l1, l2, l3, l4, l5, l6, s1, s2, s3, s4, s5, stPairIneq n L k u v].length := by simp; omega
      rw [List.getElem?_eq_getElem hlt13, Option.getD_some]
      have hmem := List.getElem_mem hlt13
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h]
      · exact lineqMaxAbs_mono hl0 (by decide)
      · exact lineqMaxAbs_mono hl1 (by decide)
      · exact lineqMaxAbs_mono hl2 (by decide)
      · exact lineqMaxAbs_mono hl3 (by decide)
      · exact lineqMaxAbs_mono hl4 (by decide)
      · exact lineqMaxAbs_mono hl5 (by decide)
      · exact lineqMaxAbs_mono hl6 (by decide)
      · exact lineqMaxAbs_mono hs1 (by decide)
      · exact lineqMaxAbs_mono hs2 (by decide)
      · exact lineqMaxAbs_mono hs3 (by decide)
      · exact lineqMaxAbs_mono hs4 (by decide)
      · exact hs5
      · exact lineqMaxAbs_mono (stPairIneq_maxAbs k u v) (by decide)
    · intro s hs; simp only [ss, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [cpStepParamLe]

private theorem sum_indicator_finRange_take_le {n L : Nat} (k : Fin (L + 1)) (r : Nat)
    (x : Fin (stVarCount n L)) :
    0 ≤ (((List.finRange n).take r).map (fun u => if x = stPathVar n L k u then (1 : Int) else 0)).sum ∧
    (((List.finRange n).take r).map (fun u => if x = stPathVar n L k u then (1 : Int) else 0)).sum ≤ 1 := by
  have hgen : ∀ (us : List (Fin n)), us.Nodup →
      0 ≤ (us.map (fun u => if x = stPathVar n L k u then (1 : Int) else 0)).sum ∧
      (us.map (fun u => if x = stPathVar n L k u then (1 : Int) else 0)).sum ≤ 1 := by
    intro us hnd
    induction us with
    | nil => simp
    | cons a as ih =>
        obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
        simp only [List.map_cons, List.sum_cons]
        by_cases hxa : x = stPathVar n L k a
        · subst hxa; simp only [↓reduceIte]
          have hzero : (as.map (fun u => if stPathVar n L k a = stPathVar n L k u then (1 : Int) else 0)).sum = 0 := by
            have hall : ∀ u ∈ as, (if stPathVar n L k a = stPathVar n L k u then (1 : Int) else 0) = 0 := fun u hu => by
              have hne : stPathVar n L k a ≠ stPathVar n L k u := fun h => hnot ((stPathVar_inj h).2 ▸ hu)
              simp [hne]
            clear ih hnd' hnot hnd
            induction as with
            | nil => rfl
            | cons b bs ihb =>
                simp only [List.map_cons, List.sum_cons, hall b List.mem_cons_self, zero_add]
                exact ihb (fun u hu => hall u (List.mem_cons_of_mem b hu))
          rw [hzero]; omega
        · simp only [hxa, ↓reduceIte, zero_add]; exact ih hnd'
  exact hgen ((List.finRange n).take r) ((List.nodup_finRange n).sublist (List.take_sublist r _))

private theorem cp_stconn_ind_vertex {n L : Nat} (hn : 2 ≤ n) (k : Fin L) (v : Fin n)
    (prev : List (CPLineq (stVarCount n L))) (ihIdx : Fin n → Nat)
    (hih : ∀ u : Fin n, ihIdx u < prev.length ∧
      prev.getD (ihIdx u) (.zero _) = stIHIneq n L k.castSucc u) :
    ∃ (ss : List (CPStep (stVarCount n L))),
      cpStepsValid (undirSTConnPathCutCNF n L hn) prev ss = true ∧
      1 ≤ ss.length ∧ ss.length ≤ 14 * n + 3 ∧
      (cpRun prev ss).getD (prev.length + ss.length - 1) (.zero _) = stIHIneq n L k.succ v ∧
      (∀ j, prev.length ≤ j → j < (cpRun prev ss).length →
        lineqMaxAbs ((cpRun prev ss).getD j (.zero _)) (max 8 n)) ∧
      (∀ s ∈ ss, cpStepParamLe (max 3 n) s) := by
  let foldIneq : Nat → CPLineq (stVarCount n L) := fun r =>
    ⟨fun x =>
      (r : Int) * (if x = stCutVar n L v then 1 else 0) +
      -(((List.finRange n).take r).map
          (fun u => if x = stPathVar n L k.castSucc u then (1 : Int) else 0)).sum +
      (r : Int) * (if x = stPathVar n L k.succ v then -1 else 0),
     -(r : Int)⟩
  have hfold_max : ∀ r, r ≤ n → lineqMaxAbs (foldIneq r) (max 8 n) := by
    intro r hr
    refine ⟨fun x => ?_, by dsimp only [foldIneq]; omega⟩
    dsimp only [foldIneq]
    have hsum := sum_indicator_finRange_take_le (L := L) k.castSucc r x
    have h1 := stPathVar_ne_stCutVar (L := L) k.succ v v
    have hsum0 : ∀ (y : Fin (stVarCount n L)), (∀ u : Fin n, y ≠ stPathVar n L k.castSucc u) →
        (((List.finRange n).take r).map
          (fun u => if y = stPathVar n L k.castSucc u then (1 : Int) else 0)).sum = 0 := by
      intro y hy
      have : ∀ us : List (Fin n),
          (us.map (fun u => if y = stPathVar n L k.castSucc u then (1 : Int) else 0)).sum = 0 := by
        intro us; induction us with
        | nil => rfl
        | cons a as iha => simp only [List.map_cons, List.sum_cons, hy a, ↓reduceIte, zero_add, iha]
      exact this _
    by_cases hc : x = stCutVar n L v
    · subst hc; rw [hsum0 _ (fun u => (stPathVar_ne_stCutVar (L := L) k.castSucc u v).symm)]
      simp [h1.symm]; omega
    · by_cases hp : x = stPathVar n L k.succ v
      · subst hp
        rw [hsum0 _ (fun u h => by have := congrArg Fin.val (stPathVar_inj h).1; simp at this)]
        simp [hc]; omega
      · simp only [hc, hp, ↓reduceIte, mul_zero, zero_add, add_zero]; omega
  have hfold : ∀ (r : Nat), 1 ≤ r → r ≤ n →
      ∃ (ss : List (CPStep (stVarCount n L))),
        cpStepsValid (undirSTConnPathCutCNF n L hn) prev ss = true ∧
        1 ≤ ss.length ∧ ss.length ≤ 14 * r ∧
        (cpRun prev ss).getD (prev.length + ss.length - 1) (.zero _) = foldIneq r ∧
        (∀ j, prev.length ≤ j → j < (cpRun prev ss).length →
          lineqMaxAbs ((cpRun prev ss).getD j (.zero _)) (max 8 n)) ∧
        (∀ s ∈ ss, cpStepParamLe (3) s) := by
    intro r
    induction r with
    | zero => intro h0; omega
    | succ r ih =>
        intro _ hrn
        let ur : Fin n := ⟨r, hrn⟩
        by_cases hr0 : r = 0
        · subst hr0
          obtain ⟨ss0, hv0, hpos0, hl0, hlast0, hmax0, hpar0⟩ :=
            cp_stconn_pair_step hn k ur v prev (ihIdx ur) (hih ur).1 (hih ur).2
          refine ⟨ss0, hv0, hpos0, by omega, ?_,
            fun j h1 h2 => lineqMaxAbs_mono (hmax0 j h1 h2) (Nat.le_max_left 8 n), hpar0⟩
          rw [hlast0]; apply cplineq_ext
          · intro x
            have htake1 : (List.finRange n).take 1 = [ur] := by
              rw [List.take_add_one, List.take_zero, List.getElem?_eq_getElem (by simp; omega)]
              simp only [List.getElem_finRange, Option.toList_some, List.nil_append]; rfl
            dsimp only [foldIneq, stPairIneq]; rw [htake1]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_one, one_mul]
            split_ifs <;> omega
          · simp [foldIneq, stPairIneq]
        · obtain ⟨ssA, hvA, hposA, hlA, hlastA, hmaxA, hparA⟩ := ih (by omega) (by omega)
          let trA := cpRun prev ssA
          have htrA_len : trA.length = prev.length + ssA.length := cpRun_length prev ssA
          have hur_lt : ihIdx ur < prev.length := (hih ur).1
          obtain ⟨ssB, hvB, hposB, hlB, hlastB, hmaxB, hparB⟩ :=
            cp_stconn_pair_step hn k ur v trA (ihIdx ur) (by omega)
              (by rw [cpRun_prefix_getD prev ssA (hih ur).1]; exact (hih ur).2)
          let trB := cpRun trA ssB
          have htrB_len : trB.length = trA.length + ssB.length := cpRun_length trA ssB
          let idxA := prev.length + ssA.length - 1
          let idxB := trA.length + ssB.length - 1
          let ss := ssA ++ ssB ++ [.add idxA idxB]
          have htake_succ : (List.finRange n).take (r + 1) = (List.finRange n).take r ++ [ur] := by
            rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]
            simp only [List.getElem_finRange, Option.toList_some]; rfl
          have hadd_eq : (foldIneq r).add (stPairIneq n L k ur v) = foldIneq (r + 1) := by
            apply cplineq_ext
            · intro x; dsimp only [CPLineq.add, foldIneq, stPairIneq]
              rw [htake_succ, List.map_append, List.sum_append]
              simp only [List.map_singleton, List.sum_singleton, Nat.cast_add, Nat.cast_one]; split_ifs <;> ring
            · dsimp only [CPLineq.add, foldIneq, stPairIneq]; push_cast; ring
          have htr_eq : cpRun prev ss = trB ++ [foldIneq (r + 1)] := by
            dsimp only [ss]; rw [cpRun_append, cpRun_append]; change cpRun trB [.add idxA idxB] = _
            simp only [cpRun, CPStep.ineq]
            rw [cpRun_prefix_getD trA ssB (by omega), hlastA, hlastB, hadd_eq]
          refine ⟨ss, ?_, by simp [ss]; omega, by simp [ss]; omega, ?_, ?_, ?_⟩
          · dsimp only [ss]
            rw [cpStepsValid_append, cpStepsValid_append, hvA, Bool.true_and, hvB, Bool.true_and, cpRun_append]
            simp only [cpStepsValid, CPStep.isValid, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq]
            change idxA < trB.length ∧ idxB < trB.length
            exact ⟨by omega, by omega⟩
          · rw [htr_eq, show prev.length + ss.length - 1 = trB.length by simp [ss]; omega,
              List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
          · intro j hj1 hj2
            rw [htr_eq] at hj2 ⊢; simp only [List.length_append, List.length_singleton] at hj2
            by_cases hltA : j < trA.length
            · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
              have hpre := cpRun_prefix_getD trA ssB hltA
              rw [← List.getD_eq_getElem?_getD]; dsimp only [trB]; rw [hpre]; exact hmaxA j hj1 hltA
            · by_cases hltB : j < trB.length
              · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hltB]
                have hm := lineqMaxAbs_mono (hmaxB j (by omega) hltB) (Nat.le_max_left 8 n)
                simpa only [List.getD_eq_getElem?_getD] using hm
              · have heq : j = trB.length := by omega
                subst heq
                simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
                  Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
                exact hfold_max (r + 1) hrn
          · intro s hs; dsimp only [ss] at hs
            rcases List.mem_append.mp hs with h12 | h3
            · rcases List.mem_append.mp h12 with h1 | h2
              · exact hparA s h1
              · exact hparB s h2
            · rcases List.mem_singleton.mp h3 with rfl; trivial
  obtain ⟨ssF, hvF, hposF, hlF, hlastF, hmaxF, hparF⟩ := hfold n (by omega) (Nat.le_refl n)
  let trF := cpRun prev ssF
  have htrF_len : trF.length = prev.length + ssF.length := cpRun_length prev ssF
  let idxF := prev.length + ssF.length - 1
  let clEx := clauseToCPLineq (clPathExist n L k.castSucc)
  let lSum := (foldIneq n).add clEx
  have hclEx_eq : clEx =
      ⟨fun x => ((List.finRange n).map (fun u => if x = stPathVar n L k.castSucc u then (1 : Int) else 0)).sum, 1⟩ := by
    have hmap_cl : clPathExist n L k.castSucc =
        ((List.finRange n).map (fun u => stPathVar n L k.castSucc u)).map (fun w => ⟨w, true⟩) := by
      dsimp only [clPathExist]; rw [List.map_map]; rfl
    dsimp only [clEx]; rw [hmap_cl, clauseToCPLineq_pos_list]
    apply cplineq_ext
    · intro x; dsimp only; rw [List.map_map]; rfl
    · rfl
  have hlSum_eq : lSum = ⟨fun x => (n : Int) * (stIHIneq n L k.succ v).coeffs x, -(n : Int) + 1⟩ := by
    apply cplineq_ext
    · intro x
      dsimp only [lSum, CPLineq.add, foldIneq, stIHIneq]
      rw [hclEx_eq, List.take_of_length_le (by simp)]; dsimp only; ring
    · dsimp only [lSum, CPLineq.add, foldIneq]; rw [hclEx_eq]
  have hdivN : lSum.div n = stIHIneq n L k.succ v := by
    apply cplineq_ext
    · intro x; rw [hlSum_eq]; dsimp only [CPLineq.div]; exact Int.mul_ediv_cancel_left _ (by omega)
    · rw [hlSum_eq]; dsimp only [CPLineq.div, stIHIneq]
      exact ((eq_ceilDiv_iff (b := -(n : Int) + 1) (d := n) (k := 0) (by omega)).mpr ⟨by omega, by omega⟩).symm
  let ss := ssF ++ [.axiomClause (clPathExist n L k.castSucc), .add idxF trF.length, .div n (trF.length + 1)]
  have htr2 : cpRun trF [.axiomClause (clPathExist n L k.castSucc), .add idxF trF.length] = trF ++ [clEx, lSum] := by
    simp only [cpRun, CPStep.ineq, List.append_assoc, List.cons_append, List.nil_append]
    have h1 : (trF ++ [clEx]).getD idxF (.zero _) = foldIneq n := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega)]
      simpa only [List.getD_eq_getElem?_getD] using hlastF
    have h2 : (trF ++ [clEx]).getD trF.length (.zero _) = clEx := by simp [List.getD_eq_getElem?_getD]
    rw [h1, h2]
  have hget_sum : (trF ++ [clEx, lSum]).getD (trF.length + 1) (.zero _) = lSum := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      show trF.length + 1 - trF.length = 1 by omega]; rfl
  have htr_eq : cpRun prev ss = trF ++ [clEx, lSum, stIHIneq n L k.succ v] := by
    dsimp only [ss]
    rw [show ssF ++ [.axiomClause (clPathExist n L k.castSucc), .add idxF trF.length, .div n (trF.length + 1)] =
      ssF ++ [.axiomClause (clPathExist n L k.castSucc), .add idxF trF.length] ++ [.div n (trF.length + 1)] by simp,
      cpRun_append, cpRun_append, htr2]
    simp only [cpRun, CPStep.ineq, hget_sum, hdivN, List.append_assoc]; rfl
  refine ⟨ss, ?_, by simp [ss], by simp [ss]; omega, ?_, ?_, ?_⟩
  · dsimp only [ss]
    rw [show ssF ++ [.axiomClause (clPathExist n L k.castSucc), .add idxF trF.length, .div n (trF.length + 1)] =
      ssF ++ [.axiomClause (clPathExist n L k.castSucc), .add idxF trF.length] ++ [.div n (trF.length + 1)] by simp,
      cpStepsValid_append, cpStepsValid_append, hvF, Bool.true_and, cpRun_append, htr2]
    have hv12 : cpStepsValid (undirSTConnPathCutCNF n L hn) trF
        [.axiomClause (clPathExist n L k.castSucc), .add idxF trF.length] = true := by
      simp only [cpStepsValid, CPStep.isValid, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq,
        List.length_append, List.length_singleton]
      exact ⟨mem_undirSTConnPathCutCNF_exist hn k.castSucc, by omega, by omega⟩
    rw [hv12, Bool.true_and]
    simp only [cpStepsValid, CPStep.isValid, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq,
      List.all_eq_true, beq_iff_eq, List.length_append, List.length_cons, List.length_nil]
    refine ⟨⟨by omega, by omega⟩, fun x _ => ?_⟩
    rw [hget_sum, hlSum_eq]; exact Int.mul_emod_right (n : Int) _
  · rw [htr_eq, show prev.length + ss.length - 1 = trF.length + 2 by simp [ss]; omega,
      List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      show trF.length + 2 - trF.length = 2 by omega]; rfl
  · intro j hj1 hj2
    rw [htr_eq] at hj2 ⊢; simp only [List.length_append, List.length_cons, List.length_nil] at hj2
    by_cases hltF : j < trF.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hltF]
      simpa only [List.getD_eq_getElem?_getD] using hmaxF j hj1 hltF
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
      rcases (show j - trF.length = 0 ∨ j - trF.length = 1 ∨ j - trF.length = 2 by omega) with h0 | h1 | h2
      · rw [h0]; simp only [List.getElem?_cons_zero, Option.getD_some, hclEx_eq]
        refine ⟨fun x => ?_, by dsimp only; omega⟩
        dsimp only
        have hs := sum_indicator_finRange_take_le (L := L) k.castSucc n x
        rw [List.take_of_length_le (by simp)] at hs; omega
      · rw [h1]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, hlSum_eq]
        have hihm := stIHIneq_maxAbs k.succ v
        refine ⟨fun x => ?_, by dsimp only; omega⟩
        dsimp only; rw [Int.natAbs_mul, Int.natAbs_natCast]
        have := hihm.1 x; exact Nat.le_trans (Nat.mul_le_mul_left n this) (by omega)
      · rw [h2]; exact lineqMaxAbs_mono (stIHIneq_maxAbs k.succ v) (by omega)
  · intro s hs; dsimp only [ss] at hs
    rcases List.mem_append.mp hs with h1 | h2
    · have hp := hparF s h1
      cases s with
      | scale c _ => exact Nat.le_trans hp (Nat.le_max_left 3 n)
      | div d _ => exact Nat.le_trans hp (Nat.le_max_left 3 n)
      | _ => trivial
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl | rfl
      · trivial
      · trivial
      · exact Nat.le_max_right 3 n

private theorem cpStepsUnarySizeAux_le_of_bound {N : Nat} (K W : Nat)
    (hKW : K + 1 ≤ W) (hW : ∀ l : CPLineq N, lineqMaxAbs l K → cplineqUnaryWeight l ≤ W) :
    ∀ (ss : List (CPStep N)) (prev : List (CPLineq N)),
      (∀ j, j < (cpRun prev ss).length → lineqMaxAbs ((cpRun prev ss).getD j (.zero N)) K) →
      (∀ s ∈ ss, cpStepParamLe (K) s) →
      cpStepsUnarySizeAux prev ss ≤ ss.length * (4 * W) := by
  intro ss
  induction ss with
  | nil => intro _ _ _; simp [cpStepsUnarySizeAux]
  | cons s ss ih =>
      intro prev htr hpar
      rw [cpStepsUnarySizeAux, List.length_cons, Nat.succ_mul]
      have h0 : lineqMaxAbs (.zero N) K := ⟨fun _ => by simp [CPLineq.zero], by simp [CPLineq.zero]⟩
      have hget : ∀ i, cplineqUnaryWeight (prev.getD i (.zero N)) ≤ W := fun i => by
        by_cases hi : i < prev.length
        · apply hW
          have hlen : prev.length ≤ (cpRun prev (s :: ss)).length := by rw [cpRun_length]; omega
          have h := htr i (Nat.lt_of_lt_of_le hi hlen)
          rwa [cpRun_prefix_getD prev (s :: ss) hi] at h
        · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact hW _ h0
      have hout : cplineqUnaryWeight (CPStep.ineq prev s) ≤ W := by
        apply hW
        have hlt : prev.length < (prev ++ [CPStep.ineq prev s]).length := by simp
        have hlen : (prev ++ [CPStep.ineq prev s]).length ≤
            (cpRun (prev ++ [CPStep.ineq prev s]) ss).length := by rw [cpRun_length]; omega
        have h := htr prev.length (Nat.lt_of_lt_of_le hlt hlen)
        change lineqMaxAbs ((cpRun (prev ++ [CPStep.ineq prev s]) ss).getD prev.length (.zero N)) K at h
        rw [cpRun_prefix_getD (prev ++ [CPStep.ineq prev s]) ss hlt] at h
        simpa [List.getD_eq_getElem?_getD] using h
      have hstep_u : cpStepUnarySize prev s ≤ 4 * W := by
        have hp := hpar s List.mem_cons_self
        cases s with
        | axiomNonneg v =>
            rw [cpStep_ineq_axiomNonneg] at hout
            dsimp only [cpStepUnarySize]; omega
        | axiomUpper v =>
            rw [cpStep_ineq_axiomUpper] at hout
            dsimp only [cpStepUnarySize]; omega
        | axiomClause _ =>
            dsimp only [cpStepUnarySize, CPStep.ineq] at hout ⊢; omega
        | add i j =>
            dsimp only [cpStepUnarySize, CPStep.ineq] at hout ⊢
            have := hget i; have := hget j; omega
        | scale c i =>
            dsimp only [cpStepUnarySize, CPStep.ineq, cpStepParamLe] at hout hp ⊢
            have := hget i; omega
        | div d i =>
            dsimp only [cpStepUnarySize, CPStep.ineq, cpStepParamLe] at hout hp ⊢
            have := hget i; omega
      have hrec := ih (prev ++ [CPStep.ineq prev s]) htr (fun s' hs' => hpar s' (List.mem_cons_of_mem s hs'))
      exact Nat.add_le_add hstep_u hrec |>.trans (by rw [Nat.add_comm])

/-- **Buss–Clote Polynomial-Size Cutting Planes Upper Bound for Undirected `s-t` Connectivity
(`cp_undirected_stconn_poly_ub`):**
For every `n ≥ 2` and path horizon `L`, `undirSTConnPathCutCNF n L hn` admits an explicit Cutting
Planes refutation `π` with `≤ 18 * (L + 1) * n ^ 2` lines, binary bit-size
`≤ 1000 * (L + 1) ^ 2 * n ^ 5`, and unary weight `≤ 3000 * (L + 1) ^ 2 * n ^ 5`. -/
theorem cp_undirected_stconn_poly_ub (n L : Nat) (hn : 2 ≤ n) :
    ∃ π : CPProof (undirSTConnPathCutCNF n L hn),
      π.steps.length ≤ 18 * (L + 1) * n ^ 2 ∧
      cpProofBitSize π ≤ 1000 * (L + 1) ^ 2 * n ^ 5 ∧
      cpProofUnaryWeightSize π ≤ 3000 * (L + 1) ^ 2 * n ^ 5 := by
  let cnf := undirSTConnPathCutCNF n L hn
  let K : Nat := max 8 n
  have hlayer0 : ∀ (r : Nat), r ≤ n →
      ∃ (ss : List (CPStep (stVarCount n L))) (idx : Fin n → Nat),
        cpStepsValid cnf [] ss = true ∧ ss.length ≤ 5 * r ∧
        (∀ v : Fin n, v.val < r →
          idx v < (cpRun [] ss).length ∧
          (cpRun [] ss).getD (idx v) (.zero _) = stIHIneq n L ⟨0, Nat.zero_lt_succ L⟩ v) ∧
        (∀ j, j < (cpRun [] ss).length → lineqMaxAbs ((cpRun [] ss).getD j (.zero _)) K) ∧
        (∀ s ∈ ss, cpStepParamLe (K) s) := by
    intro r; induction r with
    | zero => intro _; exact ⟨[], fun _ => 0, rfl, by simp, fun _ hv => by omega,
        fun _ hj => by simp [cpRun] at hj, fun _ hs => by cases hs⟩
    | succ r ih =>
        intro hrn
        obtain ⟨ss0, idx0, hv0, hl0, hget0, hmax0, hpar0⟩ := ih (by omega)
        let tr0 := cpRun [] ss0
        have htr0_len : tr0.length = ss0.length := by rw [cpRun_length]; simp
        obtain ⟨ss1, hv1, hpos1, hl1, hlast1, hmax1, hpar1⟩ := cp_stconn_base_step hn tr0 ⟨r, hrn⟩
        let ss := ss0 ++ ss1
        let idx : Fin n → Nat := fun v => if v.val < r then idx0 v else tr0.length + ss1.length - 1
        have htr_eq : cpRun [] ss = cpRun tr0 ss1 := by rw [cpRun_append]
        have htr_len : (cpRun [] ss).length = tr0.length + ss1.length := by rw [htr_eq, cpRun_length]
        refine ⟨ss, idx, by rw [cpStepsValid_append, hv0, Bool.true_and]; exact hv1, by simp [ss]; omega, ?_, ?_, ?_⟩
        · intro v hv
          by_cases hlt : v.val < r
          · obtain ⟨hvi, hvg⟩ := hget0 v hlt
            have hvi' : idx0 v < tr0.length := hvi
            exact ⟨by simp only [idx, hlt, ↓reduceIte]; omega,
              by simp only [idx, hlt, ↓reduceIte]; rw [htr_eq, cpRun_prefix_getD tr0 ss1 hvi]; exact hvg⟩
          · have hveq : v = ⟨r, hrn⟩ := Fin.ext (by show v.val = r; omega)
            subst hveq; simp only [idx, Nat.lt_irrefl, ↓reduceIte]
            exact ⟨by omega, by rw [htr_eq]; exact hlast1⟩
        · intro j hj; rw [htr_eq] at hj ⊢
          by_cases hlt : j < tr0.length
          · rw [cpRun_prefix_getD tr0 ss1 hlt]; exact hmax0 j hlt
          · exact lineqMaxAbs_mono (hmax1 j (by omega) hj) (by dsimp only [K]; omega)
        · intro s hs; rcases List.mem_append.mp hs with h1 | h2
          · exact hpar0 s h1
          · have hp := hpar1 s h2
            cases s with
            | scale c _ => exact Nat.le_trans hp (by dsimp only [K]; omega)
            | div d _ => exact Nat.le_trans hp (by dsimp only [K]; omega)
            | _ => trivial
  have hlayer_step : ∀ (k : Fin L) (prev : List (CPLineq (stVarCount n L))) (idxPrev : Fin n → Nat),
      (∀ u : Fin n, idxPrev u < prev.length ∧
        prev.getD (idxPrev u) (.zero _) = stIHIneq n L k.castSucc u) →
      ∀ (r : Nat), r ≤ n →
        ∃ (ss : List (CPStep (stVarCount n L))) (idxNext : Fin n → Nat),
          cpStepsValid cnf prev ss = true ∧ ss.length ≤ (14 * n + 3) * r ∧
          (∀ v : Fin n, v.val < r →
            idxNext v < (cpRun prev ss).length ∧
            (cpRun prev ss).getD (idxNext v) (.zero _) = stIHIneq n L k.succ v) ∧
          (∀ j, prev.length ≤ j → j < (cpRun prev ss).length →
            lineqMaxAbs ((cpRun prev ss).getD j (.zero _)) K) ∧
          (∀ s ∈ ss, cpStepParamLe (K) s) := by
    intro k prev idxPrev hprev r; induction r with
    | zero => intro _; exact ⟨[], fun _ => 0, rfl, by simp, fun _ hv => by omega,
        fun _ h1 h2 => by simp [cpRun] at h2; omega, fun _ hs => by cases hs⟩
    | succ r ih =>
        intro hrn
        obtain ⟨ss0, idx0, hv0, hl0, hget0, hmax0, hpar0⟩ := ih (by omega)
        let tr0 := cpRun prev ss0
        have htr0_len : tr0.length = prev.length + ss0.length := cpRun_length prev ss0
        obtain ⟨ss1, hv1, hpos1, hl1, hlast1, hmax1, hpar1⟩ :=
          cp_stconn_ind_vertex hn k ⟨r, hrn⟩ tr0 idxPrev
            (fun u => ⟨by have := (hprev u).1; omega,
              by rw [cpRun_prefix_getD prev ss0 (hprev u).1]; exact (hprev u).2⟩)
        let ss := ss0 ++ ss1
        let idxNext : Fin n → Nat := fun v => if v.val < r then idx0 v else tr0.length + ss1.length - 1
        have htr_eq : cpRun prev ss = cpRun tr0 ss1 := by rw [cpRun_append]
        have htr_len : (cpRun prev ss).length = tr0.length + ss1.length := by rw [htr_eq, cpRun_length]
        refine ⟨ss, idxNext, by rw [cpStepsValid_append, hv0, Bool.true_and]; exact hv1,
          by simp only [ss, List.length_append, Nat.mul_succ]; omega, ?_, ?_, ?_⟩
        · intro v hv
          by_cases hlt : v.val < r
          · obtain ⟨hvi, hvg⟩ := hget0 v hlt
            have hvi' : idx0 v < tr0.length := hvi
            exact ⟨by simp only [idxNext, hlt, ↓reduceIte]; omega,
              by simp only [idxNext, hlt, ↓reduceIte]; rw [htr_eq, cpRun_prefix_getD tr0 ss1 hvi]; exact hvg⟩
          · have hveq : v = ⟨r, hrn⟩ := Fin.ext (by show v.val = r; omega)
            subst hveq; simp only [idxNext, Nat.lt_irrefl, ↓reduceIte]
            exact ⟨by omega, by rw [htr_eq]; exact hlast1⟩
        · intro j hj1 hj2; rw [htr_eq] at hj2 ⊢
          by_cases hlt : j < tr0.length
          · rw [cpRun_prefix_getD tr0 ss1 hlt]; exact hmax0 j hj1 hlt
          · exact hmax1 j (by omega) hj2
        · intro s hs; rcases List.mem_append.mp hs with h1 | h2
          · exact hpar0 s h1
          · have hp := hpar1 s h2
            cases s with
            | scale c _ => exact Nat.le_trans hp (by dsimp only [K]; omega)
            | div d _ => exact Nat.le_trans hp (by dsimp only [K]; omega)
            | _ => trivial
  have hall_layers : ∀ (k : Nat) (hk : k ≤ L),
      ∃ (ss : List (CPStep (stVarCount n L))) (idx : Fin n → Nat),
        cpStepsValid cnf [] ss = true ∧ ss.length ≤ 5 * n + k * ((14 * n + 3) * n) ∧
        (∀ v : Fin n, idx v < (cpRun [] ss).length ∧
          (cpRun [] ss).getD (idx v) (.zero _) = stIHIneq n L ⟨k, by omega⟩ v) ∧
        (∀ j, j < (cpRun [] ss).length → lineqMaxAbs ((cpRun [] ss).getD j (.zero _)) K) ∧
        (∀ s ∈ ss, cpStepParamLe (K) s) := by
    intro k; induction k with
    | zero =>
        intro _; obtain ⟨ss, idx, hv, hl, hget, hmax, hpar⟩ := hlayer0 n (Nat.le_refl n)
        exact ⟨ss, idx, hv, by omega, fun v => hget v v.isLt, hmax, hpar⟩
    | succ k ih =>
        intro hk
        obtain ⟨ss0, idx0, hv0, hl0, hget0, hmax0, hpar0⟩ := ih (by omega)
        let tr0 := cpRun [] ss0
        obtain ⟨ss1, idx1, hv1, hl1, hget1, hmax1, hpar1⟩ :=
          hlayer_step ⟨k, by omega⟩ tr0 idx0 hget0 n (Nat.le_refl n)
        have htr_eq : cpRun [] (ss0 ++ ss1) = cpRun tr0 ss1 := by rw [cpRun_append]
        have hlen_succ : (ss0 ++ ss1).length ≤ 5 * n + (k + 1) * ((14 * n + 3) * n) := by
          rw [List.length_append]
          calc ss0.length + ss1.length
              ≤ (5 * n + k * ((14 * n + 3) * n)) + (14 * n + 3) * n := Nat.add_le_add hl0 hl1
            _ = 5 * n + (k + 1) * ((14 * n + 3) * n) := by ring
        refine ⟨ss0 ++ ss1, idx1, by rw [cpStepsValid_append, hv0, Bool.true_and]; exact hv1,
          hlen_succ, fun v => by rw [htr_eq]; exact hget1 v v.isLt, ?_, ?_⟩
        · intro j hj; rw [htr_eq] at hj ⊢
          by_cases hlt : j < tr0.length
          · rw [cpRun_prefix_getD tr0 ss1 hlt]; exact hmax0 j hlt
          · exact hmax1 j (by omega) hj
        · intro s hs; rcases List.mem_append.mp hs with h1 | h2
          · exact hpar0 s h1
          · exact hpar1 s h2
  obtain ⟨ssL, idxL, hvL, hlL, hgetL, hmaxL, hparL⟩ := hall_layers L (Nat.le_refl L)
  let trL := cpRun [] ssL
  let t := stSink n hn
  let kL : Fin (L + 1) := ⟨L, Nat.lt_succ_self L⟩
  obtain ⟨ht_lt, ht_eq⟩ := hgetL t
  let m := trL.length
  let clPE := clauseToCPLineq (clPathEnd n L hn)
  let clCE := clauseToCPLineq (clCutEnd n L hn)
  let lMid : CPLineq (stVarCount n L) := ⟨fun x => if x = stCutVar n L t then 1 else 0, 1⟩
  let lBot : CPLineq (stVarCount n L) := ⟨fun _ => 0, 1⟩
  have hmid_eq : (stIHIneq n L kL t).add clPE = lMid := by
    apply cplineq_ext
    · intro x; dsimp only [CPLineq.add, stIHIneq, clPE, clPathEnd, lMid]
      rw [clauseToCPLineq_single_pos]; dsimp only; split_ifs <;> omega
    · dsimp only [CPLineq.add, stIHIneq, clPE, clPathEnd, lMid]; rw [clauseToCPLineq_single_pos]; simp
  have hbot_eq : lMid.add clCE = lBot := by
    apply cplineq_ext
    · intro x; dsimp only [CPLineq.add, lMid, clCE, clCutEnd, lBot]
      rw [clauseToCPLineq_single_neg]; dsimp only; split_ifs <;> omega
    · dsimp only [CPLineq.add, lMid, clCE, clCutEnd, lBot]; rw [clauseToCPLineq_single_neg]; simp
  let tail : List (CPStep (stVarCount n L)) :=
    [.axiomClause (clPathEnd n L hn), .axiomClause (clCutEnd n L hn),
     .add (idxL t) m, .add (m + 2) (m + 1)]
  let finalSteps := ssL ++ tail
  have htr_tail : cpRun [] finalSteps = trL ++ [clPE, clCE, lMid, lBot] := by
    dsimp only [finalSteps, tail]; rw [cpRun_append]; change cpRun trL _ = _
    simp only [cpRun, CPStep.ineq, List.append_assoc, List.cons_append, List.nil_append]
    have h1 : (trL ++ [clPE, clCE]).getD (idxL t) (.zero _) = stIHIneq n L kL t := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left ht_lt]
      simpa only [List.getD_eq_getElem?_getD] using ht_eq
    have h2 : (trL ++ [clPE, clCE]).getD m (.zero _) = clPE := by simp [m, List.getD_eq_getElem?_getD]
    have h3 : (trL ++ [clPE, clCE, lMid]).getD (m + 2) (.zero _) = lMid := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), show m + 2 - trL.length = 2 by omega]; rfl
    have h4 : (trL ++ [clPE, clCE, lMid]).getD (m + 1) (.zero _) = clCE := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), show m + 1 - trL.length = 1 by omega]; rfl
    rw [h1, h2, hmid_eq]
    change trL ++ [clPE, clCE, lMid,
      ((trL ++ [clPE, clCE, lMid]).getD (m + 2) (.zero _)).add
        ((trL ++ [clPE, clCE, lMid]).getD (m + 1) (.zero _))] = _
    rw [h3, h4, hbot_eq]
  have hval_final : cpStepsValid cnf [] finalSteps = true := by
    have htrL_len : m = (cpRun [] ssL).length := rfl
    dsimp only [finalSteps, tail]; rw [cpStepsValid_append, hvL, Bool.true_and]
    simp only [cpStepsValid, CPStep.isValid, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq,
      List.length_append, List.length_singleton]
    exact ⟨mem_undirSTConnPathCutCNF_end hn, mem_undirSTConnPathCutCNF_cutEnd hn,
      ⟨by omega, by omega⟩, by omega, by omega⟩
  have hne_final : finalSteps ≠ [] := by
    intro h; have := congrArg List.length h; simp [finalSteps, tail] at this
  have hcontra_final :
      ((cpRun [] finalSteps).getD (finalSteps.length - 1) (.zero _)).isContradiction = true := by
    have hfl : finalSteps.length = (cpRun [] finalSteps).length := by rw [cpRun_length]; simp
    rw [hfl, htr_tail, show (trL ++ [clPE, clCE, lMid, lBot]).length - 1 = trL.length + 3 by simp,
      List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      show trL.length + 3 - trL.length = 3 by omega]
    simp [CPLineq.isContradiction, lBot]
  let π : CPProof cnf := ⟨finalSteps, hval_final, hne_final, hcontra_final⟩
  have hlen_π : π.steps.length ≤ 18 * (L + 1) * n ^ 2 := by
    have h1 : finalSteps.length ≤ 5 * n + L * ((14 * n + 3) * n) + 4 := by
      dsimp only [finalSteps, tail]; rw [List.length_append]; simp; omega
    have h143 : (14 * n + 3) * n ≤ 18 * n ^ 2 := by rw [Nat.pow_two]; nlinarith
    have h54 : 5 * n + 4 ≤ 18 * n ^ 2 := by rw [Nat.pow_two]; nlinarith
    calc finalSteps.length ≤ 5 * n + L * ((14 * n + 3) * n) + 4 := h1
      _ ≤ 18 * n ^ 2 + L * (18 * n ^ 2) := by have := Nat.mul_le_mul_left L h143; omega
      _ = 18 * (L + 1) * n ^ 2 := by ring
  have htr_max : ∀ j, j < (cpRun [] finalSteps).length →
      lineqMaxAbs ((cpRun [] finalSteps).getD j (.zero _)) K := by
    intro j hj; rw [htr_tail] at hj ⊢; simp only [List.length_append, List.length_cons, List.length_nil] at hj
    by_cases hlt : j < trL.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      simpa only [List.getD_eq_getElem?_getD] using hmaxL j hlt
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
      rcases (show j - trL.length = 0 ∨ j - trL.length = 1 ∨ j - trL.length = 2 ∨ j - trL.length = 3 by omega)
        with h0 | h1 | h2 | h3
      · rw [h0]; simp only [List.getElem?_cons_zero, Option.getD_some, clPE, clPathEnd, clauseToCPLineq_single_pos]
        exact ⟨fun x => by dsimp only [K]; split_ifs <;> omega, by dsimp only [K]; omega⟩
      · rw [h1]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
          clCE, clCutEnd, clauseToCPLineq_single_neg]
        exact ⟨fun x => by dsimp only [K]; split_ifs <;> omega, by dsimp only [K]; omega⟩
      · rw [h2]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, lMid]
        exact ⟨fun x => by dsimp only [K]; split_ifs <;> omega, by dsimp only [K]; omega⟩
      · rw [h3]; simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, lBot]
        exact ⟨fun _ => by dsimp only [K]; omega, by dsimp only [K]; omega⟩
  have hpar_all : ∀ s ∈ finalSteps, cpStepParamLe (K) s := by
    intro s hs; rcases List.mem_append.mp hs with h1 | h2
    · exact hparL s h1
    · simp only [tail, List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl | rfl | rfl <;> trivial
  have hvar_le : stVarCount n L + 2 ≤ 3 * (L + 1) * n ^ 2 := by
    dsimp only [stVarCount]; rw [Nat.pow_two]; nlinarith
  have hK_le : natBitLen K + 1 ≤ 3 * n := by
    dsimp only [K]
    by_cases hn8 : n ≤ 8
    · rw [Nat.max_eq_left hn8]
      have h8 : natBitLen 8 = 4 := by decide
      rw [h8]; omega
    · rw [Nat.max_eq_right (by omega)]
      have hlog : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
      dsimp only [natBitLen]; split_ifs <;> omega
  have hbit_π : cpProofBitSize π ≤ 1000 * (L + 1) ^ 2 * n ^ 5 := by
    calc cpProofBitSize π
        ≤ finalSteps.length * (3 * (stVarCount n L + 2) * (natBitLen K + 1)) :=
          cpStepsBitSizeAux_le_of_bound K finalSteps [] htr_max hpar_all
      _ ≤ (18 * (L + 1) * n ^ 2) * (3 * (3 * (L + 1) * n ^ 2) * (3 * n)) :=
          Nat.mul_le_mul hlen_π (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hvar_le) hK_le)
      _ = 486 * (L + 1) ^ 2 * n ^ 5 := by ring
      _ ≤ 1000 * (L + 1) ^ 2 * n ^ 5 := Nat.mul_le_mul_right _ (by omega)
  have hunary_line : ∀ l : CPLineq (stVarCount n L), lineqMaxAbs l K →
      cplineqUnaryWeight l ≤ 18 * (L + 1) * n ^ 3 := by
    intro l hl; dsimp only [cplineqUnaryWeight]
    have hgen : ∀ (vs : List (Fin (stVarCount n L))) (init : Nat),
        vs.foldl (fun acc v => acc + (l.coeffs v).natAbs) init ≤ init + vs.length * K := by
      intro vs; induction vs with
      | nil => intro init; simp
      | cons v vs ih => intro init; simp only [List.foldl_cons, List.length_cons, Nat.succ_mul]
                        have := hl.1 v; have := ih (init + (l.coeffs v).natAbs); omega
    have hfin := hgen (List.finRange (stVarCount n L)) (l.rhs.natAbs + 1)
    rw [List.length_finRange] at hfin
    have hK4 : K ≤ 4 * n := by dsimp only [K]; omega
    have hr := hl.2
    have hn3 : n ≤ n ^ 3 := by
      calc n = n ^ 1 := (Nat.pow_one n).symm
        _ ≤ n ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
    calc (List.finRange (stVarCount n L)).foldl (fun acc v => acc + (l.coeffs v).natAbs) (l.rhs.natAbs + 1)
        ≤ (l.rhs.natAbs + 1) + stVarCount n L * K := hfin
      _ ≤ (4 * n + 1) + (3 * (L + 1) * n ^ 2) * (4 * n) :=
          Nat.add_le_add (by omega) (Nat.mul_le_mul (by omega) hK4)
      _ = 12 * (L + 1) * n ^ 3 + 4 * n + 1 := by ring
      _ ≤ 18 * (L + 1) * n ^ 3 := by nlinarith
  have hunary_π : cpProofUnaryWeightSize π ≤ 3000 * (L + 1) ^ 2 * n ^ 5 := by
    have hKW : K + 1 ≤ 18 * (L + 1) * n ^ 3 := by
      have : K ≤ 4 * n := by dsimp only [K]; omega
      have hn3 : n ≤ n ^ 3 := by
        calc n = n ^ 1 := (Nat.pow_one n).symm
          _ ≤ n ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
      nlinarith
    calc cpProofUnaryWeightSize π
        ≤ finalSteps.length * (4 * (18 * (L + 1) * n ^ 3)) :=
          cpStepsUnarySizeAux_le_of_bound K (18 * (L + 1) * n ^ 3) hKW hunary_line finalSteps [] htr_max hpar_all
      _ ≤ (18 * (L + 1) * n ^ 2) * (4 * (18 * (L + 1) * n ^ 3)) := Nat.mul_le_mul_right _ hlen_π
      _ = 1296 * (L + 1) ^ 2 * n ^ 5 := by ring
      _ ≤ 3000 * (L + 1) ^ 2 * n ^ 5 := Nat.mul_le_mul_right _ (by omega)
  exact ⟨π, hlen_π, hbit_π, hunary_π⟩

/-- Unsatisfiability of `undirSTConnPathCutCNF n L hn` directly certified by
`cp_undirected_stconn_poly_ub`. -/
theorem undirSTConnPathCutCNF_unsat (n L : Nat) (hn : 2 ≤ n) :
    CNF.Unsatisfiable (undirSTConnPathCutCNF n L hn) := by
  obtain ⟨π, _, _, _⟩ := cp_undirected_stconn_poly_ub n L hn
  exact cuttingPlanes_sound π

/-- **Polynomial-Size Fixed-Divisor `CP_q` Refutations of Undirected `s-t` Connectivity
(`cpFixedDiv_undirected_stconn_poly_ub`):**
For every fixed divisor `q ≥ 2` and every `n ≥ 2`, `undirSTConnPathCutCNF n n hn` admits an explicit
polynomial-size `CP_q` refutation simultaneously bounding line count, binary bit-size, and unary
weight. -/
theorem cpFixedDiv_undirected_stconn_poly_ub {q : Nat} (hq : 2 ≤ q) (n : Nat) (hn : 2 ≤ n) :
    ∃ πq : CPFixedDivProof q (undirSTConnPathCutCNF n n hn),
      πq.steps.length ≤ 16 * (1000 * (n + 1) ^ 2 * n ^ 5 + stVarCount n n + 2) ^ 2 ∧
      cpFixedDivBitSize πq ≤
        400 * natBitLen q * (1000 * (n + 1) ^ 2 * n ^ 5 + stVarCount n n + 2) ^ 4 ∧
      cpFixedDivUnarySize πq ≤
        400 * q * (3000 * (n + 1) ^ 2 * n ^ 5 + stVarCount n n + 2) ^ 6 := by
  obtain ⟨π, _, hbit, hunary⟩ := cp_undirected_stconn_poly_ub n n hn
  obtain ⟨πq, hlen, hqb, hqu⟩ := cp_to_cpFixedDiv hq π
  refine ⟨πq,
    Nat.le_trans hlen (Nat.mul_le_mul_left 16 (Nat.pow_le_pow_left (by omega) 2)),
    Nat.le_trans hqb (Nat.mul_le_mul_left (400 * natBitLen q) (Nat.pow_le_pow_left (by omega) 4)),
    Nat.le_trans hqu (Nat.mul_le_mul_left (400 * q) (Nat.pow_le_pow_left (by omega) 6))⟩

/-- **Polynomial-Size Binary-Division `CP_2` Refutations of Undirected `s-t` Connectivity
(`cp2_undirected_stconn_poly_ub`):**
Specializing `cpFixedDiv_undirected_stconn_poly_ub` to `q = 2` yields explicit polynomial-size
binary-division Cutting Planes refutations of undirected `s-t` connectivity. -/
theorem cp2_undirected_stconn_poly_ub (n : Nat) (hn : 2 ≤ n) :
    ∃ π2 : CPFixedDivProof 2 (undirSTConnPathCutCNF n n hn),
      π2.steps.length ≤ 16 * (1000 * (n + 1) ^ 2 * n ^ 5 + stVarCount n n + 2) ^ 2 ∧
      cpFixedDivBitSize π2 ≤
        400 * natBitLen 2 * (1000 * (n + 1) ^ 2 * n ^ 5 + stVarCount n n + 2) ^ 4 ∧
      cpFixedDivUnarySize π2 ≤
        800 * (3000 * (n + 1) ^ 2 * n ^ 5 + stVarCount n n + 2) ^ 6 :=
  cpFixedDiv_undirected_stconn_poly_ub (by decide : 2 ≤ 2) n hn

/-! ## Section 3: Propositional Threshold Logic (`PTK`) Completeness & `CPLE⁺` Bridge -/

private def buildFullDPLL {n : Nat} (cnf : CNF n) :
    (k : Nat) → k ≤ n → PartialAssign n → DPLLTree n
  | 0, _, ρ =>
      let a : Assignment n := fun v => (ρ v).getD false
      match cnf.find? (fun c => !Clause.eval c a) with
      | some c => .falsified c
      | none => .falsified []
  | k + 1, hk, ρ =>
      let v : Fin n := ⟨n - (k + 1), by omega⟩
      .branch v
        (buildFullDPLL cnf k (by omega) (assignSet ρ v false))
        (buildFullDPLL cnf k (by omega) (assignSet ρ v true))

private theorem buildFullDPLL_valid {n : Nat} (cnf : CNF n) (hunsat : CNF.Unsatisfiable cnf) :
    ∀ (k : Nat) (hk : k ≤ n) (ρ : PartialAssign n),
      (∀ v : Fin n, v.val < n - k → (ρ v).isSome = true) →
      (∀ v : Fin n, n - k ≤ v.val → ρ v = none) →
      (buildFullDPLL cnf k hk ρ).isValid cnf ρ = true := by
  intro k; induction k with
  | zero =>
      intro _ ρ hsome _
      dsimp only [buildFullDPLL]
      let a : Assignment n := fun v => (ρ v).getD false
      have hrho_eq : ∀ v : Fin n, ρ v = some (a v) := fun v => by
        have hs := hsome v (by omega)
        cases hrv : ρ v with
        | none => rw [hrv] at hs; cases hs
        | some b => dsimp only [a]; rw [hrv]; rfl
      have hfalse : CNF.eval cnf a = false := hunsat a
      have hex : ∃ c ∈ cnf, Clause.eval c a = false := by
        by_contra hno; push Not at hno
        have ht : CNF.eval cnf a = true := (CNF.eval_eq_true_iff cnf a).mpr fun c hc => by
          cases hce : Clause.eval c a with
          | true => rfl
          | false => exact absurd hce (hno c hc)
        rw [ht] at hfalse; cases hfalse
      cases hfind : cnf.find? (fun c => !Clause.eval c a) with
      | none =>
          exfalso; obtain ⟨c, hc, hce⟩ := hex
          have hnot := List.find?_eq_none.mp hfind c hc; simp [hce] at hnot
      | some c =>
          have hmem : c ∈ cnf := List.mem_of_find?_eq_some hfind
          have hpred := List.find?_some hfind
          have hce : Clause.eval c a = false := by
            cases h : Clause.eval c a with | false => rfl | true => simp [h] at hpred
          simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨hmem, (Clause.falsifiedBy_iff ρ c).mpr fun l hl => ?_⟩
          have hl_false : Lit.eval l a = false := by
            cases hle : Lit.eval l a with
            | false => rfl
            | true => have ht := (Clause.eval_eq_true_iff c a).mpr ⟨l, hl, hle⟩; rw [ht] at hce; cases hce
          rw [hrho_eq l.var]; congr 1
          dsimp only [Lit.eval] at hl_false
          cases hs : l.sign <;> cases ha : a l.var <;> simp [hs, ha] at hl_false ⊢
  | succ k ih =>
      intro hk ρ hsome hnone
      let v : Fin n := ⟨n - (k + 1), by omega⟩
      dsimp only [buildFullDPLL, DPLLTree.isValid]
      have hvn : ρ v = none := hnone v (by dsimp only [v]; omega)
      have hset : ∀ b : Bool,
          (buildFullDPLL cnf k (by omega) (assignSet ρ v b)).isValid cnf (assignSet ρ v b) = true := fun b =>
        ih (by omega) (assignSet ρ v b)
          (fun u hu => by
            by_cases huv : u = v
            · subst huv; simp [assignSet_self]
            · rw [assignSet_ne ρ huv]
              exact hsome u (by have hne : u.val ≠ n - (k + 1) := fun h => huv (Fin.ext h); omega))
          (fun u hu => by
            have huv : u ≠ v := fun h => by have := congrArg Fin.val h; dsimp only [v] at this; omega
            rw [assignSet_ne ρ huv]; exact hnone u (by omega))
      change (((ρ v).isNone &&
          (buildFullDPLL cnf k (by omega) (assignSet ρ v false)).isValid cnf (assignSet ρ v false)) &&
          (buildFullDPLL cnf k (by omega) (assignSet ρ v true)).isValid cnf (assignSet ρ v true)) = true
      rw [hvn, Option.isNone_none, hset false, hset true]; rfl

/-- **Constructive Choice-Free Completeness of DPLL (`dpll_complete`):**
Every unsatisfiable CNF admits a valid `DPLLRefutation`. -/
theorem dpll_complete {n : Nat} (cnf : CNF n) (hunsat : CNF.Unsatisfiable cnf) :
    Nonempty (DPLLRefutation cnf) :=
  ⟨⟨buildFullDPLL cnf n (Nat.le_refl n) (emptyAssign n),
    buildFullDPLL_valid cnf hunsat n (Nat.le_refl n) (emptyAssign n)
      (fun _ hv => by omega) (fun _ _ => rfl)⟩⟩

/-- **Constructive Choice-Free Completeness of Tree-Like Resolution (`treeRes_complete`):**
Every unsatisfiable CNF admits a valid `TreeResProof`. -/
theorem treeRes_complete {n : Nat} (cnf : CNF n) (hunsat : CNF.Unsatisfiable cnf) :
    Nonempty (TreeResProof cnf) := by
  obtain ⟨d⟩ := dpll_complete cnf hunsat; exact ⟨d.toTreeRes⟩

/-- **Constructive Choice-Free Completeness of Propositional Threshold Logic `PTK` (`ptk_complete`):**
Every unsatisfiable CNF admits a depth-`1` `PKTRefutation` (and hence a `PTKRefutation`), proved
without `Classical.choice` by compiling `treeRes_complete` through `tc0_frege_p_simulates_treeRes`. -/
theorem ptk_complete {n : Nat} (cnf : CNF n) (hunsat : CNF.Unsatisfiable cnf) :
    Nonempty (PTKRefutation cnf) := by
  obtain ⟨t⟩ := treeRes_complete cnf hunsat
  obtain ⟨_, _, hsim⟩ := tc0_frege_p_simulates_treeRes (Nat.le_refl 1)
  obtain ⟨π, _⟩ := hsim t; exact ⟨⟨1, π⟩⟩

private theorem intSum_single_indicator {m : Nat} (u : Fin m) (c : Int) (a : Assignment m) :
    intSum (List.finRange m) (fun w => if a w then (if w == u then c else 0) else 0) =
      if a u then c else 0 := by
  have hgen : ∀ (ws : List (Fin m)), ws.Nodup →
      intSum ws (fun w => if a w then (if w == u then c else 0) else 0) =
        if u ∈ ws then (if a u then c else 0) else 0 := by
    intro ws; induction ws with
    | nil => intro _; simp [intSum_nil]
    | cons w ws ih =>
        intro hnd; obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
        rw [intSum_cons, ih hnd']
        by_cases hwu : w = u
        · subst hwu; have hbt : (w == w) = true := decide_eq_true rfl
          simp only [hbt, ↓reduceIte, List.mem_cons_self, hnot, add_zero]
        · have hbf : (w == u) = false := decide_eq_false hwu
          have hmem : (u ∈ w :: ws) ↔ u ∈ ws := by simp [List.mem_cons, Ne.symm hwu]
          simp only [hbf, ↓reduceIte, Bool.false_eq_true, ite_self, zero_add, hmem]
  simpa [List.mem_finRange] using hgen (List.finRange m) (List.nodup_finRange m)

private theorem intSum_two_indicator {m : Nat} (u v : Fin m) (a : Assignment m) :
    intSum (List.finRange m)
      (fun w => if a w then (if w == u then (1 : Int) else 0) + (if w == v then 1 else 0) else 0) =
      (if a u then (1 : Int) else 0) + (if a v then (1 : Int) else 0) := by
  have hgen : ∀ (ws : List (Fin m)), ws.Nodup →
      intSum ws
        (fun w => if a w then (if w == u then (1 : Int) else 0) + (if w == v then 1 else 0) else 0) =
        (if u ∈ ws then if a u then (1 : Int) else 0 else 0) +
        (if v ∈ ws then if a v then (1 : Int) else 0 else 0) := by
    intro ws; induction ws with
    | nil => intro _; simp [intSum_nil]
    | cons w ws ih =>
        intro hnd; obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
        rw [intSum_cons, ih hnd']
        by_cases hwu : w = u <;> by_cases hwv : w = v
        · subst hwu; subst hwv; have hbt : (w == w) = true := decide_eq_true rfl
          simp only [hbt, ↓reduceIte, List.mem_cons_self, hnot]; cases a w <;> simp
        · subst hwu; have hbt : (w == w) = true := decide_eq_true rfl
          have hbf : (w == v) = false := decide_eq_false hwv
          have hmv : (v ∈ w :: ws) ↔ v ∈ ws := by simp [List.mem_cons, Ne.symm hwv]
          simp only [hbt, hbf, ↓reduceIte, Bool.false_eq_true, List.mem_cons_self, hnot, hmv]
          cases a w <;> simp
        · subst hwv; have hbf : (w == u) = false := decide_eq_false hwu
          have hbt : (w == w) = true := decide_eq_true rfl
          have hmu : (u ∈ w :: ws) ↔ u ∈ ws := by simp [List.mem_cons, Ne.symm hwu]
          simp only [hbf, hbt, ↓reduceIte, Bool.false_eq_true, List.mem_cons_self, hnot, hmu]
          cases a w <;> simp [Int.add_comm]
        · have hbu : (w == u) = false := decide_eq_false hwu
          have hbv : (w == v) = false := decide_eq_false hwv
          have hmu : (u ∈ w :: ws) ↔ u ∈ ws := by simp [List.mem_cons, Ne.symm hwu]
          have hmv : (v ∈ w :: ws) ↔ v ∈ ws := by simp [List.mem_cons, Ne.symm hwv]
          simp only [hbu, hbv, ↓reduceIte, Bool.false_eq_true, add_zero, ite_self, zero_add, hmu, hmv]
  simpa [List.mem_finRange] using hgen (List.finRange m) (List.nodup_finRange m)

/-- Exact Boolean semantics of the `CPLE⁺` NOT threshold extension `extDefNot u`. -/
theorem cplePlus_gate_not_sound {m : Nat} (u : Fin m) (a : Assignment m) :
    extendAssign a ((extDefNot u).evalBit a) (Fin.last m) = !(a u) := by
  dsimp only [extendAssign, CPThresholdExtDef.evalBit, extDefNot, CPLineq.eval, CPLineq.lhs]
  have hlt : ¬ ((Fin.last m).val < m) := by simp
  simp only [hlt, ↓reduceDIte, intSum_single_indicator]
  cases a u <;> decide

/-- Exact Boolean semantics of the `CPLE⁺` AND threshold extension `extDefAnd u v`. -/
theorem cplePlus_gate_and_sound {m : Nat} (u v : Fin m) (a : Assignment m) :
    extendAssign a ((extDefAnd u v).evalBit a) (Fin.last m) = (a u && a v) := by
  dsimp only [extendAssign, CPThresholdExtDef.evalBit, extDefAnd, CPLineq.eval, CPLineq.lhs]
  have hlt : ¬ ((Fin.last m).val < m) := by simp
  simp only [hlt, ↓reduceDIte, intSum_two_indicator]
  cases a u <;> cases a v <;> decide

/-- Exact Boolean semantics of the `CPLE⁺` OR threshold extension `extDefOr u v`. -/
theorem cplePlus_gate_or_sound {m : Nat} (u v : Fin m) (a : Assignment m) :
    extendAssign a ((extDefOr u v).evalBit a) (Fin.last m) = (a u || a v) := by
  dsimp only [extendAssign, CPThresholdExtDef.evalBit, extDefOr, CPLineq.eval, CPLineq.lhs]
  have hlt : ¬ ((Fin.last m).val < m) := by simp
  simp only [hlt, ↓reduceDIte, intSum_two_indicator]
  cases a u <;> cases a v <;> decide

/-- `PTK` polynomially simulates fixed-divisor unary Cutting Planes `CP*_q` for every `q ≥ 2`. -/
theorem ptk_p_simulates_cpFixedDivUnary {q : Nat} (_hq : 2 ≤ q) :
    PSimulates ptkSystem (cpFixedDivUnarySystem q) :=
  PNP.TC0Frege.PSimulates.trans ptk_p_simulates_unaryCPWeight (cpUnary_p_simulates_cpFixedDivUnary q)

/-- Depth-`d` `TC⁰`-Frege (`d ≥ 1`) polynomially simulates fixed-divisor unary Cutting Planes
`CP*_q` for every `q ≥ 2`. -/
theorem tc0_frege_p_simulates_cpFixedDivUnary {q d : Nat} (_hq : 2 ≤ q) (hd : 1 ≤ d) :
    PSimulates (tc0PKFregeSystem d) (cpFixedDivUnarySystem q) :=
  PNP.TC0Frege.PSimulates.trans (tc0_frege_p_simulates_unaryCPWeight hd) (cpUnary_p_simulates_cpFixedDivUnary q)

/-- Unrestricted Frege (`pkFregeSystem`) polynomially simulates fixed-divisor unary Cutting Planes
`CP*_q` for every `q ≥ 2`. -/
theorem frege_p_simulates_cpFixedDivUnary {q : Nat} (hq : 2 ≤ q) :
    PSimulates pkFregeSystem (cpFixedDivUnarySystem q) :=
  PNP.TC0Frege.PSimulates.trans (frege_p_simulates_tc0_frege 1)
    (tc0_frege_p_simulates_cpFixedDivUnary hq (Nat.le_refl 1))

/-- **Buss–Clote Unified Threshold-Logic & Cutting-Planes Simulation Hierarchy
(`buss_clote_threshold_hierarchy`):**
Packages:
1. Unconditional `CP_q ≡_p CP ≡_p Bit-CP` across all `q ≥ 2` in line count, binary bit-size, and
   unary weight;
2. `CP*_q ≡_p CP* ≤_p TC⁰-Frege_1 ≤_p PTK` and `CP*_q ≤_p TC⁰-Frege_d ≤_p Frege` for all `d ≥ 1`;
3. `CP_q ≡_p CP ≤_p CPLE⁺` and soundness + completeness of `PTK`. -/
theorem buss_clote_threshold_hierarchy :
    (∀ q, 2 ≤ q →
      (PSimulates (cpFixedDivLineSystem q) cuttingPlanesSystem ∧
       PSimulates cuttingPlanesSystem (cpFixedDivLineSystem q)) ∧
      (PSimulates (cpFixedDivBitSystem q) bitCuttingPlanesSystem ∧
       PSimulates bitCuttingPlanesSystem (cpFixedDivBitSystem q)) ∧
      (PSimulates (cpFixedDivUnarySystem q) unaryCPWeightSystem ∧
       PSimulates unaryCPWeightSystem (cpFixedDivUnarySystem q))) ∧
    (PSimulates bitCuttingPlanesSystem cuttingPlanesSystem ∧
     PSimulates cuttingPlanesSystem bitCuttingPlanesSystem) ∧
    (∀ q, 2 ≤ q → PSimulates ptkSystem (cpFixedDivUnarySystem q)) ∧
    (∀ d, PSimulates ptkSystem (tc0PKFregeSystem d)) ∧
    (∀ d, PSimulates pkFregeSystem (tc0PKFregeSystem d)) ∧
    (∀ q, 2 ≤ q → PSimulates cplePlusLineSystem (cpFixedDivLineSystem q)) ∧
    (∀ {n} (cnf : CNF n), Nonempty (PTKRefutation cnf) ↔ CNF.Unsatisfiable cnf) := by
  refine ⟨fun q hq => ⟨cp_p_equiv_cpFixedDiv_line hq, cp_p_equiv_cpFixedDiv_bit hq,
      cp_p_equiv_cpFixedDiv_unary hq⟩,
    cp_p_equiv_bitCP,
    fun q hq => ptk_p_simulates_cpFixedDivUnary hq,
    fun d => ptk_p_simulates_tc0_frege d,
    fun d => frege_p_simulates_tc0_frege d,
    fun q _ => cplePlus_p_simulates_cpFixedDiv q,
    fun cnf => ⟨fun ⟨π⟩ => ptk_sound π, ptk_complete cnf⟩⟩

end PNP.BussCloteCPConnectivityAndNormForm
