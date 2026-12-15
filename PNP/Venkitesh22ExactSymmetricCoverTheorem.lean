/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DY22ExactHyperplaneCoverCore
import PNP.Venkitesh22BooleanCubeClosureCore
import PNP.Venkitesh22HyperplaneClosureAndAlgCore

/-!
# Symmetric Hyperplane Exact Covers, Applications, and Errata Refutations

This module completes the Boolean-cube `{0, 1}^n` formalization of S. Venkitesh (2022),
*Covering Symmetric Sets of the Boolean Cube by Affine Hyperplanes*
(`doi:10.37236/10600`, `arXiv:2107.10385v2`), building on
`PNP.Venkitesh22BooleanCubeClosureCore`, `PNP.Venkitesh22HyperplaneClosureAndAlgCore`,
and `PNP.DY22ExactHyperplaneCoverCore`:

1. **Modular residue & `[ABCO88]` balancing bounds (`Prop 5.2`, `Prop 1.15`, `Lem 1.14`):**
   general proof via `Prop 1.8(a)` for all `1 ≤ m ≤ n`, `i < m` (bypassing the parity
   defect in the paper's proof), specialized to `{−1, +1}^n` via `θ(x) = 1^n - 2x`.
2. **Certifying degree & exact cover characterizations (`Thm 1.16`, `Cor 6.2`, `Prop 6.3`):**
   `cert-deg(E) = PC_n(E) = HC_n(E)` for nonempty proper `E ⊂ [0, n]` (plus explicit
   `E = ∅` boundary refutation), `EPC_n(E) = PPC_n(E) = PHC_n(E) = |E| - i*`, and the
   repaired `Prop 6.3` cases.
3. **Self-contained pure-`ℤ` repaired `Lemma 7.1`, `Corollary 7.2`, and `DY22` tightening:**
   exact linear antisymmetry `H_j(1 - x) = -H_j(x)` and discrete intermediate-value
   argument over any `[CommRing R] [CharZero R]`, yielding
   `EHC_n(E) = EPC_n(E) = PPC_n(E) = PHC_n(E) = |E| - max {i ≤ ⌊n / 2⌋ : T_{n, i} ⊆ E}`
   and strictly sharpening `DY22ExactHyperplaneCoverCore.exactCover_symmetric_le_succ` to
   an optimal cover under arbitrary (even unconstrained) `AffineHyperplane`s.
4. **Refutations & Negative Controls:** `Conjecture 6.4` refutation (`n = 6`, `T_{6, 3}`),
   `NC-V1` (`[0, 2]^2`, `T_{4, 2}`), `NC-V2` (broken `Lemma 7.1` & `⌈n / 2⌉` ceiling),
   `NC-V3` (`n = 4, E = {0, 1, 3}`), `NC-V4` (`Lemma 4.1(b)` witness length),
   `NC-V5` (`Prop 5.2` parity claim), `NC-V6` (`Prop 6.3(c)` out-of-range index), and
   `NC-Alg1` (unguarded `Algorithm 1` underflow at `d = 0`).
-/

namespace PNP.Venkitesh22ExactSymmetricCoverTheorem

open PNP.DY22ExactHyperplaneCoverCore
open PNP.Venkitesh22BooleanCubeClosureCore
open PNP.Venkitesh22HyperplaneClosureAndAlgCore
open MvPolynomial

/-! ## Section 1: Modular Residue Sets & `[ABCO88]` (`Prop 5.2`, `Prop 1.15`, `Lem 1.14`) -/

/-- Modular weight set `E_{m, i} = {k ∈ [0, n] : k ≡ i (mod m)}`. -/
def modWeightSet (n m i : ℕ) : Finset ℕ :=
  (Finset.range (n + 1)).filter fun k => k % m = i

/-- Membership characterization for `modWeightSet n m i`. -/
@[simp] theorem mem_modWeightSet {n m i k : ℕ} :
    k ∈ modWeightSet n m i ↔ k ≤ n ∧ k % m = i := by
  simp [modWeightSet, Finset.mem_filter, Finset.mem_range]

/-- `modWeightSet n m i ⊆ Finset.range (n + 1)`. -/
theorem modWeightSet_subset_range (n m i : ℕ) :
    modWeightSet n m i ⊆ Finset.range (n + 1) :=
  Finset.filter_subset _ _

/-- When `2 ≤ m` and `n ≥ 1`, `modWeightSet n m i` is a proper subset of `[0, n]`. -/
theorem modWeightSet_ssubset_range {n m i : ℕ} (hn : 1 ≤ n) (hm : 2 ≤ m) :
    modWeightSet n m i ⊂ Finset.range (n + 1) := by
  refine Finset.ssubset_iff_subset_ne.mpr ⟨modWeightSet_subset_range n m i, fun heq => ?_⟩
  have h0 : 0 ∈ modWeightSet n m i := by
    rw [heq]
    exact Finset.mem_range.mpr (Nat.zero_lt_succ n)
  have h1 : 1 ∈ modWeightSet n m i := by
    rw [heq]
    exact Finset.mem_range.mpr (by omega)
  rw [mem_modWeightSet] at h0 h1
  have hmod0 : 0 % m = 0 := Nat.zero_mod m
  have hmod1 : 1 % m = 1 := Nat.mod_eq_of_lt (by omega)
  omega

/-- **Proposition 5.2 (General Modular Closure Theorem):**
for every `1 ≤ m ≤ n` and `i < m`, `L̄_{n, ⌊n / m⌋ - 1}(E_{m, i}) = [0, n]`. -/
theorem prop5_2_lBar_modWeightSet {n m i : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) (hi : i < m) :
    lBar n (n / m - 1) (modWeightSet n m i) = Finset.range (n + 1) := by
  by_cases hm_eq : m = 1
  · subst hm_eq
    have hi0 : i = 0 := by omega
    subst hi0
    have hfull : modWeightSet n 1 0 = Finset.range (n + 1) := by
      ext k
      simp [mem_modWeightSet, Finset.mem_range, Nat.mod_one]
    rw [hfull]
    exact Finset.Subset.antisymm (lBar_subset_range (Finset.Subset.refl _))
      (subset_lBarInterval fun k hk =>
        Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩)
  · have hm2 : 2 ≤ m := by omega
    have hq_pos : 1 ≤ n / m := Nat.div_pos hmn hm1
    have hd_le : n / m - 1 ≤ n := by
      have hdiv : n / m ≤ n := Nat.div_le_self n m
      omega
    have hE_sub : modWeightSet n m i ⊆ Finset.range (n + 1) := modWeightSet_subset_range n m i
    by_contra hne
    have hadm := ((prop1_8_lBar_char hE_sub hd_le).1).mp hne
    rcases hadm with ⟨r, hr_le, hr_n, _, hcard⟩
    have hqm : n / m * m ≤ n := Nat.div_mul_le_self n m
    let q := n / m
    have hrq : r ≤ q - 1 := hr_le
    let f : Fin (q - r) → ℕ := fun u =>
      let a := r + u.1 * m
      a + (i + m - a % m) % m
    have hf_mem : ∀ u : Fin (q - r), f u ∈ modWeightSet n m i \ symTrunc n r := by
      intro u
      have hu : u.1 < q - r := u.2
      let a := r + u.1 * m
      have hmod_lt : (i + m - a % m) % m < m := Nat.mod_lt _ hm1
      have hqm' : q * m ≤ n := hqm
      have hbound : a + (i + m - a % m) % m ≤ n - r := by
        have hstep1 : r + u.1 * m + (m - 1) ≤ r + (q - r - 1) * m + (m - 1) := by
          have hule : u.1 ≤ q - r - 1 := by omega
          have hmul : u.1 * m ≤ (q - r - 1) * m := Nat.mul_le_mul_right m hule
          omega
        have hmul_sub : (q - r - 1) * m + m = (q - r) * m := by
          have h1 : (q - r - 1) + 1 = q - r := by omega
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, h1]
        have hmul2 : (q - r) * m + r ≤ n - r := by
          have hrm : r * m ≤ q * m := Nat.mul_le_mul_right m (by omega)
          have hr2 : 2 * r ≤ r * m := by
            have := Nat.mul_le_mul_left r hm2
            omega
          rw [Nat.sub_mul]
          omega
        omega
      have ha_lt : a % m < m := Nat.mod_lt _ hm1
      have hf_mod : f u % m = i := by
        have hsub : a % m ≤ i + m := Nat.le_trans (le_of_lt ha_lt) (Nat.le_add_left _ _)
        change (a + (i + m - a % m) % m) % m = i
        rw [Nat.add_mod_mod, ← Nat.mod_add_mod, Nat.add_sub_cancel' hsub, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt hi
      have hf_ge : r ≤ f u := by dsimp only [f]; omega
      have hf_n : f u ≤ n := hbound.trans (Nat.sub_le n r)
      have hf_le_nr : f u ≤ n - r := hbound
      refine Finset.mem_sdiff.mpr ⟨mem_modWeightSet.mpr ⟨hf_n, hf_mod⟩, ?_⟩
      rw [mem_symTrunc_iff]
      omega
    have hf_inj : Function.Injective f := by
      intro u1 u2 heq
      by_contra hne_u
      have hlt_or : u1.1 < u2.1 ∨ u2.1 < u1.1 := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne_u)
      rcases hlt_or with hlt | hlt
      · have hm_lt1 : (i + m - (r + u1.1 * m) % m) % m < m := Nat.mod_lt _ hm1
        have hsep : (u1.1 + 1) * m ≤ u2.1 * m := Nat.mul_le_mul_right m hlt
        dsimp only [f] at heq
        rw [Nat.succ_mul] at hsep
        omega
      · have hm_lt2 : (i + m - (r + u2.1 * m) % m) % m < m := Nat.mod_lt _ hm1
        have hsep : (u2.1 + 1) * m ≤ u1.1 * m := Nat.mul_le_mul_right m hlt
        dsimp only [f] at heq
        rw [Nat.succ_mul] at hsep
        omega
    have hcard_ge : q - r ≤ (modWeightSet n m i \ symTrunc n r).card := by
      have hsub : Finset.univ.image f ⊆ modWeightSet n m i \ symTrunc n r := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨u, _, rfl⟩
        exact hf_mem u
      have hle := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin] at hle
      exact hle
    omega

/-- **Proposition 5.2 (Lower Bound on `PC_n` and `HC_n`):**
for every `2 ≤ m ≤ n` and `i < m`, `n / m ≤ PC_n(E_{m, i}) = HC_n(E_{m, i})`. -/
theorem prop5_2_pcNum_ge {F : Type*} [Field F] [CharZero F] {n m i : ℕ}
    (hm2 : 2 ≤ m) (hmn : m ≤ n) (hi : i < m) :
    n / m ≤ pcNum n F (modWeightSet n m i) ∧
      pcNum n F (modWeightSet n m i) = hcNum n F (modWeightSet n m i) := by
  have hm1 : 1 ≤ m := by omega
  have hn1 : 1 ≤ n := by omega
  have hE : modWeightSet n m i ⊂ Finset.range (n + 1) := modWeightSet_ssubset_range hn1 hm2
  have hth := theorem1_4_and_1_5_cube_covers (F := F) hE
  refine ⟨?_, hth.1.1.symm⟩
  rw [hth.1.2]
  have hq_pos : 1 ≤ n / m := Nat.div_pos hmn hm1
  have hadm_witness : IsDAdmitting n (minAdmitting n (modWeightSet n m i)) (modWeightSet n m i) :=
    Nat.sInf_mem (s := {d | IsDAdmitting n d (modWeightSet n m i)})
      ⟨(modWeightSet n m i).card, 0, Nat.zero_le _, Nat.zero_le _, by simpa using hE.ne, by simp⟩
  by_contra hlt
  have hle : minAdmitting n (modWeightSet n m i) ≤ n / m - 1 := by omega
  have hle_n : n / m - 1 ≤ n := by
    have := Nat.div_le_self n m
    omega
  rcases hadm_witness with ⟨r, hr1, hr2, hne_u, hcard_d⟩
  have hadm_q : IsDAdmitting n (n / m - 1) (modWeightSet n m i) :=
    ⟨r, hr1.trans hle, hr2.trans hle, hne_u, hcard_d.trans (by omega)⟩
  have hnot_full := ((prop1_8_lBar_char hE.subset hle_n).1).mpr hadm_q
  exact hnot_full (prop5_2_lBar_modWeightSet hm1 hmn hi)

/-- **Proposition 1.15:** for every even `n = 2 * k` (`k ≥ 1`),
`L̄_{2k, k - 1}(E_{2, 0}) = L̄_{2k, k - 1}(E_{2, 1}) = [0, 2k]`. -/
theorem prop1_15_lBar_even_odd {k : ℕ} (hk : 1 ≤ k) :
    lBar (2 * k) (k - 1) (modWeightSet (2 * k) 2 0) = Finset.range (2 * k + 1) ∧
    lBar (2 * k) (k - 1) (modWeightSet (2 * k) 2 1) = Finset.range (2 * k + 1) := by
  have hdiv : (2 * k) / 2 = k := by omega
  have h0 := prop5_2_lBar_modWeightSet (n := 2 * k) (m := 2) (i := 0) (by omega) (by omega) (by omega)
  have h1 := prop5_2_lBar_modWeightSet (n := 2 * k) (m := 2) (i := 1) (by omega) (by omega) (by omega)
  rw [hdiv] at h0 h1
  exact ⟨h0, h1⟩

/-- Maps a Boolean vector `x : Fin n → Bool` to `{−1, +1}^n ⊆ F^n` via `θ(x)_r = 1 - 2 x_r`
(`0 ↦ +1`, `1 ↦ −1`). -/
def pmVec (F : Type*) [Ring F] {n : ℕ} (x : Fin n → Bool) : Fin n → F :=
  fun r => if x r = true then -1 else 1

/-- Affine substitution `X_r ↦ g r` with `(g r).totalDegree ≤ 1` does not increase `totalDegree`. -/
private theorem totalDegree_eval₂_affine {F : Type*} [CommRing F] {n : ℕ}
    (P : MvPolynomial (Fin n) F) (g : Fin n → MvPolynomial (Fin n) F)
    (hg : ∀ r : Fin n, (g r).totalDegree ≤ 1) :
    (MvPolynomial.eval₂ MvPolynomial.C g P).totalDegree ≤ P.totalDegree := by
  classical
  have has : P = ∑ s ∈ P.support, MvPolynomial.C (P.coeff s) *
      ∏ r ∈ s.support, (MvPolynomial.X r) ^ (s r) := by
    conv_lhs => rw [P.as_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [MvPolynomial.monomial_eq]
    rfl
  conv_lhs => rw [has]
  rw [MvPolynomial.eval₂_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun s hs => ?_
  rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_prod]
  have hmul := MvPolynomial.totalDegree_mul (MvPolynomial.C (P.coeff s))
    (∏ r ∈ s.support, MvPolynomial.eval₂ MvPolynomial.C g ((MvPolynomial.X r) ^ (s r)))
  rw [MvPolynomial.totalDegree_C, zero_add] at hmul
  refine hmul.trans ?_
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ r ∈ s.support, (MvPolynomial.eval₂ MvPolynomial.C g ((MvPolynomial.X r) ^ (s r))).totalDegree
      = ∑ r ∈ s.support, ((g r) ^ (s r)).totalDegree := by
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X]
    _ ≤ ∑ r ∈ s.support, s r * (g r).totalDegree :=
        Finset.sum_le_sum fun r _ => MvPolynomial.totalDegree_pow (g r) (s r)
    _ ≤ ∑ r ∈ s.support, s r * 1 :=
        Finset.sum_le_sum fun r _ => Nat.mul_le_mul_left (s r) (hg r)
    _ = s.sum (fun _ e => e) := by simp [Finsupp.sum]
    _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hs

/-- Evaluates `P.eval₂ C (fun r => 1 - 2 X_r)` on `{0, 1}^n` as `P` evaluated at `pmVec F x`. -/
theorem evalBoolPoly_eval₂_pm {F : Type*} [CommRing F] {n : ℕ}
    (P : MvPolynomial (Fin n) F) (x : Fin n → Bool) :
    evalBoolPoly (MvPolynomial.eval₂ MvPolynomial.C
      (fun r => MvPolynomial.C (1 : F) - MvPolynomial.C 2 * MvPolynomial.X r) P) x =
      MvPolynomial.eval (pmVec F x) P := by
  unfold evalBoolPoly
  rw [MvPolynomial.eval_eval₂]
  have hcomp : (MvPolynomial.eval (boolVec F x)).comp MvPolynomial.C = RingHom.id F := by
    ext a
    simp
  rw [hcomp]
  have harg : (fun r => MvPolynomial.eval (boolVec F x)
      (MvPolynomial.C (1 : F) - MvPolynomial.C 2 * MvPolynomial.X r)) = pmVec F x := by
    funext r
    simp only [map_sub, map_mul, eval_C, eval_X, boolVec, pmVec]
    cases hx : x r
    · simp
    · norm_num
  rw [harg]
  rfl

/-- **Lemma 1.14 (`[ABCO88]` Balancing Bound over `{−1, +1}^n`):**
for `n = 2 * k` (`k ≥ 1`), any polynomial `P` that vanishes on `{x ∈ {−1, +1}^n : |x| ≡ i (mod 2)}`
and is nonzero somewhere on `{−1, +1}^n` has `totalDegree P ≥ n / 2 = k`. -/
theorem lemma1_14_abco88 {F : Type*} [Field F] [CharZero F] {k : ℕ} (hk : 1 ≤ k)
    {i : ℕ} (hi : i < 2) (P : MvPolynomial (Fin (2 * k)) F)
    (hvan : ∀ x : Fin (2 * k) → Bool, hammingWeight x % 2 = i →
      MvPolynomial.eval (pmVec F x) P = 0)
    (hnz : ∃ x0 : Fin (2 * k) → Bool, MvPolynomial.eval (pmVec F x0) P ≠ 0) :
    k ≤ P.totalDegree := by
  let g : Fin (2 * k) → MvPolynomial (Fin (2 * k)) F := fun r =>
    MvPolynomial.C (1 : F) - MvPolynomial.C 2 * MvPolynomial.X r
  let Q := MvPolynomial.eval₂ MvPolynomial.C g P
  have hg_deg : ∀ r : Fin (2 * k), (g r).totalDegree ≤ 1 := fun r => by
    dsimp only [g]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · simp
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
  have hQ_deg : Q.totalDegree ≤ P.totalDegree := totalDegree_eval₂_affine P g hg_deg
  have hQ_cov : IsNontrivialPolyCoverDeg (2 * k) F (modWeightSet (2 * k) 2 i) Q.totalDegree := by
    refine ⟨Q, le_rfl, fun x hx => ?_, ?_⟩
    · rw [mem_cubeWeightSet, mem_modWeightSet] at hx
      rw [evalBoolPoly_eval₂_pm]
      exact hvan x hx.2
    · rcases hnz with ⟨x0, hx0⟩
      exact ⟨x0, by rw [evalBoolPoly_eval₂_pm]; exact hx0⟩
  have hpc_le : pcNum (2 * k) F (modWeightSet (2 * k) 2 i) ≤ Q.totalDegree :=
    Nat.sInf_le hQ_cov
  have hge := (prop5_2_pcNum_ge (F := F) (n := 2 * k) (m := 2) (i := i)
    (by omega) (by omega) hi).1
  have hdiv : (2 * k) / 2 = k := by omega
  rw [hdiv] at hge
  exact hge.trans (hpc_le.trans hQ_deg)

/-! ## Section 2: Certifying Degree & Exact Cover Cases (`Thm 1.16`, `Cor 6.2`, `Prop 6.3`) -/

/-- A polynomial `P` is a **certifying polynomial** for `S ⊆ {0, 1}^n` if `P` is nonconstant on
`{0, 1}^n` and constant on `S`. -/
def IsCertifyingPoly (n : ℕ) (F : Type*) [Field F] (S : Finset (Fin n → Bool))
    (P : MvPolynomial (Fin n) F) : Prop :=
  (∃ x y : Fin n → Bool, evalBoolPoly P x ≠ evalBoolPoly P y) ∧
  (∃ c : F, ∀ x ∈ S, evalBoolPoly P x = c)

/-- Certifying degree `cert-deg_n(S)`: minimum `d` admitting a certifying polynomial of degree `≤ d`. -/
noncomputable def certDeg (n : ℕ) (F : Type*) [Field F] (S : Finset (Fin n → Bool)) : ℕ :=
  sInf {d : ℕ | ∃ P : MvPolynomial (Fin n) F, P.totalDegree ≤ d ∧ IsCertifyingPoly n F S P}

/-- **Theorem 1.16 (`cert-deg(E) = PC_n(E) = HC_n(E) = min {d : E is d-admitting}`):**
for every nonempty proper symmetric subset `E ⊂ [0, n]` over `[Field F] [CharZero F]`,
`certDeg n F (cubeWeightSet n E) = pcNum n F E`. (The nonemptiness hypothesis `E.Nonempty`
is necessary: see `theorem1_16_empty_boundary_refutation` for `E = ∅`.) -/
theorem theorem1_16_certDeg_eq_pc {F : Type*} [Field F] [CharZero F] {n : ℕ}
    {E : Finset ℕ} (hE : E ⊂ Finset.range (n + 1)) (hEne : E.Nonempty) :
    certDeg n F (cubeWeightSet n E) = pcNum n F E ∧
      pcNum n F E = hcNum n F E ∧
      pcNum n F E = minAdmitting n E := by
  have hcov := theorem1_4_and_1_5_cube_covers (F := F) hE
  refine ⟨?_, hcov.1.1.symm, hcov.1.2⟩
  rcases hEne with ⟨w0, hw0⟩
  have hw0_le : w0 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hE.subset hw0))
  obtain ⟨z0, hz0⟩ := weightLayer_nonempty hw0_le
  have hz0_mem : z0 ∈ cubeWeightSet n E := mem_cubeWeightSet.mpr ((mem_weightLayer.mp hz0) ▸ hw0)
  have hiff : ∀ d : ℕ,
      (∃ P : MvPolynomial (Fin n) F, P.totalDegree ≤ d ∧
        IsCertifyingPoly n F (cubeWeightSet n E) P) ↔
      IsNontrivialPolyCoverDeg n F E d := fun d => by
    constructor
    · rintro ⟨P, hdeg, ⟨x1, x2, hne⟩, c, hconst⟩
      let Q := P - MvPolynomial.C c
      have hQdeg : Q.totalDegree ≤ d :=
        (MvPolynomial.totalDegree_sub P (MvPolynomial.C c)).trans (max_le hdeg (by simp))
      have hQvan : ∀ y ∈ cubeWeightSet n E, evalBoolPoly Q y = 0 := fun y hy => by
        dsimp only [Q]
        rw [evalBoolPoly_sub, evalBoolPoly_C, hconst y hy, sub_self]
      have hQnz : ∃ x : Fin n → Bool, evalBoolPoly Q x ≠ 0 := by
        by_cases hx1 : evalBoolPoly P x1 = c
        · refine ⟨x2, ?_⟩
          dsimp only [Q]
          rw [evalBoolPoly_sub, evalBoolPoly_C, sub_ne_zero]
          intro heq
          exact hne (hx1.trans heq.symm)
        · refine ⟨x1, ?_⟩
          dsimp only [Q]
          rw [evalBoolPoly_sub, evalBoolPoly_C, sub_ne_zero]
          exact hx1
      exact ⟨Q, hQdeg, hQvan, hQnz⟩
    · rintro ⟨P, hdeg, hvan, x0, hx0⟩
      refine ⟨P, hdeg, ⟨x0, z0, ?_⟩, 0, fun y hy => hvan y hy⟩
      rw [hvan z0 hz0_mem]
      exact hx0
  have hset : {d : ℕ | ∃ P : MvPolynomial (Fin n) F, P.totalDegree ≤ d ∧
      IsCertifyingPoly n F (cubeWeightSet n E) P} =
      {d : ℕ | IsNontrivialPolyCoverDeg n F E d} := by
    ext d
    exact hiff d
  unfold certDeg pcNum
  rw [hset]

/-- **`Theorem 1.16` `E = ∅` Boundary Refutation:** for `E = ∅` on `{0, 1}^2`, `PC_2(∅) = 0`
(witnessed by `P = 1`) whereas `certDeg 2 F ∅ = 1` (since degree-0 polynomials are constants). -/
theorem theorem1_16_empty_boundary_refutation {F : Type*} [Field F] [CharZero F] :
    pcNum 2 F ∅ = 0 ∧ certDeg 2 F (cubeWeightSet 2 ∅) = 1 := by
  have hpc0 : pcNum 2 F ∅ = 0 := by
    have hcov0 : IsNontrivialPolyCoverDeg 2 F ∅ 0 := by
      refine ⟨1, by simp, fun x hx => ?_, fun _ => false, by simp [evalBoolPoly]⟩
      simp at hx
    exact Nat.eq_zero_of_le_zero (Nat.sInf_le hcov0)
  have hcert1 : certDeg 2 F (cubeWeightSet 2 ∅) = 1 := by
    have hex0 : ∃ x y : Fin 2 → Bool,
        evalBoolPoly (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) x ≠
          evalBoolPoly (MvPolynomial.X 0 : MvPolynomial (Fin 2) F) y := by
      refine ⟨fun _ => true, fun _ => false, ?_⟩
      simp [evalBoolPoly_X]
    have hmem1 : 1 ∈ {d : ℕ | ∃ P : MvPolynomial (Fin 2) F, P.totalDegree ≤ d ∧
        IsCertifyingPoly 2 F (cubeWeightSet 2 ∅) P} := by
      refine ⟨MvPolynomial.X 0, (MvPolynomial.totalDegree_X _).le, hex0, 0, fun x hx => ?_⟩
      simp at hx
    have hle1 : certDeg 2 F (cubeWeightSet 2 ∅) ≤ 1 := Nat.sInf_le hmem1
    have hne0 : 0 ∉ {d : ℕ | ∃ P : MvPolynomial (Fin 2) F, P.totalDegree ≤ d ∧
        IsCertifyingPoly 2 F (cubeWeightSet 2 ∅) P} := by
      rintro ⟨P, hdeg0, ⟨x, y, hxy⟩, _⟩
      have hP0 : P.totalDegree = 0 := Nat.eq_zero_of_le_zero hdeg0
      obtain ⟨c, rfl⟩ : ∃ c : F, P = MvPolynomial.C c :=
        ⟨P.coeff 0, MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hP0⟩
      simp only [evalBoolPoly_C] at hxy
      exact hxy rfl
    have hge1 : 1 ≤ certDeg 2 F (cubeWeightSet 2 ∅) := by
      refine le_csInf ⟨1, hmem1⟩ ?_
      intro d hd
      by_contra hd0
      have hd_eq : d = 0 := by omega
      subst hd_eq
      exact hne0 hd
    exact le_antisymm hle1 hge1
  exact ⟨hpc0, hcert1⟩

/-! ## Section 3: Pure-`ℤ` Repaired `Lemma 7.1`, `Corollary 7.2`, & `DY22` Tightening -/

/-- Repaired exact hyperplane `H_j` (`0 ≤ j < i`, `2 * i ≤ n`, 0-indexed coordinates) for
`T_{n, i}` (`[Venkitesh22-E2]`):
`H_j(X) := -(n - i - j) * X_{i - 1 - j} + ∑_{r ≥ i - j} X_r - j = 0`. -/
def repairedExactHyperplane (R : Type*) [CommRing R] (n i j : ℕ) : AffineHyperplane R n where
  normal := fun r =>
    if r.1 = i - 1 - j then -((n - i - j : ℕ) : R) else if i - j ≤ r.1 then 1 else 0
  offset := (j : R)

/-- Every `repairedExactHyperplane R n i j` with `j < i` and `2 * i ≤ n` has nonzero normal
(`normal (n - 1) = 1 ≠ 0`) over `[Nontrivial R]`. -/
theorem repairedExactHyperplane_normal_ne_zero {R : Type*} [CommRing R] [Nontrivial R]
    {n i j : ℕ} (hi : 2 * i ≤ n) (hj : j < i) :
    (repairedExactHyperplane R n i j).normal ≠ 0 := by
  have hn1 : 1 ≤ n := by omega
  let rLast : Fin n := ⟨n - 1, by omega⟩
  intro h
  have hr := congrFun h rLast
  have hneq : rLast.1 ≠ i - 1 - j := by dsimp [rLast]; omega
  have hge : i - j ≤ rLast.1 := by dsimp [rLast]; omega
  dsimp only [repairedExactHyperplane] at hr
  simp only [hneq, hge, ↓reduceIte, Pi.zero_apply] at hr
  exact one_ne_zero hr

/-- Integer tail weight `∑_{r ≥ k} x_r`. -/
private def tailWeight {n : ℕ} (x : Fin n → Bool) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun r : Fin n => k ≤ r.1 ∧ x r = true).card

private theorem tailWeight_zero {n : ℕ} (x : Fin n → Bool) :
    tailWeight x 0 = hammingWeight x := by
  unfold tailWeight hammingWeight
  congr 1
  ext r
  simp

private theorem tailWeight_succ_step {n : ℕ} (x : Fin n → Bool) {k : ℕ} (hk : k < n) :
    tailWeight x k = tailWeight x (k + 1) + (if x ⟨k, hk⟩ = true then 1 else 0) := by
  unfold tailWeight
  let s1 := Finset.univ.filter fun r : Fin n => k + 1 ≤ r.1 ∧ x r = true
  let s0 := Finset.univ.filter fun r : Fin n => k ≤ r.1 ∧ x r = true
  by_cases hxk : x ⟨k, hk⟩ = true
  · have hnot : (⟨k, hk⟩ : Fin n) ∉ s1 := by simp [s1]
    have hins : s0 = insert ⟨k, hk⟩ s1 := by
      ext r
      simp only [s0, s1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hkr, hxr⟩
        by_cases heq : r.1 = k
        · left; exact Fin.ext heq
        · right; exact ⟨by omega, hxr⟩
      · rintro (rfl | ⟨hkr, hxr⟩)
        · exact ⟨le_rfl, hxk⟩
        · exact ⟨by omega, hxr⟩
    change s0.card = s1.card + (if x ⟨k, hk⟩ = true then 1 else 0)
    rw [hins, Finset.card_insert_of_notMem hnot, hxk]
    simp
  · have heq : s0 = s1 := by
      ext r
      simp only [s0, s1, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hkr, hxr⟩
        have hne : r ≠ ⟨k, hk⟩ := fun h => hxk (h ▸ hxr)
        have hne_val : r.1 ≠ k := Fin.val_ne_of_ne hne
        exact ⟨by omega, hxr⟩
      · rintro ⟨hkr, hxr⟩
        exact ⟨by omega, hxr⟩
    change s0.card = s1.card + (if x ⟨k, hk⟩ = true then 1 else 0)
    rw [heq]
    simp [hxk]

private theorem tailWeight_le_sub {n : ℕ} (x : Fin n → Bool) (k : ℕ) :
    tailWeight x k ≤ n - k := by
  unfold tailWeight
  let f : Fin (n - k) → Fin n := fun u => ⟨k + u.1, by omega⟩
  have hsub : (Finset.univ.filter fun r : Fin n => k ≤ r.1 ∧ x r = true) ⊆
      Finset.univ.image f := by
    intro r hr
    rw [Finset.mem_filter] at hr
    refine Finset.mem_image.mpr ⟨⟨r.1 - k, by omega⟩, Finset.mem_univ _, ?_⟩
    exact Fin.ext (by dsimp [f]; omega)
  have hle := Finset.card_le_card hsub
  exact hle.trans ((Finset.card_image_le).trans (by simp))

private theorem tailWeight_ge_of_false {n : ℕ} (x : Fin n → Bool) {k : ℕ} (hk : k < n)
    (hx : x ⟨k, hk⟩ = false) :
    hammingWeight x ≤ k + tailWeight x (k + 1) := by
  have hsub : suppSet x ⊆ (Finset.univ.filter fun r : Fin n => r.1 < k) ∪
      (Finset.univ.filter fun r : Fin n => k + 1 ≤ r.1 ∧ x r = true) := by
    intro r hr
    rw [suppSet, Finset.mem_filter] at hr
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hlt : r.1 < k
    · left; exact ⟨Finset.mem_univ _, hlt⟩
    · have hne : r ≠ ⟨k, hk⟩ := fun h => by
        have htr : x ⟨k, hk⟩ = true := h ▸ hr.2
        rw [hx] at htr
        exact Bool.false_ne_true htr
      have hne_val : r.1 ≠ k := Fin.val_ne_of_ne hne
      right; exact ⟨Finset.mem_univ _, by omega, hr.2⟩
  have hhead : (Finset.univ.filter fun r : Fin n => r.1 < k).card ≤ k := by
    let g : Fin k → Fin n := fun u => ⟨u.1, by omega⟩
    have hsub2 : (Finset.univ.filter fun r : Fin n => r.1 < k) ⊆ Finset.univ.image g := by
      intro r hr
      rw [Finset.mem_filter] at hr
      exact Finset.mem_image.mpr ⟨⟨r.1, hr.2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    exact (Finset.card_le_card hsub2).trans ((Finset.card_image_le).trans (by simp))
  have hcard := Finset.card_le_card hsub
  rw [card_suppSet] at hcard
  exact hcard.trans (Finset.card_union_le _ _ |>.trans (Nat.add_le_add_right hhead _))

/-- Exact `ℤ` evaluation of `repairedExactHyperplane ℤ n i j`. -/
theorem repairedExactHyperplane_evalBool_int {n i j : ℕ} (hi : 2 * i ≤ n) (hj : j < i)
    (x : Fin n → Bool) :
    (repairedExactHyperplane ℤ n i j).evalBool x =
      (tailWeight x (i - j) : ℤ) -
        (if x ⟨i - 1 - j, by omega⟩ = true then ((n - i - j : ℕ) : ℤ) else 0) := by
  unfold AffineHyperplane.evalBool repairedExactHyperplane
  let p : Fin n := ⟨i - 1 - j, by omega⟩
  have hpt : ∀ r : Fin n,
      (if x r = true then
        (if r.1 = i - 1 - j then -((n - i - j : ℕ) : ℤ) else if i - j ≤ r.1 then 1 else 0)
        else 0) =
      (if i - j ≤ r.1 ∧ x r = true then (1 : ℤ) else 0) -
        (if r = p then (if x p = true then ((n - i - j : ℕ) : ℤ) else 0) else 0) := fun r => by
    by_cases hrp : r = p
    · rw [hrp]
      have h1 : p.1 = i - 1 - j := rfl
      have h2 : ¬ i - j ≤ i - 1 - j := by omega
      rw [h1]
      cases hxp : x p
      · simp
      · simp [h2]
    · have h1 : r.1 ≠ i - 1 - j := fun h => hrp (Fin.ext h)
      simp only [h1, ↓reduceIte, hrp]
      by_cases hge : i - j ≤ r.1 <;> cases x r <;> simp [hge]
  simp_rw [hpt]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_boole]
  rfl

/-- Ring-cast compatibility of `repairedExactHyperplane` from `ℤ` to any `[CommRing R]`. -/
theorem repairedExactHyperplane_evalBool_cast (R : Type*) [CommRing R] {n i j : ℕ}
    (x : Fin n → Bool) :
    (repairedExactHyperplane R n i j).evalBool x =
      ((repairedExactHyperplane ℤ n i j).evalBool x : R) := by
  unfold AffineHyperplane.evalBool repairedExactHyperplane
  push_cast
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hxr : x r = true
  · by_cases h1 : r.1 = i - 1 - j <;> by_cases h2 : i - j ≤ r.1 <;> simp [hxr, h1, h2]
  · simp [hxr]

/-- **Exact Linear Antisymmetry of Repaired `Lemma 7.1`:**
for any `x : Fin n → Bool`, `H_j(x) - j + (H_j(1 - x) - j) = 0` over `ℤ`. -/
theorem repairedExactHyperplane_antisymm {n i j : ℕ} (hi : 2 * i ≤ n) (hj : j < i)
    (x : Fin n → Bool) :
    ((repairedExactHyperplane ℤ n i j).evalBool x - (j : ℤ)) +
      ((repairedExactHyperplane ℤ n i j).evalBool (fun r => !(x r)) - (j : ℤ)) = 0 := by
  have hsum_comp : (repairedExactHyperplane ℤ n i j).evalBool x +
      (repairedExactHyperplane ℤ n i j).evalBool (fun r => !(x r)) =
      ∑ r : Fin n, (repairedExactHyperplane ℤ n i j).normal r := by
    unfold AffineHyperplane.evalBool
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    cases hxr : x r <;> simp [hxr]
  have hnorm_sum : (∑ r : Fin n, (repairedExactHyperplane ℤ n i j).normal r) = 2 * (j : ℤ) := by
    unfold repairedExactHyperplane
    dsimp only
    let p : Fin n := ⟨i - 1 - j, by omega⟩
    have hpt : ∀ r : Fin n,
        (if r.1 = i - 1 - j then -((n - i - j : ℕ) : ℤ) else if i - j ≤ r.1 then 1 else 0) =
        (if i - j ≤ r.1 then (1 : ℤ) else 0) -
          (if r = p then ((n - i - j : ℕ) : ℤ) else 0) := fun r => by
      by_cases hrp : r = p
      · rw [hrp]
        have h1 : p.1 = i - 1 - j := rfl
        have h2 : ¬ i - j ≤ i - 1 - j := by omega
        rw [h1]
        simp [h2]
      · have h1 : r.1 ≠ i - 1 - j := fun h => hrp (Fin.ext h)
        by_cases hge : i - j ≤ r.1 <;> simp [h1, hge, hrp]
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, Finset.sum_boole]
    have hcard_tail : (Finset.univ.filter fun r : Fin n => i - j ≤ r.1).card = n - (i - j) := by
      have hbij : (Finset.range (n - (i - j))).card =
          (Finset.univ.filter fun r : Fin n => i - j ≤ r.1).card := by
        refine Finset.card_bij (fun m hm => ⟨(i - j) + m, by rw [Finset.mem_range] at hm; omega⟩)
          ?_ ?_ ?_
        · intro m _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Nat.le_add_right _ _
        · intro _ _ _ _ h; exact Nat.add_left_cancel (congrArg Fin.val h)
        · intro r hr
          rw [Finset.mem_filter] at hr
          exact ⟨r.1 - (i - j), Finset.mem_range.mpr (by omega), Fin.ext (by dsimp; omega)⟩
      rw [← hbij, Finset.card_range]
    rw [hcard_tail]
    omega
  linarith

/-- Discrete intermediate-value witness for `hammingWeight x < i` (`2 * i ≤ n`):
there exists `j < i` such that `repairedExactHyperplane ℤ n i j` contains `x`. -/
private theorem repairedExactHyperplane_hits_low {n i : ℕ} (hi : 2 * i ≤ n)
    {x : Fin n → Bool} (hw : hammingWeight x < i) :
    ∃ j < i, (repairedExactHyperplane ℤ n i j).containsBool x := by
  let g : ℕ → ℤ := fun j => (tailWeight x (i - j) : ℤ) - (j : ℤ)
  have hg0 : 0 ≤ g 0 := by dsimp [g]; omega
  have hgi : g i < 0 := by
    dsimp [g]
    rw [Nat.sub_self, tailWeight_zero]
    omega
  have hivt : ∀ m ≤ i, g m < 0 → ∃ j < m, 0 ≤ g j ∧ g (j + 1) < 0 := by
    intro m hm hgm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : g m < 0
      · obtain ⟨j, hj, h1, h2⟩ := ih (by omega) hm0
        exact ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
      · exact ⟨m, Nat.lt_succ_self m, by omega, hgm⟩
  obtain ⟨j, hj, hg_ge, hg_lt⟩ := hivt i le_rfl hgi
  have hlt_n : i - 1 - j < n := by omega
  have htw := tailWeight_succ_step x (k := i - 1 - j) hlt_n
  have hsub_eq : i - 1 - j + 1 = i - j := by omega
  rw [hsub_eq] at htw
  dsimp only [g] at hg_ge hg_lt
  have hsub1 : i - (j + 1) = i - 1 - j := by omega
  rw [hsub1, htw] at hg_lt
  have hx0 : x ⟨i - 1 - j, hlt_n⟩ = false := by
    by_contra htrue
    have hxt : x ⟨i - 1 - j, hlt_n⟩ = true := Bool.eq_true_of_not_eq_false htrue
    rw [hxt] at hg_lt
    simp only [↓reduceIte] at hg_lt
    omega
  have htw_eq : tailWeight x (i - j) = j := by
    rw [hx0] at hg_lt
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hg_lt
    omega
  refine ⟨j, hj, ?_⟩
  unfold AffineHyperplane.containsBool
  rw [repairedExactHyperplane_evalBool_int hi hj x, hx0]
  simp only [repairedExactHyperplane, Bool.false_eq_true, ↓reduceIte, htw_eq, sub_zero]

/-- **Self-Contained Pure-`ℤ` Repaired `Lemma 7.1` (`[Venkitesh22-E2]`):**
for every `[CommRing R] [CharZero R]`, `n`, and `i` with `2 * i ≤ n`, the explicit list
`(List.range i).map (repairedExactHyperplane R n i)` has length `i`, nonzero normals, and is an
exact hyperplane cover (`IsExactHyperplaneCover`) of `T_{n, i}` in `{0, 1}^n`. -/
theorem lemma7_1_repairedExactCover (R : Type*) [CommRing R] [CharZero R] {n i : ℕ}
    (hi : 2 * i ≤ n) :
    let C := (List.range i).map (repairedExactHyperplane R n i)
    C.length = i ∧ (∀ H ∈ C, H.normal ≠ 0) ∧
      IsExactHyperplaneCover C (cubeWeightSet n (symTrunc n i)) := by
  intro C
  refine ⟨by simp [C], fun H hH => ?_, fun x => ?_⟩
  · rcases List.mem_map.mp hH with ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    exact repairedExactHyperplane_normal_ne_zero hi hj
  · rw [mem_cubeWeightSet, mem_symTrunc_iff]
    constructor
    · rintro ⟨_, hlo | hhi⟩
      · obtain ⟨j, hj, hcov⟩ := repairedExactHyperplane_hits_low hi hlo
        refine ⟨repairedExactHyperplane R n i j,
          List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, ?_⟩
        unfold AffineHyperplane.containsBool at hcov ⊢
        rw [repairedExactHyperplane_evalBool_cast R x, hcov]
        simp [repairedExactHyperplane]
      · have hcomp_w : hammingWeight (fun r => !(x r)) < i := by
          have := hammingWeight_le x
          have hadd : hammingWeight x + hammingWeight (fun r => !(x r)) = n := by
            unfold hammingWeight
            have heq : (Finset.univ.filter fun r : Fin n => (!x r) = true) =
                (suppSet x)ᶜ := by
              ext r
              simp [suppSet]
            change (suppSet x).card +
              (Finset.univ.filter fun r : Fin n => (!x r) = true).card = n
            rw [heq]
            simpa using Finset.card_add_card_compl (suppSet x)
          omega
        obtain ⟨j, hj, hcov⟩ := repairedExactHyperplane_hits_low hi hcomp_w
        have hanti := repairedExactHyperplane_antisymm hi hj x
        unfold AffineHyperplane.containsBool at hcov
        have hcov' : (repairedExactHyperplane ℤ n i j).evalBool (fun r => !(x r)) = (j : ℤ) :=
          hcov
        have hx0 : (repairedExactHyperplane ℤ n i j).evalBool x = (j : ℤ) := by linarith
        refine ⟨repairedExactHyperplane R n i j,
          List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩, ?_⟩
        unfold AffineHyperplane.containsBool
        rw [repairedExactHyperplane_evalBool_cast R x, hx0]
        simp [repairedExactHyperplane]
    · rintro ⟨H, hH, hxH⟩
      rcases List.mem_map.mp hH with ⟨j, hj, rfl⟩
      rw [List.mem_range] at hj
      refine ⟨hammingWeight_le x, ?_⟩
      by_contra hnot
      push Not at hnot
      unfold AffineHyperplane.containsBool at hxH
      rw [repairedExactHyperplane_evalBool_cast R x] at hxH
      have hxH' : ((repairedExactHyperplane ℤ n i j).evalBool x : R) = ((j : ℤ) : R) := by
        simpa [repairedExactHyperplane] using hxH
      have hxZ : (repairedExactHyperplane ℤ n i j).evalBool x = (j : ℤ) :=
        Int.cast_injective hxH'
      rw [repairedExactHyperplane_evalBool_int hi hj x] at hxZ
      have hmid_w : i ≤ hammingWeight x ∧ hammingWeight x ≤ n - i := by omega
      by_cases hbit : x ⟨i - 1 - j, by omega⟩ = true
      · rw [hbit] at hxZ
        simp only [↓reduceIte] at hxZ
        have htw := tailWeight_succ_step x (k := i - 1 - j) (by omega)
        have hsub : i - 1 - j + 1 = i - j := by omega
        rw [hsub, hbit] at htw
        simp only [↓reduceIte] at htw
        have hle_tot : tailWeight x (i - 1 - j) ≤ hammingWeight x := by
          unfold tailWeight hammingWeight
          exact Finset.card_le_card fun r hr =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2.2⟩
        have h1 : tailWeight x (i - j) + 1 ≤ hammingWeight x := htw ▸ hle_tot
        omega
      · have hbf : x ⟨i - 1 - j, by omega⟩ = false := Bool.eq_false_of_not_eq_true hbit
        rw [hbf] at hxZ
        simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hxZ
        have hgf := tailWeight_ge_of_false x (k := i - 1 - j) (by omega) hbf
        have hsub : i - 1 - j + 1 = i - j := by omega
        rw [hsub] at hgf
        omega

/-- Constructive exact hyperplane cover of `cubeWeightSet n E` of size `E.card - maxTruncContained n E`:
`repairedExactHyperplane`s for `T_{n, i*}` plus `sliceHyperplane`s for `E \ T_{n, i*}`. -/
noncomputable def exactSymCoverWitness (R : Type*) [CommRing R] (n : ℕ) (E : Finset ℕ) :
    List (AffineHyperplane R n) :=
  let iStar := maxTruncContained n E
  (List.range iStar).map (repairedExactHyperplane R n iStar) ++
    (E \ symTrunc n iStar).toList.map (sliceHyperplane R n)

/-- **Corollary 7.2 (Constructive Pure-`ℤ` Witness):**
for every `[CommRing R] [CharZero R]` and `E ⊂ [0, n]`, `exactSymCoverWitness R n E` has exact
length `E.card - maxTruncContained n E`, all nonzero normals, and is an exact hyperplane cover of
`cubeWeightSet n E`. -/
theorem exactSymCoverWitness_spec (R : Type*) [CommRing R] [CharZero R] {n : ℕ}
    {E : Finset ℕ} (hE : E ⊂ Finset.range (n + 1)) :
    (exactSymCoverWitness R n E).length = E.card - maxTruncContained n E ∧
    (∀ H ∈ exactSymCoverWitness R n E, H.normal ≠ 0) ∧
    IsExactHyperplaneCover (exactSymCoverWitness R n E) (cubeWeightSet n E) := by
  let iStar := maxTruncContained n E
  have hi_props := symTrunc_maxTruncContained_subset n E
  have hi_half : 2 * iStar ≤ n := hi_props.1
  have hi_sub : symTrunc n iStar ⊆ E := hi_props.2
  have hi_card : (symTrunc n iStar).card = 2 * iStar := card_symTrunc_of_le hi_half
  have hdiff_card : (E \ symTrunc n iStar).card = E.card - 2 * iStar := by
    rw [Finset.card_sdiff_of_subset hi_sub, hi_card]
  have h2le : 2 * iStar ≤ E.card := hi_card ▸ Finset.card_le_card hi_sub
  have h71 := lemma7_1_repairedExactCover R hi_half
  refine ⟨?_, ?_, fun x => ?_⟩
  · unfold exactSymCoverWitness
    dsimp only
    rw [List.length_append, List.length_map, List.length_map,
      List.length_range, Finset.length_toList]
    change iStar + (E \ symTrunc n iStar).card = E.card - iStar
    rw [hdiff_card]
    omega
  · intro H hH
    rcases List.mem_append.mp hH with h1 | h2
    · exact h71.2.1 H h1
    · rcases List.mem_map.mp h2 with ⟨t, ht, rfl⟩
      rw [Finset.mem_toList, Finset.mem_sdiff] at ht
      have hn1 : 1 ≤ n := by
        have ht_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp (hE.subset ht.1))
        by_contra h0
        have hn0 : n = 0 := by omega
        subst hn0
        have ht0 : t = 0 := by omega
        subst ht0
        have hfull : E = Finset.range 1 := by
          ext k; simp only [Finset.mem_range, Nat.lt_one_iff]
          exact ⟨fun hk => by have := Finset.mem_range.mp (hE.subset hk); omega, fun h => h ▸ ht.1⟩
        exact hE.ne hfull
      exact sliceHyperplane_normal_ne_zero hn1
  · constructor
    · intro hx
      have hxE := mem_cubeWeightSet.mp hx
      by_cases hxT : hammingWeight x ∈ symTrunc n iStar
      · obtain ⟨H, hH, hxH⟩ := (h71.2.2 x).mp (mem_cubeWeightSet.mpr hxT)
        exact ⟨H, List.mem_append_left _ hH, hxH⟩
      · have hdiff : hammingWeight x ∈ E \ symTrunc n iStar := Finset.mem_sdiff.mpr ⟨hxE, hxT⟩
        exact ⟨sliceHyperplane R n (hammingWeight x),
          List.mem_append_right _ (List.mem_map.mpr ⟨_, Finset.mem_toList.mpr hdiff, rfl⟩),
          (sliceHyperplane_containsBool_iff x).mpr rfl⟩
    · rintro ⟨H, hH, hxH⟩
      rcases List.mem_append.mp hH with h1 | h2
      · exact cubeWeightSet_mono hi_sub ((h71.2.2 x).mpr ⟨H, h1, hxH⟩)
      · rcases List.mem_map.mp h2 with ⟨t, ht, rfl⟩
        rw [Finset.mem_toList, Finset.mem_sdiff] at ht
        rw [sliceHyperplane_containsBool_iff] at hxH
        exact mem_cubeWeightSet.mpr (hxH ▸ ht.1)

/-- **Corollaries 6.2 & 7.2 (Complete Exact-Cover Collapse on `{0, 1}^n`):**
for every proper symmetric set `E ⊂ [0, n]` over `[Field F] [CharZero F]`,
`EHC_n(E) = EPC_n(E) = PHC_n(E) = PPC_n(E) = |E| - max {i ≤ ⌊n / 2⌋ : T_{n, i} ⊆ E}`. -/
theorem corollary6_2_and_7_2_exact_covers {F : Type*} [Field F] [CharZero F] {n : ℕ}
    {E : Finset ℕ} (hE : E ⊂ Finset.range (n + 1)) :
    ehcNum n F E = epcNum n F E ∧
    epcNum n F E = phcNum n F E ∧
    phcNum n F E = ppcNum n F E ∧
    ppcNum n F E = E.card - maxTruncContained n E := by
  have h14 := theorem1_4_and_1_5_cube_covers (F := F) hE
  have hineq := cover_inequalities (F := F) hE
  have hw := exactSymCoverWitness_spec F hE
  have hehc_le : ehcNum n F E ≤ E.card - maxTruncContained n E :=
    Nat.sInf_le ⟨exactSymCoverWitness F n E, hw.1.le, hw.2.1, hw.2.2⟩
  have hppc_eq : ppcNum n F E = E.card - maxTruncContained n E := h14.2.2
  have hphc_eq : phcNum n F E = E.card - maxTruncContained n E := h14.2.1.trans hppc_eq
  have hepc_eq : epcNum n F E = E.card - maxTruncContained n E :=
    le_antisymm (hineq.2.2.2.2.2.2.trans hehc_le) (hppc_eq ▸ hineq.2.2.2.2.1)
  have hehc_eq : ehcNum n F E = E.card - maxTruncContained n E :=
    le_antisymm hehc_le (hphc_eq ▸ hineq.2.2.2.2.2.1)
  exact ⟨hehc_eq.trans hepc_eq.symm, hepc_eq.trans hphc_eq.symm,
    hphc_eq.trans hppc_eq.symm, hppc_eq⟩

/-- **Proposition 6.3 (`EHC_n` Partial Characterizations + `[Venkitesh22-E6]` Index Repair):**
(a) `¬ T_{n, 1} ⊆ E ⇒ EHC_n(E) = |E|`,
(b) `n ≥ 2 ∧ T_{n, 1} ⊆ E ∧ ¬ T_{n, 2} ⊆ E ⇒ EHC_n(E) = |E| - 1`,
(c) `n ≥ 4 ⇒ EHC_n(T_{n, 2}) = 2`, together with valid repaired unit-vector witness lengths
`j + 1 + (n - j - 1) = n` for all `j ∈ [1, n - 1]` (`[Venkitesh22-E6]`). -/
theorem prop6_3_exact_hyperplane_cases {F : Type*} [Field F] [CharZero F] {n : ℕ}
    {E : Finset ℕ} (hE : E ⊂ Finset.range (n + 1)) :
    ((¬ symTrunc n 1 ⊆ E) → ehcNum n F E = E.card) ∧
    ((2 ≤ n → symTrunc n 1 ⊆ E → ¬ symTrunc n 2 ⊆ E → ehcNum n F E = E.card - 1)) ∧
    ((4 ≤ n → ehcNum n F (symTrunc n 2) = 2)) ∧
    (∀ j : ℕ, 1 ≤ j → j ≤ n - 1 → j + 1 + (n - j - 1) = n) := by
  have h72 := corollary6_2_and_7_2_exact_covers (F := F) hE
  have hehc_val : ehcNum n F E = E.card - maxTruncContained n E :=
    h72.1.trans (h72.2.1.trans (h72.2.2.1.trans h72.2.2.2))
  refine ⟨?_, ?_, ?_, fun j hj1 hj2 => by omega⟩
  · intro hnot1
    have hi0 : maxTruncContained n E = 0 := by
      have hprops := symTrunc_maxTruncContained_subset n E
      by_contra hpos
      have h1_le : 1 ≤ maxTruncContained n E := Nat.pos_of_ne_zero hpos
      exact hnot1 ((symTrunc_mono h1_le).trans hprops.2)
    rw [hehc_val, hi0, Nat.sub_zero]
  · intro hn2 h1 hnot2
    have hi1 : maxTruncContained n E = 1 := by
      apply le_antisymm
      · by_contra hgt
        have h2_le : 2 ≤ maxTruncContained n E := by omega
        exact hnot2 ((symTrunc_mono h2_le).trans (symTrunc_maxTruncContained_subset n E).2)
      · exact le_maxTruncContained (by omega) h1
    rw [hehc_val, hi1]
  · intro hn4
    have hT2 : symTrunc n 2 ⊂ Finset.range (n + 1) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨symTrunc_subset_range n 2, fun heq => ?_⟩
      have h2_mem : 2 ∈ symTrunc n 2 := by
        rw [heq]
        exact Finset.mem_range.mpr (by omega)
      rw [mem_symTrunc_iff] at h2_mem
      omega
    have h72T := corollary6_2_and_7_2_exact_covers (F := F) hT2
    have hehcT : ehcNum n F (symTrunc n 2) = (symTrunc n 2).card - maxTruncContained n (symTrunc n 2) :=
      h72T.1.trans (h72T.2.1.trans (h72T.2.2.1.trans h72T.2.2.2))
    have hi2 : maxTruncContained n (symTrunc n 2) = 2 := by
      apply le_antisymm
      · by_contra hgt
        have h3_le : 3 ≤ maxTruncContained n (symTrunc n 2) := by omega
        have hsub3 : symTrunc n 3 ⊆ symTrunc n 2 :=
          (symTrunc_mono h3_le).trans (symTrunc_maxTruncContained_subset n _).2
        have h2in : 2 ∈ symTrunc n 3 := mem_symTrunc_iff.mpr ⟨by omega, Or.inl (by omega)⟩
        have h2out := hsub3 h2in
        rw [mem_symTrunc_iff] at h2out
        omega
      · exact le_maxTruncContained (by omega) (Finset.Subset.refl _)
    rw [hehcT, card_symTrunc_of_le (by omega), hi2]

/-- **Optimal Tightening of `DY22ExactHyperplaneCoverCore.exactCover_symmetric_le_succ`:**
for every `[CommRing R] [CharZero R]` and every proper symmetric `S ⊂ Finset.univ` (`{0, 1}^n`),
there is an exact cover `C` of `S` in `DY22.IsExactHyperplaneCover` of size `|E| - i* ≤ n`
(strictly sharper than `DY22`'s `n + 1` slice cover), and over any `[Field F] [CharZero F]`,
EVERY arbitrary `DY22.IsExactHyperplaneCover C' S` (even without assuming `H.normal ≠ 0`)
has length `C'.length ≥ |E| - i*`. -/
theorem dy22_exactCover_symmetric_tightened {n : ℕ} (S : Finset (Fin n → Bool))
    (hS_proper : S ⊂ Finset.univ)
    (hsym : ∀ x y : Fin n → Bool, hammingWeight x = hammingWeight y → (x ∈ S ↔ y ∈ S)) :
    ∃ E : Finset ℕ, E ⊂ Finset.range (n + 1) ∧ S = cubeWeightSet n E ∧
      (∀ (R : Type*) [CommRing R] [CharZero R],
        ∃ C : List (AffineHyperplane R n),
          C.length = E.card - maxTruncContained n E ∧
          C.length ≤ n ∧
          IsExactHyperplaneCover C S) ∧
      (∀ (F : Type*) [Field F] [CharZero F] (C' : List (AffineHyperplane F n)),
        IsExactHyperplaneCover C' S →
          E.card - maxTruncContained n E ≤ C'.length) := by
  have hIsSym : IsSymmetricCubeSet S := fun σ x => by
    apply hsym
    unfold hammingWeight
    refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ _, hi.2⟩
    · intro i1 _ i2 _ heq
      exact σ.injective heq
    · intro j hj
      rw [Finset.mem_filter] at hj
      refine ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, σ.apply_symm_apply j⟩
      change x (σ (σ.symm j)) = true
      rw [σ.apply_symm_apply]
      exact hj.2
  obtain ⟨E, hE_sub, hSE⟩ := (symmetric_iff_exists_weightSet S).mp hIsSym
  have hE_ssub : E ⊂ Finset.range (n + 1) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hE_sub, fun hfull => ?_⟩
    apply hS_proper.ne
    rw [hSE, hfull, cubeWeightSet_eq_univ_iff]
  have hEcard_le : E.card ≤ n := by
    have hlt := Finset.card_lt_card hE_ssub
    rw [Finset.card_range] at hlt
    omega
  refine ⟨E, hE_ssub, hSE, fun R _ _ => ?_, fun F _ _ C' hC' => ?_⟩
  · have hw := exactSymCoverWitness_spec R hE_ssub
    refine ⟨exactSymCoverWitness R n E, hw.1, hw.1 ▸ (Nat.sub_le _ _).trans hEcard_le, ?_⟩
    rw [hSE]
    exact hw.2.2
  · classical
    let C_nz := C'.filter fun H => decide (H.normal ≠ 0)
    have hC_nz_cov : IsExactBoolHyperplaneCover E C_nz := by
      refine ⟨fun H hH => ?_, fun x => ?_⟩
      · rw [List.mem_filter] at hH
        exact of_decide_eq_true hH.2
      · rw [← hSE, hC' x]
        constructor
        · rintro ⟨H, hH, hxH⟩
          refine ⟨H, List.mem_filter.mpr ⟨hH, decide_eq_true fun hzero => ?_⟩, hxH⟩
          obtain ⟨x0, hx0⟩ : ∃ x0 : Fin n → Bool, x0 ∉ S := by
            by_contra hall
            push Not at hall
            exact hS_proper.ne (Finset.eq_univ_iff_forall.mpr hall)
          have hev_all : ∀ y : Fin n → Bool, H.evalBool y = 0 := fun y => by
            unfold AffineHyperplane.evalBool
            simp [hzero]
          have h0 : (0 : F) = H.offset := by
            unfold AffineHyperplane.containsBool at hxH
            rw [hev_all x] at hxH
            exact hxH
          have hx0_in : x0 ∈ S := (hC' x0).mpr ⟨H, hH, by
            unfold AffineHyperplane.containsBool
            rw [hev_all x0]
            exact h0⟩
          exact hx0 hx0_in
        · rintro ⟨H, hH, hxH⟩
          exact ⟨H, (List.mem_filter.mp hH).1, hxH⟩
    have h72 := corollary6_2_and_7_2_exact_covers (F := F) hE_ssub
    have hehc_val : ehcNum n F E = E.card - maxTruncContained n E :=
      h72.1.trans (h72.2.1.trans (h72.2.2.1.trans h72.2.2.2))
    rw [← hehc_val]
    exact (Nat.sInf_le (s := {d : ℕ | ∃ C : List (AffineHyperplane F n),
      C.length ≤ d ∧ IsExactBoolHyperplaneCover E C}) ⟨C_nz, le_rfl, hC_nz_cov⟩).trans
      (List.length_filter_le _ _)

/-! ## Section 4: `Conjecture 6.4` Refutation & Negative Controls (`NC-V1..V6`, `NC-Alg1`) -/

/-- **Refutation of `Conjecture 6.4` (`n = 6, E = T_{6, 3}`):**
`T_{6, 2} ⊆ T_{6, 3} ⊂ [0, 6]` and `|T_{6, 3}| = 6`, so `Conjecture 6.4` predicted
`EHC_6(T_{6, 3}) = |E| - 2 = 4`, whereas repaired `Corollary 7.2` yields `EHC_6(T_{6, 3}) = 3 < 4`. -/
theorem conj6_4_refutation (F : Type*) [Field F] [CharZero F] :
    let E := symTrunc 6 3
    symTrunc 6 2 ⊆ E ∧ E ⊂ Finset.range 7 ∧ E.card = 6 ∧
      ehcNum 6 F E = 3 ∧ ehcNum 6 F E < E.card - 2 := by
  intro E
  have h23 : symTrunc 6 2 ⊆ E := symTrunc_mono (n := 6) (by omega)
  have hE_ss : E ⊂ Finset.range 7 := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨symTrunc_subset_range 6 3, fun heq => ?_⟩
    have h3 : 3 ∈ E := by rw [heq]; exact Finset.mem_range.mpr (by omega)
    rw [mem_symTrunc_iff] at h3
    omega
  have hcard : E.card = 6 := card_symTrunc_of_le (n := 6) (i := 3) (by omega)
  have hi3 : maxTruncContained 6 E = 3 :=
    le_antisymm
      (by have h := (symTrunc_maxTruncContained_subset 6 E).1; omega)
      (le_maxTruncContained (n := 6) (i := 3) (by omega) (Finset.Subset.refl _))
  have h72 := corollary6_2_and_7_2_exact_covers (F := F) hE_ss
  have hehc3 : ehcNum 6 F E = 3 := by
    have h := h72.1.trans (h72.2.1.trans (h72.2.2.1.trans h72.2.2.2))
    rw [h, hcard, hi3]
  refine ⟨h23, hE_ss, hcard, hehc3, ?_⟩
  omega

section
open Classical

/-- **`[Venkitesh22-E1]` Negative Control (`NC-V1`, Reversed Inequality `PPC ≥ PHC`):**
over the uniform grid `G = [0, 2]^2` (`3 × 3` points) and `E = {0, 1, 3, 4}`, the degree-2
polynomial `X_0^2 - X_0 X_1 + X_1^2 - X_0 - X_1` vanishes on all `6` points of `S_G(E)` and
avoids all `3` middle points `{(2,0), (1,1), (0,2)}` (`PPC_G(E) ≤ 2`), whereas every affine line
avoiding `{(2,0), (1,1), (0,2)}` hits at most `2` points of `S_G(E)`, forcing `PHC_G(E) ≥ 3 > 2`. -/
theorem nc_v1_reversed_ppc_phc {F : Type*} [Field F] [CharZero F] :
    let grid012 : Finset (ℕ × ℕ) :=
      Finset.range 3 ×ˢ Finset.range 3
    let isWt : ℕ × ℕ → Prop := fun p => p.1 + p.2 ∈ ({0, 1, 3, 4} : Finset ℕ)
    let P : MvPolynomial (Fin 2) F :=
      X 0 * (X 0 - 1) - X 0 * X 1 + X 1 * (X 1 - 1)
    let evalNat : MvPolynomial (Fin 2) F → ℕ × ℕ → F := fun Q p =>
      MvPolynomial.eval (fun r => if r = 0 then (p.1 : F) else (p.2 : F)) Q
    P.totalDegree ≤ 2 ∧
    (∀ p ∈ grid012, isWt p ↔ evalNat P p = 0) ∧
    (∀ a b c : F, ¬ (a = 0 ∧ b = 0) →
      (∀ p ∈ grid012, ¬ isWt p → a * (p.1 : F) + b * (p.2 : F) ≠ c) →
      (grid012.filter fun p => isWt p ∧ a * (p.1 : F) + b * (p.2 : F) = c).card ≤ 2) := by
  intro grid012 isWt P evalNat
  have hPdeg : P.totalDegree ≤ 2 := by
    dsimp only [P]
    have hX0 : (X (0 : Fin 2) : MvPolynomial (Fin 2) F).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_X (0 : Fin 2)).le
    have hX1 : (X (1 : Fin 2) : MvPolynomial (Fin 2) F).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_X (1 : Fin 2)).le
    have h1 : (1 : MvPolynomial (Fin 2) F).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_one (R := F) (σ := Fin 2)).le.trans (Nat.zero_le 1)
    have hX0_1 : (X (0 : Fin 2) - 1 : MvPolynomial (Fin 2) F).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_sub _ _).trans (max_le hX0 h1)
    have hX1_1 : (X (1 : Fin 2) - 1 : MvPolynomial (Fin 2) F).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_sub _ _).trans (max_le hX1 h1)
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
      · exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  refine ⟨hPdeg, fun p hp => ?_, fun a b c hab hmiss => ?_⟩
  · rcases p with ⟨u, v⟩
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    have hev : evalNat P (u, v) =
        (u : F) * ((u : F) - 1) - (u : F) * (v : F) + (v : F) * ((v : F) - 1) := by
      simp [evalNat, P]
    rw [hev]
    dsimp only [isWt]
    rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl <;>
      rcases (show v = 0 ∨ v = 1 ∨ v = 2 by omega) with rfl | rfl | rfl <;>
      simp <;> norm_num
  · have h20 : a * 2 + b * 0 ≠ c := by
      simpa using hmiss (2, 0) (by decide) (by decide)
    have h11 : a * 1 + b * 1 ≠ c := by
      simpa using hmiss (1, 1) (by decide) (by decide)
    have h02 : a * 0 + b * 2 ≠ c := by
      simpa using hmiss (0, 2) (by decide) (by decide)
    let S_pts : Finset (ℕ × ℕ) :=
      grid012.filter fun p => isWt p ∧ a * (p.1 : F) + b * (p.2 : F) = c
    by_contra hgt
    have h3 : 3 ≤ S_pts.card := Nat.lt_of_not_ge (fun h => hgt h)
    obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq h3
    have hall_wt : ∀ p ∈ t, p ∈ grid012 ∧ isWt p ∧ a * (p.1 : F) + b * (p.2 : F) = c := by
      intro p hp
      have hm : p ∈ grid012 ∧ (isWt p ∧ a * (p.1 : F) + b * (p.2 : F) = c) :=
        Finset.mem_filter.mp (ht_sub hp)
      exact ⟨hm.1, hm.2⟩
    let sixPts : Finset (ℕ × ℕ) := {(0, 0), (1, 0), (0, 1), (2, 1), (1, 2), (2, 2)}
    have ht_in_six : t ⊆ sixPts := by
      intro p hp
      rcases hall_wt p hp with ⟨hg, hwt, _⟩
      rcases p with ⟨u, v⟩
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hg
      dsimp only [isWt] at hwt
      rcases (show u = 0 ∨ u = 1 ∨ u = 2 by omega) with rfl | rfl | rfl <;>
        rcases (show v = 0 ∨ v = 1 ∨ v = 2 by omega) with rfl | rfl | rfl
      all_goals first | (exfalso; revert hwt; decide) | decide
    have collinear_absurd : ∀ p1 ∈ t, ∀ p2 ∈ t, ∀ p3 ∈ t,
        ((p2.1 : ℤ) - p1.1) * ((p3.2 : ℤ) - p1.2) -
          ((p3.1 : ℤ) - p1.1) * ((p2.2 : ℤ) - p1.2) ≠ 0 → False := by
      intro p1 hp1 p2 hp2 p3 hp3 hdet
      have e1 := (hall_wt p1 hp1).2.2
      have e2 := (hall_wt p2 hp2).2.2
      have e3 := (hall_wt p3 hp3).2.2
      let dF : F :=
        ((((p2.1 : ℤ) - p1.1) * ((p3.2 : ℤ) - p1.2) -
          ((p3.1 : ℤ) - p1.1) * ((p2.2 : ℤ) - p1.2) : ℤ) : F)
      have hdF : dF ≠ 0 := Int.cast_ne_zero.mpr hdet
      have ha_mul : dF * a = 0 := by
        dsimp only [dF]
        push_cast
        have hring :
            (((p2.1 : F) - p1.1) * ((p3.2 : F) - p1.2) -
              ((p3.1 : F) - p1.1) * ((p2.2 : F) - p1.2)) * a =
            ((p3.2 : F) - p1.2) * ((a * p2.1 + b * p2.2) - (a * p1.1 + b * p1.2)) -
            ((p2.2 : F) - p1.2) * ((a * p3.1 + b * p3.2) - (a * p1.1 + b * p1.2)) := by
          ring
        rw [hring, e1, e2, e3]
        ring
      have hb_mul : dF * b = 0 := by
        dsimp only [dF]
        push_cast
        have hring :
            (((p2.1 : F) - p1.1) * ((p3.2 : F) - p1.2) -
              ((p3.1 : F) - p1.1) * ((p2.2 : F) - p1.2)) * b =
            ((p2.1 : F) - p1.1) * ((a * p3.1 + b * p3.2) - (a * p1.1 + b * p1.2)) -
            ((p3.1 : F) - p1.1) * ((a * p2.1 + b * p2.2) - (a * p1.1 + b * p1.2)) := by
          ring
        rw [hring, e1, e2, e3]
        ring
      exact hab ⟨(mul_eq_zero.mp ha_mul).resolve_left hdF,
        (mul_eq_zero.mp hb_mul).resolve_left hdF⟩
    by_cases h00 : (0, 0) ∈ t
    · have e00 := (hall_wt (0, 0) h00).2.2
      have hsub3 : t ⊆ ({(0, 0), (2, 1), (1, 2)} : Finset (ℕ × ℕ)) := by
        intro q hq
        have eq := (hall_wt q hq).2.2
        have hqs : q ∈ sixPts := ht_in_six hq
        simp only [sixPts, Finset.mem_insert, Finset.mem_singleton] at hqs
        rcases hqs with rfl | rfl | rfl | rfl | rfl | rfl
        · simp
        · have hc : a * 2 + b * 0 = c := by
            have hring : a * 2 + b * 0 =
                2 * (a * ((1 : ℕ) : F) + b * ((0 : ℕ) : F)) -
                  (a * ((0 : ℕ) : F) + b * ((0 : ℕ) : F)) := by
              norm_num; ring
            rw [hring, eq, e00]
            ring
          exact False.elim (h20 hc)
        · have hc : a * 0 + b * 2 = c := by
            have hring : a * 0 + b * 2 =
                2 * (a * ((0 : ℕ) : F) + b * ((1 : ℕ) : F)) -
                  (a * ((0 : ℕ) : F) + b * ((0 : ℕ) : F)) := by
              norm_num; ring
            rw [hring, eq, e00]
            ring
          exact False.elim (h02 hc)
        · simp
        · simp
        · have h2c : 2 * (a * 1 + b * 1) = 2 * c := by
            have hring : 2 * (a * 1 + b * 1) =
                (a * ((2 : ℕ) : F) + b * ((2 : ℕ) : F)) +
                  (a * ((0 : ℕ) : F) + b * ((0 : ℕ) : F)) := by
              norm_num; ring
            rw [hring, eq, e00]
            ring
          exact False.elim (h11 (mul_left_cancel₀ two_ne_zero h2c))
      have ht_eq : t = {(0, 0), (2, 1), (1, 2)} :=
        Finset.eq_of_subset_of_card_le hsub3
          (by rw [ht_card]; decide)
      exact collinear_absurd (0, 0) (by rw [ht_eq]; decide)
        (2, 1) (by rw [ht_eq]; decide) (1, 2) (by rw [ht_eq]; decide) (by decide)
    · let fivePts : Finset (ℕ × ℕ) := {(1, 0), (0, 1), (2, 1), (1, 2), (2, 2)}
      have ht_five : t ⊆ fivePts := by
        intro q hq
        have hqs := ht_in_six hq
        simp only [sixPts, Finset.mem_insert, Finset.mem_singleton] at hqs
        rcases hqs with rfl | hrest
        · exact False.elim (h00 hq)
        · simp only [fivePts, Finset.mem_insert, Finset.mem_singleton]
          exact hrest
      have hdet_five : ∀ p1 ∈ fivePts, ∀ p2 ∈ fivePts, ∀ p3 ∈ fivePts,
          p1 ≠ p2 → p1 ≠ p3 → p2 ≠ p3 →
          ((p2.1 : ℤ) - p1.1) * ((p3.2 : ℤ) - p1.2) -
            ((p3.1 : ℤ) - p1.1) * ((p2.2 : ℤ) - p1.2) ≠ 0 := by decide
      obtain ⟨p1, p2, p3, hp1, hp2, hp3, h12, h13, h23⟩ :=
        Finset.two_lt_card_iff.mp (by omega : 2 < t.card)
      exact collinear_absurd p1 hp1 p2 hp2 p3 hp3
        (hdet_five p1 (ht_five hp1) p2 (ht_five hp2) p3 (ht_five hp3) h12 h13 h23)

end

/-- Broken `Lemma 7.1` hyperplane formula printed in the paper (`-(n - 2i + j) X_{i-1-j} + ∑_{t ≥ i-j} X_t - j`
in 1-based indices). -/
def brokenLem71Hyperplane (R : Type*) [CommRing R] (n i j : ℕ) : AffineHyperplane R n where
  normal := fun r =>
    if r.1 + 1 = i - 1 - j then -((n : ℤ) - 2 * (i : ℤ) + (j : ℤ) : ℤ) else
      if i - j ≤ r.1 + 1 then 1 else 0
  offset := (j : R)

/-- **`[Venkitesh22-E2]` Negative Control (`NC-V2`):**
the paper's printed `Lemma 7.1` fails at `n = 4, i = 2` (both hyperplanes miss `1^4 ∈ T_{4, 2}`
and `j = 1` references out-of-range 1-based index `X_0`), and `⌈n / 2⌉` fails at `n = 3`
(`T_{3, 2} = [0, 3]` is not proper). -/
theorem nc_v2_broken_lem7_1_and_ceil :
    let allOnes4 : Fin 4 → Bool := fun _ => true
    hammingWeight allOnes4 ∈ symTrunc 4 2 ∧
    ¬ (brokenLem71Hyperplane ℤ 4 2 0).containsBool allOnes4 ∧
    ¬ (brokenLem71Hyperplane ℤ 4 2 1).containsBool allOnes4 ∧
    (2 - 1 - 1 = 0) ∧
    symTrunc 3 ((3 + 1) / 2) = Finset.range 4 := by
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · decide
  · unfold AffineHyperplane.containsBool AffineHyperplane.evalBool brokenLem71Hyperplane
    decide
  · unfold AffineHyperplane.containsBool AffineHyperplane.evalBool brokenLem71Hyperplane
    decide
  · decide

/-- **`[Venkitesh22-E3]` Negative Control (`NC-V3`, Refutation of `PC_G = PPC_G`):**
on `{0, 1}^4` with `E = {0, 1, 3} ⊂ [0, 4]`, `PC_4(E) = 2 < 3 = PPC_4(E)` (and `HC_4 = 2 < 3 = PHC_4`). -/
theorem nc_v3_pc_lt_ppc (F : Type*) [Field F] [CharZero F] :
    let E : Finset ℕ := {0, 1, 3}
    E ⊂ Finset.range 5 ∧
    pcNum 4 F E = 2 ∧
    ppcNum 4 F E = 3 ∧
    pcNum 4 F E < ppcNum 4 F E := by
  intro E
  have hE : E ⊂ Finset.range 5 := by decide
  have h14 := theorem1_4_and_1_5_cube_covers (F := F) hE
  have hL1 : lBar 4 1 E = Finset.range 5 := by decide
  have hL2 : lBar 4 2 E ≠ Finset.range 5 := by decide
  have hadm2 : IsDAdmitting 4 2 E := ((prop1_8_lBar_char hE.subset (by omega)).1).mp hL2
  have hmin_le : minAdmitting 4 E ≤ 2 := Nat.sInf_le hadm2
  have hnot0 : ¬ IsDAdmitting 4 0 E := by
    intro h0
    have hL0 := ((prop1_8_lBar_char hE.subset (by omega)).1).mpr h0
    exact hL0 (by decide)
  have hnot1 : ¬ IsDAdmitting 4 1 E := by
    intro h1
    have hL1' := ((prop1_8_lBar_char hE.subset (by omega)).1).mpr h1
    exact hL1' hL1
  have hmin_ge : 2 ≤ minAdmitting 4 E := by
    refine le_csInf ⟨2, hadm2⟩ ?_
    intro d hd
    by_contra hlt
    have hcases : d = 0 ∨ d = 1 := by omega
    rcases hcases with rfl | rfl
    · exact hnot0 hd
    · exact hnot1 hd
  have hpc2 : pcNum 4 F E = 2 := h14.1.2.trans (le_antisymm hmin_le hmin_ge)
  have hi0 : maxTruncContained 4 E = 0 := by decide
  have hcard : E.card = 3 := by decide
  have hppc3 : ppcNum 4 F E = 3 := by rw [h14.2.2, hcard, hi0]
  refine ⟨hE, hpc2, hppc3, by omega⟩

/-- **`[Venkitesh22-E4]` Negative Control (`NC-V4`, Witness Length Mismatch):**
the paper's printed length `n + i - 1` disagrees with `n` whenever `i ≠ 1` (e.g., `(2, 0)` and
`(4, 2)`), whereas repaired `canonWitnessVec n i j` has exact domain `Fin n` and weight `j`. -/
theorem nc_v4_witness_length_mismatch :
    (∀ n i : ℕ, i ≠ 1 → 1 ≤ n + i → n + i - 1 ≠ n) ∧
    (2 + 0 - 1 ≠ 2) ∧ (4 + 2 - 1 ≠ 4) ∧
    (∀ n i j : ℕ, i ≤ j → j + i ≤ n → hammingWeight (canonWitnessVec n i j) = j) :=
  ⟨fun _ _ hi h => by omega, by decide, by decide, fun _ _ _ hi hj =>
    hammingWeight_canonWitnessVec hi hj⟩

/-- **`[Venkitesh22-E5]` Negative Control (`NC-V5`, `Proposition 5.2` Parity Bug):**
at `k = 3, i = 1`, `F_1 = E_{2, 0} ∩ [k - i, k + i] = {2, 4}` has cardinality `2 ≠ 1`, refuting
the paper's claim `|F_i| = i` for odd `i`. -/
theorem nc_v5_prop5_2_parity_bug :
    (modWeightSet 6 2 0 ∩ Finset.Icc (3 - 1) (3 + 1)).card = 2 ∧
    (modWeightSet 6 2 0 ∩ Finset.Icc (3 - 1) (3 + 1)).card ≠ 1 := by
  decide

/-- **`[Venkitesh22-E6]` Negative Control (`NC-V6`, `Proposition 6.3(c)` Index Out-of-Range):**
the printed index range `j ∈ [2, n]` hits `j = n` where `j + 1 > n`, exceeding ambient dimension
`n` (e.g. `n = 4, j = 4`), whereas repaired `1 ≤ j ≤ n - 1` yields valid total length `n`. -/
theorem nc_v6_prop6_3c_index_oob :
    (¬ (4 + 1 ≤ 4)) ∧
    (∀ n j : ℕ, 1 ≤ j → j ≤ n - 1 → j + 1 ≤ n ∧ j + 1 + (n - j - 1) = n) :=
  ⟨by omega, fun n j h1 h2 => ⟨by omega, by omega⟩⟩

/-- Literal unguarded `Algorithm 1` without the `d = 0` guard. -/
def alg1LBarUnguarded (a b d : ℕ) (E : Finset ℕ) : Finset ℕ :=
  if hlt : a < b then
    if b = a + 1 then E
    else if b - a ≤ d ∨ E.card ≤ d then E
    else {a, b} ∪ alg1LBarUnguarded (a + 1) (b - 1) (d - 1) (E \ {a, b})
  else E
termination_by b - a
decreasing_by omega

/-- **`NC-Alg1` Negative Control (`Algorithm 1` `d = 0` Underflow):**
without the `d = 0` guard, `alg1LBarUnguarded 0 3 0 {0} = {0, 3} ≠ Finset.Icc 0 3`, whereas
repaired `alg1LBar 0 3 0 {0} = Finset.Icc 0 3 = lBarInterval 0 3 0 {0}`. -/
theorem nc_alg1_d0_underflow :
    alg1LBarUnguarded 0 3 0 {0} = ({0, 3} : Finset ℕ) ∧
    alg1LBarUnguarded 0 3 0 {0} ≠ Finset.Icc 0 3 ∧
    alg1LBar 0 3 0 {0} = Finset.Icc 0 3 ∧
    lBarInterval 0 3 0 {0} = Finset.Icc 0 3 := by
  have h12 : alg1LBarUnguarded 1 2 0 ({0} \ {0, 3}) = ∅ := by
    rw [alg1LBarUnguarded]
    simp
  have h1 : alg1LBarUnguarded 0 3 0 {0} = ({0, 3} : Finset ℕ) := by
    rw [alg1LBarUnguarded]
    have hcard : ({0} : Finset ℕ).card = 1 := Finset.card_singleton 0
    simp [hcard, h12]
  refine ⟨h1, ?_, ?_, ?_⟩
  · rw [h1]
    decide
  · rw [alg1LBar_eq_lBarInterval 3 0 3 0 {0} rfl (by omega) (by omega) (by decide)]
    exact ((prop3_7_bar_recursion (a := 0) (b := 3) (d := 0) (E := {0}) (by decide)).1 rfl).2
      ⟨0, by decide⟩
  · exact ((prop3_7_bar_recursion (a := 0) (b := 3) (d := 0) (E := {0}) (by decide)).1 rfl).2
      ⟨0, by decide⟩

end PNP.Venkitesh22ExactSymmetricCoverTheorem

