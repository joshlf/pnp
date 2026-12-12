/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BL13ExactNegModQImmunityTheorem
import PNP.Smol93AC0pLinearAlgebraLBTheorem
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Beck–Li (2013) Repaired Hilbert Correlation, Carlet–Feng Arcs, & `AC⁰[p]`/`AC⁰[⊕]` Lower Bounds

This module formalizes Section 7 of Chris Beck and Yuan Li, *"Represent MOD function by low degree
polynomial with unbounded one-sided error"*, `arXiv:1304.0713v1`
(`https://doi.org/10.48550/arXiv.1304.0713`), closing directly onto `AC0pDagCircuit` and
`ac0pDag_razborov_smolensky_approx` in `PNP.Smol93AC0pLinearAlgebraLBTheorem`, and repairing all
mathematical defects found during adversarial verification:

1. **Hilbert Function & Repaired `Theorem 7.3` (`Section 1`):**
   - Defines `hilbertFn F m S = dim_F(res_S(PolyLe F n m))` and proves its exact rank-nullity
     duality with immunity (`bl13_hilbertFn_add_vanish`, `bl13_hilbertFn_eq_binomSum_of_immunity`).
   - Refutes the paper's `"(all nonzero is viewed as 1)"` statement of Theorem 7.3 over `𝔽_3` at
     `n = 3, d = 2, m = 0, S = {000}` (`bl13_thm7_3_f3_nonzero_as_one_counterexample`:
     `g(x) = x₀ + x₁ + x₂ + 2 x₀ x₁` has `0` nonzero-as-1 errors while `2 h₀(S) - |S| = 1`).
   - Proves **Repaired Theorem 7.3 (`bl13_thm7_3_repaired_strict_01`)** universally over every field
     `F` under strict `{0, 1}` agreement via the alternating inner product
     `⟨u, v⟩ = ∑ (-1)^{|x|} u(x) v(x)`: `2 * hilbertFn F m S ≤ |S| + |E|` whenever `d + 2m < n`.
2. **Sharp `MOD_q` vs `AC⁰[p]` Bounds Eliminating Smolensky's `2^{q-2}` Loss (`Section 2`):**
   - Proves the exact complex-exponential Hamming-weight equidistribution bound
     `|q · |{x : q ∣ |x|}| - 2^n| ≤ (q - 1) · (2 (1 - 2 / q^2))^n` (`bl13_modQZero_card_approx`)
     and the sharp central-binomial bound `C(2k, k)^2 · (3k + 1) ≤ (2^{2k})^2`
     (`central_binom_sq_three_bound`).
   - Combines Theorem 3.4, Repaired Theorem 7.3, and `ac0pDag_razborov_smolensky_approx` to prove
     exact correlation and size lower bounds for `AC0pDagCircuit n p` against `MOD_q` (prime or
     composite `q` with a divisor `r ≥ 2`, `p ∤ r`), achieving **`p^ℓ ≤ 2 * q * S`** (linear `2q`
     vs. Smolensky's exponential `4 * 2^{q-2}` in `smol93_prob_poly_to_ac0p_modq_circuit_lb`) plus a
     concrete `n = 1024, q = 7, d = 4` witness (`> 13 / 1000 > 1 / 128`).
3. **Univariate `𝔽_{2^n}` Degree, Repaired `Theorem 7.4a/b`, & `Λ_q` Refutations (`Section 3`):**
   - Proves the exact `𝔽_{2^n}` univariate-to-multilinear degree correspondence
     (`polyLe_eq_span_pow_binWeight`).
   - Proves **Repaired Theorem 7.4a (`bl13_thm7_4a_lambdaQ_noncollision`)** under explicit
     non-collision modulo `t = (2^n - 1) / q`.
   - Refutes unrepaired Theorem 7.4 on `Λ_q` with `decide` witnesses at `n = 6, 8, 10, 12` AND two
     infinite constructive algebraic families: `n = 2k (k ≥ 3), q = 2^k + 1` (`Tr(y^q) = 0`) and
     `q = 3, n = 4s (s ≥ 3)` (`Tr(x^{I₁} + x^{I₂}) ∈ PolyLe (ZMod 2) (4s) (s + 1)` vanishing on all
     cubes `y^3`, including `n = 12, I₁ = 1376, I₂ = 11`).
   - Proves **Unconditional Theorem 7.4b (`bl13_thm7_4b_carlet_feng_exact_hilbert`)**: partitioning
     `𝔽_{2^n}` into Carlet–Feng consecutive cyclic arcs `Q_0, ..., Q_{q-1}` yields exact Hilbert
     rank **`hilbertFn (ZMod 2) d Q_r = min |Q_r| (binomSum n d)`** in both `≤ |Q_r|` and `> |Q_r|`
     regimes without any collision hypothesis.
4. **`Theorem 7.5` — Binary & `q`-ary `AC⁰[⊕]` `2^{n^{1/((2+ε)h)}}` Correlation Bounds (`Section 4`):**
   - Proves exact finite and asymptotic `2^{n^{1/((2+ε)h)}}` `AC0pDagCircuit` correlation lower
     bounds for `MOD_q` vs `AC⁰[p]` and for binary & `q`-ary Carlet–Feng blocks `Q_0..Q_{q-1}` over
     `GaloisField 2 n` vs `AC⁰[⊕]` (repairing the paper's simultaneous agreement set
     `S' := Ag ∩ ⋂_r agreeSet (g r) (C r)`).
-/

set_option autoImplicit false

namespace PNP.BL13CarletFengAndAC0ParityLBTheorem

open scoped BigOperators
open PNP.Smol93HilbertDimensionCore
open PNP.Smol93ExactModAndMajDegreeCore
open PNP.Smol93AC0pLinearAlgebraLBTheorem
open PNP.BL13ModQIdealImmunityCore
open PNP.BL13ExactNegModQImmunityTheorem

/-! ## Section 1: Hilbert Function & Repaired Theorem 7.3 (`2 h_m(S) - |S| ≤ |E|`) -/

/-- **Definition 7.2 (Beck–Li 2013):** Hilbert function `h_m(S) = dim_F(res_S(PolyLe F n m))`. -/
noncomputable def hilbertFn (F : Type*) [Field F] {n : Nat} (m : Nat)
    (S : Finset (Cube n)) : Nat :=
  Module.finrank F ((PolyLe F n m).map (resMap F S))

/-- Exact rank-nullity relation between `hilbertFn F m S` and degree-`≤ m` annihilators of `S`. -/
theorem bl13_hilbertFn_add_vanish (F : Type*) [Field F] {n : Nat} (m : Nat)
    (S : Finset (Cube n)) :
    hilbertFn F m S + Module.finrank F ↥(PolyLe F n m ⊓ LinearMap.ker (resMap F S)) =
      binomSum n m := by
  let φ : PolyLe F n m →ₗ[F] (S → F) := (resMap F S).domRestrict (PolyLe F n m)
  have hrn := LinearMap.finrank_range_add_finrank_ker φ
  have hrange : LinearMap.range φ = (PolyLe F n m).map (resMap F S) := by
    ext y; simp [φ, Submodule.mem_map]
  have hker : Module.finrank F (LinearMap.ker φ) =
      Module.finrank F ↥(PolyLe F n m ⊓ LinearMap.ker (resMap F S)) := by
    let e : LinearMap.ker φ ≃ₗ[F] ↥(PolyLe F n m ⊓ LinearMap.ker (resMap F S)) :=
      { toFun := fun v => ⟨v.1.1, v.1.2, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp v.2)⟩
        invFun := fun v => ⟨⟨v.1, v.2.1⟩, LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp v.2.2)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact e.finrank_eq
  rw [hrange, hker, finrank_polyLe] at hrn
  exact hrn

/-- If the immunity of `Sᶜ` (`fun x => decide (x ∉ S)`) is `≥ m + 1`, then `h_m(S) = binomSum n m`. -/
theorem bl13_hilbertFn_eq_binomSum_of_immunity (F : Type*) [Field F] {n m : Nat}
    (S : Finset (Cube n)) (himm : HasImmunityGe F (fun x => decide (x ∉ S)) (m + 1)) :
    hilbertFn F m S = binomSum n m := by
  have hbot : (PolyLe F n m ⊓ LinearMap.ker (resMap F S)) = ⊥ := by
    rw [eq_bot_iff]
    intro f hf
    rcases hf with ⟨hf_deg, hf_ker⟩
    have hf_ideal : InBoolIdeal F (fun x => decide (x ∉ S)) f := by
      intro x hx
      have hxS : x ∈ S := by simpa using hx
      exact congrFun (LinearMap.mem_ker.mp hf_ker) ⟨x, hxS⟩
    exact (Submodule.mem_bot F).mpr (himm m (Nat.lt_succ_self m) f hf_deg hf_ideal)
  have hrn := bl13_hilbertFn_add_vanish F m S
  rw [hbot, finrank_bot, add_zero] at hrn
  exact hrn

/-- `hilbertFn F m S` is monotone in `m` and bounded above by `S.card` and `binomSum n m`. -/
theorem bl13_hilbertFn_bounds (F : Type*) [Field F] {n : Nat} (m : Nat) (S : Finset (Cube n)) :
    hilbertFn F m S ≤ S.card ∧
    hilbertFn F m S ≤ binomSum n m ∧
    (∀ m', m ≤ m' → hilbertFn F m S ≤ hilbertFn F m' S) := by
  refine ⟨?_, ?_, ?_⟩
  · calc hilbertFn F m S ≤ Module.finrank F (S → F) := Submodule.finrank_le _
      _ = S.card := finrank_resTarget F S
  · have := bl13_hilbertFn_add_vanish F m S; omega
  · intro m' hm'
    exact Submodule.finrank_mono (Submodule.map_mono (polyLe_mono F hm'))

private def flipBit {n : Nat} (i₀ : Fin n) (x : Cube n) : Cube n :=
  fun i => if i = i₀ then !(x i₀) else x i

private theorem flipBit_invol {n : Nat} (i₀ : Fin n) (x : Cube n) :
    flipBit i₀ (flipBit i₀ x) = x := by
  funext i
  by_cases h : i = i₀ <;> simp [flipBit, h]

private theorem hammingWeight_flipBit_false {n : Nat} (i₀ : Fin n) (x : Cube n)
    (hx : x i₀ = false) :
    hammingWeight (flipBit i₀ x) = hammingWeight x + 1 := by
  dsimp only [hammingWeight]
  have hEq : Finset.univ.filter (fun i : Fin n => flipBit i₀ x i = true) =
      insert i₀ (Finset.univ.filter (fun i : Fin n => x i = true)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, flipBit]
    by_cases h : i = i₀
    · subst h; simp [hx]
    · simp [h]
  have hnot : i₀ ∉ Finset.univ.filter (fun i : Fin n => x i = true) := by simp [hx]
  rw [hEq, Finset.card_insert_of_notMem hnot]

/-- **Alternating-Sign Sum Annihilation:** Over ANY field `F` (of arbitrary characteristic,
including characteristic `2`), every polynomial `h ∈ PolyLe F n k` with `k < n` satisfies
`∑ x : Cube n, (-1)^{|x|} * h x = 0`. -/
theorem altSum_eq_zero_of_polyLe_lt (F : Type*) [Field F] {n k : Nat} (hk : k < n)
    {h : FuncSpace F n} (hh : h ∈ PolyLe F n k) :
    ∑ x : Cube n, ((-1 : F) ^ hammingWeight x) * h x = 0 := by
  induction hh using Submodule.span_induction with
  | mem f hf =>
    rcases hf with ⟨⟨T, hT⟩, rfl⟩
    have hnot_univ : T ≠ Finset.univ := by
      intro hEq
      have hcard : T.card = n := by rw [hEq, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨i₀, _, hi₀⟩ : ∃ i₀ ∈ (Finset.univ : Finset (Fin n)), i₀ ∉ T := by
      by_contra hall
      push Not at hall
      apply hnot_univ
      ext i; simp [hall i]
    let C0 : Finset (Cube n) := Finset.univ.filter (fun x => x i₀ = false)
    let C1 : Finset (Cube n) := Finset.univ.filter (fun x => x i₀ = true)
    have hunion : (Finset.univ : Finset (Cube n)) = C0 ∪ C1 := by
      ext x; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff, C0, C1]
      cases x i₀ <;> simp
    have hdisj : Disjoint C0 C1 := by
      rw [Finset.disjoint_left]
      intro x h0 h1
      have a0 := (Finset.mem_filter.mp h0).2
      have a1 := (Finset.mem_filter.mp h1).2
      rw [a0] at a1; cases a1
    rw [hunion, Finset.sum_union hdisj]
    have hsum1 : ∑ x ∈ C1, ((-1 : F) ^ hammingWeight x) * monomialFun F T x =
        ∑ x ∈ C0, -(((-1 : F) ^ hammingWeight x) * monomialFun F T x) := by
      symm
      apply Finset.sum_bij (fun x _ => flipBit i₀ x)
      · intro x hx
        have hx0 := (Finset.mem_filter.mp hx).2
        simp [C1, flipBit, hx0]
      · intro x₁ _ x₂ _ hEq
        have := congrArg (flipBit i₀) hEq
        rwa [flipBit_invol, flipBit_invol] at this
      · intro y hy
        have hy1 := (Finset.mem_filter.mp hy).2
        refine ⟨flipBit i₀ y, ?_, flipBit_invol i₀ y⟩
        simp [C0, flipBit, hy1]
      · intro x hx
        have hx0 := (Finset.mem_filter.mp hx).2
        have hmono : monomialFun F T (flipBit i₀ x) = monomialFun F T x := by
          dsimp only [monomialFun]
          apply Finset.prod_congr rfl
          intro i hi
          have hne : i ≠ i₀ := fun h => hi₀ (h ▸ hi)
          simp [flipBit, hne]
        rw [hammingWeight_flipBit_false i₀ x hx0, hmono, pow_succ]
        ring
    rw [hsum1, Finset.sum_neg_distrib, add_neg_cancel]
  | zero => simp
  | add f₁ f₂ _ _ ih₁ ih₂ =>
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ih₁, ih₂, add_zero]
  | smul c f _ ih =>
    have hrew : ∀ x : Cube n, ((-1 : F) ^ hammingWeight x) * (c • f) x =
        c * (((-1 : F) ^ hammingWeight x) * f x) := by
      intro x; simp only [Pi.smul_apply, smul_eq_mul]; ring
    simp_rw [hrew]
    rw [← Finset.mul_sum, ih, mul_zero]

/-- **Repaired Theorem 7.3 (Beck–Li 2013 — Strict `{0, 1}` Agreement, Universal Field `F`):**
Over EVERY field `F` (characteristic `0` or any prime `p`, including `𝔽_2` and `𝔽_3`), if
`d + 2 * m < n`, `S : Finset (Cube n)`, and `g ∈ PolyLe F n d`, then the strict `{0, 1}`
disagreement set `E := {x : Cube n | g x ≠ if x ∈ S then 0 else 1}` satisfies
`2 * hilbertFn F m S ≤ S.card + E.card` (equivalently `2 * hilbertFn F m S - S.card ≤ E.card`). -/
theorem bl13_thm7_3_repaired_strict_01 (F : Type*) [Field F] [DecidableEq F] {n d m : Nat}
    (hdm : d + 2 * m < n) (S : Finset (Cube n)) {g : FuncSpace F n} (hg : g ∈ PolyLe F n d) :
    let E := Finset.univ.filter (fun x : Cube n => g x ≠ if x ∈ S then (0 : F) else 1)
    2 * hilbertFn F m S ≤ S.card + E.card := by
  let E : Finset (Cube n) :=
    Finset.univ.filter (fun x : Cube n => g x ≠ if x ∈ S then (0 : F) else 1)
  change 2 * hilbertFn F m S ≤ S.card + E.card
  let H_S : Submodule F (S → F) := (PolyLe F n m).map (resMap F S)
  let altPair : (S → F) → (S → F) → F :=
    fun u v => ∑ x : S, ((-1 : F) ^ hammingWeight x.1) * u x * v x
  let orthMap : (S → F) →ₗ[F] (H_S →ₗ[F] F) :=
    { toFun := fun w =>
        { toFun := fun v => altPair w v.1
          map_add' := fun v₁ v₂ => by
            dsimp only [altPair]
            simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
          map_smul' := fun r v => by
            dsimp only [altPair]
            simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
              Finset.mul_sum]
            apply Finset.sum_congr rfl; intro x _; ring }
      map_add' := fun w₁ w₂ => by
        ext v; dsimp only [altPair, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r w => by
        ext v; dsimp only [altPair, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          RingHom.id_apply]
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _; ring }
  -- Prove `orthMap` is surjective (using complement of `H_S` in `S → F`), giving `dim(ker orthMap) = |S| - h_m(S)`!
  have horth_surj : Function.Surjective orthMap := by
    intro ψ
    obtain ⟨C, hC⟩ := Submodule.exists_isCompl H_S
    let proj : (S → F) →ₗ[F] H_S := H_S.projectionOnto C hC
    let ψExt : (S → F) →ₗ[F] F := ψ.comp proj
    let w : S → F := fun x => ((-1 : F) ^ hammingWeight x.1) * ψExt (Pi.single x 1)
    refine ⟨w, ?_⟩
    ext ⟨v, hv⟩
    change altPair w v = ψ ⟨v, hv⟩
    have hv_eq : v = ∑ x : S, v x • Pi.single x (1 : F) := by
      funext y
      rw [Finset.sum_apply, Finset.sum_eq_single y]
      · simp
      · intro x _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
      · simp
    have hψ_ext : ψ ⟨v, hv⟩ = ψExt v := by
      dsimp only [ψExt, LinearMap.comp_apply, proj]
      rw [Submodule.projectionOnto_apply_left hC ⟨v, hv⟩]
    rw [hψ_ext]
    conv_rhs => rw [hv_eq, map_sum]
    dsimp only [altPair, w]
    apply Finset.sum_congr rfl
    intro x _
    rw [map_smul, smul_eq_mul]
    have hsq : ((-1 : F) ^ hammingWeight x.1) * ((-1 : F) ^ hammingWeight x.1) = 1 := by
      rw [← pow_add, show hammingWeight x.1 + hammingWeight x.1 = 2 * hammingWeight x.1 by omega,
        pow_mul]
      simp
    calc ((-1 : F) ^ hammingWeight x.1) * (((-1 : F) ^ hammingWeight x.1) * ψExt (Pi.single x 1)) * v x
        = (((-1 : F) ^ hammingWeight x.1) * ((-1 : F) ^ hammingWeight x.1)) * (v x * ψExt (Pi.single x 1)) := by
            ring
      _ = v x * ψExt (Pi.single x 1) := by rw [hsq, one_mul]
  have hker_orth : Module.finrank F (LinearMap.ker orthMap) + hilbertFn F m S = S.card := by
    have hrn := LinearMap.finrank_range_add_finrank_ker orthMap
    rw [LinearMap.range_eq_top.mpr horth_surj, finrank_top, finrank_resTarget F S] at hrn
    have hdual : Module.finrank F (H_S →ₗ[F] F) = Module.finrank F H_S :=
      Subspace.dual_finrank_eq
    rw [hdual] at hrn
    change Module.finrank F (LinearMap.ker orthMap) + Module.finrank F H_S = S.card
    omega
  -- Choose a complement `U ≤ PolyLe F n m` of `ker (res_S|_{PolyLe})` and push it into `FuncSpace F n`.
  let resS_poly : PolyLe F n m →ₗ[F] (S → F) := (resMap F S).domRestrict (PolyLe F n m)
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl (LinearMap.ker resS_poly)
  let U' : Submodule F (FuncSpace F n) := U.map (PolyLe F n m).subtype
  have hU'_le : U' ≤ PolyLe F n m := by
    rintro _ ⟨u, _, rfl⟩
    exact u.2
  have hU'_inj : Function.Injective ((resMap F S).domRestrict U') := by
    intro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ hEq
    rcases Submodule.mem_map.mp hu₁ with ⟨v₁, hv₁, rfl⟩
    rcases Submodule.mem_map.mp hu₂ with ⟨v₂, hv₂, rfl⟩
    have hsub_ker : v₁ - v₂ ∈ LinearMap.ker resS_poly := by
      rw [LinearMap.mem_ker, map_sub]
      exact sub_eq_zero.mpr hEq
    have hsub_U : v₁ - v₂ ∈ U := Submodule.sub_mem U hv₁ hv₂
    have hbot : v₁ - v₂ ∈ (⊥ : Submodule F (PolyLe F n m)) := hU.inf_eq_bot ▸ ⟨hsub_ker, hsub_U⟩
    have hv_eq : v₁ = v₂ := sub_eq_zero.mp ((Submodule.mem_bot F).mp hbot)
    exact Subtype.ext (congrArg (PolyLe F n m).subtype hv_eq)
  have hU'_dim : Module.finrank F U' = hilbertFn F m S := by
    let eU : U ≃ₗ[F] U' :=
      { toFun := fun v => ⟨v.1.1, Submodule.mem_map.mpr ⟨v.1, v.2, rfl⟩⟩
        invFun := fun v =>
          ⟨⟨v.1, hU'_le v.2⟩, by
            rcases Submodule.mem_map.mp v.2 with ⟨w, hw, hEq⟩
            have hw_eq : w = ⟨v.1, hU'_le v.2⟩ := Subtype.ext hEq
            exact hw_eq ▸ hw⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have heq_sub : Module.finrank F U' = Module.finrank F U := eU.symm.finrank_eq
    have hcod := Submodule.finrank_add_eq_of_isCompl hU
    have hrn := LinearMap.finrank_range_add_finrank_ker resS_poly
    have hrange : LinearMap.range resS_poly = H_S := by ext y; simp [resS_poly, H_S, Submodule.mem_map]
    rw [hrange] at hrn
    change Module.finrank F U' = Module.finrank F H_S
    omega
  -- Restrict `res_E` to `U'`: kernel `K_U` has `dim(K_U) ≥ dim(U') - |E| = h_m(S) - |E|`!
  let resE_U : U' →ₗ[F] (E → F) := (resMap F E).domRestrict U'
  have hKU_lb : hilbertFn F m S ≤ Module.finrank F (LinearMap.ker resE_U) + E.card := by
    have hrn := LinearMap.finrank_range_add_finrank_ker resE_U
    have hrange_le : Module.finrank F (LinearMap.range resE_U) ≤ E.card := by
      calc Module.finrank F (LinearMap.range resE_U)
          ≤ Module.finrank F (E → F) := Submodule.finrank_le _
        _ = E.card := finrank_resTarget F E
    rw [hU'_dim] at hrn
    omega
  -- Map `K_U` injectively into `ker orthMap` via `res_S`!
  let ι : LinearMap.ker resE_U →ₗ[F] LinearMap.ker orthMap :=
    { toFun := fun u =>
        ⟨resMap F S u.1.1, by
          rw [LinearMap.mem_ker]
          ext ⟨vS, hvS⟩
          rcases Submodule.mem_map.mp hvS with ⟨v, hv_deg, rfl⟩
          change altPair (resMap F S u.1.1) (resMap F S v) = 0
          have h1g : (1 : FuncSpace F n) - g ∈ PolyLe F n d :=
            Submodule.sub_mem _ (one_mem_polyLe F n d) hg
          have hprod_deg : ((1 : FuncSpace F n) - g) * u.1.1 * v ∈ PolyLe F n (d + 2 * m) := by
            have h1 := polyLe_mul_mem F h1g (hU'_le u.1.2)
            have h2 := polyLe_mul_mem F h1 hv_deg
            have hdeg_eq : d + m + m = d + 2 * m := by omega
            rwa [hdeg_eq] at h2
          have hsum0 := altSum_eq_zero_of_polyLe_lt F hdm hprod_deg
          have hreduce : ∑ x : Cube n, ((-1 : F) ^ hammingWeight x) *
              (((1 : FuncSpace F n) - g) * u.1.1 * v) x =
              ∑ x ∈ S, ((-1 : F) ^ hammingWeight x) * u.1.1 x * v x := by
            rw [← Finset.sum_subset (Finset.subset_univ S)]
            · apply Finset.sum_congr rfl
              intro x hxS
              change ((-1 : F) ^ hammingWeight x) * ((1 - g x) * u.1.1 x * v x) = _
              by_cases hxE : x ∈ E
              · have hu0 : u.1.1 x = 0 := congrFun (LinearMap.mem_ker.mp u.2) ⟨x, hxE⟩
                rw [hu0]; ring
              · have hg0 : g x = 0 := by
                  have hnot := (Finset.mem_filter.not.mp hxE)
                  push Not at hnot
                  have hEq := hnot (Finset.mem_univ x)
                  simpa [hxS] using hEq
                rw [hg0]; ring
            · intro x _ hxS
              change ((-1 : F) ^ hammingWeight x) * ((1 - g x) * u.1.1 x * v x) = 0
              by_cases hxE : x ∈ E
              · have hu0 : u.1.1 x = 0 := congrFun (LinearMap.mem_ker.mp u.2) ⟨x, hxE⟩
                rw [hu0]; ring
              · have hg1 : g x = 1 := by
                  have hnot := (Finset.mem_filter.not.mp hxE)
                  push Not at hnot
                  have hEq := hnot (Finset.mem_univ x)
                  simpa [hxS] using hEq
                rw [hg1]; ring
          rw [hreduce] at hsum0
          dsimp only [altPair, resMap, LinearMap.coe_mk, AddHom.coe_mk]
          rw [Finset.sum_coe_sort S (fun x => ((-1 : F) ^ hammingWeight x) * u.1.1 x * v x)]
          exact hsum0⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hι_inj : Function.Injective ι := by
    intro a b hEq
    have hres : (resMap F S).domRestrict U' a.1 = (resMap F S).domRestrict U' b.1 :=
      congrArg Subtype.val hEq
    exact Subtype.ext (hU'_inj hres)
  have hKU_le : Module.finrank F (LinearMap.ker resE_U) ≤ Module.finrank F (LinearMap.ker orthMap) :=
    LinearMap.finrank_le_finrank_of_injective hι_inj
  omega

/-- Concrete degree-`2` polynomial `g(x) = x₀ + x₁ + x₂ + 2 x₀ x₁` over `𝔽_3` refuting the
paper's `"(all nonzero is viewed as 1)"` variant of Theorem 7.3 at `n = 3, d = 2, m = 0, S = {000}`. -/
def thm7_3F3CounterexPoly : FuncSpace (ZMod 3) 3 :=
  monomialFun (ZMod 3) {0} + monomialFun (ZMod 3) {1} + monomialFun (ZMod 3) {2} +
    (2 : ZMod 3) • monomialFun (ZMod 3) {0, 1}

/-- **Refutation of Unrepaired Theorem 7.3 (`"(all nonzero is viewed as 1)"`) over `𝔽_3`:**
At `n = 3, d = 2, m = 0` (`d + 2m = 2 < 3`) and `S = {000}` (zero set of `OR_3`):
1. `thm7_3F3CounterexPoly ∈ PolyLe (ZMod 3) 3 2`,
2. `hilbertFn (ZMod 3) 0 {000} = 1`, so `2 * h_0(S) - |S| = 1 > 0`,
3. Under `"nonzero viewed as 1"`, `g(000) = 0` and `g(x) ≠ 0` on all 7 remaining points of `{0,1}^3`
   (`0` errors `< 1 = 2 * h_0(S) - |S|`), whereas under strict `{0, 1}` agreement `|E| = 3 ≥ 1`. -/
theorem bl13_thm7_3_f3_nonzero_as_one_counterexample :
    let S : Finset (Cube 3) := {fun _ => false}
    thm7_3F3CounterexPoly ∈ PolyLe (ZMod 3) 3 2 ∧
    hilbertFn (ZMod 3) 0 S = 1 ∧
    (Finset.univ.filter (fun x : Cube 3 =>
      decide (thm7_3F3CounterexPoly x ≠ 0) ≠ decide (x ∉ S))).card = 0 ∧
    (Finset.univ.filter (fun x : Cube 3 =>
      thm7_3F3CounterexPoly x ≠ if x ∈ S then (0 : ZMod 3) else 1)).card = 3 := by
  let S : Finset (Cube 3) := {fun _ => false}
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [thm7_3F3CounterexPoly]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _
      (monomialFun_mem_polyLe (ZMod 3) (by decide))
      (monomialFun_mem_polyLe (ZMod 3) (by decide)))
      (monomialFun_mem_polyLe (ZMod 3) (by decide)))
      (Submodule.smul_mem _ _ (monomialFun_mem_polyLe (ZMod 3) (by decide)))
  · have hle := (bl13_hilbertFn_bounds (ZMod 3) 0 S).1
    have hge : 1 ≤ hilbertFn (ZMod 3) 0 S := by
      have hne : (PolyLe (ZMod 3) 3 0).map (resMap (ZMod 3) S) ≠ ⊥ := by
        intro hbot
        have h1mem : resMap (ZMod 3) S (1 : FuncSpace (ZMod 3) 3) ∈
            (PolyLe (ZMod 3) 3 0).map (resMap (ZMod 3) S) :=
          Submodule.mem_map.mpr ⟨1, one_mem_polyLe (ZMod 3) 3 0, rfl⟩
        rw [hbot] at h1mem
        have h0_fn : resMap (ZMod 3) S (1 : FuncSpace (ZMod 3) 3) = 0 := (Submodule.mem_bot (ZMod 3)).mp h1mem
        have h0 := congrFun h0_fn ⟨fun _ => false, Finset.mem_singleton_self _⟩
        exact one_ne_zero h0
      by_contra hlt
      have hz : Module.finrank (ZMod 3) ((PolyLe (ZMod 3) 3 0).map (resMap (ZMod 3) S)) = 0 := by
        change hilbertFn (ZMod 3) 0 S = 0; omega
      exact hne (Submodule.finrank_eq_zero.mp hz)
    have hcard : S.card = 1 := Finset.card_singleton _
    exact le_antisymm (hcard ▸ hle) hge
  · decide
  · decide

/-! ## Section 2: Sharp `MOD_q` vs `AC⁰[p]` Bounds Eliminating Smolensky's `2^{q-2}` Loss -/

/-- **Sharp Central-Binomial Bound (`C(2k, k)^2 * (3k + 1) ≤ (2^{2k})^2`):**
Improves the `1/√(2k+1)` constant to `1/√(3k+1)` via a 5-line elementary induction (`RHS - LHS = k`). -/
theorem central_binom_sq_three_bound (k : Nat) :
    (Nat.choose (2 * k) k) ^ 2 * (3 * k + 1) ≤ (2 ^ (2 * k)) ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : Nat.choose (2 * (k + 1)) (k + 1) * (k + 1) =
        2 * (2 * k + 1) * Nat.choose (2 * k) k := by
      have hsym : Nat.choose (2 * k + 1) (k + 1) = Nat.choose (2 * k + 1) k := by
        have := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
        simpa [show 2 * k + 1 - k = k + 1 by omega] using this
      have h1 : Nat.choose (2 * k + 2) (k + 1) = 2 * Nat.choose (2 * k + 1) k := by
        rw [Nat.choose_succ_succ, hsym]; ring
      have h2 : (k + 1) * Nat.choose (2 * k + 1) k = (2 * k + 1) * Nat.choose (2 * k) k := by
        have hright := Nat.choose_succ_right_eq (2 * k) k
        have hsub : 2 * k - k = k := by omega
        rw [hsub] at hright
        have hpas : Nat.choose (2 * k + 1) (k + 1) =
            Nat.choose (2 * k) k + Nat.choose (2 * k) (k + 1) := Nat.choose_succ_succ (2 * k) k
        rw [← hsym, hpas]
        linarith
      calc Nat.choose (2 * (k + 1)) (k + 1) * (k + 1)
          = (k + 1) * Nat.choose (2 * k + 2) (k + 1) := by rw [show 2 * (k + 1) = 2 * k + 2 by omega, mul_comm]
        _ = 2 * ((k + 1) * Nat.choose (2 * k + 1) k) := by rw [h1]; ring
        _ = 2 * (2 * k + 1) * Nat.choose (2 * k) k := by rw [h2]; ring
    have hpoly : (2 * k + 1) ^ 2 * (3 * (k + 1) + 1) ≤ 4 * (k + 1) ^ 2 * (3 * k + 1) := by nlinarith
    have hpow : (2 ^ (2 * (k + 1))) ^ 2 = 16 * (2 ^ (2 * k)) ^ 2 := by
      have : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [this, pow_add]; ring
    have hmain : (Nat.choose (2 * (k + 1)) (k + 1) ^ 2 * (3 * (k + 1) + 1)) * (k + 1) ^ 2 ≤
        (2 ^ (2 * (k + 1))) ^ 2 * (k + 1) ^ 2 := by
      calc (Nat.choose (2 * (k + 1)) (k + 1) ^ 2 * (3 * (k + 1) + 1)) * (k + 1) ^ 2
          = (Nat.choose (2 * (k + 1)) (k + 1) * (k + 1)) ^ 2 * (3 * (k + 1) + 1) := by ring
        _ = (2 * (2 * k + 1) * Nat.choose (2 * k) k) ^ 2 * (3 * (k + 1) + 1) := by rw [hstep]
        _ = 4 * (Nat.choose (2 * k) k) ^ 2 * ((2 * k + 1) ^ 2 * (3 * (k + 1) + 1)) := by ring
        _ ≤ 4 * (Nat.choose (2 * k) k) ^ 2 * (4 * (k + 1) ^ 2 * (3 * k + 1)) :=
            Nat.mul_le_mul_left _ hpoly
        _ = 16 * ((Nat.choose (2 * k) k) ^ 2 * (3 * k + 1)) * (k + 1) ^ 2 := by ring
        _ ≤ 16 * (2 ^ (2 * k)) ^ 2 * (k + 1) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 ih)
        _ = (2 ^ (2 * (k + 1))) ^ 2 * (k + 1) ^ 2 := by rw [hpow]
    exact Nat.le_of_mul_le_mul_right hmain (Nat.pow_pos (Nat.succ_pos k))

private theorem sum_cube_pow_hammingWeight {R : Type*} [CommRing R] (z : R) (n : Nat) :
    ∑ x : Cube n, z ^ hammingWeight x = (1 + z) ^ n := by
  induction n with
  | zero =>
    have huniq : ∀ x : Cube 0, hammingWeight x = 0 := fun x =>
      Nat.eq_zero_of_le_zero (hammingWeight_le x)
    simp [huniq]
  | succ n ih =>
    let e : Bool × Cube n ≃ Cube (n + 1) :=
      { toFun := fun p i => Fin.cases p.1 p.2 i
        invFun := fun x => (x 0, fun j => x j.succ)
        left_inv := fun ⟨b, y⟩ => by ext <;> rfl
        right_inv := fun x => by
          funext i; refine Fin.cases rfl (fun _ => rfl) i }
    have hwt : ∀ (b : Bool) (y : Cube n),
        hammingWeight (e (b, y)) = (if b = true then 1 else 0) + hammingWeight y := by
      intro b y
      dsimp only [hammingWeight]
      rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
      rfl
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
    simp_rw [hwt]
    simp only [↓reduceIte, Bool.false_eq_true, zero_add, pow_add, pow_one, ← Finset.mul_sum, ih]
    ring

/-- **Exact Complex-Exponential Equidistribution of `MOD_q` Hamming Weights:**
For every `q ≥ 2` and `n : ℕ`, letting `Z_q = {x : Cube n | q ∣ |x|}`,
`|(q : ℝ) * |Z_q| - 2^n| ≤ (q - 1) * (2 * (1 - 2 / q^2))^n`. -/
theorem bl13_modQZero_card_approx {q : Nat} (hq : 2 ≤ q) (n : Nat) :
    let Zq := Finset.univ.filter (fun x : Cube n => hammingWeight x % q = 0)
    |(q : ℝ) * (Zq.card : ℝ) - (2 : ℝ) ^ n| ≤
      ((q : ℝ) - 1) * (2 * (1 - 2 / (q : ℝ) ^ 2)) ^ n := by
  let Zq := Finset.univ.filter (fun x : Cube n => hammingWeight x % q = 0)
  let ζ : ℂ := Complex.exp (((2 * Real.pi / (q : ℝ) : ℝ) : ℂ) * Complex.I)
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hqR_ne : (q : ℝ) ≠ 0 := ne_of_gt hqR_pos
  have hζ_pow_val : ∀ k : Nat, ζ ^ k = Complex.exp (((2 * Real.pi * (k : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I) := by
    intro k
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hζ_q : ζ ^ q = 1 := by
    rw [hζ_pow_val q]
    have hEq : 2 * Real.pi * (q : ℝ) / (q : ℝ) = 2 * Real.pi := mul_div_cancel_right₀ _ hqR_ne
    rw [hEq, Complex.ofReal_mul, Complex.ofReal_ofNat]
    exact Complex.exp_two_pi_mul_I
  have hgeom : ∀ w : Nat, ∑ j ∈ Finset.range q, (ζ ^ j) ^ w = if w % q = 0 then (q : ℂ) else 0 := by
    intro w
    have hrew : ∀ j : Nat, (ζ ^ j) ^ w = (ζ ^ w) ^ j := fun j => by
      rw [← pow_mul, mul_comm, pow_mul]
    simp_rw [hrew]
    by_cases hdiv : w % q = 0
    · simp only [hdiv, ↓reduceIte]
      rcases Nat.dvd_iff_mod_eq_zero.mpr hdiv with ⟨k, hk⟩
      have h1 : ζ ^ w = 1 := by rw [hk, pow_mul, hζ_q, one_pow]
      simp [h1]
    · simp only [hdiv, ↓reduceIte]
      have hne1 : ζ ^ w ≠ 1 := by
        intro h1
        rw [hζ_pow_val w] at h1
        rw [Complex.exp_eq_one_iff] at h1
        rcases h1 with ⟨k, hk⟩
        have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
        have hre := mul_right_cancel₀ hI (by simpa [mul_assoc] using hk :
          ((2 * Real.pi * (w : ℝ) / (q : ℝ) : ℝ) : ℂ) * Complex.I =
            (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I)
        have hreal : 2 * Real.pi * (w : ℝ) / (q : ℝ) = (k : ℝ) * (2 * Real.pi) :=
          Complex.ofReal_injective hre
        have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
        have hw_eq : (w : ℝ) = (k : ℝ) * (q : ℝ) := by
          have hmul := congrArg (fun t => t * (q : ℝ)) hreal
          have h1' : 2 * Real.pi * (w : ℝ) = (2 * Real.pi) * ((k : ℝ) * (q : ℝ)) := by
            rw [div_mul_cancel₀ _ hqR_ne] at hmul; linarith
          exact mul_left_cancel₀ h2pi_ne h1'
        have hk_nonneg : 0 ≤ k := by
          by_contra hlt
          have hk_neg : (k : ℝ) < 0 := Int.cast_lt_zero.mpr (by omega)
          have : (k : ℝ) * (q : ℝ) < 0 := mul_neg_of_neg_of_pos hk_neg hqR_pos
          have : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
          linarith
        have hw_int : (w : Int) = k * (q : Int) := by
          exact_mod_cast hw_eq
        have hdvd_nat : q ∣ w := by
          refine ⟨k.toNat, ?_⟩
          have hk_eq : (k.toNat : Int) = k := Int.toNat_of_nonneg hk_nonneg
          have : (w : Int) = ((q * k.toNat : Nat) : Int) := by
            rw [hw_int, Nat.cast_mul, hk_eq, mul_comm]
          exact Int.ofNat.inj this
        exact hdiv (Nat.mod_eq_zero_of_dvd hdvd_nat)
      have htel := geomSum_mul_sub_one (ζ ^ w) q
      rw [← pow_mul, mul_comm w q, pow_mul, hζ_q, one_pow, sub_self] at htel
      exact (mul_eq_zero.mp htel).resolve_right (sub_ne_zero.mpr hne1)
  have hident : (q : ℂ) * (Zq.card : ℂ) = (2 : ℂ) ^ n + ∑ j ∈ Finset.Ico 1 q, (1 + ζ ^ j) ^ n := by
    have hsum : ∑ j ∈ Finset.range q, (1 + ζ ^ j) ^ n = (q : ℂ) * (Zq.card : ℂ) := by
      calc ∑ j ∈ Finset.range q, (1 + ζ ^ j) ^ n
          = ∑ j ∈ Finset.range q, ∑ x : Cube n, (ζ ^ j) ^ hammingWeight x := by
              apply Finset.sum_congr rfl; intro j _; exact (sum_cube_pow_hammingWeight (ζ ^ j) n).symm
        _ = ∑ x : Cube n, ∑ j ∈ Finset.range q, (ζ ^ j) ^ hammingWeight x := Finset.sum_comm
        _ = ∑ x : Cube n, if hammingWeight x % q = 0 then (q : ℂ) else 0 := by
              apply Finset.sum_congr rfl; intro x _; exact hgeom (hammingWeight x)
        _ = (Zq.card : ℂ) * (q : ℂ) := by
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ = (q : ℂ) * (Zq.card : ℂ) := mul_comm _ _
    rw [← hsum]
    have hsplit : Finset.range q = insert 0 (Finset.Ico 1 q) := by
      ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hnot : (0 : Nat) ∉ Finset.Ico 1 q := by simp
    rw [hsplit, Finset.sum_insert hnot, pow_zero]
    norm_num
  have hdiff : ((q : ℝ) * (Zq.card : ℝ) - (2 : ℝ) ^ n : ℂ) = ∑ j ∈ Finset.Ico 1 q, (1 + ζ ^ j) ^ n := by
    push_cast
    linear_combination hident
  have hnorm_term : ∀ j ∈ Finset.Ico 1 q, ‖1 + ζ ^ j‖ ≤ 2 * (1 - 2 / (q : ℝ) ^ 2) := by
    intro j hj
    rcases Finset.mem_Ico.mp hj with ⟨hj1, hjq⟩
    set θ : ℝ := 2 * Real.pi * (j : ℝ) / (q : ℝ)
    have hhalf : θ / 2 = Real.pi * (j : ℝ) / (q : ℝ) := by dsimp only [θ]; ring
    have hnorm_sq : ‖1 + ζ ^ j‖ ^ 2 = (2 * |Real.cos (θ / 2)|) ^ 2 := by
      rw [hζ_pow_val j]
      change ‖1 + Complex.exp ((θ : ℂ) * Complex.I)‖ ^ 2 = _
      rw [Complex.exp_ofReal_mul_I]
      have hre : (1 + ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)).re = 1 + Real.cos θ := by
        simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
      have him : (1 + ((Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I)).im = Real.sin θ := by
        simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_add, add_zero]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
      have htrig : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
        have := Real.cos_two_mul (θ / 2)
        have h2 : 2 * (θ / 2) = θ := by ring
        rwa [h2] at this
      have hcs := Real.cos_sq_add_sin_sq θ
      have habs : |Real.cos (θ / 2)| ^ 2 = Real.cos (θ / 2) ^ 2 := sq_abs _
      nlinarith
    have hnorm_eq : ‖1 + ζ ^ j‖ = 2 * |Real.cos (θ / 2)| := by
      have hnonneg1 : 0 ≤ ‖1 + ζ ^ j‖ := norm_nonneg _
      have hnonneg2 : 0 ≤ 2 * |Real.cos (θ / 2)| := by positivity
      nlinarith [sq_nonneg (‖1 + ζ ^ j‖ - 2 * |Real.cos (θ / 2)|)]
    rw [hnorm_eq, hhalf]
    have hcos_le : |Real.cos (Real.pi * (j : ℝ) / (q : ℝ))| ≤ Real.cos (Real.pi / (q : ℝ)) := by
      have hlo : Real.pi / (q : ℝ) ≤ Real.pi * (j : ℝ) / (q : ℝ) := by
        have hj1R : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
        have hpi : 0 ≤ Real.pi := le_of_lt Real.pi_pos
        rw [div_le_div_iff_of_pos_right hqR_pos]; nlinarith
      have hhi : Real.pi * (j : ℝ) / (q : ℝ) ≤ Real.pi - Real.pi / (q : ℝ) := by
        have hjq1 : (j : ℝ) ≤ (q : ℝ) - 1 := by
          have hnat : (j : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (show j + 1 ≤ q by omega)
          linarith
        have hpi : 0 ≤ Real.pi := le_of_lt Real.pi_pos
        have hrew : Real.pi - Real.pi / (q : ℝ) = Real.pi * ((q : ℝ) - 1) / (q : ℝ) := by
          field_simp [hqR_ne]
        rw [hrew, div_le_div_iff_of_pos_right hqR_pos]
        nlinarith
      have hpiq_nonneg : 0 ≤ Real.pi / (q : ℝ) := by positivity
      have hpiq_le_half : Real.pi / (q : ℝ) ≤ Real.pi / 2 := by
        have hq2R : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        exact div_le_div_of_nonneg_left (le_of_lt Real.pi_pos) (by positivity) hq2R
      by_cases hmid : Real.pi * (j : ℝ) / (q : ℝ) ≤ Real.pi / 2
      · have hpos : 0 ≤ Real.cos (Real.pi * (j : ℝ) / (q : ℝ)) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith, hmid⟩
        rw [abs_of_nonneg hpos]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨hpiq_nonneg, by linarith [Real.pi_pos]⟩
          ⟨by linarith, by linarith [Real.pi_pos]⟩ hlo
      · push Not at hmid
        have hneg : Real.cos (Real.pi * (j : ℝ) / (q : ℝ)) ≤ 0 :=
          Real.cos_nonpos_of_pi_div_two_le_of_le (le_of_lt hmid) (by linarith)
        rw [abs_of_nonpos hneg, ← Real.cos_pi_sub]
        exact Real.strictAntiOn_cos.antitoneOn
          ⟨hpiq_nonneg, by linarith [Real.pi_pos]⟩
          ⟨by linarith, by linarith [Real.pi_pos]⟩ (by linarith)
    have hcos_ub : Real.cos (Real.pi / (q : ℝ)) ≤ 1 - 2 / (q : ℝ) ^ 2 := by
      have h2t : Real.pi / (q : ℝ) = 2 * (Real.pi / (2 * (q : ℝ))) := by ring
      rw [h2t, Real.cos_two_mul']
      have hsin_lb : 1 / (q : ℝ) ≤ Real.sin (Real.pi / (2 * (q : ℝ))) := by
        have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
        have hmul := Real.mul_le_sin (x := Real.pi / (2 * (q : ℝ))) (by positivity) (by
          have hq2R : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [Real.pi_pos])
        have hsimp : 2 / Real.pi * (Real.pi / (2 * (q : ℝ))) = 1 / (q : ℝ) := by
          field_simp [hpi_ne, hqR_ne]
        rwa [hsimp] at hmul
      have hsq : (1 / (q : ℝ)) ^ 2 ≤ Real.sin (Real.pi / (2 * (q : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsin_lb 2
      have h1 : Real.cos (Real.pi / (2 * (q : ℝ))) ^ 2 =
          1 - Real.sin (Real.pi / (2 * (q : ℝ))) ^ 2 := by
        linarith [Real.cos_sq_add_sin_sq (Real.pi / (2 * (q : ℝ)))]
      have hqsq : (1 / (q : ℝ)) ^ 2 = 1 / (q : ℝ) ^ 2 := by ring
      have h2q : 2 * (1 / (q : ℝ) ^ 2) = 2 / (q : ℝ) ^ 2 := by ring
      rw [hqsq] at hsq
      linarith
    linarith
  have hreal_norm : |(q : ℝ) * (Zq.card : ℝ) - (2 : ℝ) ^ n| =
      ‖((q : ℝ) * (Zq.card : ℝ) - (2 : ℝ) ^ n : ℂ)‖ := by
    have hcast : (((q : ℝ) * (Zq.card : ℝ) - (2 : ℝ) ^ n : ℝ) : ℂ) =
        ((q : ℝ) * (Zq.card : ℝ) - (2 : ℝ) ^ n : ℂ) := by push_cast; rfl
    rw [← hcast, Complex.norm_real, Real.norm_eq_abs]
  change |(q : ℝ) * (Zq.card : ℝ) - (2 : ℝ) ^ n| ≤ _
  rw [hreal_norm, hdiff]
  calc ‖∑ j ∈ Finset.Ico 1 q, (1 + ζ ^ j) ^ n‖
      ≤ ∑ j ∈ Finset.Ico 1 q, ‖(1 + ζ ^ j) ^ n‖ := norm_sum_le _ _
    _ = ∑ j ∈ Finset.Ico 1 q, ‖1 + ζ ^ j‖ ^ n := by simp [norm_pow]
    _ ≤ ∑ _j ∈ Finset.Ico 1 q, (2 * (1 - 2 / (q : ℝ) ^ 2)) ^ n :=
        Finset.sum_le_sum fun j hj => pow_le_pow_left₀ (norm_nonneg _) (hnorm_term j hj) n
    _ = ((q - 1 : Nat) : ℝ) * (2 * (1 - 2 / (q : ℝ) ^ 2)) ^ n := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    _ = ((q : ℝ) - 1) * (2 * (1 - 2 / (q : ℝ) ^ 2)) ^ n := by
        rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]

/-- **Beck–Li Sharp `MOD_q` Polynomial Approximation Lower Bound (Universal Field `F`,
Prime or Composite `q`):**
Whenever `q ≥ 2` has a divisor `r ≥ 2` with `(r : F) ≠ 0` and `d < n`, every `P ∈ PolyLe F n d`
satisfies `2 * binomSum n ((n - d - 1) / 2) ≤ |{x : q ∤ |x|}| + |errSet P (modQZeroFun F q n)|`
(and the identical bound for `modQFun F q n`). -/
theorem bl13_modQ_poly_approx_lb (F : Type*) [Field F] [DecidableEq F] {q r n d : Nat}
    (hq : 2 ≤ q) (hr2 : 2 ≤ r) (hrdvd : r ∣ q) (hrF : (r : F) ≠ 0) (hdn : d < n)
    (P : FuncSpace F n) (hP : P ∈ PolyLe F n d) :
    let Szero := Finset.univ.filter (fun x : Cube n => modQZeroBool q n x = false)
    2 * binomSum n ((n - d - 1) / 2) ≤ Szero.card + (errSet P (modQZeroFun F q n)).card ∧
    2 * binomSum n ((n - d - 1) / 2) ≤ Szero.card + (errSet P (modQFun F q n)).card := by
  let Szero := Finset.univ.filter (fun x : Cube n => modQZeroBool q n x = false)
  let m := (n - d - 1) / 2
  have hdm : d + 2 * m < n := by dsimp only [m]; omega
  have hm_lt : m + 1 ≤ (n + 1) / 2 := by dsimp only [m]; omega
  have himm : HasImmunityGe F (fun x => decide (x ∉ Szero)) (m + 1) := by
    have hfun : (fun x : Cube n => decide (x ∉ Szero)) = modQZeroBool q n := by
      funext x; dsimp only [Szero]; cases hx : modQZeroBool q n x <;> simp [hx]
    rw [hfun]
    intro k hk g hg hideal
    exact bl13_thm3_4_modQ_immunity F hq hr2 hrdvd hrF k (lt_of_lt_of_le hk hm_lt) g hg hideal
  have hhilb : hilbertFn F m Szero = binomSum n m :=
    bl13_hilbertFn_eq_binomSum_of_immunity F Szero himm
  have hE_eq : ∀ Q : FuncSpace F n,
      Finset.univ.filter (fun x : Cube n => Q x ≠ if x ∈ Szero then (0 : F) else 1) =
        errSet Q (modQZeroFun F q n) := by
    intro Q
    ext x
    dsimp only [errSet]
    conv_lhs => rw [Finset.mem_filter]
    conv_rhs => rw [Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, modQZeroFun, boolToField]
    by_cases hx : modQZeroBool q n x = false
    · have hmem : x ∈ Szero := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
      simp [hmem, hx]
    · have hnot : x ∉ Szero := fun h => hx (Finset.mem_filter.mp h).2
      have htr : modQZeroBool q n x = true := by cases h : modQZeroBool q n x <;> simp_all
      simp [hnot, htr]
  have h1 : 2 * binomSum n m ≤ Szero.card + (errSet P (modQZeroFun F q n)).card := by
    have h73 := bl13_thm7_3_repaired_strict_01 F hdm Szero hP
    rw [hhilb, hE_eq P] at h73
    exact h73
  have h2 : 2 * binomSum n m ≤ Szero.card + (errSet P (modQFun F q n)).card := by
    have h1P : (1 : FuncSpace F n) - P ∈ PolyLe F n d :=
      Submodule.sub_mem _ (one_mem_polyLe F n d) hP
    have h73 := bl13_thm7_3_repaired_strict_01 F hdm Szero h1P
    rw [hhilb, hE_eq (1 - P)] at h73
    have hcard_eq : errSet ((1 : FuncSpace F n) - P) (modQZeroFun F q n) =
        errSet P (modQFun F q n) := by
      ext x
      simp only [errSet, Finset.mem_filter, Finset.mem_univ, true_and]
      have hrel := congrFun (modQZeroFun_eq_one_sub_modQFun F q n) x
      change 1 - P x ≠ modQZeroFun F q n x ↔ P x ≠ modQFun F q n x
      rw [hrel]
      change 1 - P x ≠ 1 - modQFun F q n x ↔ P x ≠ modQFun F q n x
      constructor <;> intro h hEq
      · exact h (by rw [hEq])
      · apply h; linear_combination -hEq
    rwa [hcard_eq] at h73
  exact ⟨h1, h2⟩

private theorem pow_sub_two_binomSum_le (n d : Nat) (hdn : d < n) :
    2 ^ n - 2 * binomSum n ((n - d - 1) / 2) ≤ (d + 1) * Nat.choose n (n / 2) := by
  let m := (n - d - 1) / 2
  have hm_lt : m < n := by dsimp only [m]; omega
  have hsym := binomSum_symm_add hm_lt
  have hle : m ≤ n - 1 - m := by dsimp only [m]; omega
  have hdiff : 2 ^ n - 2 * binomSum n m = binomSum n (n - 1 - m) - binomSum n m := by omega
  rw [hdiff]
  have hsplit : binomSum n (n - 1 - m) =
      binomSum n m + ∑ j ∈ Finset.Ico (m + 1) (n - m), Nat.choose n j := by
    dsimp only [binomSum]
    have h1 : n - 1 - m + 1 = n - m := by omega
    rw [h1]
    have hunion : Finset.range (n - m) = Finset.range (m + 1) ∪ Finset.Ico (m + 1) (n - m) := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (m + 1)) (Finset.Ico (m + 1) (n - m)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega
    rw [hunion, Finset.sum_union hdisj]
  rw [hsplit, Nat.add_sub_cancel_left]
  calc ∑ j ∈ Finset.Ico (m + 1) (n - m), Nat.choose n j
      ≤ ∑ _j ∈ Finset.Ico (m + 1) (n - m), Nat.choose n (n / 2) :=
        Finset.sum_le_sum fun j _ => Nat.choose_le_middle j n
    _ = (n - m - (m + 1)) * Nat.choose n (n / 2) := by
        rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
    _ ≤ (d + 1) * Nat.choose n (n / 2) := Nat.mul_le_mul_right _ (by dsimp only [m]; omega)

private theorem central_binom_div_pow_le_inv_sqrt (n : Nat) :
    (Nat.choose n (n / 2) : ℝ) / (2 : ℝ) ^ n ≤ 1 / Real.sqrt ((n : ℝ) + 1) := by
  have hcb := central_binom_sq_upper_bound n
  have hcbR : ((Nat.choose n (n / 2) : ℝ) ^ 2) * ((n : ℝ) + 1) ≤ ((2 : ℝ) ^ n) ^ 2 := by
    exact_mod_cast hcb
  have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [div_le_div_iff₀ h2pos hsqrt_pos, one_mul]
  have hsq : ((Nat.choose n (n / 2) : ℝ) * Real.sqrt ((n : ℝ) + 1)) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hcbR
  nlinarith [sq_nonneg ((2 : ℝ) ^ n - (Nat.choose n (n / 2) : ℝ) * Real.sqrt ((n : ℝ) + 1))]

private theorem errSet_card_triangle {F : Type*} [DecidableEq F] {n : Nat}
    (P Q R : FuncSpace F n) :
    (errSet P R).card ≤ (errSet P Q).card + (errSet Q R).card := by
  have hsub : errSet P R ⊆ errSet P Q ∪ errSet Q R := by
    intro x hx
    simp only [errSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
    by_cases hPQ : P x = Q x
    · exact Or.inr (hPQ ▸ hx)
    · exact Or.inl hPQ
  exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

private theorem card_modQZero_compl_add (q n : Nat) :
    (Finset.univ.filter (fun x : Cube n => modQZeroBool q n x = false)).card +
    (Finset.univ.filter (fun x : Cube n => hammingWeight x % q = 0)).card = 2 ^ n := by
  have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Cube n)))
    (p := fun x : Cube n => hammingWeight x % q = 0)
  have hS_eq : Finset.univ.filter (fun x : Cube n => modQZeroBool q n x = false) =
      Finset.univ.filter (fun x : Cube n => ¬ hammingWeight x % q = 0) := by
    ext x; simp [modQZeroBool]
  rw [hS_eq, add_comm, htot, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- **Beck–Li Sharp `MOD_q` vs `AC⁰[p]` Quantitative Correlation Lower Bound (Composite or Prime `q`):**
Directly combines `bl13_modQ_poly_approx_lb`, `bl13_modQZero_card_approx`, and
`Smol93AC0pLinearAlgebraLBTheorem.ac0pDag_razborov_smolensky_approx` on `AC0pDagCircuit n p`. -/
theorem bl13_modQ_ac0p_correlation_lb {p q r n h S ℓ : Nat} [Fact p.Prime]
    (hq : 2 ≤ q) (hr2 : 2 ≤ r) (hrdvd : r ∣ q) (hndiv : ¬ p ∣ r)
    (hℓ : 1 ≤ ℓ) (hD_lt : (ℓ * (p - 1)) ^ h < n)
    (C : AC0pDagCircuit n p) (hdepth : C.depth ≤ h) (hsize : C.size ≤ S) :
    1 / (q : ℝ) - ((q : ℝ) - 1) / (q : ℝ) * (1 - 2 / (q : ℝ) ^ 2) ^ n -
      ((((ℓ * (p - 1)) ^ h : Nat) : ℝ) + 1) / Real.sqrt ((n : ℝ) + 1) -
      (S : ℝ) / (p : ℝ) ^ ℓ ≤
      ((errSet (fun x => boolToField (ZMod p) (C.eval x)) (modQFun (ZMod p) q n)).card : ℝ) /
        (2 : ℝ) ^ n := by
  have hp : p.Prime := Fact.out
  obtain ⟨P, hPdeg, hPerr⟩ := ac0pDag_razborov_smolensky_approx hℓ C
  have hbase : 1 ≤ ℓ * (p - 1) := by
    simpa using Nat.mul_le_mul hℓ (show 1 ≤ p - 1 by have := hp.two_le; omega)
  let D := (ℓ * (p - 1)) ^ h
  have hPdeg' : P ∈ PolyLe (ZMod p) n D :=
    polyLe_mono (ZMod p) (Nat.pow_le_pow_right hbase hdepth) hPdeg
  have hrF : (r : ZMod p) ≠ 0 := fun h0 => hndiv ((ZMod.natCast_eq_zero_iff r p).mp h0)
  have hpoly := (bl13_modQ_poly_approx_lb (ZMod p) hq hr2 hrdvd hrF hD_lt P hPdeg').2
  have htri := errSet_card_triangle P (fun x => boolToField (ZMod p) (C.eval x)) (modQFun (ZMod p) q n)
  let Zq := Finset.univ.filter (fun x : Cube n => hammingWeight x % q = 0)
  let Szero := Finset.univ.filter (fun x : Cube n => modQZeroBool q n x = false)
  have hSZ_sum : Szero.card + Zq.card = 2 ^ n := card_modQZero_compl_add q n
  have htail := pow_sub_two_binomSum_le n D hD_lt
  have hcomb_nat : Zq.card ≤ (D + 1) * Nat.choose n (n / 2) +
      (errSet P (fun x => boolToField (ZMod p) (C.eval x))).card +
      (errSet (fun x => boolToField (ZMod p) (C.eval x)) (modQFun (ZMod p) q n)).card := by
    dsimp only [D, Szero] at hpoly hSZ_sum htail ⊢
    omega
  have hcombR : (Zq.card : ℝ) ≤ ((D : ℝ) + 1) * (Nat.choose n (n / 2) : ℝ) +
      ((errSet P (fun x => boolToField (ZMod p) (C.eval x))).card : ℝ) +
      ((errSet (fun x => boolToField (ZMod p) (C.eval x)) (modQFun (ZMod p) q n)).card : ℝ) := by
    exact_mod_cast hcomb_nat
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ ℓ := by
    have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    positivity
  have hZq_lb : 1 / (q : ℝ) - ((q : ℝ) - 1) / (q : ℝ) * (1 - 2 / (q : ℝ) ^ 2) ^ n ≤
      (Zq.card : ℝ) / (2 : ℝ) ^ n := by
    have happ := (abs_sub_le_iff.mp (bl13_modQZero_card_approx hq n)).2
    have hpow2 : (2 * (1 - 2 / (q : ℝ) ^ 2)) ^ n = (2 : ℝ) ^ n * (1 - 2 / (q : ℝ) ^ 2) ^ n :=
      mul_pow _ _ n
    rw [hpow2] at happ
    have hdiv := div_le_div_of_nonneg_right happ (le_of_lt (mul_pos hq_pos h2pos))
    have hlhs : ((2 : ℝ) ^ n - (q : ℝ) * (Zq.card : ℝ)) / ((q : ℝ) * (2 : ℝ) ^ n) =
        1 / (q : ℝ) - (Zq.card : ℝ) / (2 : ℝ) ^ n := by
      field_simp [ne_of_gt hq_pos, ne_of_gt h2pos]
    have hrhs : ((q : ℝ) - 1) * ((2 : ℝ) ^ n * (1 - 2 / (q : ℝ) ^ 2) ^ n) / ((q : ℝ) * (2 : ℝ) ^ n) =
        ((q : ℝ) - 1) / (q : ℝ) * (1 - 2 / (q : ℝ) ^ 2) ^ n := by
      field_simp [ne_of_gt hq_pos, ne_of_gt h2pos]
    rw [hlhs, hrhs] at hdiv
    linarith
  have hPerrR : ((errSet P (fun x => boolToField (ZMod p) (C.eval x))).card : ℝ) / (2 : ℝ) ^ n ≤
      (S : ℝ) / (p : ℝ) ^ ℓ := by
    have hle_S : p ^ ℓ * (errSet P (fun x => boolToField (ZMod p) (C.eval x))).card ≤ S * 2 ^ n :=
      le_trans hPerr (Nat.mul_le_mul_right _ hsize)
    have hleR : (p : ℝ) ^ ℓ * ((errSet P (fun x => boolToField (ZMod p) (C.eval x))).card : ℝ) ≤
        (S : ℝ) * (2 : ℝ) ^ n := by exact_mod_cast hle_S
    rw [div_le_div_iff₀ h2pos hp_pos]
    linarith
  have hcbR : ((D : ℝ) + 1) * ((Nat.choose n (n / 2) : ℝ) / (2 : ℝ) ^ n) ≤
      ((D : ℝ) + 1) / Real.sqrt ((n : ℝ) + 1) := by
    have h1 := mul_le_mul_of_nonneg_left (central_binom_div_pow_le_inv_sqrt n) (by positivity : (0 : ℝ) ≤ (D : ℝ) + 1)
    simpa [div_eq_mul_inv] using h1
  have hdiv_comb := div_le_div_of_nonneg_right hcombR (le_of_lt h2pos)
  have hsplit_div : (((D : ℝ) + 1) * (Nat.choose n (n / 2) : ℝ) +
      ((errSet P (fun x => boolToField (ZMod p) (C.eval x))).card : ℝ) +
      ((errSet (fun x => boolToField (ZMod p) (C.eval x)) (modQFun (ZMod p) q n)).card : ℝ)) /
      (2 : ℝ) ^ n =
      ((D : ℝ) + 1) * ((Nat.choose n (n / 2) : ℝ) / (2 : ℝ) ^ n) +
      ((errSet P (fun x => boolToField (ZMod p) (C.eval x))).card : ℝ) / (2 : ℝ) ^ n +
      ((errSet (fun x => boolToField (ZMod p) (C.eval x)) (modQFun (ZMod p) q n)).card : ℝ) /
      (2 : ℝ) ^ n := by
    rw [add_div, add_div, mul_div_assoc]
  rw [hsplit_div] at hdiv_comb
  linarith

/-- **Beck–Li Sharp `AC⁰[p]` Size Lower Bound for `MOD_q` Beating Smolensky's `2^{q-2}` Loss:**
For any prime `p`, any prime or composite `q ≥ 2` having a divisor `r ≥ 2` with `¬ p ∣ r`, and any
`AC0pDagCircuit n p` of depth `≤ h` and size `≤ S` computing `MOD_q`:
whenever `((q : ℝ) - 1) * (1 - 2 / q^2)^n ≤ 1 / 4` and `16 * q^2 * ((ℓ * (p - 1))^h + 1)^2 ≤ n + 1`,
**`p ^ ℓ ≤ 2 * q * S`** (eliminating Smolensky's exponential `2^(q - 2)` factor from
`Smol93AC0pLinearAlgebraLBTheorem.smol93_prob_poly_to_ac0p_modq_circuit_lb`). -/
theorem bl13_modQ_ac0p_circuit_lb_beats_smol93 {p q r n h S ℓ : Nat} [Fact p.Prime]
    (hq : 2 ≤ q) (hr2 : 2 ≤ r) (hrdvd : r ∣ q) (hndiv : ¬ p ∣ r)
    (hℓ : 1 ≤ ℓ)
    (hmod_small : ((q : ℝ) - 1) * (1 - 2 / (q : ℝ) ^ 2) ^ n ≤ 1 / 4)
    (hdeg_small : 16 * q ^ 2 * ((ℓ * (p - 1)) ^ h + 1) ^ 2 ≤ n + 1)
    (C : AC0pDagCircuit n p) (hdepth : C.depth ≤ h) (hsize : C.size ≤ S)
    (hcomp : ∀ x : Cube n, C.eval x = modQBool q n x) :
    p ^ ℓ ≤ 2 * q * S := by
  have hp : p.Prime := Fact.out
  let D := (ℓ * (p - 1)) ^ h
  have hD_lt : D < n := by
    have hq2 : 4 ≤ q ^ 2 := by nlinarith
    have hdeg' : 16 * q ^ 2 * (D + 1) ^ 2 ≤ n + 1 := hdeg_small
    nlinarith
  have hcorr := bl13_modQ_ac0p_correlation_lb hq hr2 hrdvd hndiv hℓ hD_lt C hdepth hsize
  have herr0 : (errSet (fun x => boolToField (ZMod p) (C.eval x)) (modQFun (ZMod p) q n)).card = 0 := by
    apply Finset.card_eq_zero.mpr
    ext x
    simp only [Finset.notMem_empty, iff_false]
    intro hx
    exact (Finset.mem_filter.mp hx).2 (by simp [modQFun, hcomp x])
  rw [herr0, Nat.cast_zero, zero_div] at hcorr
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ ℓ := by
    have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    positivity
  have hterm1 : ((q : ℝ) - 1) / (q : ℝ) * (1 - 2 / (q : ℝ) ^ 2) ^ n ≤ 1 / (4 * (q : ℝ)) := by
    have h1 := div_le_div_of_nonneg_right hmod_small (le_of_lt hq_pos)
    have hlhs : ((q : ℝ) - 1) * (1 - 2 / (q : ℝ) ^ 2) ^ n / (q : ℝ) =
        ((q : ℝ) - 1) / (q : ℝ) * (1 - 2 / (q : ℝ) ^ 2) ^ n := by ring
    have hrhs : (1 / 4 : ℝ) / (q : ℝ) = 1 / (4 * (q : ℝ)) := by ring
    linarith
  have hterm2 : ((D : ℝ) + 1) / Real.sqrt ((n : ℝ) + 1) ≤ 1 / (4 * (q : ℝ)) := by
    have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    rw [div_le_div_iff₀ hsqrt_pos (by positivity)]
    have hdegR : (4 * (q : ℝ) * ((D : ℝ) + 1)) ^ 2 ≤ (n : ℝ) + 1 := by
      have h1 : (4 * q * (D + 1)) ^ 2 ≤ n + 1 := by
        have heq : (4 * q * (D + 1)) ^ 2 = 16 * q ^ 2 * (D + 1) ^ 2 := by ring
        rw [heq]; exact hdeg_small
      exact_mod_cast h1
    have hsq : (4 * (q : ℝ) * ((D : ℝ) + 1)) ^ 2 ≤ (Real.sqrt ((n : ℝ) + 1)) ^ 2 := by
      rwa [Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (Real.sqrt ((n : ℝ) + 1) - 4 * (q : ℝ) * ((D : ℝ) + 1))]
  have hS_lb : 1 / (2 * (q : ℝ)) ≤ (S : ℝ) / (p : ℝ) ^ ℓ := by
    have hsub : 1 / (q : ℝ) - 1 / (4 * (q : ℝ)) - 1 / (4 * (q : ℝ)) = 1 / (2 * (q : ℝ)) := by
      field_simp [ne_of_gt hq_pos]; ring
    linarith
  rw [div_le_div_iff₀ (by positivity) hp_pos, one_mul] at hS_lb
  have hnat : (p ^ ℓ : ℝ) ≤ ((2 * q * S : Nat) : ℝ) := by
    push_cast; linarith
  exact_mod_cast hnat

/-- **Concrete `n = 1024, q = 7, d = 4` Witness Beating Smolensky (`> 13/1000 > 1/128`):**
For `MOD_7` over `𝔽_2` on `n = 1024` bits and ANY degree-`≤ 4` polynomial `P ∈ PolyLe (ZMod 2) 1024 4`,
the Beck–Li immunity error bound guarantees error fraction `> 13 / 1000 = 0.013`, strictly exceeding
Smolensky's `1 / 128 = 0.0078125` ceiling (`1 / (4 * 2^(7 - 2))`) by over `1.6x`. -/
theorem bl13_n1024_q7_beats_smol93_witness
    (P : FuncSpace (ZMod 2) 1024) (hP : P ∈ PolyLe (ZMod 2) 1024 4) :
    (1 : ℝ) / 128 < (13 : ℝ) / 1000 ∧
    (13 : ℝ) / 1000 ≤ ((errSet P (modQFun (ZMod 2) 7 1024)).card : ℝ) / (2 : ℝ) ^ 1024 := by
  refine ⟨by norm_num, ?_⟩
  have hpoly := (bl13_modQ_poly_approx_lb (ZMod 2) (q := 7) (r := 7) (n := 1024) (d := 4)
    (by omega) (by omega) (dvd_refl 7) (by decide) (by omega) P hP).2
  have hcb := central_binom_sq_three_bound 512
  have h39 : 39 * Nat.choose 1024 512 ≤ 2 ^ 1024 := by
    have h1521 : 39 ^ 2 ≤ 3 * 512 + 1 := by norm_num
    have h2m : 2 * 512 = 1024 := by norm_num
    have hsq : (39 * Nat.choose 1024 512) ^ 2 ≤ (2 ^ 1024) ^ 2 := by
      calc (39 * Nat.choose 1024 512) ^ 2
          = (Nat.choose (2 * 512) 512) ^ 2 * 39 ^ 2 := by rw [h2m]; ring
        _ ≤ (Nat.choose (2 * 512) 512) ^ 2 * (3 * 512 + 1) := Nat.mul_le_mul_left _ h1521
        _ ≤ (2 ^ (2 * 512)) ^ 2 := hcb
        _ = (2 ^ 1024) ^ 2 := by rw [h2m]
    by_contra hlt
    push Not at hlt
    have hgt : (2 ^ 1024) ^ 2 < (39 * Nat.choose 1024 512) ^ 2 :=
      Nat.pow_lt_pow_left hlt (by decide)
    exact Nat.not_lt_of_ge hsq hgt
  have htail := pow_sub_two_binomSum_le 1024 4 (by omega)
  let Zq := Finset.univ.filter (fun x : Cube 1024 => hammingWeight x % 7 = 0)
  let Szero := Finset.univ.filter (fun x : Cube 1024 => modQZeroBool 7 1024 x = false)
  have hSZ_sum : Szero.card + Zq.card = 2 ^ 1024 := card_modQZero_compl_add 7 1024
  have hdecay : (6 : ℝ) / 7 * (1 - 2 / (7 : ℝ) ^ 2) ^ 1024 ≤ 1 / 1000 := by
    have hbern : (2 : ℝ) ≤ (49 / 47 : ℝ) ^ 32 := by
      have h1 := one_add_mul_le_pow (a := (2 / 47 : ℝ)) (by norm_num) 32
      have hrew : (1 : ℝ) + 2 / 47 = 49 / 47 := by norm_num
      rw [hrew] at h1
      linarith
    have hbase : (1 - 2 / (7 : ℝ) ^ 2) ^ 32 ≤ (1 : ℝ) / 2 := by
      have hinv : 1 - 2 / (7 : ℝ) ^ 2 = (49 / 47 : ℝ)⁻¹ := by norm_num
      rw [hinv, inv_pow, one_div]
      exact inv_anti₀ (by norm_num) hbern
    have hpow : (1 - 2 / (7 : ℝ) ^ 2) ^ 1024 ≤ ((1 : ℝ) / 2) ^ 32 := by
      have : (1024 : Nat) = 32 * 32 := by omega
      rw [this, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) hbase 32
    have hhalf32 : ((1 : ℝ) / 2) ^ 32 ≤ (1 : ℝ) / 1000 := by norm_num
    have hle1 : (1 - 2 / (7 : ℝ) ^ 2) ^ 1024 ≤ (1 : ℝ) / 1000 := hpow.trans hhalf32
    have hnonneg : (0 : ℝ) ≤ (1 - 2 / (7 : ℝ) ^ 2) ^ 1024 := by positivity
    calc (6 : ℝ) / 7 * (1 - 2 / (7 : ℝ) ^ 2) ^ 1024
        ≤ 1 * (1 / 1000) := mul_le_mul (by norm_num) hle1 hnonneg (by norm_num)
      _ = 1 / 1000 := one_mul _
  have hZq_lb : (1 : ℝ) / 7 - 6 / 7 * (1 - 2 / (7 : ℝ) ^ 2) ^ 1024 ≤
      (Zq.card : ℝ) / (2 : ℝ) ^ 1024 := by
    have happ := (abs_sub_le_iff.mp (bl13_modQZero_card_approx (q := 7) (by norm_num) 1024)).2
    push_cast at happ
    have hpow2 : (2 * (1 - 2 / (7 : ℝ) ^ 2)) ^ 1024 =
        (2 : ℝ) ^ 1024 * (1 - 2 / (7 : ℝ) ^ 2) ^ 1024 := mul_pow _ _ 1024
    rw [hpow2] at happ
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ 1024 := by positivity
    have hdiv := div_le_div_of_nonneg_right happ (by positivity : (0 : ℝ) ≤ 7 * (2 : ℝ) ^ 1024)
    have hlhs : ((2 : ℝ) ^ 1024 - 7 * (Zq.card : ℝ)) / (7 * (2 : ℝ) ^ 1024) =
        1 / 7 - (Zq.card : ℝ) / (2 : ℝ) ^ 1024 := by
      rw [sub_div, div_mul_cancel_right₀ (ne_of_gt h2pos), one_div,
        mul_div_mul_left _ _ (by norm_num : (7 : ℝ) ≠ 0)]
    have hrhs : (7 - 1) * ((2 : ℝ) ^ 1024 * (1 - 2 / (7 : ℝ) ^ 2) ^ 1024) / (7 * (2 : ℝ) ^ 1024) =
        6 / 7 * (1 - 2 / (7 : ℝ) ^ 2) ^ 1024 := by
      have h6 : (7 : ℝ) - 1 = 6 := by norm_num
      rw [h6, mul_comm ((2 : ℝ) ^ 1024), ← mul_assoc,
        mul_div_mul_right _ _ (ne_of_gt h2pos), mul_div_right_comm]
    rw [hlhs, hrhs] at hdiv
    exact sub_le_iff_le_add.mpr (by rw [add_comm]; exact sub_le_iff_le_add.mp hdiv)
  have hN_cast : ((2 ^ 1024 : Nat) : ℝ) = (2 : ℝ) ^ 1024 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ 1024 := by positivity
  rw [← hN_cast] at hZq_lb h2pos ⊢
  generalize (2 ^ 1024 : Nat) = N at h39 htail hSZ_sum hZq_lb h2pos ⊢
  generalize binomSum 1024 ((1024 - 4 - 1) / 2) = B at hpoly htail
  have htailR : ((N - 2 * B : Nat) : ℝ) / (N : ℝ) ≤ 5 / 39 := by
    rw [div_le_div_iff₀ h2pos (by norm_num : (0 : ℝ) < 39)]
    have hhalf : 1024 / 2 = 512 := by omega
    rw [hhalf] at htail
    have hnat : 39 * (N - 2 * B) ≤ 5 * N := by
      calc 39 * (N - 2 * B)
          ≤ 39 * ((4 + 1) * Nat.choose 1024 512) := Nat.mul_le_mul_left 39 htail
        _ = 5 * (39 * Nat.choose 1024 512) := by ring
        _ ≤ 5 * N := Nat.mul_le_mul_left 5 h39
    have hR : (39 : ℝ) * ((N - 2 * B : Nat) : ℝ) ≤ 5 * (N : ℝ) := by exact_mod_cast hnat
    rw [mul_comm]
    exact hR
  have hZq_le : Zq.card ≤ (N - 2 * B) + (errSet P (modQFun (ZMod 2) 7 1024)).card := by
    dsimp only [Szero] at hSZ_sum
    omega
  have hZq_leR : (Zq.card : ℝ) / (N : ℝ) ≤
      ((N - 2 * B : Nat) : ℝ) / (N : ℝ) +
      ((errSet P (modQFun (ZMod 2) 7 1024)).card : ℝ) / (N : ℝ) := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (le_of_lt h2pos)
    exact_mod_cast hZq_le
  have hlin : ∀ a b c e : ℝ, (1 : ℝ) / 7 - e ≤ a → a ≤ b + c → b ≤ 5 / 39 → e ≤ 1 / 1000 →
      (13 : ℝ) / 1000 ≤ c := fun _ _ _ _ _ _ _ _ => by linarith
  exact hlin _ _ _ _ hZq_lb hZq_leR htailR hdecay

/-! ## Section 3: Univariate `𝔽_{2^n}` Degree, Repaired `Thm 7.4a/b`, & `Λ_q` Refutations -/

/-- Binary Hamming weight `w_2(i)` of an integer `i` across bit positions `0, ..., n - 1`. -/
def binWeight (n i : Nat) : Nat :=
  ((Finset.range n).filter (fun s => (i / 2 ^ s) % 2 = 1)).card

/-- Subset of bit positions `< n` whose binary sum equals `i`. -/
def natToBits (n i : Nat) : Finset (Fin n) :=
  Finset.univ.filter (fun s : Fin n => (i / 2 ^ s.val) % 2 = 1)

/-- Convert a subset of bit positions `T : Finset (Fin n)` to its integer value `∑_{s ∈ T} 2^s`. -/
def bitsToNat {n : Nat} (T : Finset (Fin n)) : Nat :=
  ∑ s ∈ T, 2 ^ s.val

private theorem bitsToNat_lt (n : Nat) (T : Finset (Fin n)) : bitsToNat T < 2 ^ n := by
  have hle : bitsToNat T ≤ ∑ s : Fin n, 2 ^ s.val :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ T)
  have hsum : ∑ s : Fin n, 2 ^ s.val = 2 ^ n - 1 := by
    rw [Fin.sum_univ_eq_sum_range (fun s => 2 ^ s) n]
    clear hle T
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
      omega
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  omega

private theorem bitsToNat_natToBits (n i : Nat) (hi : i < 2 ^ n) :
    bitsToNat (natToBits n i) = i := by
  induction n generalizing i with
  | zero =>
    have hi0 : i = 0 := by simpa using hi
    subst hi0; simp [bitsToNat, natToBits]
  | succ n ih =>
    dsimp only [bitsToNat, natToBits]
    rw [Finset.sum_filter, Fin.sum_univ_succ]
    have hih := ih (i / 2) (Nat.div_lt_of_lt_mul (by rwa [← pow_succ']))
    dsimp only [bitsToNat, natToBits] at hih
    rw [Finset.sum_filter] at hih
    have htail : ∑ x : Fin n,
        (if i / 2 ^ x.succ.val % 2 = 1 then 2 ^ x.succ.val else 0) =
        2 * ∑ x : Fin n, (if (i / 2) / 2 ^ x.val % 2 = 1 then 2 ^ x.val else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      have hdiv : i / 2 ^ x.succ.val = (i / 2) / 2 ^ x.val := by
        rw [Fin.val_succ, pow_succ', Nat.div_div_eq_div_mul]
      rw [hdiv, Fin.val_succ, pow_succ']
      split_ifs <;> ring
    rw [htail, hih]
    have hdm := Nat.div_add_mod i 2
    have hlt2 : i % 2 < 2 := Nat.mod_lt i (by decide)
    by_cases hm : i % 2 = 1
    · simp only [Fin.val_zero, pow_zero, Nat.div_one, hm, ↓reduceIte]; omega
    · have hm0 : i % 2 = 0 := by omega
      simp only [Fin.val_zero, pow_zero, Nat.div_one, hm, ↓reduceIte]; omega

private theorem natToBits_bitsToNat {n : Nat} (T : Finset (Fin n)) :
    natToBits n (bitsToNat T) = T := by
  induction n with
  | zero => ext s; exact Fin.elim0 s
  | succ n ih =>
    let T' : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.succ ∈ T)
    have hval : bitsToNat T = (if (0 : Fin (n + 1)) ∈ T then 1 else 0) + 2 * bitsToNat T' := by
      dsimp only [bitsToNat, T']
      rw [Finset.sum_filter, Finset.mul_sum]
      have hsplit : ∑ s ∈ T, 2 ^ s.val = ∑ s : Fin (n + 1), if s ∈ T then 2 ^ s.val else 0 := by
        rw [← Finset.sum_filter]
        congr 1; ext s; simp
      rw [hsplit, Fin.sum_univ_succ]
      congr 1
      apply Finset.sum_congr rfl; intro j _
      rw [Fin.val_succ, pow_succ']
      split_ifs <;> ring
    have hdiv : bitsToNat T / 2 = bitsToNat T' := by
      rw [hval]
      by_cases h0 : (0 : Fin (n + 1)) ∈ T
      · simp only [h0, ↓reduceIte]
        rw [add_comm, Nat.mul_add_div (by decide), Nat.div_eq_of_lt (by decide : 1 < 2), add_zero]
      · simp only [h0, ↓reduceIte, zero_add]
        exact Nat.mul_div_right (bitsToNat T') (by decide : 0 < 2)
    have hmod : bitsToNat T % 2 = if (0 : Fin (n + 1)) ∈ T then 1 else 0 := by
      rw [hval, add_comm, Nat.mul_add_mod]
      split_ifs <;> decide
    ext s
    refine Fin.cases ?_ (fun j => ?_) s
    · simp only [natToBits, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero, pow_zero,
        Nat.div_one, hmod]
      split_ifs with h0 <;> simp [h0]
    · have hj := Finset.ext_iff.mp (ih T') j
      simp only [natToBits, Finset.mem_filter, Finset.mem_univ, true_and, T'] at hj ⊢
      have hpow : bitsToNat T / 2 ^ j.succ.val = bitsToNat T' / 2 ^ j.val := by
        rw [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
      rwa [hpow]

private theorem binWeight_eq_card_natToBits (n i : Nat) :
    binWeight n i = (natToBits n i).card := by
  dsimp only [binWeight, natToBits]
  symm
  apply Finset.card_bij (fun s _ => s.val)
  · intro s hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr s.isLt, (Finset.mem_filter.mp hs).2⟩
  · intro s₁ _ s₂ _ hEq; exact Fin.ext hEq
  · intro r hr
    rcases Finset.mem_filter.mp hr with ⟨hr_r, hr_bit⟩
    exact ⟨⟨r, Finset.mem_range.mp hr_r⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_bit⟩, rfl⟩

/-- Exact count of integers `i < 2^n` with binary weight `w_2(i) ≤ d` equals `binomSum n d`. -/
theorem card_binWeight_le (n d : Nat) :
    (Finset.univ.filter (fun i : Fin (2 ^ n) => binWeight n i.val ≤ d)).card = binomSum n d := by
  rw [← card_finset_card_le n d]
  apply Finset.card_bij (fun i _ => natToBits n i.val)
  · intro i hi
    have hle := (Finset.mem_filter.mp hi).2
    rw [binWeight_eq_card_natToBits] at hle
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
  · intro i₁ _ i₂ _ hEq
    have h1 := bitsToNat_natToBits n i₁.val i₁.isLt
    have h2 := bitsToNat_natToBits n i₂.val i₂.isLt
    rw [hEq] at h1
    exact Fin.ext (h1.symm.trans h2)
  · intro T hT
    have hTd := (Finset.mem_filter.mp hT).2
    refine ⟨⟨bitsToNat T, bitsToNat_lt n T⟩, ?_, natToBits_bitsToNat T⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [binWeight_eq_card_natToBits, natToBits_bitsToNat]
    exact hTd

private theorem zmod2_eq_zero_or_one (v : ZMod 2) : v = 0 ∨ v = 1 := by
  fin_cases v
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem binWeight_zero (n : Nat) : binWeight n 0 = 0 := by
  simp [binWeight]

/-- Coordinate-to-field bijection `φ : Cube n ≃ K` induced by an `𝔽_2`-basis `b` of `K`. -/
noncomputable def cubeToField {K : Type*} [Field K] [Algebra (ZMod 2) K] {n : Nat}
    (b : Module.Basis (Fin n) (ZMod 2) K) : Cube n ≃ K :=
  { toFun := fun x => ∑ j : Fin n, boolToField (ZMod 2) (x j) • b j
    invFun := fun y j => decide (b.repr y j = 1)
    left_inv := fun x => by
      funext j
      simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      cases x j <;> decide
    right_inv := fun y => by
      conv_rhs => rw [← b.sum_repr y]
      apply Finset.sum_congr rfl
      intro j _
      rcases zmod2_eq_zero_or_one (b.repr y j) with h0 | h1
      · simp [h0]
      · simp [h1] }

private theorem pow_two_pow_sum_char2 {K : Type*} [Field K] [Algebra (ZMod 2) K]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → K) (k : Nat) :
    (∑ j ∈ s, f j) ^ (2 ^ k) = ∑ j ∈ s, (f j) ^ (2 ^ k) := by
  have : CharP K 2 := RingHom.charP_iff_charP (algebraMap (ZMod 2) K) 2 |>.mp (ZMod.charP 2)
  have hsq : ∀ (g : ι → K), (∑ j ∈ s, g j) ^ 2 = ∑ j ∈ s, (g j) ^ 2 := by
    intro g
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ihs =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_pow_two]
      have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
      rw [h2, zero_mul, zero_mul, add_zero, ihs]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, hsq]
    apply Finset.sum_congr rfl; intro j _; rw [← pow_mul]

private theorem pow_binWeight_mem_polyLe {K : Type*} [Field K] [Algebra (ZMod 2) K] {n : Nat}
    (b : Module.Basis (Fin n) (ZMod 2) K) (i : Nat) (hi : i < 2 ^ n) :
    (fun x : Cube n => (cubeToField b x) ^ i) ∈ PolyLe K n (binWeight n i) := by
  have hbits := bitsToNat_natToBits n i hi
  have hprod : (fun x : Cube n => (cubeToField b x) ^ i) =
      ∏ s ∈ natToBits n i, fun x : Cube n => (cubeToField b x) ^ (2 ^ s.val) := by
    funext x
    rw [Finset.prod_apply, Finset.prod_pow_eq_pow_sum]
    change (cubeToField b x) ^ i = (cubeToField b x) ^ bitsToNat (natToBits n i)
    rw [hbits]
  rw [hprod, binWeight_eq_card_natToBits]
  have hmem := polyLe_prod_mem K (natToBits n i)
    (fun s => fun x : Cube n => (cubeToField b x) ^ (2 ^ s.val))
    (fun _ => 1)
    (fun s _ => by
      have hlin : (fun x : Cube n => (cubeToField b x) ^ (2 ^ s.val)) =
          ∑ j : Fin n, ((b j) ^ (2 ^ s.val)) • (fun x : Cube n => boolToField K (x j)) := by
        funext x
        dsimp only [cubeToField, Equiv.coe_fn_mk]
        rw [pow_two_pow_sum_char2, Finset.sum_apply]
        apply Finset.sum_congr rfl
        intro j _
        rw [Algebra.smul_def, mul_pow, map_boolToField, Pi.smul_apply, smul_eq_mul]
        cases x j
        · simp [zero_pow (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2)))]
        · simp
      rw [hlin]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (coord_mem_polyLe K j))
  simpa using hmem

private theorem pow_cubeToField_linearIndependent {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {n : Nat} (hcard : Fintype.card K = 2 ^ n)
    (b : Module.Basis (Fin n) (ZMod 2) K) :
    LinearIndependent K (fun i : Fin (2 ^ n) => fun x : Cube n => (cubeToField b x) ^ i.val) := by
  let eK : Fin (2 ^ n) ≃ K := Fintype.equivOfCardEq (by simp [hcard])
  let V : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) K := Matrix.vandermonde (fun k => eK k)
  have hdet : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr eK.injective
  have hcols := Matrix.linearIndependent_cols_of_det_ne_zero hdet
  rw [Fintype.linearIndependent_iff] at hcols ⊢
  intro c hc i
  apply hcols c
  funext k
  have hx := congrFun hc ((cubeToField b).symm (eK k))
  rw [Finset.sum_apply] at hx ⊢
  simpa [V, Matrix.vandermonde_apply, Pi.smul_apply, smul_eq_mul] using hx

/-- **Exact `𝔽_{2^n}` Univariate-to-Multilinear Degree Equivalence (Beck–Li §7, eq. (7)):**
Over any `𝔽_{2^n}` (`K`) with `𝔽_2`-basis `b`, `PolyLe K n d` is spanned identically by the
univariate powers `x ↦ (cubeToField b x)^i` with `binWeight n i ≤ d`. -/
theorem polyLe_eq_span_pow_binWeight {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {n : Nat} (hcard : Fintype.card K = 2 ^ n)
    (b : Module.Basis (Fin n) (ZMod 2) K) (d : Nat) :
    PolyLe K n d =
      Submodule.span K (Set.range (fun i : {i : Fin (2 ^ n) // binWeight n i.val ≤ d} =>
        fun x : Cube n => (cubeToField b x) ^ i.1.val)) := by
  let U := Submodule.span K (Set.range (fun i : {i : Fin (2 ^ n) // binWeight n i.val ≤ d} =>
    fun x : Cube n => (cubeToField b x) ^ i.1.val))
  have hle : U ≤ PolyLe K n d := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨i, hi⟩, rfl⟩
    exact polyLe_mono K hi (pow_binWeight_mem_polyLe b i.val i.isLt)
  have hli : LinearIndependent K (fun i : {i : Fin (2 ^ n) // binWeight n i.val ≤ d} =>
      fun x : Cube n => (cubeToField b x) ^ i.1.val) :=
    (pow_cubeToField_linearIndependent hcard b).comp Subtype.val Subtype.val_injective
  have hdim : Module.finrank K U = Module.finrank K (PolyLe K n d) := by
    rw [finrank_span_eq_card hli, finrank_polyLe, Fintype.card_subtype, card_binWeight_le]
  exact (Submodule.eq_of_le_of_finrank_eq hle hdim).symm

private theorem mem_polyLe_iff_exists_pow_coeffs {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {n : Nat} (hcard : Fintype.card K = 2 ^ n)
    (b : Module.Basis (Fin n) (ZMod 2) K) {d : Nat} (P : FuncSpace K n) :
    P ∈ PolyLe K n d ↔
      ∃ c : Fin (2 ^ n) → K,
        (∀ i : Fin (2 ^ n), d < binWeight n i.val → c i = 0) ∧
        ∀ x : Cube n, P x = ∑ i : Fin (2 ^ n), c i * (cubeToField b x) ^ i.val := by
  rw [polyLe_eq_span_pow_binWeight hcard b d]
  constructor
  · intro hP
    induction hP using Submodule.span_induction with
    | mem f hf =>
      rcases hf with ⟨⟨i₀, hi₀⟩, rfl⟩
      refine ⟨fun i => if i = i₀ then 1 else 0, ?_, ?_⟩
      · intro i hi
        have hne : i ≠ i₀ := fun h => by subst h; omega
        simp [hne]
      · intro x
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro i _ hne; simp [hne]
        · simp
    | zero => exact ⟨fun _ => 0, fun _ _ => rfl, fun _ => by simp⟩
    | add f₁ f₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨c₁, hc₁, hf₁⟩
      rcases ih₂ with ⟨c₂, hc₂, hf₂⟩
      refine ⟨fun i => c₁ i + c₂ i, fun i hi => by simp [hc₁ i hi, hc₂ i hi], fun x => ?_⟩
      change f₁ x + f₂ x = _
      rw [hf₁ x, hf₂ x, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    | smul r f _ ih =>
      rcases ih with ⟨c, hc, hf⟩
      refine ⟨fun i => r * c i, fun i hi => by simp [hc i hi], fun x => ?_⟩
      change r * f x = _
      rw [hf x, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
  · rintro ⟨c, hc, hP⟩
    have hEq : P = ∑ i : Fin (2 ^ n), c i • (fun x : Cube n => (cubeToField b x) ^ i.val) := by
      funext x; rw [hP x, Finset.sum_apply]; rfl
    rw [hEq]
    apply Submodule.sum_mem
    intro i _
    by_cases hle : binWeight n i.val ≤ d
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hle⟩, rfl⟩)
    · rw [hc i (by omega), zero_smul]
      exact Submodule.zero_mem _

/-- The `q`-th residue character function `Λ_q(x) = [∃ y ∈ K, y^q = φ(x)]` over `𝔽_{2^n}`. -/
noncomputable def lambdaQBool {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {n : Nat} (b : Module.Basis (Fin n) (ZMod 2) K) (q : Nat) :
    Cube n → Bool :=
  fun x => decide (∃ y : K, y ^ q = cubeToField b x)

private theorem exists_primitive_root_gf2 {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {n : Nat} (hcard : Fintype.card K = 2 ^ n) :
    ∃ ξ : Kˣ, orderOf ξ = 2 ^ n - 1 ∧ ∀ u : Kˣ, ∃ k < 2 ^ n - 1, ξ ^ k = u := by
  obtain ⟨ξ, hgen⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hcard_u : Fintype.card Kˣ = 2 ^ n - 1 := by
    rw [Fintype.card_units, hcard]
  have hord : orderOf ξ = 2 ^ n - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hgen, Nat.card_eq_fintype_card, hcard_u]
  refine ⟨ξ, hord, fun u => ?_⟩
  have hu : u ∈ Subgroup.zpowers ξ := hgen u
  have hpos : 0 < orderOf ξ := by
    rw [hord]
    have h1 : 1 ≤ Fintype.card Kˣ := Fintype.card_pos
    rw [hcard_u] at h1; omega
  rcases Subgroup.mem_zpowers_iff.mp hu with ⟨z, hz⟩
  let r : Nat := (z % (orderOf ξ : Int)).toNat
  have hr_nonneg : 0 ≤ z % (orderOf ξ : Int) := Int.emod_nonneg z (by omega)
  have hr_lt : r < 2 ^ n - 1 := by
    have hlt := Int.emod_lt_of_pos z (by omega : (0 : Int) < (orderOf ξ : Int))
    dsimp only [r]
    omega
  refine ⟨r, hr_lt, ?_⟩
  have hr_eq : (r : Int) = z % (orderOf ξ : Int) := Int.toNat_of_nonneg hr_nonneg
  have hz_pow : ξ ^ (r : Int) = ξ ^ z := by
    rw [hr_eq, zpow_mod_orderOf]
  simpa [zpow_natCast] using hz_pow.trans hz

/-- **Repaired Theorem 7.4a (Beck–Li 2013 — `Λ_q` Immunity Under Non-Collision Hypothesis):**
Over `K ≅ 𝔽_{2^n}` with `q ∣ (2^n - 1)`, `q ≥ 1`, and `binomSum n d ≤ (2^n - 1) / q + 1`,
assuming pairwise distinct exponents modulo `t = (2^n - 1) / q` for `1 ≤ i < 2^n` with `w_2(i) ≤ d`,
`imm_{𝔽_2}(¬Λ_q) ≥ d + 1` and `hilbertFn (ZMod 2) d (Λ_q⁻¹(1)) = binomSum n d`. -/
theorem bl13_thm7_4a_lambdaQ_noncollision {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {n q d : Nat} (hcard : Fintype.card K = 2 ^ n)
    (b : Module.Basis (Fin n) (ZMod 2) K)
    (hq : 1 ≤ q) (hqdvd : q ∣ 2 ^ n - 1)
    (_hsize : binomSum n d ≤ (2 ^ n - 1) / q + 1)
    (hnoncoll : ∀ i j : Fin (2 ^ n), 1 ≤ i.val → 1 ≤ j.val →
      binWeight n i.val ≤ d → binWeight n j.val ≤ d → i ≠ j →
      i.val % ((2 ^ n - 1) / q) ≠ j.val % ((2 ^ n - 1) / q)) :
    HasImmunityGe (ZMod 2) (fun x => !(lambdaQBool b q x)) (d + 1) ∧
    hilbertFn (ZMod 2) d (Finset.univ.filter (fun x : Cube n => lambdaQBool b q x = true)) =
      binomSum n d := by
  have himm : HasImmunityGe (ZMod 2) (fun x => !(lambdaQBool b q x)) (d + 1) := by
    intro k hk f hf_deg hf_ideal
    have hfK_deg : (fun x => algebraMap (ZMod 2) K (f x)) ∈ PolyLe K n d :=
      polyLe_mono K (by omega) (polyLe_comp_ringHom (algebraMap (ZMod 2) K) hf_deg)
    rcases (mem_polyLe_iff_exists_pow_coeffs hcard b _).mp hfK_deg with ⟨c, hc_out, hf_eq⟩
    have hvan_pow : ∀ y : K, ∑ i : Fin (2 ^ n), c i * (y ^ q) ^ i.val = 0 := by
      intro y
      let x := (cubeToField b).symm (y ^ q)
      have hx_eq : cubeToField b x = y ^ q := (cubeToField b).apply_symm_apply (y ^ q)
      have hlam : lambdaQBool b q x = true := by
        simp [lambdaQBool, hx_eq]
      have hf0 : f x = 0 := hf_ideal x (by simp [hlam])
      have hval := hf_eq x
      rw [hf0, map_zero, hx_eq] at hval
      exact hval.symm
    -- Vanishing at `y = 0` forces `c 0 = 0`!
    have hc0 : c ⟨0, Nat.pow_pos (by decide)⟩ = 0 := by
      have h0 := hvan_pow 0
      rw [zero_pow (by omega : q ≠ 0), Finset.sum_eq_single ⟨0, Nat.pow_pos (by decide)⟩] at h0
      · simpa using h0
      · intro i _ hne
        have hi0 : i.val ≠ 0 := fun h => hne (Fin.ext h)
        rw [zero_pow hi0, mul_zero]
      · simp
    obtain ⟨ξ, hord, _⟩ := exists_primitive_root_gf2 hcard
    let t := (2 ^ n - 1) / q
    have hqt : q * t = 2 ^ n - 1 := Nat.mul_div_cancel' hqdvd
    let Ipos : Finset (Fin (2 ^ n)) :=
      Finset.univ.filter (fun i : Fin (2 ^ n) => 1 ≤ i.val ∧ binWeight n i.val ≤ d)
    -- Enumerate `Ipos` via `Fin Ipos.card` and build the square Vandermonde matrix `(ξ^{q * i})^k`!
    let eI : Fin Ipos.card ≃ Ipos := (Fintype.equivFinOfCardEq (Fintype.card_coe Ipos)).symm
    let α : Fin Ipos.card → K := fun j => (ξ : K) ^ (q * (eI j).1.val)
    have hα_inj : Function.Injective α := by
      intro j₁ j₂ hEq
      have hu : ξ ^ (q * (eI j₁).1.val) = ξ ^ (q * (eI j₂).1.val) := Units.ext (by simpa [α] using hEq)
      have hmod := (pow_eq_pow_iff_modEq (x := ξ)).mp hu
      rw [hord, ← hqt] at hmod
      have hmod_t : (eI j₁).1.val ≡ (eI j₂).1.val [MOD t] := by
        rw [Nat.ModEq] at hmod ⊢
        have h1 : q * (eI j₁).1.val % (q * t) = q * ((eI j₁).1.val % t) := Nat.mul_mod_mul_left q _ t
        have h2 : q * (eI j₂).1.val % (q * t) = q * ((eI j₂).1.val % t) := Nat.mul_mod_mul_left q _ t
        rw [h1, h2] at hmod
        exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) hmod
      have h1 := (Finset.mem_filter.mp (eI j₁).2).2
      have h2 := (Finset.mem_filter.mp (eI j₂).2).2
      have hval_eq : (eI j₁).1 = (eI j₂).1 := by
        by_contra hne
        exact hnoncoll (eI j₁).1 (eI j₂).1 h1.1 h2.1 h1.2 h2.2 hne hmod_t
      exact eI.injective (Subtype.ext hval_eq)
    let V : Matrix (Fin Ipos.card) (Fin Ipos.card) K := Matrix.vandermonde α
    have hdet : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hα_inj
    have hli_rows := Matrix.linearIndependent_rows_of_det_ne_zero hdet
    have hsum_rows : ∑ j : Fin Ipos.card, c (eI j).1 • V j = 0 := by
      funext r
      rw [Finset.sum_apply]
      have hvan_r := hvan_pow ((ξ : K) ^ r.val)
      have hpow_simp : ∀ i : Fin (2 ^ n), (((ξ : K) ^ r.val) ^ q) ^ i.val = ((ξ : K) ^ (q * i.val)) ^ r.val :=
        fun i => by rw [← pow_mul, ← pow_mul, ← pow_mul]; congr 1; ring
      simp_rw [hpow_simp] at hvan_r
      have hsub_sum : ∑ i : Fin (2 ^ n), c i * ((ξ : K) ^ (q * i.val)) ^ r.val =
          ∑ i ∈ Ipos, c i * ((ξ : K) ^ (q * i.val)) ^ r.val := by
        symm
        apply Finset.sum_subset (Finset.subset_univ Ipos)
        intro i _ hnot
        by_cases h0 : i.val = 0
        · have hi0 : i = ⟨0, Nat.pow_pos (by decide)⟩ := Fin.ext h0
          rw [hi0, hc0, zero_mul]
        · have hgt : d < binWeight n i.val := by
            by_contra hle; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩)
          rw [hc_out i hgt, zero_mul]
      rw [hsub_sum] at hvan_r
      have hbij : ∑ j : Fin Ipos.card, c (eI j).1 * V j r =
          ∑ i ∈ Ipos, c i * ((ξ : K) ^ (q * i.val)) ^ r.val := by
        rw [← Finset.sum_coe_sort Ipos (fun i => c i * ((ξ : K) ^ (q * i.val)) ^ r.val)]
        exact Fintype.sum_equiv eI _ _ (fun j => rfl)
      simpa [Pi.smul_apply, smul_eq_mul, hbij] using hvan_r
    have hc_Ipos := Fintype.linearIndependent_iff.mp hli_rows (fun j => c (eI j).1) hsum_rows
    have hc_all : ∀ i : Fin (2 ^ n), c i = 0 := by
      intro i
      by_cases h0 : i.val = 0
      · exact (Fin.ext h0 : i = ⟨0, Nat.pow_pos (by decide)⟩) ▸ hc0
      · by_cases hle : binWeight n i.val ≤ d
        · have hi_mem : i ∈ Ipos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hle⟩
          have h := hc_Ipos (eI.symm ⟨i, hi_mem⟩)
          simpa using h
        · exact hc_out i (by omega)
    funext x
    have hx := hf_eq x
    simp only [hc_all, zero_mul, Finset.sum_const_zero] at hx
    change f x = 0
    exact (algebraMap (ZMod 2) K).injective (by rw [hx, map_zero])
  refine ⟨himm, ?_⟩
  apply bl13_hilbertFn_eq_binomSum_of_immunity (ZMod 2)
  have hEq : (fun x : Cube n => decide (x ∉ Finset.univ.filter (fun y => lambdaQBool b q y = true))) =
      (fun x : Cube n => !(lambdaQBool b q x)) := by
    funext x; cases hx : lambdaQBool b q x <;> simp [hx]
  rwa [hEq]

/-- **Constructive `decide` Collision Refutations of Unrepaired `Theorem 7.4` (`n = 6, 8, 10, 12`):**
Verifies exact Vandermonde exponent collisions `((2^n - 1) / q) ∣ (i₂ - i₁)` with
`binomSum n d ≤ 2^n / q` and `w_2(i₁), w_2(i₂) ≤ d` at `(n=6, q=9, d=1)` (distinct residues `4 < 7`),
`(n=8, q=17, d=1)`, `(n=10, q=3, d=3)` (`352 - 11 = 341`), and `(n=12, q=3, d=4)` (`1376 - 11 = 1365`). -/
theorem bl13_thm7_4_decide_collision_witnesses :
    -- `n = 6, q = 9, d = 1`: `t = 7`, `binomSum 6 1 = 7 ≤ 64 / 9 = 7`, `8 ≡ 1 (mod 7)`, only 4 residues!
    (9 ∣ 2 ^ 6 - 1 ∧ binomSum 6 1 ≤ 2 ^ 6 / 9 ∧
      binWeight 6 1 ≤ 1 ∧ binWeight 6 8 ≤ 1 ∧ 8 % ((2 ^ 6 - 1) / 9) = 1 % ((2 ^ 6 - 1) / 9) ∧
      (((Finset.range (2 ^ 6)).filter (fun i => binWeight 6 i ≤ 1)).image
        (fun i => if i = 0 then 7 else i % 7)).card = 4) ∧
    -- `n = 8, q = 17, d = 1`: `t = 15`, `binomSum 8 1 = 9 ≤ 256 / 17 = 15`, `16 ≡ 1 (mod 15)`
    (17 ∣ 2 ^ 8 - 1 ∧ binomSum 8 1 ≤ 2 ^ 8 / 17 ∧
      binWeight 8 1 ≤ 1 ∧ binWeight 8 16 ≤ 1 ∧ 16 % ((2 ^ 8 - 1) / 17) = 1 % ((2 ^ 8 - 1) / 17)) ∧
    -- `n = 10, q = 3, d = 3`: `t = 341`, `binomSum 10 3 = 176 ≤ 1024 / 3 = 341`, `352 - 11 = 341`
    (3 ∣ 2 ^ 10 - 1 ∧ binomSum 10 3 ≤ 2 ^ 10 / 3 ∧
      binWeight 10 11 = 3 ∧ binWeight 10 352 = 3 ∧ 352 - 11 = (2 ^ 10 - 1) / 3) ∧
    -- `n = 12, q = 3, d = 4`: `t = 1365`, `binomSum 12 4 = 794 ≤ 4096 / 3 = 1365`, `1376 - 11 = 1365`
    (3 ∣ 2 ^ 12 - 1 ∧ binomSum 12 4 ≤ 2 ^ 12 / 3 ∧
      binWeight 12 11 = 3 ∧ binWeight 12 1376 = 4 ∧ 1376 - 11 = (2 ^ 12 - 1) / 3) := by
  decide

private theorem trace_gf2_val_in_zmod2 {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {n : Nat} (hcard : Fintype.card K = 2 ^ n) (y : K) :
    (∑ j ∈ Finset.range n, y ^ (2 ^ j)) ^ 2 = ∑ j ∈ Finset.range n, y ^ (2 ^ j) := by
  have : CharP K 2 := RingHom.charP_iff_charP (algebraMap (ZMod 2) K) 2 |>.mp (ZMod.charP 2)
  have hsq := pow_two_pow_sum_char2 (Finset.range n) (fun j => y ^ (2 ^ j)) 1
  simp only [pow_one] at hsq
  rw [hsq]
  have hcard_pow : y ^ (2 ^ n) = y := by
    have := FiniteField.pow_card y
    rwa [hcard] at this
  have hterm : ∀ j : Nat, (y ^ (2 ^ j)) ^ 2 = y ^ (2 ^ (j + 1)) := fun j => by
    rw [← pow_mul, pow_succ]
  simp_rw [hterm]
  rcases n with _ | n
  · simp
  · rw [Finset.sum_range_succ, Finset.sum_range_succ', hcard_pow, pow_zero, pow_one, add_comm]

private theorem exists_zmod2_of_sq_eq_self {K : Type*} [Field K] [Algebra (ZMod 2) K] {z : K}
    (hz : z ^ 2 = z) :
    ∃ a : ZMod 2, algebraMap (ZMod 2) K a = z := by
  have hfac : z * (z - 1) = 0 := by rw [mul_sub, mul_one, ← sq, hz, sub_self]
  rcases mul_eq_zero.mp hfac with rfl | h1
  · exact ⟨0, map_zero _⟩
  · exact ⟨1, by rw [map_one, sub_eq_zero.mp h1]⟩

private theorem polyLe_descend_zmod2 {K : Type*} [Field K] [Algebra (ZMod 2) K] {n d : Nat}
    {f : FuncSpace (ZMod 2) n} (hfK : (fun x => algebraMap (ZMod 2) K (f x)) ∈ PolyLe K n d) :
    f ∈ PolyLe (ZMod 2) n d := by
  let B := Module.Basis.ofVectorSpace (ZMod 2) K
  have hex : ∃ idx, B.coord idx (1 : K) ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : B.repr (1 : K) = 0 := by ext idx; exact hall idx
    exact one_ne_zero (B.repr.injective (by rw [h0, map_zero]))
  rcases hex with ⟨idx, hidx⟩
  have h1 : B.coord idx (1 : K) = 1 :=
    (zmod2_eq_zero_or_one (B.coord idx (1 : K))).resolve_left hidx
  rcases (mem_polyLe_iff_exists_coeffs K _).mp hfK with ⟨c, hc_out, hEq⟩
  rw [mem_polyLe_iff_exists_coeffs]
  refine ⟨fun T => B.coord idx (c T), fun T hT => by dsimp only; rw [hc_out T hT, map_zero], ?_⟩
  funext x
  have hfx : f x = B.coord idx (algebraMap (ZMod 2) K (f x)) := by
    rw [← mul_one (algebraMap (ZMod 2) K (f x)), ← Algebra.smul_def, map_smul, h1, smul_eq_mul,
      mul_one]
  rw [hfx]
  have hval := congrFun hEq x
  rw [hval, Finset.sum_apply, Finset.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro T _
  simp only [Pi.smul_apply, smul_eq_mul]
  have hmono : monomialFun K T x = algebraMap (ZMod 2) K (monomialFun (ZMod 2) T x) :=
    (map_monomialFun (algebraMap (ZMod 2) K) T x).symm
  rw [hmono, mul_comm (c T), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

/-- **Infinite Algebraic Refutation of Unrepaired `Theorem 7.4` (`n = 2k, q = 2^k + 1, d = 1`):**
For EVERY `k ≥ 3` (`n = 2k`, `q = 2^k + 1` — including `n=6, q=9`, `n=8, q=17`, `n=16, q=257`),
`q ∣ (2^n - 1)` and `binomSum n 1 ≤ 2^n / q`, yet `Tr_{𝔽_{2^n}/𝔽_2}(φ x)` yields a **nonzero
degree-`1`** polynomial `f ∈ PolyLe (ZMod 2) (2k) 1` vanishing on ALL `q`-th powers `y^q`! -/
theorem bl13_thm7_4_infinite_trace_refutation_2k {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {k : Nat} (hk : 3 ≤ k) (hcard : Fintype.card K = 2 ^ (2 * k))
    (b : Module.Basis (Fin (2 * k)) (ZMod 2) K) :
    (2 ^ k + 1) ∣ (2 ^ (2 * k) - 1) ∧
    binomSum (2 * k) 1 ≤ 2 ^ (2 * k) / (2 ^ k + 1) ∧
    HasImmunityLe (ZMod 2) (fun x => !(lambdaQBool b (2 ^ k + 1) x)) 1 := by
  have : CharP K 2 := RingHom.charP_iff_charP (algebraMap (ZMod 2) K) 2 |>.mp (ZMod.charP 2)
  have h2k_ge : 8 ≤ 2 ^ k := by
    calc 8 = 2 ^ 3 := by decide
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  have hdvd : (2 ^ k + 1) ∣ (2 ^ (2 * k) - 1) := by
    refine ⟨2 ^ k - 1, ?_⟩
    have hmul : (2 ^ k + 1) * (2 ^ k - 1) = 2 ^ k * 2 ^ k - 1 := by
      rw [Nat.mul_sub_left_distrib, add_mul, one_mul, mul_one]
      have : 2 ^ k ≤ 2 ^ k * 2 ^ k := by nlinarith
      omega
    rw [hmul, ← pow_add, show k + k = 2 * k by omega]
  have hbinom : binomSum (2 * k) 1 ≤ 2 ^ (2 * k) / (2 ^ k + 1) := by
    have hsum : binomSum (2 * k) 1 = 2 * k + 1 := by
      simp [binomSum, Finset.sum_range_succ, Nat.add_comm]
    rw [hsum]
    have hlin : 2 * k + 2 ≤ 2 ^ k := by
      clear hcard b hdvd hsum h2k_ge
      induction k, hk using Nat.le_induction with
      | base => decide
      | succ m hm ih => rw [pow_succ]; omega
    have hdiv : 2 ^ k - 1 ≤ 2 ^ (2 * k) / (2 ^ k + 1) := by
      have hmul : (2 ^ k - 1) * (2 ^ k + 1) ≤ 2 ^ (2 * k) := by
        rcases hdvd with ⟨_, _⟩
        have h1 : (2 ^ k + 1) * (2 ^ k - 1) = 2 ^ (2 * k) - 1 := by
          rw [Nat.mul_sub_left_distrib, add_mul, one_mul, mul_one, ← pow_add, show k + k = 2 * k by omega]
          have : 2 ^ k ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        rw [mul_comm, h1]; exact Nat.sub_le _ 1
      exact (Nat.le_div_iff_mul_le (by omega : 0 < 2 ^ k + 1)).mpr hmul
    omega
  refine ⟨hdvd, hbinom, ?_⟩
  let TrK : K → K := fun y => ∑ j ∈ Finset.range (2 * k), y ^ (2 ^ j)
  have hTr_bool : ∀ x : Cube (2 * k), ∃ a : ZMod 2, algebraMap (ZMod 2) K a = TrK (cubeToField b x) :=
    fun x => exists_zmod2_of_sq_eq_self (trace_gf2_val_in_zmod2 hcard (cubeToField b x))
  choose f hf using hTr_bool
  have hfK_deg : (fun x => algebraMap (ZMod 2) K (f x)) ∈ PolyLe K (2 * k) 1 := by
    have hEq : (fun x => algebraMap (ZMod 2) K (f x)) =
        ∑ j ∈ Finset.range (2 * k), fun x : Cube (2 * k) => (cubeToField b x) ^ (2 ^ j) := by
      funext x; rw [hf x, Finset.sum_apply]
    rw [hEq]
    apply Submodule.sum_mem
    intro j hj
    have hj_lt : j < 2 * k := Finset.mem_range.mp hj
    have hpow_lt : 2 ^ j < 2 ^ (2 * k) := Nat.pow_lt_pow_right (by decide) hj_lt
    have hw1 : binWeight (2 * k) (2 ^ j) = 1 := by
      rw [binWeight_eq_card_natToBits]
      have hT : natToBits (2 * k) (2 ^ j) = {⟨j, hj_lt⟩} := by
        have h1 := natToBits_bitsToNat ({⟨j, hj_lt⟩} : Finset (Fin (2 * k)))
        simpa [bitsToNat] using h1
      rw [hT, Finset.card_singleton]
    have hmem := pow_binWeight_mem_polyLe b (2 ^ j) hpow_lt
    rwa [hw1] at hmem
  have hf_deg : f ∈ PolyLe (ZMod 2) (2 * k) 1 := polyLe_descend_zmod2 hfK_deg
  have hf_ideal : InBoolIdeal (ZMod 2) (fun x => !(lambdaQBool b (2 ^ k + 1) x)) f := by
    intro x hfalse
    have hlam : lambdaQBool b (2 ^ k + 1) x = true := by simpa using hfalse
    rcases of_decide_eq_true hlam with ⟨y, hy⟩
    have htr0 : TrK (y ^ (2 ^ k + 1)) = 0 := by
      dsimp only [TrK]
      have hsplit : Finset.range (2 * k) = Finset.range k ∪ Finset.Ico k (2 * k) := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range k) (Finset.Ico k (2 * k)) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega
      rw [hsplit, Finset.sum_union hdisj]
      have hshift : ∑ j ∈ Finset.Ico k (2 * k), (y ^ (2 ^ k + 1)) ^ (2 ^ j) =
          ∑ j ∈ Finset.range k, (y ^ (2 ^ k + 1)) ^ (2 ^ j) := by
        symm
        apply Finset.sum_bij (fun j _ => j + k)
        · intro j hj; exact Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩
        · intro j₁ _ j₂ _ hEq; omega
        · intro r hr; rcases Finset.mem_Ico.mp hr with ⟨h1, h2⟩
          exact ⟨r - k, Finset.mem_range.mpr (by omega), by omega⟩
        · intro j _
          have hy_fix : (y ^ (2 ^ k + 1)) ^ (2 ^ k) = y ^ (2 ^ k + 1) := by
            have hcard_y : y ^ (2 ^ (2 * k)) = y := by
              have := FiniteField.pow_card y; rwa [hcard] at this
            calc (y ^ (2 ^ k + 1)) ^ (2 ^ k)
                = y ^ ((2 ^ k + 1) * 2 ^ k) := (pow_mul _ _ _).symm
              _ = y ^ (2 ^ (2 * k) + 2 ^ k) := by
                    congr 1; rw [add_mul, one_mul, ← pow_add, show k + k = 2 * k by omega]
              _ = y ^ (2 ^ (2 * k)) * y ^ (2 ^ k) := pow_add _ _ _
              _ = y * y ^ (2 ^ k) := by rw [hcard_y]
              _ = y ^ (2 ^ k + 1) := by rw [pow_succ']
          rw [show (2 : Nat) ^ (j + k) = 2 ^ k * 2 ^ j by rw [pow_add, mul_comm], pow_mul, hy_fix]
      rw [hshift, ← two_mul]
      have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
      rw [h2, zero_mul]
    have hfx : algebraMap (ZMod 2) K (f x) = 0 := by rw [hf x, ← hy, htr0]
    exact (algebraMap (ZMod 2) K).injective (by rw [hfx, map_zero])
  have hf_ne : f ≠ 0 := by
    intro h0
    have hli := pow_cubeToField_linearIndependent hcard b
    let c : Fin (2 ^ (2 * k)) → K := fun i =>
      if ∃ j < 2 * k, i.val = 2 ^ j then 1 else 0
    have hsum0 : ∑ i : Fin (2 ^ (2 * k)),
        c i • (fun x : Cube (2 * k) => (cubeToField b x) ^ i.val) = 0 := by
      funext x
      rw [Finset.sum_apply]
      have hfx0 : TrK (cubeToField b x) = 0 := by
        rw [← hf x, h0]; simp
      change _ = 0
      rw [← hfx0]
      dsimp only [TrK]
      have h1 : ∑ i : Fin (2 ^ (2 * k)),
          (c i • (fun y : Cube (2 * k) => (cubeToField b y) ^ i.val)) x =
          ∑ i ∈ Finset.univ.filter (fun i : Fin (2 ^ (2 * k)) => ∃ j < 2 * k, i.val = 2 ^ j),
            (cubeToField b x) ^ i.val := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro i _
        simp only [Pi.smul_apply, smul_eq_mul, c]
        split_ifs <;> simp
      rw [h1]
      symm
      apply Finset.sum_bij (fun j hj =>
        (⟨2 ^ j, Nat.pow_lt_pow_right (by decide) (Finset.mem_range.mp hj)⟩ : Fin (2 ^ (2 * k))))
      · intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, Finset.mem_range.mp hj, rfl⟩⟩
      · intro j₁ _ j₂ _ hEq
        exact Nat.pow_right_injective (by decide : 1 < 2) (congrArg Fin.val hEq)
      · intro i hi
        rcases (Finset.mem_filter.mp hi).2 with ⟨j, hj, hij⟩
        exact ⟨j, Finset.mem_range.mpr hj, Fin.ext hij.symm⟩
      · intro j _; rfl
    have h1lt : 1 < 2 ^ (2 * k) := Nat.one_lt_pow (by omega) (by decide)
    have hc0 := Fintype.linearIndependent_iff.mp hli c hsum0 ⟨1, h1lt⟩
    have hc1 : c ⟨1, h1lt⟩ = 1 := by
      have hex : ∃ j < 2 * k, (1 : Nat) = 2 ^ j := ⟨0, by omega, by simp⟩
      simp [c, hex]
    exact one_ne_zero (hc1.symm.trans hc0)
  exact ⟨f, hf_deg, hf_ideal, hf_ne⟩

private def rotBits (n r : Nat) (T : Finset (Fin n)) (hn : 0 < n) : Finset (Fin n) :=
  T.image (fun j => ⟨(j.val + r) % n, Nat.mod_lt _ hn⟩)

private theorem rotBits_card (n r : Nat) (T : Finset (Fin n)) (_hn : 0 < n) :
    (rotBits n r T _hn).card = T.card := by
  dsimp only [rotBits]
  apply Finset.card_image_of_injective
  intro a b hEq
  have hmod : (a.val + r) % n = (b.val + r) % n := congrArg Fin.val hEq
  have h1 : a.val % n = b.val % n := by
    have hme : a.val + r ≡ b.val + r [MOD n] := hmod
    exact Nat.ModEq.add_right_cancel' r hme
  rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h1
  exact Fin.ext h1

private theorem pow_two_pow_mod_card {K : Type*} [Field K] [Fintype K] {n : Nat} (_hn : 0 < n)
    (hcard : Fintype.card K = 2 ^ n) (y : K) (a : Nat) :
    y ^ (2 ^ a) = y ^ (2 ^ (a % n)) := by
  have hfix : ∀ q : Nat, ∀ m : Nat, y ^ (2 ^ (n * q + m)) = y ^ (2 ^ m) := by
    intro q
    induction q with
    | zero => intro m; simp
    | succ q ih =>
      intro m
      have hexp : n * (q + 1) + m = n * q + (m + n) := by ring
      rw [hexp, ih (m + n), pow_add, mul_comm (2 ^ m), pow_mul]
      have hcard_y : y ^ (2 ^ n) = y := by
        have := FiniteField.pow_card y; rwa [hcard] at this
      rw [hcard_y]
  have hdm := Nat.div_add_mod a n
  conv_lhs => rw [← hdm]
  exact hfix (a / n) (a % n)

private theorem pow_bitsToNat_pow_two_pow {K : Type*} [Field K] [Fintype K] {n : Nat} (hn : 0 < n)
    (hcard : Fintype.card K = 2 ^ n) (y : K) (r : Nat) (T : Finset (Fin n)) :
    (y ^ bitsToNat T) ^ (2 ^ r) = y ^ bitsToNat (rotBits n r T hn) := by
  dsimp only [bitsToNat, rotBits]
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_image]
  · apply Finset.prod_congr rfl
    intro j _
    rw [← pow_mul, ← pow_add]
    exact pow_two_pow_mod_card hn hcard y (j.val + r)
  · intro a _ b _ hEq
    have hmod : (a.val + r) % n = (b.val + r) % n := congrArg Fin.val hEq
    have h1 : a.val % n = b.val % n := Nat.ModEq.add_right_cancel' r hmod
    rw [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at h1
    exact Fin.ext h1

private theorem binomSum_four_s_le_div_three {s : Nat} (hs : 3 ≤ s) :
    binomSum (4 * s) (s + 1) ≤ 2 ^ (4 * s) / 3 := by
  by_cases hs3 : s = 3
  · subst hs3; decide
  · have hs4 : 4 ≤ s := by omega
    have h3pow : 3 * 3 ^ (4 * s) ≤ 2 ^ (7 * s - 1) := by
      clear hs hs3
      induction s, hs4 using Nat.le_induction with
      | base => decide
      | succ m hm ih =>
        have hL : 3 * 3 ^ (4 * (m + 1)) = 81 * (3 * 3 ^ (4 * m)) := by
          rw [show 4 * (m + 1) = 4 * m + 4 by omega, pow_add]; ring
        have hR : 2 ^ (7 * (m + 1) - 1) = 128 * 2 ^ (7 * m - 1) := by
          rw [show 7 * (m + 1) - 1 = (7 * m - 1) + 7 by omega, pow_add]; ring
        rw [hL, hR]
        calc 81 * (3 * 3 ^ (4 * m)) ≤ 81 * 2 ^ (7 * m - 1) := Nat.mul_le_mul_left 81 ih
          _ ≤ 128 * 2 ^ (7 * m - 1) := Nat.mul_le_mul_right _ (by decide)
    have hbin : 2 ^ (3 * s - 1) * binomSum (4 * s) (s + 1) ≤ 3 ^ (4 * s) := by
      dsimp only [binomSum]
      rw [Finset.mul_sum]
      calc ∑ k ∈ Finset.range (s + 1 + 1), 2 ^ (3 * s - 1) * Nat.choose (4 * s) k
          ≤ ∑ k ∈ Finset.range (s + 1 + 1), Nat.choose (4 * s) k * 2 ^ (4 * s - k) := by
            apply Finset.sum_le_sum; intro k hk
            have hk_le : k ≤ s + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [mul_comm]
            exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
        _ ≤ ∑ k ∈ Finset.range (4 * s + 1), Nat.choose (4 * s) k * 2 ^ (4 * s - k) :=
            Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
        _ = (1 + 2) ^ (4 * s) := by
            rw [add_pow]
            apply Finset.sum_congr rfl; intro k _; simp [mul_comm]
        _ = 3 ^ (4 * s) := by norm_num
    have hmul : 2 ^ (3 * s - 1) * (3 * binomSum (4 * s) (s + 1)) ≤ 2 ^ (3 * s - 1) * 2 ^ (4 * s) := by
      calc 2 ^ (3 * s - 1) * (3 * binomSum (4 * s) (s + 1))
          = 3 * (2 ^ (3 * s - 1) * binomSum (4 * s) (s + 1)) := by ring
        _ ≤ 3 * 3 ^ (4 * s) := Nat.mul_le_mul_left 3 hbin
        _ ≤ 2 ^ (7 * s - 1) := h3pow
        _ = 2 ^ (3 * s - 1) * 2 ^ (4 * s) := by
            rw [← pow_add, show 3 * s - 1 + 4 * s = 7 * s - 1 by omega]
    have h3le : 3 * binomSum (4 * s) (s + 1) ≤ 2 ^ (4 * s) :=
      Nat.le_of_mul_le_mul_left hmul (Nat.pow_pos (by decide))
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr (by omega)

/-- **Infinite Fixed-`q = 3` Algebraic Refutation of Unrepaired `Theorem 7.4` (`n = 4s, d = s + 1`):**
For EVERY `s ≥ 3` (`n = 4s`, including `n = 12, d = 4`), `3 ∣ (2^(4s) - 1)` and
`binomSum (4s) (s + 1) ≤ 2^(4s) / 3`, yet `Tr_{𝔽_{2^(4s)}/𝔽_2}(φ(x)^{I₁} + φ(x)^{I₂})` with
`I₁ = 2^(2s-1) + ∑_{j=s}^{2s-1} 2^(2j)` and `I₂ = 1 + ∑_{j=0}^{s-2} 2^(2j+1)` (satisfying
`I₁ - I₂ = (2^(4s) - 1) / 3`, `w_2(I₁) = s + 1 ≠ s = w_2(I₂)`) produces a **nonzero degree-`≤ s + 1`**
`𝔽_2`-polynomial vanishing on all cubes `Λ_3⁻¹(1)`. -/
theorem bl13_thm7_4_infinite_q3_refutation_4s {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {s : Nat} (hs : 3 ≤ s) (hcard : Fintype.card K = 2 ^ (4 * s))
    (b : Module.Basis (Fin (4 * s)) (ZMod 2) K) :
    3 ∣ (2 ^ (4 * s) - 1) ∧
    binomSum (4 * s) (s + 1) ≤ 2 ^ (4 * s) / 3 ∧
    HasImmunityLe (ZMod 2) (fun x => !(lambdaQBool b 3 x)) (s + 1) := by
  have : CharP K 2 := RingHom.charP_iff_charP (algebraMap (ZMod 2) K) 2 |>.mp (ZMod.charP 2)
  have hn_pos : 0 < 4 * s := by omega
  -- Explicit sum formula for `t = (2^(4s) - 1) / 3 = ∑_{j=0}^{2s-1} 2^(2j)`.
  have hgeom4 : ∀ m : Nat, 3 * (∑ j ∈ Finset.range m, 2 ^ (2 * j)) = 2 ^ (2 * m) - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Nat.mul_add, ih, show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
      have h1 : 1 ≤ 2 ^ (2 * m) := Nat.one_le_pow _ _ (by decide)
      omega
  have ht_eq : 3 * (∑ j ∈ Finset.range (2 * s), 2 ^ (2 * j)) = 2 ^ (4 * s) - 1 := by
    simpa [show 2 * (2 * s) = 4 * s by omega] using hgeom4 (2 * s)
  have hdvd3 : 3 ∣ (2 ^ (4 * s) - 1) := ⟨∑ j ∈ Finset.range (2 * s), 2 ^ (2 * j), ht_eq.symm⟩
  refine ⟨hdvd3, binomSum_four_s_le_div_three hs, ?_⟩
  let S1 : Finset (Fin (4 * s)) :=
    Finset.univ.filter (fun j : Fin (4 * s) => j.val = 2 * s - 1 ∨ (2 * s ≤ j.val ∧ j.val % 2 = 0))
  let S2 : Finset (Fin (4 * s)) :=
    Finset.univ.filter (fun j : Fin (4 * s) => j.val = 0 ∨ (j.val < 2 * s - 1 ∧ j.val % 2 = 1))
  have hS1_card : S1.card = s + 1 := by
    have hbij : S1.card = (Finset.range (s + 1)).card := by
      symm
      apply Finset.card_bij (fun r hr =>
        if r = 0 then (⟨2 * s - 1, by omega⟩ : Fin (4 * s))
        else (⟨2 * (s + r - 1), by have := Finset.mem_range.mp hr; omega⟩ : Fin (4 * s)))
      · intro r hr
        have hr_lt := Finset.mem_range.mp hr
        split_ifs with h0
        · simp [S1]
        · simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
          right; exact ⟨by omega, by omega⟩
      · intro r₁ hr₁ r₂ hr₂ hEq
        have h1 := Finset.mem_range.mp hr₁
        have h2 := Finset.mem_range.mp hr₂
        split_ifs at hEq with h01 h02 h02
        · omega
        · have hv : 2 * s - 1 = 2 * (s + r₂ - 1) := congrArg Fin.val hEq; omega
        · have hv : 2 * (s + r₁ - 1) = 2 * s - 1 := congrArg Fin.val hEq; omega
        · have hv : 2 * (s + r₁ - 1) = 2 * (s + r₂ - 1) := congrArg Fin.val hEq; omega
      · intro j hj
        rcases (Finset.mem_filter.mp hj).2 with hj1 | ⟨hj_ge, hj_ev⟩
        · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
          simp only [↓reduceIte]; exact Fin.ext hj1.symm
        · refine ⟨j.val / 2 - s + 1, Finset.mem_range.mpr (by omega), ?_⟩
          have hne : j.val / 2 - s + 1 ≠ 0 := by omega
          simp only [hne, ↓reduceIte]
          apply Fin.ext; dsimp only; omega
    simpa using hbij
  have hS2_card : S2.card = s := by
    have hbij : S2.card = (Finset.range s).card := by
      symm
      apply Finset.card_bij (fun r hr =>
        if r = 0 then (⟨0, by omega⟩ : Fin (4 * s))
        else (⟨2 * r - 1, by have := Finset.mem_range.mp hr; omega⟩ : Fin (4 * s)))
      · intro r hr
        have hr_lt := Finset.mem_range.mp hr
        split_ifs with h0
        · simp [S2]
        · simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and]
          right; exact ⟨by omega, by omega⟩
      · intro r₁ hr₁ r₂ hr₂ hEq
        have h1 := Finset.mem_range.mp hr₁
        have h2 := Finset.mem_range.mp hr₂
        split_ifs at hEq with h01 h02 h02
        · omega
        · have hv : 0 = 2 * r₂ - 1 := congrArg Fin.val hEq; omega
        · have hv : 2 * r₁ - 1 = 0 := congrArg Fin.val hEq; omega
        · have hv : 2 * r₁ - 1 = 2 * r₂ - 1 := congrArg Fin.val hEq; omega
      · intro j hj
        rcases (Finset.mem_filter.mp hj).2 with hj0 | ⟨hj_lt, hj_odd⟩
        · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
          simp only [↓reduceIte]; exact Fin.ext hj0.symm
        · refine ⟨(j.val + 1) / 2, Finset.mem_range.mpr (by omega), ?_⟩
          have hne : (j.val + 1) / 2 ≠ 0 := by omega
          simp only [hne, ↓reduceIte]
          apply Fin.ext; dsimp only; omega
    simpa using hbij
  let I1 : Nat := bitsToNat S1
  let I2 : Nat := bitsToNat S2
  -- Prove `I1 = I2 + ∑_{j=0}^{2s-1} 2^(2j)` so `3 * (I1 - I2) = 2^(4s) - 1`!
  have hI1_val : I1 = 2 ^ (2 * s - 1) + ∑ j ∈ Finset.Ico s (2 * s), 2 ^ (2 * j) := by
    dsimp only [I1, bitsToNat]
    have hsplit : S1 = insert ⟨2 * s - 1, by omega⟩
        (Finset.univ.filter (fun j : Fin (4 * s) => 2 * s ≤ j.val ∧ j.val % 2 = 0)) := by
      ext j; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun h => h.elim (fun h1 => Or.inl (Fin.ext h1)) Or.inr,
             fun h => h.elim (fun h1 => Or.inl (congrArg Fin.val h1)) Or.inr⟩
    have hnot : (⟨2 * s - 1, by omega⟩ : Fin (4 * s)) ∉
        Finset.univ.filter (fun j : Fin (4 * s) => 2 * s ≤ j.val ∧ j.val % 2 = 0) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hsplit, Finset.sum_insert hnot]
    congr 1
    symm
    apply Finset.sum_bij (fun j hj => (⟨2 * j, by have := (Finset.mem_Ico.mp hj).2; omega⟩ : Fin (4 * s)))
    · intro j hj
      rcases Finset.mem_Ico.mp hj with ⟨h1, _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩
    · intro j₁ _ j₂ _ hEq; have hv : 2 * j₁ = 2 * j₂ := congrArg Fin.val hEq; omega
    · intro a ha
      rcases (Finset.mem_filter.mp ha).2 with ⟨hge, hev⟩
      exact ⟨a.val / 2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Fin.ext (by dsimp only; omega)⟩
    · intro j _; rfl
  have hI2_val : I2 = 1 + ∑ j ∈ Finset.range (s - 1), 2 ^ (2 * j + 1) := by
    dsimp only [I2, bitsToNat]
    have hsplit : S2 = insert ⟨0, by omega⟩
        (Finset.univ.filter (fun j : Fin (4 * s) => j.val < 2 * s - 1 ∧ j.val % 2 = 1)) := by
      ext j; simp only [S2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun h => h.elim (fun h1 => Or.inl (Fin.ext h1)) Or.inr,
             fun h => h.elim (fun h1 => Or.inl (congrArg Fin.val h1)) Or.inr⟩
    have hnot : (⟨0, by omega⟩ : Fin (4 * s)) ∉
        Finset.univ.filter (fun j : Fin (4 * s) => j.val < 2 * s - 1 ∧ j.val % 2 = 1) := by
      simp
    rw [hsplit, Finset.sum_insert hnot, pow_zero]
    congr 1
    symm
    apply Finset.sum_bij (fun j hj => (⟨2 * j + 1, by have := Finset.mem_range.mp hj; omega⟩ : Fin (4 * s)))
    · intro j hj
      have hj_lt := Finset.mem_range.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩
    · intro j₁ _ j₂ _ hEq; have hv : 2 * j₁ + 1 = 2 * j₂ + 1 := congrArg Fin.val hEq; omega
    · intro a ha
      rcases (Finset.mem_filter.mp ha).2 with ⟨hlt, hodd⟩
      exact ⟨a.val / 2, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp only; omega)⟩
    · intro j _; rfl
  have hlow_sum : (∑ j ∈ Finset.range s, 2 ^ (2 * j)) +
      (1 + ∑ j ∈ Finset.range (s - 1), 2 ^ (2 * j + 1)) = 2 ^ (2 * s - 1) := by
    have hpow2 : ∀ m : Nat, 1 + ∑ r ∈ Finset.range m, 2 ^ r = 2 ^ m := by
      intro m; induction m with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega
    have hsplit_eo : ∑ r ∈ Finset.range (2 * s - 1), 2 ^ r =
        (∑ j ∈ Finset.range s, 2 ^ (2 * j)) + ∑ j ∈ Finset.range (s - 1), 2 ^ (2 * j + 1) := by
      have hset : Finset.range (2 * s - 1) =
          (Finset.range (2 * s - 1)).filter (fun r => r % 2 = 0) ∪
          (Finset.range (2 * s - 1)).filter (fun r => r % 2 = 1) := by
        ext r; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range]; omega
      have hdisj : Disjoint ((Finset.range (2 * s - 1)).filter (fun r => r % 2 = 0))
          ((Finset.range (2 * s - 1)).filter (fun r => r % 2 = 1)) := by
        rw [Finset.disjoint_left]; intro r h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      rw [hset, Finset.sum_union hdisj]
      congr 1
      · symm
        apply Finset.sum_bij (fun j _ => 2 * j)
        · intro j hj
          have := Finset.mem_range.mp hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
        · intro _ _ _ _ hEq; omega
        · intro r hr; rcases Finset.mem_filter.mp hr with ⟨hr1, hr2⟩
          exact ⟨r / 2, Finset.mem_range.mpr (by have := Finset.mem_range.mp hr1; omega), by omega⟩
        · intro _ _; rfl
      · symm
        apply Finset.sum_bij (fun j _ => 2 * j + 1)
        · intro j hj
          have := Finset.mem_range.mp hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega⟩
        · intro _ _ _ _ hEq; omega
        · intro r hr; rcases Finset.mem_filter.mp hr with ⟨hr1, hr2⟩
          exact ⟨r / 2, Finset.mem_range.mpr (by have := Finset.mem_range.mp hr1; omega), by omega⟩
        · intro _ _; rfl
    have h2 := hpow2 (2 * s - 1)
    omega
  have hI1_eq : I1 = I2 + ∑ j ∈ Finset.range (2 * s), 2 ^ (2 * j) := by
    have hsplit : Finset.range (2 * s) = Finset.range s ∪ Finset.Ico s (2 * s) := by
      ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range s) (Finset.Ico s (2 * s)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      have := Finset.mem_range.mp h1; have := (Finset.mem_Ico.mp h2).1; omega
    rw [hsplit, Finset.sum_union hdisj, hI1_val, hI2_val]
    omega
  have hI1_pos : 1 ≤ I1 := by rw [hI1_val]; have := Nat.one_le_pow (2 * s - 1) 2 (by decide); omega
  have hI2_pos : 1 ≤ I2 := by rw [hI2_val]; omega
  let TrK : K → K := fun y => ∑ r ∈ Finset.range (4 * s), y ^ (2 ^ r)
  have hTr_bool : ∀ x : Cube (4 * s),
      ∃ a : ZMod 2, algebraMap (ZMod 2) K a = TrK ((cubeToField b x) ^ I1 + (cubeToField b x) ^ I2) :=
    fun x => exists_zmod2_of_sq_eq_self (trace_gf2_val_in_zmod2 hcard _)
  choose f hf using hTr_bool
  have hfK_expand : ∀ x : Cube (4 * s), algebraMap (ZMod 2) K (f x) =
      (∑ r ∈ Finset.range (4 * s), (cubeToField b x) ^ bitsToNat (rotBits (4 * s) r S1 hn_pos)) +
      (∑ r ∈ Finset.range (4 * s), (cubeToField b x) ^ bitsToNat (rotBits (4 * s) r S2 hn_pos)) := by
    intro x
    rw [hf x]
    dsimp only [TrK]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    have hadd : ((cubeToField b x) ^ I1 + (cubeToField b x) ^ I2) ^ (2 ^ r) =
        ((cubeToField b x) ^ I1) ^ (2 ^ r) + ((cubeToField b x) ^ I2) ^ (2 ^ r) := by
      have h := pow_two_pow_sum_char2 ({false, true} : Finset Bool)
        (fun b0 => if b0 then (cubeToField b x) ^ I2 else (cubeToField b x) ^ I1) r
      simpa using h
    rw [hadd, pow_bitsToNat_pow_two_pow hn_pos hcard, pow_bitsToNat_pow_two_pow hn_pos hcard]
  have hfK_deg : (fun x => algebraMap (ZMod 2) K (f x)) ∈ PolyLe K (4 * s) (s + 1) := by
    have hEq : (fun x => algebraMap (ZMod 2) K (f x)) =
        (∑ r ∈ Finset.range (4 * s),
          fun x : Cube (4 * s) => (cubeToField b x) ^ bitsToNat (rotBits (4 * s) r S1 hn_pos)) +
        (∑ r ∈ Finset.range (4 * s),
          fun x : Cube (4 * s) => (cubeToField b x) ^ bitsToNat (rotBits (4 * s) r S2 hn_pos)) := by
      funext x; rw [hfK_expand x, Pi.add_apply, Finset.sum_apply, Finset.sum_apply]
    rw [hEq]
    refine Submodule.add_mem _ (Submodule.sum_mem _ fun r _ => ?_) (Submodule.sum_mem _ fun r _ => ?_)
    · have hw : binWeight (4 * s) (bitsToNat (rotBits (4 * s) r S1 hn_pos)) = s + 1 := by
        rw [binWeight_eq_card_natToBits, natToBits_bitsToNat, rotBits_card, hS1_card]
      have hmem := pow_binWeight_mem_polyLe b (bitsToNat (rotBits (4 * s) r S1 hn_pos))
        (bitsToNat_lt (4 * s) (rotBits (4 * s) r S1 hn_pos))
      rwa [hw] at hmem
    · have hw : binWeight (4 * s) (bitsToNat (rotBits (4 * s) r S2 hn_pos)) = s := by
        rw [binWeight_eq_card_natToBits, natToBits_bitsToNat, rotBits_card, hS2_card]
      have hmem := pow_binWeight_mem_polyLe b (bitsToNat (rotBits (4 * s) r S2 hn_pos))
        (bitsToNat_lt (4 * s) (rotBits (4 * s) r S2 hn_pos))
      rw [hw] at hmem
      exact polyLe_mono K (by omega) hmem
  have hf_deg : f ∈ PolyLe (ZMod 2) (4 * s) (s + 1) := polyLe_descend_zmod2 hfK_deg
  have hf_ideal : InBoolIdeal (ZMod 2) (fun x => !(lambdaQBool b 3 x)) f := by
    intro x hfalse
    have hlam : lambdaQBool b 3 x = true := by simpa using hfalse
    rcases of_decide_eq_true hlam with ⟨y, hy⟩
    have hsum0 : (y ^ 3) ^ I1 + (y ^ 3) ^ I2 = 0 := by
      by_cases hy0 : y = 0
      · subst hy0
        rw [zero_pow (by decide : 3 ≠ 0), zero_pow (by omega : I1 ≠ 0), zero_pow (by omega : I2 ≠ 0),
          add_zero]
      · have hycard : y ^ (2 ^ (4 * s) - 1) = 1 := by
          have h := FiniteField.pow_card_sub_one_eq_one y hy0
          rwa [hcard] at h
        have hpow_eq : (y ^ 3) ^ I1 = (y ^ 3) ^ I2 := by
          rw [hI1_eq, pow_add, ← pow_mul, ← pow_mul, ht_eq, hycard, mul_one]
        rw [hpow_eq, ← two_mul]
        have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
        rw [h2, zero_mul]
    have htr0 : TrK ((y ^ 3) ^ I1 + (y ^ 3) ^ I2) = 0 := by
      rw [hsum0]; dsimp only [TrK]
      apply Finset.sum_eq_zero; intro r _
      exact zero_pow (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2)))
    have hfx : algebraMap (ZMod 2) K (f x) = 0 := by rw [hf x, ← hy, htr0]
    exact (algebraMap (ZMod 2) K).injective (by rw [hfx, map_zero])
  -- Prove `f ≠ 0` by checking that `I1` appears with coefficient `1` in the `{(φ x)^i}` expansion!
  have hS1_adj_unique : ∀ a : Fin (4 * s), a ∈ S1 →
      (⟨(a.val + 1) % (4 * s), Nat.mod_lt _ hn_pos⟩ : Fin (4 * s)) ∈ S1 → a.val = 2 * s - 1 := by
    intro a ha ha1
    rcases (Finset.mem_filter.mp ha).2 with h0 | ⟨hge, hev⟩
    · exact h0
    · exfalso
      have ha1_val : (a.val + 1) % (4 * s) = a.val + 1 := Nat.mod_eq_of_lt (by omega)
      rcases (Finset.mem_filter.mp ha1).2 with h1 | ⟨_, hev1⟩
      · dsimp only at h1; omega
      · dsimp only at hev1; omega
  have hrot_S1_eq : ∀ r < 4 * s, rotBits (4 * s) r S1 hn_pos = S1 → r = 0 := by
    intro r hr hEq
    have hm1 : (⟨2 * s - 1, by omega⟩ : Fin (4 * s)) ∈ S1 := by simp [S1]
    have hm2 : (⟨2 * s, by omega⟩ : Fin (4 * s)) ∈ S1 := by
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]; right; exact ⟨le_refl _, by omega⟩
    let a : Fin (4 * s) := ⟨((2 * s - 1) + r) % (4 * s), Nat.mod_lt _ hn_pos⟩
    have ha_mem : a ∈ S1 := by
      rw [← hEq]; exact Finset.mem_image.mpr ⟨⟨2 * s - 1, by omega⟩, hm1, rfl⟩
    have ha1_mem : (⟨(a.val + 1) % (4 * s), Nat.mod_lt _ hn_pos⟩ : Fin (4 * s)) ∈ S1 := by
      rw [← hEq]
      refine Finset.mem_image.mpr ⟨⟨2 * s, by omega⟩, hm2, Fin.ext ?_⟩
      dsimp only [a]
      rw [Nat.mod_add_mod]
      congr 1; omega
    have ha_eq := hS1_adj_unique a ha_mem ha1_mem
    dsimp only [a] at ha_eq
    have hmod : (2 * s - 1) + r ≡ (2 * s - 1) + 0 [MOD 4 * s] := by
      rw [Nat.ModEq, ha_eq, add_zero, Nat.mod_eq_of_lt (by omega)]
    have hr0 := Nat.ModEq.add_left_cancel' (2 * s - 1) hmod
    rw [Nat.ModEq, Nat.mod_eq_of_lt hr, Nat.zero_mod] at hr0
    exact hr0
  have hf_ne : f ≠ 0 := by
    intro h0
    have hli := pow_cubeToField_linearIndependent hcard b
    let c : Fin (2 ^ (4 * s)) → K := fun i =>
      (∑ r ∈ Finset.range (4 * s),
        if bitsToNat (rotBits (4 * s) r S1 hn_pos) = i.val then (1 : K) else 0) +
      (∑ r ∈ Finset.range (4 * s),
        if bitsToNat (rotBits (4 * s) r S2 hn_pos) = i.val then (1 : K) else 0)
    have hsum0 : ∑ i : Fin (2 ^ (4 * s)),
        c i • (fun x : Cube (4 * s) => (cubeToField b x) ^ i.val) = 0 := by
      funext x
      rw [Finset.sum_apply]
      have hfx0 : algebraMap (ZMod 2) K (f x) = 0 := by rw [h0]; simp
      rw [hfK_expand x] at hfx0
      change _ = 0
      rw [← hfx0]
      have hre : ∀ (T : Finset (Fin (4 * s))),
          ∑ i : Fin (2 ^ (4 * s)),
            (∑ r ∈ Finset.range (4 * s),
              if bitsToNat (rotBits (4 * s) r T hn_pos) = i.val then (1 : K) else 0) *
              (cubeToField b x) ^ i.val =
          ∑ r ∈ Finset.range (4 * s), (cubeToField b x) ^ bitsToNat (rotBits (4 * s) r T hn_pos) := by
        intro T
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro r _
        let i₀ : Fin (2 ^ (4 * s)) := ⟨bitsToNat (rotBits (4 * s) r T hn_pos), bitsToNat_lt _ _⟩
        rw [Finset.sum_eq_single i₀]
        · simp [i₀]
        · intro i _ hne
          have hval : bitsToNat (rotBits (4 * s) r T hn_pos) ≠ i.val := fun h => hne (Fin.ext h.symm)
          simp [hval]
        · simp
      have hsplit : ∑ i : Fin (2 ^ (4 * s)),
          (c i • (fun y : Cube (4 * s) => (cubeToField b y) ^ i.val)) x =
          (∑ i : Fin (2 ^ (4 * s)),
            (∑ r ∈ Finset.range (4 * s),
              if bitsToNat (rotBits (4 * s) r S1 hn_pos) = i.val then (1 : K) else 0) *
              (cubeToField b x) ^ i.val) +
          (∑ i : Fin (2 ^ (4 * s)),
            (∑ r ∈ Finset.range (4 * s),
              if bitsToNat (rotBits (4 * s) r S2 hn_pos) = i.val then (1 : K) else 0) *
              (cubeToField b x) ^ i.val) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _
        simp only [Pi.smul_apply, smul_eq_mul, c, add_mul]
      rw [hsplit, hre S1, hre S2]
    let iI1 : Fin (2 ^ (4 * s)) := ⟨I1, bitsToNat_lt (4 * s) S1⟩
    have hc_eq0 := Fintype.linearIndependent_iff.mp hli c hsum0 iI1
    have hsum1 : ∑ r ∈ Finset.range (4 * s),
        (if bitsToNat (rotBits (4 * s) r S1 hn_pos) = I1 then (1 : K) else 0) = 1 := by
      rw [Finset.sum_eq_single 0]
      · have hrot0 : rotBits (4 * s) 0 S1 hn_pos = S1 := by
          ext j; simp only [rotBits, Finset.mem_image, add_zero]
          constructor
          · rintro ⟨a, ha, rfl⟩
            have : (⟨a.val % (4 * s), Nat.mod_lt _ hn_pos⟩ : Fin (4 * s)) = a :=
              Fin.ext (Nat.mod_eq_of_lt a.isLt)
            rwa [this]
          · intro hj
            exact ⟨j, hj, Fin.ext (Nat.mod_eq_of_lt j.isLt)⟩
        simp [I1, hrot0]
      · intro r hr hne0
        have hne_val : bitsToNat (rotBits (4 * s) r S1 hn_pos) ≠ I1 := by
          intro hEq
          have hT : rotBits (4 * s) r S1 hn_pos = S1 := by
            have := congrArg (natToBits (4 * s)) hEq
            rwa [natToBits_bitsToNat, natToBits_bitsToNat] at this
          exact hne0 (hrot_S1_eq r (Finset.mem_range.mp hr) hT)
        simp [hne_val]
      · intro hnot; exact (hnot (Finset.mem_range.mpr hn_pos)).elim
    have hsum2 : ∑ r ∈ Finset.range (4 * s),
        (if bitsToNat (rotBits (4 * s) r S2 hn_pos) = I1 then (1 : K) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro r _
      have hne_val : bitsToNat (rotBits (4 * s) r S2 hn_pos) ≠ I1 := by
        intro hEq
        have hT : rotBits (4 * s) r S2 hn_pos = S1 := by
          have := congrArg (natToBits (4 * s)) hEq
          rwa [natToBits_bitsToNat, natToBits_bitsToNat] at this
        have hcard_eq := congrArg Finset.card hT
        rw [rotBits_card, hS1_card, hS2_card] at hcard_eq
        omega
      simp [hne_val]
    have hc1 : c iI1 = 1 := by
      dsimp only [c, iI1]
      rw [hsum1, hsum2, add_zero]
    exact one_ne_zero (hc1.symm.trans hc_eq0)
  exact ⟨f, hf_deg, hf_ideal, hf_ne⟩

/-! ### Unconditional Carlet–Feng Cyclic Arcs (`Q_0, ..., Q_{q-1}`) & Exact Hilbert Rank -/

/-- The `r`-th Carlet–Feng consecutive cyclic arc `Q_r ⊆ Cube n` induced by `𝔽_2`-basis `b` and
primitive root `ξ ∈ Kˣ` for `q ∣ (2^n - 1)`. Block `r = 0` contains `0` and `ξ^0, ..., ξ^{t-1}`
(`|Q_0| = t + 1`); blocks `r > 0` contain `ξ^{r*t}, ..., ξ^{r*t + t - 1}` (`|Q_r| = t`). -/
noncomputable def cfSet {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {n : Nat} (b : Module.Basis (Fin n) (ZMod 2) K)
    (ξ : Kˣ) (q : Nat) (r : Fin q) : Finset (Cube n) :=
  let t := (2 ^ n - 1) / q
  Finset.univ.filter (fun x : Cube n =>
    (r.val = 0 ∧ cubeToField b x = 0) ∨
    ∃ k < t, cubeToField b x = (ξ : K) ^ (r.val * t + k))

/-- Binary indicator `cfBool b ξ q r : Cube n → Bool` of the `r`-th Carlet–Feng block `Q_r`. -/
noncomputable def cfBool {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {n : Nat} (b : Module.Basis (Fin n) (ZMod 2) K)
    (ξ : Kˣ) (q : Nat) (r : Fin q) : Cube n → Bool :=
  fun x => decide (x ∈ cfSet b ξ q r)

/-- `𝔽_2`-valued indicator `cfFun b ξ q r : FuncSpace (ZMod 2) n` of the `r`-th Carlet–Feng block. -/
noncomputable def cfFun {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {n : Nat} (b : Module.Basis (Fin n) (ZMod 2) K)
    (ξ : Kˣ) (q : Nat) (r : Fin q) : FuncSpace (ZMod 2) n :=
  fun x => boolToField (ZMod 2) (cfBool b ξ q r x)

/-- Exact `q`-ary Carlet–Feng block-index function `cfBlockIdx b ξ q : Cube n → Fin q` assigning
each `x ∈ Cube n` to the unique block `r : Fin q` with `x ∈ cfSet b ξ q r`. -/
noncomputable def cfBlockIdx {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {n : Nat} (b : Module.Basis (Fin n) (ZMod 2) K)
    (ξ : Kˣ) (q : Nat) (hq : 1 ≤ q) : Cube n → Fin q :=
  fun x =>
    if h : ∃ r : Fin q, x ∈ cfSet b ξ q r then Classical.choose h else ⟨0, by omega⟩

private theorem primitive_root_pow_inj {K : Type*} [Field K] {n : Nat}
    {ξ : Kˣ} (hord : orderOf ξ = 2 ^ n - 1) {a b : Nat}
    (ha : a < 2 ^ n - 1) (hb : b < 2 ^ n - 1) (hEq : (ξ : K) ^ a = (ξ : K) ^ b) :
    a = b := by
  have hu : ξ ^ a = ξ ^ b := Units.ext (by simpa using hEq)
  have hmod := (pow_eq_pow_iff_modEq (x := ξ)).mp hu
  rw [hord, Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
  exact hmod

private theorem primitive_root_surj_nonzero {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {n : Nat} (hcard : Fintype.card K = 2 ^ n) {ξ : Kˣ} (hord : orderOf ξ = 2 ^ n - 1)
    {y : K} (hy : y ≠ 0) :
    ∃ m < 2 ^ n - 1, (ξ : K) ^ m = y := by
  let u : Kˣ := Units.mk0 y hy
  have hcard_u : Fintype.card Kˣ = 2 ^ n - 1 := by rw [Fintype.card_units, hcard]
  have hpos : 0 < 2 ^ n - 1 := by
    have : 1 ≤ Fintype.card Kˣ := Fintype.card_pos
    omega
  have hinj : Function.Injective (fun m : Fin (2 ^ n - 1) => ξ ^ m.val) := by
    intro a b hab
    exact Fin.ext (primitive_root_pow_inj hord a.isLt b.isLt (congrArg Units.val hab))
  have hsurj : Function.Surjective (fun m : Fin (2 ^ n - 1) => ξ ^ m.val) := by
    have hEq : Fintype.card (Fin (2 ^ n - 1)) = Fintype.card Kˣ := by simp [hcard_u]
    exact ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hEq⟩).2
  rcases hsurj u with ⟨m, hm⟩
  exact ⟨m.val, m.isLt, by simpa [u] using congrArg Units.val hm⟩

/-- **Exact Partition & Cardinality of Carlet–Feng Blocks `Q_0, ..., Q_{q-1}`:**
For `q ≥ 1` with `q ∣ (2^n - 1)` and primitive root `ξ`, the blocks `cfSet b ξ q r` partition
`Cube n` with `x ∈ cfSet b ξ q r ↔ cfBlockIdx b ξ q hq x = r`, `|Q_0| = (2^n - 1)/q + 1`, and
`|Q_r| = (2^n - 1)/q` for `r > 0`. -/
theorem bl13_cfSet_partition_and_card {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {n q : Nat} (hcard : Fintype.card K = 2 ^ n)
    (b : Module.Basis (Fin n) (ZMod 2) K) {ξ : Kˣ} (hord : orderOf ξ = 2 ^ n - 1)
    (hq : 1 ≤ q) (hqdvd : q ∣ 2 ^ n - 1) :
    (∀ x : Cube n, ∀ r : Fin q, x ∈ cfSet b ξ q r ↔ cfBlockIdx b ξ q hq x = r) ∧
    (∀ r : Fin q, (cfSet b ξ q r).card =
      if r.val = 0 then (2 ^ n - 1) / q + 1 else (2 ^ n - 1) / q) := by
  let t := (2 ^ n - 1) / q
  have hqt : q * t = 2 ^ n - 1 := Nat.mul_div_cancel' hqdvd
  have huniq : ∀ x : Cube n, ∀ r₁ r₂ : Fin q, x ∈ cfSet b ξ q r₁ → x ∈ cfSet b ξ q r₂ → r₁ = r₂ := by
    intro x r₁ r₂ h1 h2
    rcases (Finset.mem_filter.mp h1).2 with ⟨hr1, hx0⟩ | ⟨k₁, hk₁, hx1⟩
    · rcases (Finset.mem_filter.mp h2).2 with ⟨hr2, _⟩ | ⟨k₂, _, hx2⟩
      · exact Fin.ext (hr1.trans hr2.symm)
      · exfalso
        have hne : ((ξ : K) ^ (r₂.val * t + k₂)) ≠ 0 := pow_ne_zero _ ξ.ne_zero
        exact hne (hx2.symm.trans hx0)
    · rcases (Finset.mem_filter.mp h2).2 with ⟨_, hx0⟩ | ⟨k₂, hk₂, hx2⟩
      · exfalso
        have hne : ((ξ : K) ^ (r₁.val * t + k₁)) ≠ 0 := pow_ne_zero _ ξ.ne_zero
        exact hne (hx1.symm.trans hx0)
      · change k₁ < t at hk₁
        change k₂ < t at hk₂
        have hlt1 : r₁.val * t + k₁ < 2 ^ n - 1 := by
          have : (r₁.val + 1) * t ≤ q * t := Nat.mul_le_mul_right t r₁.isLt
          nlinarith
        have hlt2 : r₂.val * t + k₂ < 2 ^ n - 1 := by
          have : (r₂.val + 1) * t ≤ q * t := Nat.mul_le_mul_right t r₂.isLt
          nlinarith
        have hEq := primitive_root_pow_inj hord hlt1 hlt2 (hx1.symm.trans hx2)
        have hdiv : (r₁.val * t + k₁) / t = (r₂.val * t + k₂) / t := congrArg (· / t) hEq
        have ht_pos : 0 < t := by omega
        rw [mul_comm r₁.val t, mul_comm r₂.val t, Nat.mul_add_div ht_pos, Nat.mul_add_div ht_pos,
          Nat.div_eq_of_lt hk₁, Nat.div_eq_of_lt hk₂, add_zero, add_zero] at hdiv
        exact Fin.ext hdiv
  have hex : ∀ x : Cube n, ∃ r : Fin q, x ∈ cfSet b ξ q r := by
    intro x
    by_cases hx0 : cubeToField b x = 0
    · refine ⟨⟨0, by omega⟩, ?_⟩
      simp [cfSet, hx0]
    · obtain ⟨m, hm_lt, hm_eq⟩ := primitive_root_surj_nonzero hcard hord hx0
      have ht_pos : 0 < t := by
        have hqt_pos : 0 < q * t := by rw [hqt]; omega
        exact Nat.pos_of_mul_pos_left hqt_pos
      have hr_lt : m / t < q := (Nat.div_lt_iff_lt_mul ht_pos).mpr (by rw [hqt]; exact hm_lt)
      refine ⟨⟨m / t, hr_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨m % t, Nat.mod_lt m ht_pos, ?_⟩⟩⟩
      have hdm : m / t * t + m % t = m := by rw [mul_comm]; exact Nat.div_add_mod m t
      rw [hdm, hm_eq]
  refine ⟨fun x r => ?_, fun r => ?_⟩
  · constructor
    · intro hxr
      have hspec : x ∈ cfSet b ξ q (Classical.choose (hex x)) := Classical.choose_spec (hex x)
      dsimp only [cfBlockIdx]
      simp only [hex x, ↓reduceDIte]
      exact huniq x _ r hspec hxr
    · intro hEq
      dsimp only [cfBlockIdx] at hEq
      simp only [hex x, ↓reduceDIte] at hEq
      rw [← hEq]
      exact Classical.choose_spec (hex x)
  · by_cases hr0 : r.val = 0
    · simp only [hr0, ↓reduceIte]
      have hsplit : cfSet b ξ q r = insert ((cubeToField b).symm 0)
          (Finset.univ.filter (fun x : Cube n => ∃ k < t, cubeToField b x = (ξ : K) ^ k)) := by
        ext x
        simp only [cfSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, hr0,
          zero_mul, zero_add]
        constructor
        · rintro (h0 | h1)
          · left; exact ((cubeToField b).symm_apply_eq.mpr h0.symm).symm
          · right; exact h1
        · rintro (rfl | h1)
          · left; exact (cubeToField b).apply_symm_apply 0
          · right; exact h1
      have hnot : (cubeToField b).symm 0 ∉
          Finset.univ.filter (fun x : Cube n => ∃ k < t, cubeToField b x = (ξ : K) ^ k) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
        rintro ⟨k, _, hk⟩
        exact pow_ne_zero k ξ.ne_zero hk.symm
      rw [hsplit, Finset.card_insert_of_notMem hnot]
      have hcard_t : (Finset.univ.filter (fun x : Cube n => ∃ k < t, cubeToField b x = (ξ : K) ^ k)).card =
          (Finset.range t).card := by
        symm
        apply Finset.card_bij (fun k _ => (cubeToField b).symm ((ξ : K) ^ k))
        · intro k hk
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨k, Finset.mem_range.mp hk,
            (cubeToField b).apply_symm_apply _⟩⟩
        · intro k₁ hk₁ k₂ hk₂ hEq
          have hpow := (cubeToField b).symm.injective hEq
          have hlt1 : k₁ < 2 ^ n - 1 := by
            have := Finset.mem_range.mp hk₁
            have : t ≤ q * t := Nat.le_mul_of_pos_left t (by omega)
            omega
          have hlt2 : k₂ < 2 ^ n - 1 := by
            have := Finset.mem_range.mp hk₂
            have : t ≤ q * t := Nat.le_mul_of_pos_left t (by omega)
            omega
          exact primitive_root_pow_inj hord hlt1 hlt2 hpow
        · intro x hx
          rcases (Finset.mem_filter.mp hx).2 with ⟨k, hk, hxk⟩
          exact ⟨k, Finset.mem_range.mpr hk, (cubeToField b).injective (by rw [Equiv.apply_symm_apply, hxk])⟩
      rw [hcard_t, Finset.card_range]
    · simp only [hr0, ↓reduceIte]
      have hcard_t : (cfSet b ξ q r).card = (Finset.range t).card := by
        symm
        apply Finset.card_bij (fun k _ => (cubeToField b).symm ((ξ : K) ^ (r.val * t + k)))
        · intro k hk
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨k, Finset.mem_range.mp hk,
            (cubeToField b).apply_symm_apply _⟩⟩
        · intro k₁ hk₁ k₂ hk₂ hEq
          have hpow := (cubeToField b).symm.injective hEq
          have h1 := Finset.mem_range.mp hk₁
          have h2 := Finset.mem_range.mp hk₂
          have hlt1 : r.val * t + k₁ < 2 ^ n - 1 := by
            have : (r.val + 1) * t ≤ q * t := Nat.mul_le_mul_right t r.isLt
            nlinarith
          have hlt2 : r.val * t + k₂ < 2 ^ n - 1 := by
            have : (r.val + 1) * t ≤ q * t := Nat.mul_le_mul_right t r.isLt
            nlinarith
          have hEq' := primitive_root_pow_inj hord hlt1 hlt2 hpow
          omega
        · intro x hx
          rcases (Finset.mem_filter.mp hx).2 with ⟨h0, _⟩ | ⟨k, hk, hxk⟩
          · exact (hr0 h0).elim
          · exact ⟨k, Finset.mem_range.mpr hk, (cubeToField b).injective (by rw [Equiv.apply_symm_apply, hxk])⟩
      rw [hcard_t, Finset.card_range]

private theorem exists_zmod2_functional_one {K : Type*} [Field K] [Algebra (ZMod 2) K] :
    ∃ φ : K →ₗ[ZMod 2] ZMod 2, φ 1 = 1 := by
  let B := Module.Basis.ofVectorSpace (ZMod 2) K
  have hex : ∃ idx, B.coord idx (1 : K) ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : B.repr (1 : K) = 0 := by ext idx; exact hall idx
    exact one_ne_zero (B.repr.injective (by rw [h0, map_zero]))
  rcases hex with ⟨idx, hidx⟩
  exact ⟨B.coord idx, (zmod2_eq_zero_or_one (B.coord idx (1 : K))).resolve_left hidx⟩

private theorem polyLe_surj_descend_zmod2 {K : Type*} [Field K] [Algebra (ZMod 2) K] {n d : Nat}
    (S : Finset (Cube n))
    (hsurjK : ∀ gK : S → K, ∃ PK ∈ PolyLe K n d, ∀ x : S, PK x.1 = gK x) :
    ∀ g : S → ZMod 2, ∃ P ∈ PolyLe (ZMod 2) n d, ∀ x : S, P x.1 = g x := by
  obtain ⟨φ, hφ1⟩ := exists_zmod2_functional_one (K := K)
  intro g
  obtain ⟨PK, hPK_deg, hPK_eq⟩ := hsurjK (fun x => algebraMap (ZMod 2) K (g x))
  rcases (mem_polyLe_iff_exists_coeffs K PK).mp hPK_deg with ⟨c, hc_out, hPK_sum⟩
  refine ⟨fun x => φ (PK x), ?_, ?_⟩
  · rw [mem_polyLe_iff_exists_coeffs]
    refine ⟨fun T => φ (c T), fun T hT => by dsimp only; rw [hc_out T hT, map_zero], ?_⟩
    funext x
    have hval := congrFun hPK_sum x
    rw [hval, Finset.sum_apply, Finset.sum_apply, map_sum]
    apply Finset.sum_congr rfl; intro T _
    simp only [Pi.smul_apply, smul_eq_mul]
    have hmono : monomialFun K T x = algebraMap (ZMod 2) K (monomialFun (ZMod 2) T x) :=
      (map_monomialFun (algebraMap (ZMod 2) K) T x).symm
    rw [hmono, mul_comm (c T), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  · intro x
    dsimp only
    rw [hPK_eq x, ← mul_one (algebraMap (ZMod 2) K (g x)), ← Algebra.smul_def, map_smul, hφ1,
      smul_eq_mul, mul_one]

private theorem binWeight_lt_n_imp_lt_pow_sub_one {n d : Nat} (hdn : d < n)
    {i : Fin (2 ^ n)} (hw : binWeight n i.val ≤ d) :
    i.val < 2 ^ n - 1 := by
  by_contra hge
  have heq : i.val = 2 ^ n - 1 := by omega
  have hall : bitsToNat (Finset.univ : Finset (Fin n)) = 2 ^ n - 1 := by
    dsimp only [bitsToNat]
    rw [Fin.sum_univ_eq_sum_range (fun s => 2 ^ s) n]
    clear hdn hw hge heq i
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      have : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
      omega
  have hbits : natToBits n i.val = Finset.univ := by
    rw [heq, ← hall, natToBits_bitsToNat]
  rw [binWeight_eq_card_natToBits, hbits, Finset.card_univ, Fintype.card_fin] at hw
  omega

private theorem card_pos_binWeight_le (n d : Nat) :
    ((Finset.univ.filter (fun i : Fin (2 ^ n) => binWeight n i.val ≤ d)).filter
      (fun i => 1 ≤ i.val)).card = binomSum n d - 1 := by
  let Id := Finset.univ.filter (fun i : Fin (2 ^ n) => binWeight n i.val ≤ d)
  let Ipos := Id.filter (fun i => 1 ≤ i.val)
  have hsp : Id = insert ⟨0, Nat.pow_pos (by decide)⟩ Ipos := by
    ext i; simp only [Ipos, Finset.mem_filter, Finset.mem_insert]
    by_cases h0 : i.val = 0
    · have hi0 : i = ⟨0, Nat.pow_pos (by decide)⟩ := Fin.ext h0
      subst hi0
      exact ⟨fun _ => Or.inl rfl, fun _ => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by change binWeight n 0 ≤ d; rw [binWeight_zero]; exact Nat.zero_le _⟩⟩
    · have hne : i ≠ ⟨0, Nat.pow_pos (by decide)⟩ := fun h => h0 (congrArg Fin.val h)
      exact ⟨fun h => Or.inr ⟨h, by omega⟩, fun h => h.elim (fun h1 => (hne h1).elim) (·.1)⟩
  have h0_not : (⟨0, Nat.pow_pos (by decide)⟩ : Fin (2 ^ n)) ∉ Ipos := by simp [Ipos]
  have hId := card_binWeight_le n d
  change Id.card = binomSum n d at hId
  rw [hsp, Finset.card_insert_of_notMem h0_not] at hId
  change Ipos.card = binomSum n d - 1
  omega

private theorem vandermonde_transpose_surj {K : Type*} [Field K] {t : Nat} {α : Fin t → K}
    (hα_inj : Function.Injective α) :
    Function.Surjective (Matrix.mulVecLin (Matrix.vandermonde α).transpose) := by
  let M : Matrix (Fin t) (Fin t) K := (Matrix.vandermonde α).transpose
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hα_inj
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp ?_
  intro u v huv
  have h0 : Matrix.mulVecLin M (u - v) = 0 := by rw [map_sub, huv, sub_self]
  have hli := Matrix.linearIndependent_cols_of_det_ne_zero hdet
  have hlin : ∑ j : Fin t, (u j - v j) • (fun k : Fin t => M k j) = 0 := by
    funext k
    have hk := congrFun h0 k
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, mul_comm] using hk
  funext j
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hli (fun j => u j - v j) hlin j)

/-- **Unconditional Theorem 7.4b (Carlet–Feng Exact Hilbert Rank for Every Block `Q_r` & Degree `d`):**
For EVERY `K ≅ 𝔽_{2^n}`, `𝔽_2`-basis `b`, primitive root `ξ ∈ Kˣ`, `q ≥ 1` with `q ∣ (2^n - 1)`,
block `r : Fin q`, and degree `d : Nat` (in BOTH `binomSum n d ≤ |Q_r|` and `|Q_r| ≤ binomSum n d`
regimes, with ZERO collision hypothesis):
**`hilbertFn (ZMod 2) d (cfSet b ξ q r) = min (cfSet b ξ q r).card (binomSum n d)`**. -/
theorem bl13_thm7_4b_carlet_feng_exact_hilbert {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {n q : Nat} (hcard : Fintype.card K = 2 ^ n)
    (b : Module.Basis (Fin n) (ZMod 2) K) {ξ : Kˣ} (hord : orderOf ξ = 2 ^ n - 1)
    (hq : 1 ≤ q) (hqdvd : q ∣ 2 ^ n - 1) (r : Fin q) (d : Nat) :
    hilbertFn (ZMod 2) d (cfSet b ξ q r) = min (cfSet b ξ q r).card (binomSum n d) := by
  let S := cfSet b ξ q r
  let t := (2 ^ n - 1) / q
  have hqt : q * t = 2 ^ n - 1 := Nat.mul_div_cancel' hqdvd
  have hScard := (bl13_cfSet_partition_and_card hcard b hord hq hqdvd).2 r
  by_cases hdn : n ≤ d
  · have htop : PolyLe (ZMod 2) n d = ⊤ := polyLe_eq_top_of_ge (ZMod 2) hdn
    have hbin : binomSum n d = 2 ^ n := binomSum_eq_pow_two hdn
    have hle : S.card ≤ 2 ^ n := by
      calc S.card ≤ Fintype.card (Cube n) := Finset.card_le_univ S
        _ = 2 ^ n := by simp [Fintype.card_bool, Fintype.card_fin]
    have hmap : (PolyLe (ZMod 2) n d).map (resMap (ZMod 2) S) = ⊤ := by
      rw [htop, Submodule.map_top, LinearMap.range_eq_top]
      exact resMap_surjective (ZMod 2) S
    change Module.finrank (ZMod 2) ((PolyLe (ZMod 2) n d).map (resMap (ZMod 2) S)) = min S.card (binomSum n d)
    rw [hmap, finrank_top, finrank_resTarget, hbin, min_eq_left hle]
  · push Not at hdn
    let Id : Finset (Fin (2 ^ n)) :=
      Finset.univ.filter (fun i : Fin (2 ^ n) => binWeight n i.val ≤ d)
    have hId_card : Id.card = binomSum n d := card_binWeight_le n d
    have hId_lt : ∀ i ∈ Id, i.val < 2 ^ n - 1 := fun i hi =>
      binWeight_lt_n_imp_lt_pow_sub_one hdn (Finset.mem_filter.mp hi).2
    by_cases hreg : binomSum n d ≤ S.card
    · -- Injectivity regime: `binomSum n d ≤ |Q_r|` → `hilbertFn = binomSum n d`.
      rw [min_eq_right hreg]
      apply bl13_hilbertFn_eq_binomSum_of_immunity (ZMod 2) S
      intro k hk f hf_deg hf_ideal
      have hfK_deg : (fun x => algebraMap (ZMod 2) K (f x)) ∈ PolyLe K n d :=
        polyLe_mono K (by omega) (polyLe_comp_ringHom (algebraMap (ZMod 2) K) hf_deg)
      rcases (mem_polyLe_iff_exists_pow_coeffs hcard b _).mp hfK_deg with ⟨c, hc_out, hf_eq⟩
      have hvan_S : ∀ x ∈ S, ∑ i : Fin (2 ^ n), c i * (cubeToField b x) ^ i.val = 0 := by
        intro x hx
        have hf0 : f x = 0 := hf_ideal x (by simp [hx])
        have hval := hf_eq x
        rw [hf0, map_zero] at hval
        exact hval.symm
      have hc_all : ∀ i : Fin (2 ^ n), c i = 0 := by
        by_cases hr0 : r.val = 0
        · -- `r = 0`: `0 ∈ φ(S)` kills `c 0`, then `(binomSum n d - 1) × (binomSum n d - 1)` Vandermonde on `I_d^+`!
          have h0_mem : (cubeToField b).symm 0 ∈ S := by
            simp [S, cfSet, hr0]
          have hc0 : c ⟨0, Nat.pow_pos (by decide)⟩ = 0 := by
            have h0 := hvan_S _ h0_mem
            rw [Equiv.apply_symm_apply, Finset.sum_eq_single ⟨0, Nat.pow_pos (by decide)⟩] at h0
            · simpa using h0
            · intro i _ hne
              have hi0 : i.val ≠ 0 := fun h => hne (Fin.ext h)
              rw [zero_pow hi0, mul_zero]
            · simp
          let Ipos : Finset (Fin (2 ^ n)) := Id.filter (fun i => 1 ≤ i.val)
          have hIpos_card : Ipos.card = binomSum n d - 1 := card_pos_binWeight_le n d
          have hIpos_le_t : Ipos.card ≤ t := by
            have hSc : S.card = t + 1 := by simpa [S, t, hr0] using hScard
            rw [hSc] at hreg
            rw [hIpos_card]
            exact Nat.sub_le_of_le_add hreg
          let eI : Fin Ipos.card ≃ Ipos := (Fintype.equivFinOfCardEq (Fintype.card_coe Ipos)).symm
          let α : Fin Ipos.card → K := fun j => (ξ : K) ^ (eI j).1.val
          have hα_inj : Function.Injective α := by
            intro j₁ j₂ hEq
            have h1 := hId_lt _ (Finset.mem_filter.mp (eI j₁).2).1
            have h2 := hId_lt _ (Finset.mem_filter.mp (eI j₂).2).1
            exact eI.injective (Subtype.ext (Fin.ext (primitive_root_pow_inj hord h1 h2 hEq)))
          let V : Matrix (Fin Ipos.card) (Fin Ipos.card) K := Matrix.vandermonde α
          have hli_rows := Matrix.linearIndependent_rows_of_det_ne_zero
            (Matrix.det_vandermonde_ne_zero_iff.mpr hα_inj)
          have hsum_rows : ∑ j : Fin Ipos.card, c (eI j).1 • V j = 0 := by
            funext m
            rw [Finset.sum_apply]
            have hm_lt : m.val < t := lt_of_lt_of_le m.isLt hIpos_le_t
            have hxm : (cubeToField b).symm ((ξ : K) ^ m.val) ∈ S := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨m.val, hm_lt, ?_⟩⟩
              rw [hr0, zero_mul, zero_add, Equiv.apply_symm_apply]
            have hvan := hvan_S _ hxm
            rw [Equiv.apply_symm_apply] at hvan
            have hsub : ∑ i : Fin (2 ^ n), c i * ((ξ : K) ^ m.val) ^ i.val =
                ∑ i ∈ Ipos, c i * ((ξ : K) ^ i.val) ^ m.val := by
              have hpow : ∀ i : Fin (2 ^ n), ((ξ : K) ^ m.val) ^ i.val = ((ξ : K) ^ i.val) ^ m.val :=
                fun i => by rw [← pow_mul, ← pow_mul, mul_comm]
              simp_rw [hpow]
              symm
              apply Finset.sum_subset (Finset.subset_univ Ipos)
              intro i _ hnot
              by_cases h0 : i.val = 0
              · rw [show i = ⟨0, Nat.pow_pos (by decide)⟩ from Fin.ext h0, hc0, zero_mul]
              · have hgt : d < binWeight n i.val := by
                  by_contra hle; exact hnot (Finset.mem_filter.mpr
                    ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩, by omega⟩)
                rw [hc_out i hgt, zero_mul]
            rw [hsub] at hvan
            have hbij : ∑ j : Fin Ipos.card, c (eI j).1 * V j m =
                ∑ i ∈ Ipos, c i * ((ξ : K) ^ i.val) ^ m.val := by
              rw [← Finset.sum_coe_sort Ipos (fun i => c i * ((ξ : K) ^ i.val) ^ m.val)]
              exact Fintype.sum_equiv eI _ _ (fun j => rfl)
            simpa [Pi.smul_apply, smul_eq_mul, hbij] using hvan
          have hc_Ipos := Fintype.linearIndependent_iff.mp hli_rows (fun j => c (eI j).1) hsum_rows
          intro i
          by_cases h0 : i.val = 0
          · exact (Fin.ext h0 : i = ⟨0, Nat.pow_pos (by decide)⟩) ▸ hc0
          · by_cases hle : binWeight n i.val ≤ d
            · have hi_mem : i ∈ Ipos :=
                Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, by omega⟩
              simpa using hc_Ipos (eI.symm ⟨i, hi_mem⟩)
            · exact hc_out i (by omega)
        · -- `r > 0`: `binomSum n d ≤ t`, square `Id.card × Id.card` Vandermonde on `ξ^{r*t + m}`!
          have hId_le_t : Id.card ≤ t := by
            have hSc : S.card = t := by simpa [S, t, hr0] using hScard
            omega
          let eI : Fin Id.card ≃ Id := (Fintype.equivFinOfCardEq (Fintype.card_coe Id)).symm
          let α : Fin Id.card → K := fun j => (ξ : K) ^ (eI j).1.val
          have hα_inj : Function.Injective α := by
            intro j₁ j₂ hEq
            exact eI.injective (Subtype.ext (Fin.ext
              (primitive_root_pow_inj hord (hId_lt _ (eI j₁).2) (hId_lt _ (eI j₂).2) hEq)))
          let V : Matrix (Fin Id.card) (Fin Id.card) K := Matrix.vandermonde α
          have hli_rows := Matrix.linearIndependent_rows_of_det_ne_zero
            (Matrix.det_vandermonde_ne_zero_iff.mpr hα_inj)
          let w : Fin Id.card → K := fun j => c (eI j).1 * (ξ : K) ^ (r.val * t * (eI j).1.val)
          have hsum_rows : ∑ j : Fin Id.card, w j • V j = 0 := by
            funext m
            rw [Finset.sum_apply]
            have hm_lt : m.val < t := lt_of_lt_of_le m.isLt hId_le_t
            have hxm : (cubeToField b).symm ((ξ : K) ^ (r.val * t + m.val)) ∈ S := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨m.val, hm_lt, ?_⟩⟩
              rw [Equiv.apply_symm_apply]
            have hvan := hvan_S _ hxm
            rw [Equiv.apply_symm_apply] at hvan
            have hsub : ∑ i : Fin (2 ^ n), c i * ((ξ : K) ^ (r.val * t + m.val)) ^ i.val =
                ∑ i ∈ Id, (c i * (ξ : K) ^ (r.val * t * i.val)) * ((ξ : K) ^ i.val) ^ m.val := by
              have hpow : ∀ i : Fin (2 ^ n),
                  c i * ((ξ : K) ^ (r.val * t + m.val)) ^ i.val =
                  (c i * (ξ : K) ^ (r.val * t * i.val)) * ((ξ : K) ^ i.val) ^ m.val := by
                intro i
                rw [pow_add, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm m.val i.val, ← mul_assoc]
              simp_rw [hpow]
              symm
              apply Finset.sum_subset (Finset.subset_univ Id)
              intro i _ hnot
              have hgt : d < binWeight n i.val := by
                by_contra hle; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
              rw [hc_out i hgt, zero_mul, zero_mul]
            rw [hsub] at hvan
            have hbij : ∑ j : Fin Id.card, w j * V j m =
                ∑ i ∈ Id, (c i * (ξ : K) ^ (r.val * t * i.val)) * ((ξ : K) ^ i.val) ^ m.val := by
              rw [← Finset.sum_coe_sort Id
                (fun i => (c i * (ξ : K) ^ (r.val * t * i.val)) * ((ξ : K) ^ i.val) ^ m.val)]
              exact Fintype.sum_equiv eI _ _ (fun j => rfl)
            simpa [Pi.smul_apply, smul_eq_mul, hbij] using hvan
          have hw0 := Fintype.linearIndependent_iff.mp hli_rows w hsum_rows
          intro i
          by_cases hle : binWeight n i.val ≤ d
          · have hi_mem : i ∈ Id := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩
            have h0 := hw0 (eI.symm ⟨i, hi_mem⟩)
            dsimp only [w] at h0
            simp only [Equiv.apply_symm_apply] at h0
            exact (mul_eq_zero.mp h0).resolve_right (pow_ne_zero _ ξ.ne_zero)
          · exact hc_out i (by omega)
      funext x
      have hx := hf_eq x
      simp only [hc_all, zero_mul, Finset.sum_const_zero] at hx
      change f x = 0
      exact (algebraMap (ZMod 2) K).injective (by rw [hx, map_zero])
    · -- Surjectivity regime: `|Q_r| < binomSum n d` → `hilbertFn = |Q_r|`.
      have hS_le : S.card ≤ binomSum n d := by omega
      rw [min_eq_left hS_le]
      -- Prove `resMap (ZMod 2) S` is surjective from `PolyLe (ZMod 2) n d` by surjectivity over `K` + descent!
      have hsurjK : ∀ gK : S → K, ∃ PK ∈ PolyLe K n d, ∀ x : S, PK x.1 = gK x := by
        intro gK
        by_cases hr0 : r.val = 0
        · -- `r = 0`: `|S| = t + 1 ≤ Id.card`, so `t ≤ |I_d^+|`. Pick a `t`-subset `J ⊆ I_d^+`.
          let Ipos : Finset (Fin (2 ^ n)) := Id.filter (fun i => 1 ≤ i.val)
          have hIpos_card : Ipos.card = binomSum n d - 1 := card_pos_binWeight_le n d
          have ht_le : t ≤ Ipos.card := by
            have hSc : S.card = t + 1 := by simpa [S, t, hr0] using hScard
            rw [hSc] at hS_le; omega
          obtain ⟨J, hJ_sub, hJ_card⟩ := Finset.exists_subset_card_eq ht_le
          let eJ : Fin t ≃ J := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hJ_card])).symm
          let α : Fin t → K := fun j => (ξ : K) ^ (eJ j).1.val
          have hα_inj : Function.Injective α := by
            intro j₁ j₂ hEq
            have h1 := hId_lt _ (Finset.mem_filter.mp (hJ_sub (eJ j₁).2)).1
            have h2 := hId_lt _ (Finset.mem_filter.mp (hJ_sub (eJ j₂).2)).1
            exact eJ.injective (Subtype.ext (Fin.ext (primitive_root_pow_inj hord h1 h2 hEq)))
          let M : Matrix (Fin t) (Fin t) K := (Matrix.vandermonde α).transpose
          have hM_surj : Function.Surjective (Matrix.mulVecLin M) := vandermonde_transpose_surj hα_inj
          have hx0_mem : (cubeToField b).symm 0 ∈ S := by simp [S, cfSet, hr0]
          let c0 : K := gK ⟨(cubeToField b).symm 0, hx0_mem⟩
          let target : Fin t → K := fun k =>
            gK ⟨(cubeToField b).symm ((ξ : K) ^ k.val), by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨k.val, k.isLt, ?_⟩⟩
              rw [hr0, zero_mul, zero_add, Equiv.apply_symm_apply]⟩ - c0
          obtain ⟨u, hu⟩ := hM_surj target
          let PK : FuncSpace K n := fun x =>
            c0 + ∑ j : Fin t, u j * (cubeToField b x) ^ (eJ j).1.val
          refine ⟨PK, ?_, ?_⟩
          · have hEq : PK = c0 • (1 : FuncSpace K n) +
                ∑ j : Fin t, u j • (fun x : Cube n => (cubeToField b x) ^ (eJ j).1.val) := by
              funext x; simp [PK, Finset.sum_apply]
            rw [hEq]
            refine Submodule.add_mem _ (Submodule.smul_mem _ _ (one_mem_polyLe K n d))
              (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_)
            have hj_id := (Finset.mem_filter.mp (hJ_sub (eJ j).2)).1
            have hw := (Finset.mem_filter.mp hj_id).2
            exact polyLe_mono K hw (pow_binWeight_mem_polyLe b _ (eJ j).1.isLt)
          · intro ⟨x, hx⟩
            rcases (Finset.mem_filter.mp hx).2 with ⟨_, hx0⟩ | ⟨k, hk, hxk⟩
            · have hx_eq : x = (cubeToField b).symm 0 := (cubeToField b).injective (by rw [hx0, Equiv.apply_symm_apply])
              have hsum0 : ∑ j : Fin t, u j * (cubeToField b x) ^ (eJ j).1.val = 0 := by
                apply Finset.sum_eq_zero; intro j _
                have hj1 : 1 ≤ (eJ j).1.val := (Finset.mem_filter.mp (hJ_sub (eJ j).2)).2
                rw [hx0, zero_pow (by omega), mul_zero]
              dsimp only [PK]
              rw [hsum0, add_zero]
              dsimp only [c0]
              congr 1; exact Subtype.ext hx_eq.symm
            · rw [hr0, zero_mul, zero_add] at hxk
              have hku := congrFun hu ⟨k, hk⟩
              have hsum_k : ∑ j : Fin t, u j * (cubeToField b x) ^ (eJ j).1.val = target ⟨k, hk⟩ := by
                rw [← hku]
                simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M, Matrix.transpose_apply,
                  Matrix.vandermonde_apply, α]
                apply Finset.sum_congr rfl; intro j _
                rw [hxk, ← pow_mul, ← pow_mul, mul_comm k (eJ j).1.val, mul_comm]
              dsimp only [PK]
              rw [hsum_k]
              dsimp only [target]
              rw [add_sub_cancel]
              congr 1
              exact Subtype.ext ((cubeToField b).injective (by rw [Equiv.apply_symm_apply, hxk]))
        · -- `r > 0`: `|S| = t ≤ Id.card`. Pick a `t`-subset `J ⊆ Id`.
          have ht_le : t ≤ Id.card := by
            have hSc : S.card = t := by simpa [S, t, hr0] using hScard
            omega
          obtain ⟨J, hJ_sub, hJ_card⟩ := Finset.exists_subset_card_eq ht_le
          let eJ : Fin t ≃ J := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hJ_card])).symm
          let α : Fin t → K := fun j => (ξ : K) ^ (eJ j).1.val
          have hα_inj : Function.Injective α := by
            intro j₁ j₂ hEq
            exact eJ.injective (Subtype.ext (Fin.ext
              (primitive_root_pow_inj hord (hId_lt _ (hJ_sub (eJ j₁).2)) (hId_lt _ (hJ_sub (eJ j₂).2)) hEq)))
          let M : Matrix (Fin t) (Fin t) K := (Matrix.vandermonde α).transpose
          have hM_surj : Function.Surjective (Matrix.mulVecLin M) := vandermonde_transpose_surj hα_inj
          let target : Fin t → K := fun k =>
            gK ⟨(cubeToField b).symm ((ξ : K) ^ (r.val * t + k.val)), by
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨k.val, k.isLt, ?_⟩⟩
              rw [Equiv.apply_symm_apply]⟩
          obtain ⟨u, hu⟩ := hM_surj target
          let PK : FuncSpace K n := fun x =>
            ∑ j : Fin t, (u j * ((ξ : K) ^ (r.val * t * (eJ j).1.val))⁻¹) *
              (cubeToField b x) ^ (eJ j).1.val
          refine ⟨PK, ?_, ?_⟩
          · have hEq : PK = ∑ j : Fin t,
                (u j * ((ξ : K) ^ (r.val * t * (eJ j).1.val))⁻¹) •
                (fun x : Cube n => (cubeToField b x) ^ (eJ j).1.val) := by
              funext x; simp [PK, Finset.sum_apply]
            rw [hEq]
            refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
            have hw := (Finset.mem_filter.mp (hJ_sub (eJ j).2)).2
            exact polyLe_mono K hw (pow_binWeight_mem_polyLe b _ (eJ j).1.isLt)
          · intro ⟨x, hx⟩
            rcases (Finset.mem_filter.mp hx).2 with ⟨h0, _⟩ | ⟨k, hk, hxk⟩
            · exact (hr0 h0).elim
            · have hku := congrFun hu ⟨k, hk⟩
              have hsum_k : PK x = target ⟨k, hk⟩ := by
                rw [← hku]
                simp only [PK, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M,
                  Matrix.transpose_apply, Matrix.vandermonde_apply, α]
                apply Finset.sum_congr rfl; intro j _
                rw [hxk, pow_add, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm k (eJ j).1.val]
                have hne : (ξ : K) ^ (r.val * t * (eJ j).1.val) ≠ 0 := pow_ne_zero _ ξ.ne_zero
                change (u j * ((ξ : K) ^ (r.val * t * (eJ j).1.val))⁻¹) *
                  ((ξ : K) ^ (r.val * t * (eJ j).1.val) * (ξ : K) ^ ((eJ j).1.val * k)) = _
                field_simp [hne]
              rw [hsum_k]
              dsimp only [target]
              congr 1
              exact Subtype.ext ((cubeToField b).injective (by rw [Equiv.apply_symm_apply, hxk]))
      have hsurj2 := polyLe_surj_descend_zmod2 S hsurjK
      have hmap : (PolyLe (ZMod 2) n d).map (resMap (ZMod 2) S) = ⊤ := by
        rw [eq_top_iff]
        intro g _
        obtain ⟨P, hP_deg, hP_eq⟩ := hsurj2 g
        exact Submodule.mem_map.mpr ⟨P, hP_deg, funext hP_eq⟩
      change Module.finrank (ZMod 2) ((PolyLe (ZMod 2) n d).map (resMap (ZMod 2) S)) = S.card
      rw [hmap, finrank_top, finrank_resTarget]

/-- **Carlet–Feng Surjective-Restriction Corollary:**
Whenever `(cfSet b ξ q r).card ≤ binomSum n d`, EVERY `f : FuncSpace (ZMod 2) n` agrees on
`cfSet b ξ q r` with some `h ∈ PolyLe (ZMod 2) n d`. -/
theorem bl13_thm7_4b_carlet_feng_surj {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Algebra (ZMod 2) K] {n q : Nat} (hcard : Fintype.card K = 2 ^ n)
    (b : Module.Basis (Fin n) (ZMod 2) K) {ξ : Kˣ} (hord : orderOf ξ = 2 ^ n - 1)
    (hq : 1 ≤ q) (hqdvd : q ∣ 2 ^ n - 1) (r : Fin q) {d : Nat}
    (hcard_le : (cfSet b ξ q r).card ≤ binomSum n d) (f : FuncSpace (ZMod 2) n) :
    ∃ h ∈ PolyLe (ZMod 2) n d, ∀ x ∈ cfSet b ξ q r, h x = f x := by
  let S := cfSet b ξ q r
  have hhilb := bl13_thm7_4b_carlet_feng_exact_hilbert hcard b hord hq hqdvd r d
  rw [min_eq_left hcard_le] at hhilb
  have htop : (PolyLe (ZMod 2) n d).map (resMap (ZMod 2) S) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_resTarget]
    exact hhilb
  have hmem : resMap (ZMod 2) S f ∈ (PolyLe (ZMod 2) n d).map (resMap (ZMod 2) S) := by
    rw [htop]; trivial
  rcases Submodule.mem_map.mp hmem with ⟨h, hh_deg, hh_eq⟩
  exact ⟨h, hh_deg, fun x hx => congrFun hh_eq ⟨x, hx⟩⟩

/-! ## Section 4: `Theorem 7.5` — Binary & `q`-ary Carlet–Feng vs `AC⁰[⊕]` (`2^{n^{1/((2+ε)h)}}`) -/

/-- **Theorem 7.5 (Binary Carlet–Feng Block vs `AC⁰[⊕]` — Exact Finite Bound):**
For every `n ≥ 4`, `q ≥ 3` with `q ∣ (2^n - 1)`, block `r : Fin q`, `ℓ ≥ 1` with
`16 * (ℓ^h + 1)^2 ≤ n + 1`, and `AC0pDagCircuit n 2` of depth `≤ h` and size `≤ S`:
`2^ℓ * |Q_r| ≤ 2^ℓ * |errSet (C.eval) (cfFun r)| + S * 2^n` (zero binomial-tail loss!). -/
theorem bl13_thm7_5_binary_carlet_feng_ac0parity_exact {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Algebra (ZMod 2) K] {n q h S ℓ : Nat}
    (hn4 : 4 ≤ n) (hcard : Fintype.card K = 2 ^ n) (b : Module.Basis (Fin n) (ZMod 2) K)
    {ξ : Kˣ} (hord : orderOf ξ = 2 ^ n - 1) (hq : 3 ≤ q) (hqdvd : q ∣ 2 ^ n - 1) (r : Fin q)
    (hℓ : 1 ≤ ℓ) (hdeg : 16 * (ℓ ^ h + 1) ^ 2 ≤ n + 1)
    (C : AC0pDagCircuit n 2) (hdepth : C.depth ≤ h) (hsize : C.size ≤ S) :
    2 ^ ℓ * (cfSet b ξ q r).card ≤
      2 ^ ℓ * (errSet (fun x => boolToField (ZMod 2) (C.eval x)) (cfFun b ξ q r)).card +
      S * 2 ^ n ∧
    2 ^ ℓ * ((2 ^ n - 1) / q) ≤
      2 ^ ℓ * (errSet (fun x => boolToField (ZMod 2) (C.eval x)) (cfFun b ξ q r)).card +
      S * 2 ^ n := by
  have h2p : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P, hPdeg, hPerr⟩ := @ac0pDag_razborov_smolensky_approx n 2 ℓ h2p hℓ C
  let D := ℓ ^ h
  have hPdeg' : P ∈ PolyLe (ZMod 2) n D := by
    have hmul : ℓ * (2 - 1) = ℓ := by omega
    rw [hmul] at hPdeg
    exact polyLe_mono (ZMod 2) (Nat.pow_le_pow_right hℓ hdepth) hPdeg
  have hD_lt : D < n := by
    change 16 * (D + 1) ^ 2 ≤ n + 1 at hdeg
    nlinarith
  let m := (n - D - 1) / 2
  have hdm : D + 2 * m < n := by dsimp only [m]; omega
  have hScard := (bl13_cfSet_partition_and_card hcard b hord (by omega) hqdvd).2 r
  have hbin_ge : (cfSet b ξ q r).card ≤ binomSum n m := by
    have hcb : 4 * (D + 1) * Nat.choose n (n / 2) ≤ 2 ^ n := by
      apply mul_central_binom_le_pow_two
      have heq : (4 * (D + 1)) ^ 2 = 16 * (D + 1) ^ 2 := by ring
      rw [heq]; exact hdeg
    have htail := pow_sub_two_binomSum_le n D hD_lt
    have h4tail : 4 * (2 ^ n - 2 * binomSum n m) ≤ 2 ^ n := by
      calc 4 * (2 ^ n - 2 * binomSum n m)
          ≤ 4 * ((D + 1) * Nat.choose n (n / 2)) := Nat.mul_le_mul_left 4 htail
        _ = 4 * (D + 1) * Nat.choose n (n / 2) := by ring
        _ ≤ 2 ^ n := hcb
    have h16 : 16 ≤ 2 ^ n := le_trans (by decide : 16 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) hn4)
    have hq3 : (2 ^ n - 1) / q ≤ (2 ^ n - 1) / 3 := Nat.div_le_div_left hq (by decide)
    have hS_ub : (cfSet b ξ q r).card ≤ (2 ^ n - 1) / 3 + 1 := by
      rw [hScard]; split_ifs <;> omega
    omega
  have hhilb := bl13_thm7_4b_carlet_feng_exact_hilbert hcard b hord (by omega) hqdvd r m
  rw [min_eq_left hbin_ge] at hhilb
  have h1P : (1 : FuncSpace (ZMod 2) n) - P ∈ PolyLe (ZMod 2) n D :=
    Submodule.sub_mem _ (one_mem_polyLe (ZMod 2) n D) hPdeg'
  have h73 := bl13_thm7_3_repaired_strict_01 (ZMod 2) hdm (cfSet b ξ q r) h1P
  rw [hhilb] at h73
  have hE_eq : Finset.univ.filter (fun x : Cube n =>
      ((1 : FuncSpace (ZMod 2) n) - P) x ≠ if x ∈ cfSet b ξ q r then (0 : ZMod 2) else 1) =
      errSet P (cfFun b ξ q r) := by
    ext x
    rw [Finset.mem_filter, errSet, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Pi.sub_apply, Pi.one_apply, cfFun, cfBool, boolToField]
    by_cases hx : x ∈ cfSet b ξ q r
    · simp only [hx, decide_true, ↓reduceIte]
      constructor <;> intro h hEq
      · exact h (by rw [hEq, sub_self])
      · exact h (by linear_combination -hEq)
    · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceIte]
      constructor <;> intro h hEq
      · exact h (by rw [hEq, sub_zero])
      · exact h (by linear_combination -hEq)
  rw [hE_eq] at h73
  have htri := errSet_card_triangle P (fun x => boolToField (ZMod 2) (C.eval x)) (cfFun b ξ q r)
  have hPerrS : 2 ^ ℓ * (errSet P (fun x => boolToField (ZMod 2) (C.eval x))).card ≤ S * 2 ^ n :=
    le_trans hPerr (Nat.mul_le_mul_right _ hsize)
  have h1 : 2 ^ ℓ * (cfSet b ξ q r).card ≤
      2 ^ ℓ * (errSet (fun x => boolToField (ZMod 2) (C.eval x)) (cfFun b ξ q r)).card + S * 2 ^ n := by
    have hcard_le : (cfSet b ξ q r).card ≤
        (errSet P (fun x => boolToField (ZMod 2) (C.eval x))).card +
        (errSet (fun x => boolToField (ZMod 2) (C.eval x)) (cfFun b ξ q r)).card := by omega
    calc 2 ^ ℓ * (cfSet b ξ q r).card
        ≤ 2 ^ ℓ * ((errSet P (fun x => boolToField (ZMod 2) (C.eval x))).card +
            (errSet (fun x => boolToField (ZMod 2) (C.eval x)) (cfFun b ξ q r)).card) :=
          Nat.mul_le_mul_left _ hcard_le
      _ = 2 ^ ℓ * (errSet P (fun x => boolToField (ZMod 2) (C.eval x))).card +
          2 ^ ℓ * (errSet (fun x => boolToField (ZMod 2) (C.eval x)) (cfFun b ξ q r)).card :=
          Nat.mul_add _ _ _
      _ ≤ S * 2 ^ n +
          2 ^ ℓ * (errSet (fun x => boolToField (ZMod 2) (C.eval x)) (cfFun b ξ q r)).card :=
          Nat.add_le_add_right hPerrS _
      _ = 2 ^ ℓ * (errSet (fun x => boolToField (ZMod 2) (C.eval x)) (cfFun b ξ q r)).card +
          S * 2 ^ n := Nat.add_comm _ _
  have hS_lb : (2 ^ n - 1) / q ≤ (cfSet b ξ q r).card := by
    rw [hScard]; split_ifs <;> omega
  exact ⟨h1, le_trans (Nat.mul_le_mul_left _ hS_lb) h1⟩

/-- **Theorem 7.5 (`q`-ary Carlet–Feng Block-Index Function vs `AC⁰[⊕]` — Exact Finite Bound):**
Repairs Beck–Li §7's simultaneous agreement set (`S' := Ag ∩ ⋂_r agreeSet (g r) (C r)`) and proves
the exact finite bound for ANY `q` `AC0pDagCircuit n 2` indicator circuits of depth `≤ h` and size
`≤ S` computing `C_out : Cube n → Fin q`:
`2^ℓ * |{x | C_out x = cfBlockIdx x}| ≤ 2^ℓ * ((2^n - 1)/q + (ℓ^h + 1) * C(n, ⌊n/2⌋)) + q * S * 2^n`. -/
theorem bl13_thm7_5_qary_carlet_feng_ac0parity_exact {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] [Algebra (ZMod 2) K] {n q h S ℓ : Nat}
    (hcard : Fintype.card K = 2 ^ n) (b : Module.Basis (Fin n) (ZMod 2) K)
    {ξ : Kˣ} (hord : orderOf ξ = 2 ^ n - 1) (hq : 1 ≤ q) (hqdvd : q ∣ 2 ^ n - 1)
    (hℓ : 1 ≤ ℓ)
    (C_out : Cube n → Fin q) (C : Fin q → AC0pDagCircuit n 2)
    (hdepth : ∀ r : Fin q, (C r).depth ≤ h) (hsize : ∀ r : Fin q, (C r).size ≤ S)
    (hcomp : ∀ (x : Cube n) (r : Fin q), (C r).eval x = decide (C_out x = r)) :
    let Ag := Finset.univ.filter (fun x : Cube n => C_out x = cfBlockIdx b ξ q hq x)
    2 ^ ℓ * Ag.card ≤
      2 ^ ℓ * ((2 ^ n - 1) / q + (ℓ ^ h + 1) * Nat.choose n (n / 2)) + q * S * 2 ^ n := by
  have h2p : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have happrox : ∀ r : Fin q,
      ∃ gr ∈ PolyLe (ZMod 2) n (ℓ ^ h),
        2 ^ ℓ * (errSet gr (fun x => boolToField (ZMod 2) ((C r).eval x))).card ≤ S * 2 ^ n := by
    intro r
    obtain ⟨gr, hgr_deg, hgr_err⟩ := @ac0pDag_razborov_smolensky_approx n 2 ℓ h2p hℓ (C r)
    have hmul : ℓ * (2 - 1) = ℓ := by omega
    rw [hmul] at hgr_deg
    exact ⟨gr, polyLe_mono (ZMod 2) (Nat.pow_le_pow_right hℓ (hdepth r)) hgr_deg,
      le_trans hgr_err (Nat.mul_le_mul_right _ (hsize r))⟩
  choose g hg_deg hg_err using happrox
  let Ag := Finset.univ.filter (fun x : Cube n => C_out x = cfBlockIdx b ξ q hq x)
  change 2 ^ ℓ * Ag.card ≤ _
  -- Repaired simultaneous agreement set `S' = Ag ∩ ⋂ r, agreeSet (g r) (C r)`.
  let S' : Finset (Cube n) :=
    Ag.filter (fun x => ∀ r : Fin q, g r x = boolToField (ZMod 2) ((C r).eval x))
  have hAg_le : Ag.card ≤ S'.card +
      ∑ r : Fin q, (errSet (g r) (fun x => boolToField (ZMod 2) ((C r).eval x))).card := by
    have hsub : Ag ⊆ S' ∪ Finset.univ.biUnion
        (fun r : Fin q => errSet (g r) (fun x => boolToField (ZMod 2) ((C r).eval x))) := by
      intro x hx
      rw [Finset.mem_union]
      by_cases hall : ∀ r : Fin q, g r x = boolToField (ZMod 2) ((C r).eval x)
      · exact Or.inl (Finset.mem_filter.mpr ⟨hx, hall⟩)
      · push Not at hall
        rcases hall with ⟨r, hr⟩
        exact Or.inr (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, hr⟩⟩)
    exact le_trans (Finset.card_le_card hsub)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add_left Finset.card_biUnion_le _))
  -- Choose minimal degree `d₀` with `(2^n - 1) / q + 1 ≤ binomSum n d₀`.
  have hex_d0 : ∃ d : Nat, (2 ^ n - 1) / q + 1 ≤ binomSum n d := by
    refine ⟨n, ?_⟩
    rw [binomSum_eq_pow_two (le_refl n)]
    have hdiv : (2 ^ n - 1) / q ≤ 2 ^ n - 1 := Nat.div_le_self _ _
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
    omega
  classical
  let d0 : Nat := Nat.find hex_d0
  have hd0_spec : (2 ^ n - 1) / q + 1 ≤ binomSum n d0 := Nat.find_spec hex_d0
  have hpart := bl13_cfSet_partition_and_card hcard b hord hq hqdvd
  -- Every `f : FuncSpace (ZMod 2) n` agrees on `S'` with `∑ r, g r * h r ∈ PolyLe (ZMod 2) n (ℓ^h + d0)`.
  have hsurj : ∀ f : FuncSpace (ZMod 2) n,
      ∃ P ∈ PolyLe (ZMod 2) n (ℓ ^ h + d0), ∀ x ∈ S', P x = f x := by
    intro f
    have hex_h : ∀ r : Fin q, ∃ hr ∈ PolyLe (ZMod 2) n d0, ∀ x ∈ cfSet b ξ q r, hr x = f x := by
      intro r
      have hcard_le : (cfSet b ξ q r).card ≤ binomSum n d0 := by
        rw [hpart.2 r]; split_ifs <;> omega
      exact bl13_thm7_4b_carlet_feng_surj hcard b hord hq hqdvd r hcard_le f
    choose h hh_deg hh_eq using hex_h
    refine ⟨∑ r : Fin q, g r * h r, ?_, ?_⟩
    · exact Submodule.sum_mem _ fun r _ => polyLe_mul_mem (ZMod 2) (hg_deg r) (hh_deg r)
    · intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxAg, hx_all⟩
      have hx_eq : C_out x = cfBlockIdx b ξ q hq x := (Finset.mem_filter.mp hxAg).2
      let r0 : Fin q := cfBlockIdx b ξ q hq x
      have hx_r0 : x ∈ cfSet b ξ q r0 := (hpart.1 x r0).mpr rfl
      rw [Finset.sum_apply, Finset.sum_eq_single r0]
      · change g r0 x * h r0 x = f x
        rw [hx_all r0, hcomp x r0, hx_eq]
        simp only [r0, decide_true, boolToField, ↓reduceIte, one_mul]
        exact hh_eq r0 x hx_r0
      · intro r _ hne
        change g r x * h r x = 0
        rw [hx_all r, hcomp x r, hx_eq]
        have hne' : r0 ≠ r := hne.symm
        simp [r0, hne', boolToField]
      · simp
  have hS'_le : S'.card ≤ binomSum n (ℓ ^ h + d0) :=
    (smol93_polyLe_surjective_res_bound (ZMod 2) S' hsurj).1
  have hbin_ub : binomSum n (ℓ ^ h + d0) ≤ (2 ^ n - 1) / q + (ℓ ^ h + 1) * Nat.choose n (n / 2) := by
    have hcb_pos : 1 ≤ Nat.choose n (n / 2) := Nat.choose_pos (Nat.div_le_self n 2)
    rcases Nat.eq_zero_or_pos d0 with hd0_zero | hd0_pos
    · rw [hd0_zero, add_zero]
      have h1 := binomSum_add_le n 0 (ℓ ^ h)
      have hb0 : binomSum n 0 = 1 := by simp [binomSum]
      rw [zero_add, hb0] at h1
      have hmul : (ℓ ^ h + 1) * Nat.choose n (n / 2) =
          ℓ ^ h * Nat.choose n (n / 2) + Nat.choose n (n / 2) := by ring
      have hle : 1 + ℓ ^ h * Nat.choose n (n / 2) ≤ (ℓ ^ h + 1) * Nat.choose n (n / 2) := by
        rw [hmul]; omega
      exact le_trans h1 (le_trans hle (Nat.le_add_left _ _))
    · have hmin : binomSum n (d0 - 1) < (2 ^ n - 1) / q + 1 :=
        Nat.lt_of_not_ge (Nat.find_min hex_d0 (show d0 - 1 < d0 by omega))
      have h1 := binomSum_add_le n (d0 - 1) (ℓ ^ h + 1)
      have heq : d0 - 1 + (ℓ ^ h + 1) = ℓ ^ h + d0 := by omega
      rw [heq] at h1
      omega
  have herr_sum : 2 ^ ℓ * ∑ r : Fin q,
      (errSet (g r) (fun x => boolToField (ZMod 2) ((C r).eval x))).card ≤ q * S * 2 ^ n := by
    rw [Finset.mul_sum]
    calc ∑ r : Fin q, 2 ^ ℓ * (errSet (g r) (fun x => boolToField (ZMod 2) ((C r).eval x))).card
        ≤ ∑ _r : Fin q, S * 2 ^ n := Finset.sum_le_sum fun r _ => hg_err r
      _ = q * (S * 2 ^ n) := by simp
      _ = q * S * 2 ^ n := by ring
  calc 2 ^ ℓ * Ag.card
      ≤ 2 ^ ℓ * (S'.card + ∑ r : Fin q,
          (errSet (g r) (fun x => boolToField (ZMod 2) ((C r).eval x))).card) :=
        Nat.mul_le_mul_left _ hAg_le
    _ = 2 ^ ℓ * S'.card + 2 ^ ℓ * ∑ r : Fin q,
          (errSet (g r) (fun x => boolToField (ZMod 2) ((C r).eval x))).card := Nat.mul_add _ _ _
    _ ≤ 2 ^ ℓ * ((2 ^ n - 1) / q + (ℓ ^ h + 1) * Nat.choose n (n / 2)) + q * S * 2 ^ n :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (le_trans hS'_le hbin_ub)) herr_sum

/-- **Concrete `GaloisField 2 n` Realization of `𝔽_{2^n}` Basis & Primitive Root:**
For every `n ≥ 1`, instantiates `K = GaloisField 2 n` with `Fintype.card K = 2^n`, an explicit
`𝔽_2`-basis `b : Module.Basis (Fin n) (ZMod 2) K`, and a primitive root `ξ : Kˣ` of order
`2^n - 1`. -/
theorem exists_gf2n_basis_and_primRoot {n : Nat} (hn : 1 ≤ n) :
    ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K) (_ : Algebra (ZMod 2) K),
      Fintype.card K = 2 ^ n ∧
      Nonempty (Module.Basis (Fin n) (ZMod 2) K) ∧
      ∃ ξ : Kˣ, orderOf ξ = 2 ^ n - 1 := by
  classical
  have h2p : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfin : Fintype (GaloisField 2 n) := Fintype.ofFinite (GaloisField 2 n)
  have hcard : Fintype.card (GaloisField 2 n) = 2 ^ n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 n (by omega)
  have hfr : Module.finrank (ZMod 2) (GaloisField 2 n) = n :=
    GaloisField.finrank 2 (by omega)
  let b : Module.Basis (Fin n) (ZMod 2) (GaloisField 2 n) :=
    (Module.finBasis (ZMod 2) (GaloisField 2 n)).reindex (finCongr hfr)
  obtain ⟨ξ, hord, _⟩ := exists_primitive_root_gf2 hcard
  exact ⟨GaloisField 2 n, inferInstance, hfin, inferInstance, inferInstance, hcard, ⟨b⟩, ξ, hord⟩

private theorem exists_nat_rpow_ge {γ : ℝ} (hγ : 0 < γ) (M : ℝ) :
    ∃ N0 : Nat, ∀ n ≥ N0, M ≤ (n : ℝ) ^ γ := by
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  refine ⟨Nat.ceil (M' ^ (1 / γ)) + 1, fun n hn => ?_⟩
  have hn_ge : M' ^ (1 / γ) ≤ (n : ℝ) := by
    have h1 : M' ^ (1 / γ) ≤ (Nat.ceil (M' ^ (1 / γ)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (M' ^ (1 / γ)) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show Nat.ceil (M' ^ (1 / γ)) ≤ n by omega)
    linarith
  have hpow : (M' ^ (1 / γ)) ^ γ ≤ (n : ℝ) ^ γ :=
    Real.rpow_le_rpow (le_of_lt (Real.rpow_pos_of_pos hM'_pos _)) hn_ge (le_of_lt hγ)
  rw [← Real.rpow_mul (le_of_lt hM'_pos), one_div_mul_cancel (ne_of_gt hγ), Real.rpow_one] at hpow
  exact le_trans (le_max_left M 1) hpow

private theorem exists_exp_decay_le {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (A δ : ℝ) (hδ : 0 < δ) :
    ∃ N0 : Nat, ∀ n ≥ N0, A * c ^ n ≤ δ := by
  let a : ℝ := 1 / c - 1
  have ha : 0 < a := by
    dsimp only [a]
    have h1 : 1 < 1 / c := (one_lt_div hc0).mpr hc1
    linarith
  let N0 : Nat := Nat.ceil (max A 1 / (δ * a)) + 1
  refine ⟨N0, fun n hn => ?_⟩
  have hbern : 1 + (n : ℝ) * a ≤ (1 / c) ^ n := by
    have h := one_add_mul_le_pow (a := a) (by linarith) n
    have h1a : 1 + a = 1 / c := by dsimp only [a]; ring
    rwa [h1a] at h
  have hna_pos : 0 < (n : ℝ) * a := mul_pos (by exact_mod_cast (show 0 < n by omega)) ha
  have hc_pow : c ^ n ≤ 1 / ((n : ℝ) * a) := by
    have hinv : c ^ n = ((1 / c) ^ n)⁻¹ := by rw [one_div, inv_pow, inv_inv]
    rw [hinv, one_div ((n : ℝ) * a)]
    exact inv_anti₀ hna_pos (show (n : ℝ) * a ≤ (1 / c) ^ n by linarith)
  have hA : A ≤ max A 1 := le_max_left A 1
  have hM_pos : 0 < max A 1 := lt_of_lt_of_le zero_lt_one (le_max_right A 1)
  have hn_ge : max A 1 / (δ * a) ≤ (n : ℝ) := by
    have h1 := Nat.le_ceil (max A 1 / (δ * a))
    have h2 : (Nat.ceil (max A 1 / (δ * a)) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (show Nat.ceil (max A 1 / (δ * a)) ≤ n by omega)
    linarith
  have hdiv_le : max A 1 / ((n : ℝ) * a) ≤ δ := by
    rw [div_le_iff₀ hna_pos]
    have hmul := (div_le_iff₀ (mul_pos hδ ha)).mp hn_ge
    linarith
  calc A * c ^ n ≤ max A 1 * c ^ n := mul_le_mul_of_nonneg_right hA (by positivity)
    _ ≤ max A 1 * (1 / ((n : ℝ) * a)) := mul_le_mul_of_nonneg_left hc_pow (le_of_lt hM_pos)
    _ = max A 1 / ((n : ℝ) * a) := by ring
    _ ≤ δ := hdiv_le

private theorem bl13_asymptotic_rpow_choice {h A B p : Nat} {ε δ : ℝ}
    (hh : 1 ≤ h) (hA : 1 ≤ A) (hB : 1 ≤ B) (hp : 2 ≤ p) (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N0 : Nat, ∀ n ≥ N0,
      4 ≤ n ∧
      ∃ ℓ : Nat, 1 ≤ ℓ ∧
        (ℓ * A) ^ h < n ∧
        16 * (ℓ ^ h + 1) ^ 2 ≤ n + 1 ∧
        ((((ℓ * A) ^ h : Nat) : ℝ) + 1) / Real.sqrt ((n : ℝ) + 1) ≤ δ / 3 ∧
        (∀ S : Nat, (S : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ (1 / ((2 + ε) * (h : ℝ)))) →
          (B : ℝ) * (S : ℝ) / (p : ℝ) ^ ℓ ≤ δ / 3) := by
  have hhR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  let α1 : ℝ := 1 / ((2 + ε) * (h : ℝ))
  let α2 : ℝ := 1 / ((2 + ε / 2) * (h : ℝ))
  have hα1_pos : 0 < α1 := by positivity
  have hα2_pos : 0 < α2 := by positivity
  have hα_lt : α1 < α2 := by
    dsimp only [α1, α2]
    exact one_div_lt_one_div_of_lt (by positivity) (by nlinarith)
  have hgap1 : 0 < (1 : ℝ) / 2 - (h : ℝ) * α2 := by
    have hha2 : (h : ℝ) * α2 = 1 / (2 + ε / 2) := by
      dsimp only [α2]; field_simp [ne_of_gt hhR]
    rw [hha2]
    have hlt : 1 / (2 + ε / 2) < (1 : ℝ) / 2 :=
      one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    linarith
  have hgap2 : 0 < α2 - α1 := by linarith
  let C1 : ℝ := ((2 * (A : ℝ)) ^ h + 1)
  have hC1_pos : 0 < C1 := by positivity
  let M1 : ℝ := max (3 * C1 / δ) (max (4 * C1) (2 * C1))
  obtain ⟨N1, hN1⟩ := exists_nat_rpow_ge hgap1 M1
  obtain ⟨N2, hN2⟩ := exists_nat_rpow_ge hgap2 2
  let K0 : Nat := Nat.ceil (3 * (B : ℝ) / δ) + 1
  obtain ⟨N3, hN3⟩ := exists_nat_rpow_ge hα2_pos (2 * (K0 : ℝ))
  refine ⟨max 4 (max N1 (max N2 N3)), fun n hn => ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : N1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn2 : N2 ≤ n := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hn
  have hn3 : N3 ≤ n := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hn
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnR_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  let ℓ : Nat := Nat.ceil ((n : ℝ) ^ α2)
  have hna2_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ α2 := Real.one_le_rpow hnR_ge1 (le_of_lt hα2_pos)
  have hℓ1 : 1 ≤ ℓ := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have := Nat.le_ceil ((n : ℝ) ^ α2)
    rw [show Nat.ceil ((n : ℝ) ^ α2) = 0 from h0, Nat.cast_zero] at this
    linarith)
  have hℓ_ub : (ℓ : ℝ) ≤ 2 * (n : ℝ) ^ α2 := by
    have hlt := Nat.ceil_lt_add_one (le_of_lt (Real.rpow_pos_of_pos hnR_pos α2))
    linarith
  have hpow_ub : (((ℓ * A) ^ h : Nat) : ℝ) + 1 ≤ C1 * (n : ℝ) ^ ((h : ℝ) * α2) := by
    push_cast
    have hmul_le : (ℓ : ℝ) * (A : ℝ) ≤ (2 * (A : ℝ)) * (n : ℝ) ^ α2 := by
      have : (0 : ℝ) ≤ (A : ℝ) := by positivity
      nlinarith
    have hp1 : ((ℓ : ℝ) * (A : ℝ)) ^ h ≤ ((2 * (A : ℝ)) * (n : ℝ) ^ α2) ^ h :=
      pow_le_pow_left₀ (by positivity) hmul_le h
    rw [mul_pow (2 * (A : ℝ)), ← Real.rpow_natCast ((n : ℝ) ^ α2) h,
      ← Real.rpow_mul (le_of_lt hnR_pos), mul_comm α2 (h : ℝ)] at hp1
    have h1le : (1 : ℝ) ≤ (n : ℝ) ^ ((h : ℝ) * α2) :=
      Real.one_le_rpow hnR_ge1 (by positivity)
    dsimp only [C1]
    linarith
  have hsqrt_ge : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ Real.sqrt ((n : ℝ) + 1) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (by linarith)
  have hratio : ((((ℓ * A) ^ h : Nat) : ℝ) + 1) / Real.sqrt ((n : ℝ) + 1) ≤
      C1 / (n : ℝ) ^ ((1 : ℝ) / 2 - (h : ℝ) * α2) := by
    have hsp : 0 < (n : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hnR_pos _
    have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    calc ((((ℓ * A) ^ h : Nat) : ℝ) + 1) / Real.sqrt ((n : ℝ) + 1)
        ≤ (C1 * (n : ℝ) ^ ((h : ℝ) * α2)) / (n : ℝ) ^ ((1 : ℝ) / 2) :=
          div_le_div₀ (by positivity) hpow_ub hsp hsqrt_ge
      _ = C1 / (n : ℝ) ^ ((1 : ℝ) / 2 - (h : ℝ) * α2) := by
          rw [Real.rpow_sub hnR_pos, div_div_eq_mul_div, mul_comm C1]
  have hM1_le := hN1 n hn1
  have hgap1_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / 2 - (h : ℝ) * α2) := Real.rpow_pos_of_pos hnR_pos _
  have hterm_le_δ : ((((ℓ * A) ^ h : Nat) : ℝ) + 1) / Real.sqrt ((n : ℝ) + 1) ≤ δ / 3 := by
    refine le_trans hratio ?_
    rw [div_le_div_iff₀ hgap1_pos (by norm_num : (0 : ℝ) < 3)]
    have h1 : 3 * C1 / δ ≤ (n : ℝ) ^ ((1 : ℝ) / 2 - (h : ℝ) * α2) :=
      le_trans (le_max_left _ _) hM1_le
    have h2 := (div_le_iff₀ hδ).mp h1
    linarith
  have h16_le : 16 * (ℓ ^ h + 1) ^ 2 ≤ n + 1 := by
    have h4C : 4 * C1 ≤ (n : ℝ) ^ ((1 : ℝ) / 2 - (h : ℝ) * α2) :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM1_le
    have hquarter : ((((ℓ * A) ^ h : Nat) : ℝ) + 1) / Real.sqrt ((n : ℝ) + 1) ≤ 1 / 4 := by
      refine le_trans hratio ?_
      rw [div_le_div_iff₀ hgap1_pos (by norm_num : (0 : ℝ) < 4)]
      linarith
    have hleA : (ℓ ^ h : Nat) ≤ (ℓ * A) ^ h :=
      Nat.pow_le_pow_left (Nat.le_mul_of_pos_right ℓ (by omega)) h
    have hleAR : ((ℓ ^ h : Nat) : ℝ) + 1 ≤ (((ℓ * A) ^ h : Nat) : ℝ) + 1 := by
      have : ((ℓ ^ h : Nat) : ℝ) ≤ (((ℓ * A) ^ h : Nat) : ℝ) := by exact_mod_cast hleA
      linarith
    have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
    have hq2 : (((ℓ ^ h : Nat) : ℝ) + 1) * 4 ≤ Real.sqrt ((n : ℝ) + 1) := by
      have h1 := (div_le_div_iff₀ hsqrt_pos (by norm_num : (0 : ℝ) < 4)).mp hquarter
      linarith
    have hsq := pow_le_pow_left₀ (by positivity) hq2 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    push_cast at hsq
    have hnatR : ((16 * (ℓ ^ h + 1) ^ 2 : Nat) : ℝ) ≤ ((n + 1 : Nat) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hnatR
  have hD_lt : (ℓ * A) ^ h < n := by
    have h2C : 2 * C1 ≤ (n : ℝ) ^ ((1 : ℝ) / 2 - (h : ℝ) * α2) :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM1_le
    have hhalf : ((((ℓ * A) ^ h : Nat) : ℝ) + 1) ≤ Real.sqrt ((n : ℝ) + 1) / 2 := by
      have h1 : C1 / (n : ℝ) ^ ((1 : ℝ) / 2 - (h : ℝ) * α2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hgap1_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      have h2 := le_trans hratio h1
      have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      rw [div_le_div_iff₀ hsqrt_pos (by norm_num : (0 : ℝ) < 2)] at h2
      linarith
    have hsqrt_le : Real.sqrt ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
      have h1 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
      calc Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt (((n : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt h1
        _ = (n : ℝ) + 1 := Real.sqrt_sq (by positivity)
    have hnatR : (((ℓ * A) ^ h : Nat) : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast hnatR
  refine ⟨hn4, ℓ, hℓ1, hD_lt, h16_le, hterm_le_δ, fun S hS => ?_⟩
  have h2_le_p : (2 : ℝ) ^ ℓ ≤ (p : ℝ) ^ ℓ :=
    pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp) ℓ
  have h2_rpow : (2 : ℝ) ^ ((n : ℝ) ^ α2) ≤ (2 : ℝ) ^ ℓ := by
    rw [← Real.rpow_natCast (2 : ℝ) ℓ]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  have hdiff_ge : (K0 : ℝ) ≤ (n : ℝ) ^ α2 - (n : ℝ) ^ α1 := by
    have hN2' := hN2 n hn2
    have hN3' := hN3 n hn3
    have hmul : (n : ℝ) ^ α1 * 2 ≤ (n : ℝ) ^ α2 := by
      calc (n : ℝ) ^ α1 * 2 ≤ (n : ℝ) ^ α1 * (n : ℝ) ^ (α2 - α1) :=
            mul_le_mul_of_nonneg_left hN2' (le_of_lt (Real.rpow_pos_of_pos hnR_pos _))
        _ = (n : ℝ) ^ (α1 + (α2 - α1)) := (Real.rpow_add hnR_pos _ _).symm
        _ = (n : ℝ) ^ α2 := by ring_nf
    linarith
  have h2K0_ge : (K0 : ℝ) ≤ (2 : ℝ) ^ K0 := by
    have hlt : K0 < 2 ^ K0 := Nat.lt_two_pow_self
    exact_mod_cast le_of_lt hlt
  have hK0_ge : 3 * (B : ℝ) / δ ≤ (K0 : ℝ) := by
    have h1 := Nat.le_ceil (3 * (B : ℝ) / δ)
    dsimp only [K0]; push_cast; linarith
  have hS_div : (S : ℝ) / (p : ℝ) ^ ℓ ≤ 1 / (2 : ℝ) ^ K0 := by
    have hp_pos : (0 : ℝ) < (p : ℝ) ^ ℓ := by
      have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
      positivity
    have h2a2_pos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) ^ α2) := Real.rpow_pos_of_pos (by norm_num) _
    calc (S : ℝ) / (p : ℝ) ^ ℓ
        ≤ (2 : ℝ) ^ ((n : ℝ) ^ α1) / (2 : ℝ) ^ ((n : ℝ) ^ α2) :=
          div_le_div₀ (by positivity) hS h2a2_pos (le_trans h2_rpow h2_le_p)
      _ = (2 : ℝ) ^ ((n : ℝ) ^ α1 - (n : ℝ) ^ α2) := (Real.rpow_sub (by norm_num) _ _).symm
      _ ≤ (2 : ℝ) ^ (-(K0 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / (2 : ℝ) ^ K0 := by
          rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div]
  calc (B : ℝ) * (S : ℝ) / (p : ℝ) ^ ℓ
      = (B : ℝ) * ((S : ℝ) / (p : ℝ) ^ ℓ) := by ring
    _ ≤ (B : ℝ) * (1 / (2 : ℝ) ^ K0) := mul_le_mul_of_nonneg_left hS_div (by positivity)
    _ = (B : ℝ) / (2 : ℝ) ^ K0 := by ring
    _ ≤ (B : ℝ) / (3 * (B : ℝ) / δ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (le_trans hK0_ge h2K0_ge)
    _ = δ / 3 := by
        have hBne : (B : ℝ) ≠ 0 := by exact_mod_cast (show B ≠ 0 by omega)
        field_simp [hBne, ne_of_gt hδ]

/-- **Theorem 7.5 — Asymptotic `2^{n^{1/((2+ε)h)}}` `AC⁰` Correlation Lower Bounds:**
Unites all three Beck–Li §7 exponential correlation bounds at size `S ≤ 2^{n^{1/((2+ε)h)}}`:
1. `MOD_q` vs `AC⁰[p]` (prime or composite `q ≥ 2` with divisor `r ≥ 2`, `p ∤ r`): error `≥ 1/q - δ`;
2. Binary Carlet–Feng block `cfFun b ξ q r` over `GaloisField 2 n` vs `AC⁰[⊕]`: error `≥ 1/q - δ`;
3. `q`-ary Carlet–Feng block-index `cfBlockIdx b ξ q` over `GaloisField 2 n` vs `AC⁰[⊕]`:
   agreement `≤ 1/q + δ`. -/
theorem bl13_thm7_5_asymptotic_2_pow_rpow_bounds :
    (∀ {p q r h : Nat} [Fact p.Prime] {ε δ : ℝ},
      2 ≤ q → 2 ≤ r → r ∣ q → ¬ p ∣ r → 1 ≤ h → 0 < ε → 0 < δ →
      ∃ N0 : Nat, ∀ n ≥ N0, ∀ (C : AC0pDagCircuit n p), C.depth ≤ h →
        (C.size : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ (1 / ((2 + ε) * (h : ℝ)))) →
        1 / (q : ℝ) - δ ≤
          ((errSet (fun x => boolToField (ZMod p) (C.eval x)) (modQFun (ZMod p) q n)).card : ℝ) /
            (2 : ℝ) ^ n) ∧
    (∀ {q h : Nat} {ε δ : ℝ} (hq : 3 ≤ q), 1 ≤ h → 0 < ε → 0 < δ →
      ∃ N0 : Nat, ∀ n ≥ N0, q ∣ 2 ^ n - 1 →
        ∃ (K : Type) (_ : Field K) (_ : Fintype K) (_ : DecidableEq K) (_ : Algebra (ZMod 2) K)
          (_ : Fintype.card K = 2 ^ n) (b : Module.Basis (Fin n) (ZMod 2) K) (ξ : Kˣ),
          orderOf ξ = 2 ^ n - 1 ∧
          (∀ (r : Fin q) (C : AC0pDagCircuit n 2), C.depth ≤ h →
            (C.size : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ (1 / ((2 + ε) * (h : ℝ)))) →
            1 / (q : ℝ) - δ ≤
              ((errSet (fun x => boolToField (ZMod 2) (C.eval x)) (cfFun b ξ q r)).card : ℝ) /
                (2 : ℝ) ^ n) ∧
          (∀ (C_out : Cube n → Fin q) (C : Fin q → AC0pDagCircuit n 2),
            (∀ r, (C r).depth ≤ h) →
            (∀ r, ((C r).size : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ (1 / ((2 + ε) * (h : ℝ))))) →
            (∀ x r, (C r).eval x = decide (C_out x = r)) →
            ((Finset.univ.filter (fun x : Cube n =>
                C_out x = cfBlockIdx b ξ q (by omega : 1 ≤ q) x)).card : ℝ) / (2 : ℝ) ^ n ≤
              1 / (q : ℝ) + δ)) := by
  refine ⟨?_, ?_⟩
  · intro p q r h _ ε δ hq hr2 hrdvd hndiv hh hε hδ
    have hp : p.Prime := Fact.out
    have hp2 : 2 ≤ p := hp.two_le
    obtain ⟨N1, hN1⟩ := bl13_asymptotic_rpow_choice (h := h) (A := p - 1) (B := 1) (p := p)
      hh (by omega) (le_refl 1) hp2 hε hδ
    have hc0 : (0 : ℝ) < 1 - 2 / (q : ℝ) ^ 2 := by
      have hq4 : (4 : ℝ) ≤ (q : ℝ) ^ 2 := by
        have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        nlinarith
      have hdiv : 2 / (q : ℝ) ^ 2 ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    have hc1 : 1 - 2 / (q : ℝ) ^ 2 < (1 : ℝ) := by
      have : (0 : ℝ) < 2 / (q : ℝ) ^ 2 := by positivity
      linarith
    obtain ⟨N2, hN2⟩ := exists_exp_decay_le hc0 hc1 (((q : ℝ) - 1) / (q : ℝ)) (δ / 3) (by positivity)
    refine ⟨max N1 N2, fun n hn C hdepth hS => ?_⟩
    obtain ⟨_, ℓ, hℓ1, hD_lt, _, hdeg_δ, hS_δ⟩ := hN1 n (le_trans (le_max_left _ _) hn)
    have hcorr := bl13_modQ_ac0p_correlation_lb hq hr2 hrdvd hndiv hℓ1 hD_lt C hdepth (le_refl C.size)
    have hdec := hN2 n (le_trans (le_max_right _ _) hn)
    have hS_le : (C.size : ℝ) / (p : ℝ) ^ ℓ ≤ δ / 3 := by
      simpa using hS_δ C.size hS
    linarith
  · intro q h ε δ hq hh hε hδ
    obtain ⟨N1, hN1⟩ := bl13_asymptotic_rpow_choice (h := h) (A := 1) (B := q) (p := 2)
      hh (le_refl 1) (by omega) (le_refl 2) hε hδ
    let N2 : Nat := Nat.ceil (3 / δ) + 1
    refine ⟨max N1 N2, fun n hn hqdvd => ?_⟩
    obtain ⟨hn4, ℓ, hℓ1, _, h16, hdeg_δ, hS_δ⟩ := hN1 n (le_trans (le_max_left _ _) hn)
    obtain ⟨K, instF, instFin, instDec, instAlg, hcard, ⟨b⟩, ξ, hord⟩ :=
      exists_gf2n_basis_and_primRoot (show 1 ≤ n by omega)
    refine ⟨K, instF, instFin, instDec, instAlg, hcard, b, ξ, hord, ?_, ?_⟩
    · intro r C hdepth hS
      have hbin := (bl13_thm7_5_binary_carlet_feng_ac0parity_exact hn4 hcard b hord hq hqdvd r
        hℓ1 h16 C hdepth (le_refl C.size)).2
      have hbinR : (2 : ℝ) ^ ℓ * (((2 ^ n - 1) / q : Nat) : ℝ) ≤
          (2 : ℝ) ^ ℓ * ((errSet (fun x => boolToField (ZMod 2) (C.eval x)) (cfFun b ξ q r)).card : ℝ) +
          (C.size : ℝ) * (2 : ℝ) ^ n := by exact_mod_cast hbin
      have h2ℓ_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hdiv := div_le_div_of_nonneg_right hbinR (le_of_lt (mul_pos h2ℓ_pos h2n_pos))
      have hL : (2 : ℝ) ^ ℓ * (((2 ^ n - 1) / q : Nat) : ℝ) / ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ n) =
          (((2 ^ n - 1) / q : Nat) : ℝ) / (2 : ℝ) ^ n := by
        rw [mul_div_mul_left _ _ (ne_of_gt h2ℓ_pos)]
      have hR : ((2 : ℝ) ^ ℓ *
          ((errSet (fun x => boolToField (ZMod 2) (C.eval x)) (cfFun b ξ q r)).card : ℝ) +
          (C.size : ℝ) * (2 : ℝ) ^ n) / ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ n) =
          ((errSet (fun x => boolToField (ZMod 2) (C.eval x)) (cfFun b ξ q r)).card : ℝ) / (2 : ℝ) ^ n +
          (C.size : ℝ) / (2 : ℝ) ^ ℓ := by
        rw [add_div, mul_div_mul_left _ _ (ne_of_gt h2ℓ_pos), mul_div_mul_right _ _ (ne_of_gt h2n_pos)]
      rw [hL, hR] at hdiv
      have hq_exact : (((2 ^ n - 1) / q : Nat) : ℝ) / (2 : ℝ) ^ n = 1 / (q : ℝ) - 1 / ((q : ℝ) * (2 : ℝ) ^ n) := by
        have hqt : q * ((2 ^ n - 1) / q) = 2 ^ n - 1 := Nat.mul_div_cancel' hqdvd
        have hqtR : (q : ℝ) * (((2 ^ n - 1) / q : Nat) : ℝ) = (2 : ℝ) ^ n - 1 := by
          have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by decide)
          have h2 : ((q * ((2 ^ n - 1) / q) : Nat) : ℝ) = ((2 ^ n - 1 : Nat) : ℝ) := congrArg Nat.cast hqt
          rw [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at h2
          exact h2
        have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
        field_simp [hqne, ne_of_gt h2n_pos]
        linarith
      have h1_small : 1 / ((q : ℝ) * (2 : ℝ) ^ n) ≤ δ / 3 := by
        have h2n_ge : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := n))
        have hN2_le : 3 / δ ≤ (n : ℝ) := by
          have h1 := Nat.le_ceil (3 / δ)
          have h2 : (Nat.ceil (3 / δ) : ℝ) ≤ (n : ℝ) := by
            have hN2_n : Nat.ceil (3 / δ) + 1 ≤ n := le_trans (le_max_right _ _) hn
            exact_mod_cast (show Nat.ceil (3 / δ) ≤ n by omega)
          linarith
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
        have hprod : 3 / δ ≤ (q : ℝ) * (2 : ℝ) ^ n := by nlinarith
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 3)]
        have hmul := (div_le_iff₀ hδ).mp hprod
        linarith
      have hS_le : (C.size : ℝ) / (2 : ℝ) ^ ℓ ≤ δ / 3 := by
        have h1 := hS_δ C.size hS
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
        have hnonneg : (0 : ℝ) ≤ (C.size : ℝ) / (2 : ℝ) ^ ℓ := by positivity
        have hle : (C.size : ℝ) / (2 : ℝ) ^ ℓ ≤ (q : ℝ) * (C.size : ℝ) / (2 : ℝ) ^ ℓ := by
          rw [mul_div_assoc]; nlinarith
        linarith
      rw [hq_exact] at hdiv
      linarith
    · intro C_out C hdepth hS hcomp
      let Smax : Nat := Finset.univ.sup (fun r : Fin q => (C r).size)
      have hSmax_le : (Smax : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ (1 / ((2 + ε) * (h : ℝ)))) := by
        by_cases h0 : Smax = 0
        · rw [h0, Nat.cast_zero]; positivity
        · have hex_r : ∃ r : Fin q, (C r).size = Smax := by
            have hne : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
            obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun r : Fin q => (C r).size)
            exact ⟨r, hr.symm⟩
          rcases hex_r with ⟨r, hr⟩
          rw [← hr]; exact hS r
      have hqary := bl13_thm7_5_qary_carlet_feng_ac0parity_exact hcard b hord (by omega) hqdvd
        hℓ1 C_out C hdepth (fun r => Finset.le_sup (f := fun r : Fin q => (C r).size) (Finset.mem_univ r))
        hcomp
      let Ag := Finset.univ.filter (fun x : Cube n => C_out x = cfBlockIdx b ξ q (by omega) x)
      have hqaryR : (2 : ℝ) ^ ℓ * (Ag.card : ℝ) ≤
          (2 : ℝ) ^ ℓ * ((((2 ^ n - 1) / q : Nat) : ℝ) + ((ℓ ^ h : Nat) + 1) * (Nat.choose n (n / 2) : ℝ)) +
          (q : ℝ) * (Smax : ℝ) * (2 : ℝ) ^ n := by exact_mod_cast hqary
      have h2ℓ_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
      have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      have hdiv := div_le_div_of_nonneg_right hqaryR (le_of_lt (mul_pos h2ℓ_pos h2n_pos))
      have hL : (2 : ℝ) ^ ℓ * (Ag.card : ℝ) / ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ n) =
          (Ag.card : ℝ) / (2 : ℝ) ^ n := by rw [mul_div_mul_left _ _ (ne_of_gt h2ℓ_pos)]
      have hR : ((2 : ℝ) ^ ℓ * ((((2 ^ n - 1) / q : Nat) : ℝ) +
          ((ℓ ^ h : Nat) + 1) * (Nat.choose n (n / 2) : ℝ)) +
          (q : ℝ) * (Smax : ℝ) * (2 : ℝ) ^ n) / ((2 : ℝ) ^ ℓ * (2 : ℝ) ^ n) =
          (((2 ^ n - 1) / q : Nat) : ℝ) / (2 : ℝ) ^ n +
          (((ℓ ^ h : Nat) : ℝ) + 1) * ((Nat.choose n (n / 2) : ℝ) / (2 : ℝ) ^ n) +
          (q : ℝ) * (Smax : ℝ) / (2 : ℝ) ^ ℓ := by
        rw [add_div, mul_div_mul_left _ _ (ne_of_gt h2ℓ_pos), add_div, mul_div_assoc,
          mul_div_mul_right _ _ (ne_of_gt h2n_pos)]
      rw [hL, hR] at hdiv
      have hq_le : (((2 ^ n - 1) / q : Nat) : ℝ) / (2 : ℝ) ^ n ≤ 1 / (q : ℝ) := by
        have hqt : q * ((2 ^ n - 1) / q) ≤ 2 ^ n := le_trans (Nat.mul_div_le _ _) (Nat.sub_le _ 1)
        have hqtR : (q : ℝ) * (((2 ^ n - 1) / q : Nat) : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast hqt
        rw [div_le_div_iff₀ h2n_pos (by positivity : (0 : ℝ) < (q : ℝ)), one_mul]
        linarith
      have hcb_le : (((ℓ ^ h : Nat) : ℝ) + 1) * ((Nat.choose n (n / 2) : ℝ) / (2 : ℝ) ^ n) ≤ δ / 3 := by
        have h1 := mul_le_mul_of_nonneg_left (central_binom_div_pow_le_inv_sqrt n)
          (by positivity : (0 : ℝ) ≤ ((ℓ ^ h : Nat) : ℝ) + 1)
        have h2 : (((ℓ ^ h : Nat) : ℝ) + 1) * (1 / Real.sqrt ((n : ℝ) + 1)) =
            ((((ℓ * 1) ^ h : Nat) : ℝ) + 1) / Real.sqrt ((n : ℝ) + 1) := by simp [div_eq_mul_inv]
        linarith
      have hS_le : (q : ℝ) * (Smax : ℝ) / (2 : ℝ) ^ ℓ ≤ δ / 3 := hS_δ Smax hSmax_le
      change (Ag.card : ℝ) / (2 : ℝ) ^ n ≤ 1 / (q : ℝ) + δ
      linarith

end PNP.BL13CarletFengAndAC0ParityLBTheorem
