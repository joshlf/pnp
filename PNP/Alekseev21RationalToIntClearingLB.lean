/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Alekseev21ExtPCRadicalCore

/-!
# Rational-to-Integer Clearing, Cramer Re-Parametrization, & `Ext-PC_ℚ^sqrt` Lower Bounds

This module proves Yaroslav Alekseev's rational lower bounds (*CCC 2021*, LIPIcs Vol. 200,
Art. 21, pp. 21:1–21:18, https://doi.org/10.4230/LIPIcs.CCC.2021.21 ) — **Theorem 11**
(`Ext-PC_ℚ^sqrt` exponential bit-size lower bound on `BVP_n`) and **Theorem 22** (`Ext-PC_ℚ`
without square root cannot efficiently derive `BVP_n` from `BVP_n^2`) — with complete,
self-contained repairs to every subtle detail in the published text:

1. **Unused-Extension Zeroing (`Section 1`):**
   - Zeros every extension definition `Q_k := 0` whose axiom `y_k - Q_k` is never invoked in a
     derivation (`zeroUnusedExtDeriv`), preserving all derived lines and bit-sizes verbatim while
     guaranteeing every prime dividing `ratPolyDenProd (Q_k)` already divides `ratPolyDenProd R_l`
     for some proof line `R_l` (`zeroUnused_extDef_denProd_dvd_line`).

2. **Cramer `2×2`-Minor Canonical Re-Parametrization (`Section 2`):**
   - For arbitrary `P, Q, R ∈ ℚ[X]` with `R = α P + β Q`, constructs canonical rational scalars
     `α', β'` with `R = α' P + β' Q` whose numerator/denominator bit-sizes are bounded directly
     by `ratPolyBitSize P + ratPolyBitSize Q + ratPolyBitSize R` (`cramer_linComb_reparam`), and
     lifts this to any rational `ExtPCDeriv` (`cramerReparamDeriv`) without changing any derived
     line. This resolves uncharged linear-combination scalars in Alekseev Def. 5 vs. Thm. 11 and
     also serves the `Res-Lin` `linMerge` simulations in Theorems 17 and 19.

3. **Scaling Isomorphism `Φ` (Claim 12) & Linear-Length `D_r` Clearing Compiler (`Sections 3–5`):**
   - Constructs scaling factors `T_j` supported strictly on primes dividing line denominators,
     clears denominators of `Q_j(x, y'/T)` via `MvPolynomial.aeval` (`scaleHom`), and compiles any
     rational derivation (preserving `allowSqrt : Bool`) into an integer `Ext-PC_ℤ` derivation of
     length `≤ 2 * s` via per-line multipliers `D_r`, handling arbitrary non-square `D_k` at `.sqrt`
     steps via `scale_sq = D_k * (M')^2` (`ratToInt_extPC_clearing`).

4. **Alekseev Theorem 11 & Theorem 22 (`Section 6`):**
   - **`alekseev21_thm11_extPCRat_sqrt_bvp_lb`:** For EVERY `n ≥ 1` and EVERY `Ext-PC_ℚ^sqrt`
     refutation `π` of `BVP_n`, proves BOTH `2 ^ (n - 1) ≤ π.ratSizeFull` (charged scalars) AND
     `2 ^ (n - 1) ≤ 5 * π.ratSizeLines ^ 2` (uncharged line-only size, `2 ^ ((n - 1) / 2) ≤ 3 * Size_lines`).
   - **`alekseev21_thm22_extPCRat_noSqrt_bvpSq_to_bvp_lb` & `bvpSq_to_bvp_sqrt_two_step_deriv`:**
     Proves EVERY square-root-free `Ext-PC_ℚ` derivation of `BVP_n` from `(BVP_n)^2` obeys
     `2 ^ (n - 1) ≤ π.ratSizeFull` and `2 ^ (n - 1) ≤ 5 * π.ratSizeLines ^ 2`, contrasted against
     an explicit `2`-step `Ext-PC_ℚ^sqrt` derivation using `.sqrt`.

## References

- Yaroslav Alekseev (2021), *A Lower Bound for Polynomial Calculus with Extension Rule*,
  Proc. 36th CCC, LIPIcs Vol. 200, Art. 21, pp. 21:1–21:18,
  https://doi.org/10.4230/LIPIcs.CCC.2021.21 .
-/

set_option autoImplicit false

namespace PNP.Alekseev21RationalToIntClearingLB

open scoped BigOperators
open PNP.Alekseev21ExtPCRadicalCore

/-! ## Section 1: Unused-Extension Zeroing & Line/Scalar Denominator Products -/

/-- Replace every extension definition `Q_k` not invoked by `.extAxiom k` in `steps` with `0`. -/
noncomputable def zeroUnusedExtDefs {R : Type} [CommRing R] {n m : Nat}
    (extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) R) (steps : List (ExtPCStep R n m)) :
    Fin m → MvPolynomial (Fin n ⊕ Fin m) R :=
  fun k => by
    classical
    exact if ExtPCStep.extAxiom k ∈ steps then extDefs k else 0

/-- Zeroing unused extension definitions preserves acyclicity. -/
theorem zeroUnusedExtDefs_acyclic {R : Type} [CommRing R] {n m : Nat}
    {extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) R} (hacyc : ExtDefsAcyclic extDefs)
    (steps : List (ExtPCStep R n m)) :
    ExtDefsAcyclic (zeroUnusedExtDefs extDefs steps) := by
  classical
  intro j k hk
  unfold zeroUnusedExtDefs at hk
  by_cases hmem : ExtPCStep.extAxiom j ∈ steps
  · simp only [hmem, ↓reduceIte] at hk
    exact hacyc j k hk
  · simp only [hmem, ↓reduceIte] at hk
    have h0 : (0 : MvPolynomial (Fin n ⊕ Fin m) R).vars = ∅ := by
      rw [← map_zero MvPolynomial.C]; exact MvPolynomial.vars_C
    rw [h0] at hk
    exact absurd hk (Finset.notMem_empty _)

/-- Helper: `extPCRun` and `extPCStepsValid` depend on `extDefs` only at invoked `.extAxiom k`. -/
private theorem extPCRun_valid_zeroUnused {R : Type} [CommRing R] {allowSqrt : Bool} {n m : Nat}
    (axioms : List (MvPolynomial (Fin n) R))
    (extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) R)
    (allSteps : List (ExtPCStep R n m)) :
    ∀ (steps : List (ExtPCStep R n m)) (acc : List (MvPolynomial (Fin n ⊕ Fin m) R)),
      (∀ s ∈ steps, s ∈ allSteps) →
      extPCRun axioms (zeroUnusedExtDefs extDefs allSteps) acc steps =
        extPCRun axioms extDefs acc steps ∧
      (extPCStepsValid allowSqrt axioms (zeroUnusedExtDefs extDefs allSteps) acc steps ↔
        extPCStepsValid allowSqrt axioms extDefs acc steps) := by
  classical
  intro steps
  induction steps with
  | nil => intro acc _; exact ⟨rfl, Iff.rfl⟩
  | cons s ss ih =>
      intro acc hsub
      have hs_mem : s ∈ allSteps := hsub s List.mem_cons_self
      have hss_sub : ∀ t ∈ ss, t ∈ allSteps := fun t ht => hsub t (List.mem_cons_of_mem _ ht)
      have heval : extPCEvalStep axioms (zeroUnusedExtDefs extDefs allSteps) acc s =
          extPCEvalStep axioms extDefs acc s := by
        cases s with
        | origAxiom j => rfl
        | extAxiom k =>
            unfold extPCEvalStep extAxiomPoly zeroUnusedExtDefs
            simp only [hs_mem, ↓reduceIte]
        | linComb j k α β => rfl
        | mulVar v k => rfl
        | sqrt k p => rfl
      have hih := ih (acc ++ [extPCEvalStep axioms extDefs acc s]) hss_sub
      constructor
      · dsimp only [extPCRun]
        rw [heval]
        exact hih.1
      · dsimp only [extPCStepsValid]
        rw [heval]
        exact and_congr Iff.rfl hih.2

/-- Clean derivation obtained by zeroing all unused extension definitions in `π`. -/
noncomputable def zeroUnusedExtDeriv {R : Type} [CommRing R] {allowSqrt : Bool} {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {target : MvPolynomial (Fin n) R}
    (π : ExtPCDeriv R allowSqrt axioms target) : ExtPCDeriv R allowSqrt axioms target where
  numExt := π.numExt
  extDefs := zeroUnusedExtDefs π.extDefs π.steps
  extAcyclic := zeroUnusedExtDefs_acyclic π.extAcyclic π.steps
  steps := π.steps
  valid :=
    ((extPCRun_valid_zeroUnused (allowSqrt := allowSqrt) axioms π.extDefs π.steps π.steps []
      fun _ h => h).2).mpr π.valid
  last_eq := by
    rw [(extPCRun_valid_zeroUnused (allowSqrt := allowSqrt) axioms π.extDefs π.steps π.steps []
      fun _ h => h).1]
    exact π.last_eq

/-- Zeroing unused extensions preserves all derived lines verbatim. -/
theorem zeroUnusedExtDeriv_lines {R : Type} [CommRing R] {allowSqrt : Bool} {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} {target : MvPolynomial (Fin n) R}
    (π : ExtPCDeriv R allowSqrt axioms target) :
    (zeroUnusedExtDeriv π).lines = π.lines :=
  (extPCRun_valid_zeroUnused (allowSqrt := allowSqrt) axioms π.extDefs π.steps π.steps []
    fun _ h => h).1

/-- Helper: every step's evaluated polynomial appears in `extPCRun`. -/
private theorem mem_extPCRun_of_mem_steps_extAxiom {R : Type} [CommRing R] {n m : Nat}
    (axioms : List (MvPolynomial (Fin n) R))
    (extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) R)
    (k : Fin m) :
    ∀ (steps : List (ExtPCStep R n m)) (acc : List (MvPolynomial (Fin n ⊕ Fin m) R)),
      ExtPCStep.extAxiom k ∈ steps →
      extAxiomPoly extDefs k ∈ extPCRun axioms extDefs acc steps := by
  have hmem_acc : ∀ (steps : List (ExtPCStep R n m)) (acc : List (MvPolynomial (Fin n ⊕ Fin m) R))
      (g : MvPolynomial (Fin n ⊕ Fin m) R),
      g ∈ acc → g ∈ extPCRun axioms extDefs acc steps := by
    intro steps
    induction steps with
    | nil => intro acc g hg; exact hg
    | cons s ss ih =>
        intro acc g hg
        exact ih _ g (List.mem_append_left _ hg)
  intro steps
  induction steps with
  | nil => intro _ h; cases h
  | cons s ss ih =>
      intro acc hmem
      rcases List.mem_cons.mp hmem with rfl | hrest
      · dsimp only [extPCRun]
        exact hmem_acc ss _ _ (List.mem_append_right _ List.mem_cons_self)
      · exact ih _ hrest

/-- For any acyclic `extDefs`, `ratPolyDenProd (extDefs k) ∣ ratPolyDenProd (y_k - extDefs k)`. -/
theorem ratPolyDenProd_extDef_dvd_extAxiom {n m : Nat}
    {extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) ℚ} (hacyc : ExtDefsAcyclic extDefs)
    (k : Fin m) :
    ratPolyDenProd (extDefs k) ∣ ratPolyDenProd (extAxiomPoly extDefs k) := by
  classical
  have hnot_var : Sum.inr k ∉ (extDefs k).vars := fun hv => Nat.lt_irrefl k.val (hacyc k k hv)
  have hsub : (extDefs k).support ⊆ (extAxiomPoly extDefs k).support := by
    intro μ hμ
    have hcoeff_ne : (extDefs k).coeff μ ≠ 0 := MvPolynomial.mem_support_iff.mp hμ
    have hμ_ne : μ ≠ Finsupp.single (Sum.inr k) 1 := by
      intro heq
      apply hnot_var
      rw [MvPolynomial.mem_vars_iff_mem_support]
      refine ⟨μ, hμ, ?_⟩
      rw [heq, Finsupp.mem_support_iff, Finsupp.single_eq_same]
      exact one_ne_zero
    rw [MvPolynomial.mem_support_iff]
    unfold extAxiomPoly
    rw [MvPolynomial.coeff_sub, MvPolynomial.X, MvPolynomial.coeff_monomial,
      ite_eq_right_iff.mpr (fun h => absurd h.symm hμ_ne), zero_sub, neg_ne_zero]
    exact hcoeff_ne
  have hden_eq : ∀ μ ∈ (extDefs k).support,
      ((extAxiomPoly extDefs k).coeff μ).den = ((extDefs k).coeff μ).den := by
    intro μ hμ
    have hμ_ne : μ ≠ Finsupp.single (Sum.inr k) 1 := by
      intro heq
      apply hnot_var
      rw [MvPolynomial.mem_vars_iff_mem_support]
      refine ⟨μ, hμ, ?_⟩
      rw [heq, Finsupp.mem_support_iff, Finsupp.single_eq_same]
      exact one_ne_zero
    unfold extAxiomPoly
    rw [MvPolynomial.coeff_sub, MvPolynomial.X, MvPolynomial.coeff_monomial,
      ite_eq_right_iff.mpr (fun h => absurd h.symm hμ_ne), zero_sub, Rat.den_neg_eq_den]
  unfold ratPolyDenProd
  have hprod_eq : ∏ μ ∈ (extDefs k).support, ((extDefs k).coeff μ).den =
      ∏ μ ∈ (extDefs k).support, ((extAxiomPoly extDefs k).coeff μ).den :=
    Finset.prod_congr rfl fun μ hμ => (hden_eq μ hμ).symm
  rw [hprod_eq]
  exact Finset.prod_dvd_prod_of_subset _ _ _ hsub

/-- Product of `ratPolyDenProd` over all derived lines of a rational `ExtPCDeriv`. -/
noncomputable def lineDenProd {allowSqrt : Bool} {n : Nat}
    {axioms : List (MvPolynomial (Fin n) ℚ)} {target : MvPolynomial (Fin n) ℚ}
    (π : ExtPCDeriv ℚ allowSqrt axioms target) : Nat :=
  (π.lines.map ratPolyDenProd).prod

/-- Scalar denominator product of a single rational `ExtPCStep`. -/
def ratStepScalarDenProd {n m : Nat} : ExtPCStep ℚ n m → Nat
  | .linComb _ _ α β => α.den * β.den
  | _ => 1

/-- Product of all `linComb` scalar denominators in a rational `ExtPCDeriv`. -/
def scalarDenProd {allowSqrt : Bool} {n : Nat}
    {axioms : List (MvPolynomial (Fin n) ℚ)} {target : MvPolynomial (Fin n) ℚ}
    (π : ExtPCDeriv ℚ allowSqrt axioms target) : Nat :=
  (π.steps.map ratStepScalarDenProd).prod

/-- Every line denominator product divides `lineDenProd π`. -/
theorem ratPolyDenProd_dvd_lineDenProd {allowSqrt : Bool} {n : Nat}
    {axioms : List (MvPolynomial (Fin n) ℚ)} {target : MvPolynomial (Fin n) ℚ}
    (π : ExtPCDeriv ℚ allowSqrt axioms target) {R : MvPolynomial (Fin n ⊕ Fin π.numExt) ℚ}
    (hR : R ∈ π.lines) : ratPolyDenProd R ∣ lineDenProd π :=
  List.dvd_prod (List.mem_map_of_mem hR)

/-- `lineDenProd π` is strictly positive. -/
theorem lineDenProd_pos {allowSqrt : Bool} {n : Nat}
    {axioms : List (MvPolynomial (Fin n) ℚ)} {target : MvPolynomial (Fin n) ℚ}
    (π : ExtPCDeriv ℚ allowSqrt axioms target) : 0 < lineDenProd π := by
  unfold lineDenProd
  have haux : ∀ l : List (MvPolynomial (Fin n ⊕ Fin π.numExt) ℚ), 0 < (l.map ratPolyDenProd).prod := by
    intro l
    induction l with
    | nil => simp
    | cons a tl ih =>
        simp only [List.map_cons, List.prod_cons]
        exact Nat.mul_pos (ratPolyDenProd_pos a) ih
  exact haux π.lines

/-- `scalarDenProd π` is strictly positive. -/
theorem scalarDenProd_pos {allowSqrt : Bool} {n : Nat}
    {axioms : List (MvPolynomial (Fin n) ℚ)} {target : MvPolynomial (Fin n) ℚ}
    (π : ExtPCDeriv ℚ allowSqrt axioms target) : 0 < scalarDenProd π := by
  unfold scalarDenProd
  have haux : ∀ l : List (ExtPCStep ℚ n π.numExt), 0 < (l.map ratStepScalarDenProd).prod := by
    intro l
    induction l with
    | nil => simp
    | cons s ss ih =>
        simp only [List.map_cons, List.prod_cons]
        apply Nat.mul_pos _ ih
        cases s with
        | linComb _ _ α β => exact Nat.mul_pos α.den_pos β.den_pos
        | _ => exact Nat.one_pos
  exact haux π.steps

/-- After zeroing unused extensions, every extension definition's denominator product divides
`lineDenProd π` (with `1 ∣ lineDenProd π` for unused extensions). -/
theorem zeroUnused_extDef_denProd_dvd_lineDenProd {allowSqrt : Bool} {n : Nat}
    {axioms : List (MvPolynomial (Fin n) ℚ)} {target : MvPolynomial (Fin n) ℚ}
    (π : ExtPCDeriv ℚ allowSqrt axioms target) (k : Fin π.numExt) :
    ratPolyDenProd ((zeroUnusedExtDeriv π).extDefs k) ∣ lineDenProd (zeroUnusedExtDeriv π) := by
  classical
  change ratPolyDenProd (zeroUnusedExtDefs π.extDefs π.steps k) ∣ lineDenProd (zeroUnusedExtDeriv π)
  unfold zeroUnusedExtDefs
  by_cases hmem : ExtPCStep.extAxiom k ∈ π.steps
  · simp only [hmem, ↓reduceIte]
    have hax_mem : extAxiomPoly (zeroUnusedExtDeriv π).extDefs k ∈ (zeroUnusedExtDeriv π).lines :=
      mem_extPCRun_of_mem_steps_extAxiom axioms (zeroUnusedExtDeriv π).extDefs k π.steps [] hmem
    have hax_eq : extAxiomPoly (zeroUnusedExtDeriv π).extDefs k = extAxiomPoly π.extDefs k := by
      unfold extAxiomPoly zeroUnusedExtDeriv zeroUnusedExtDefs
      simp only [hmem, ↓reduceIte]
    rw [hax_eq] at hax_mem
    exact dvd_trans (ratPolyDenProd_extDef_dvd_extAxiom π.extAcyclic k)
      (ratPolyDenProd_dvd_lineDenProd (zeroUnusedExtDeriv π) hax_mem)
  · simp only [hmem, ↓reduceIte, ratPolyDenProd_zero]
    exact one_dvd _

/-- `lineDenProd π ≤ 2 ^ π.ratSizeLines`. -/
theorem lineDenProd_le_two_pow_ratSizeLines {allowSqrt : Bool} {n : Nat}
    {axioms : List (MvPolynomial (Fin n) ℚ)} {target : MvPolynomial (Fin n) ℚ}
    (π : ExtPCDeriv ℚ allowSqrt axioms target) :
    lineDenProd π ≤ 2 ^ π.ratSizeLines := by
  unfold lineDenProd ExtPCDeriv.ratSizeLines
  have haux : ∀ l : List (MvPolynomial (Fin n ⊕ Fin π.numExt) ℚ),
      (l.map ratPolyDenProd).prod ≤ 2 ^ (l.map ratPolyBitSize).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a tl ih =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
        exact Nat.mul_le_mul (ratPolyDenProd_le_two_pow a) ih
  exact haux π.lines

/-- For a rational refutation ending in `C M` (`M ≠ 0`),
`M.num.natAbs * lineDenProd π ≤ 2 ^ π.ratSizeLines` (strictly `<` in fact). -/
theorem num_mul_lineDenProd_le_two_pow_ratSizeLines {allowSqrt : Bool} {n : Nat}
    {axioms : List (MvPolynomial (Fin n) ℚ)} (π : ExtPCRefutation ℚ allowSqrt axioms) :
    π.finalConst.num.natAbs * lineDenProd π.deriv ≤ 2 ^ π.ratSizeLines := by
  have hlast : π.deriv.lines.getLast? =
      some (MvPolynomial.C π.finalConst : MvPolynomial (Fin n ⊕ Fin π.deriv.numExt) ℚ) := by
    simpa [ExtPCDeriv.lines] using π.deriv.last_eq
  have haux : ∀ (l : List (MvPolynomial (Fin n ⊕ Fin π.deriv.numExt) ℚ)),
      l.getLast? = some (MvPolynomial.C π.finalConst) →
      π.finalConst.num.natAbs * (l.map ratPolyDenProd).prod ≤ 2 ^ (l.map ratPolyBitSize).sum := by
    intro l
    induction l with
    | nil => intro h; simp at h
    | cons a tl ih =>
        cases tl with
        | nil =>
            intro h
            simp only [List.getLast?_singleton, Option.some.injEq] at h
            subst h
            simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
              List.sum_cons, List.sum_nil, add_zero]
            exact Nat.le_of_lt (rat_num_mul_denProd_C_lt_two_pow π.finalConst_ne_zero)
        | cons b tl' =>
            intro h
            have htl : (b :: tl').getLast? = some (MvPolynomial.C π.finalConst) := by
              simpa using h
            have hih := ih htl
            have h1 : ((a :: b :: tl').map ratPolyDenProd).prod =
                ratPolyDenProd a * ((b :: tl').map ratPolyDenProd).prod := rfl
            have h2 : ((a :: b :: tl').map ratPolyBitSize).sum =
                ratPolyBitSize a + ((b :: tl').map ratPolyBitSize).sum := rfl
            rw [h1, h2, pow_add]
            calc
              π.finalConst.num.natAbs * (ratPolyDenProd a * ((b :: tl').map ratPolyDenProd).prod)
                = ratPolyDenProd a * (π.finalConst.num.natAbs * ((b :: tl').map ratPolyDenProd).prod) := by
                    ring
              _ ≤ 2 ^ ratPolyBitSize a * 2 ^ ((b :: tl').map ratPolyBitSize).sum :=
                    Nat.mul_le_mul (ratPolyDenProd_le_two_pow a) hih
  exact haux π.deriv.lines hlast

/-- `scalarDenProd π ≤ 2 ^ (π.steps.map ratStepScalarSize).sum`. -/
theorem scalarDenProd_le_two_pow_scalarSize {allowSqrt : Bool} {n : Nat}
    {axioms : List (MvPolynomial (Fin n) ℚ)} {target : MvPolynomial (Fin n) ℚ}
    (π : ExtPCDeriv ℚ allowSqrt axioms target) :
    scalarDenProd π ≤ 2 ^ (π.steps.map ratStepScalarSize).sum := by
  unfold scalarDenProd
  have haux : ∀ l : List (ExtPCStep ℚ n π.numExt),
      (l.map ratStepScalarDenProd).prod ≤ 2 ^ (l.map ratStepScalarSize).sum := by
    intro l
    induction l with
    | nil => simp
    | cons s ss ih =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons, pow_add]
        apply Nat.mul_le_mul _ ih
        cases s with
        | linComb _ _ α β =>
            dsimp only [ratStepScalarDenProd, ratStepScalarSize]
            rw [pow_add]
            exact Nat.mul_le_mul (Nat.le_of_lt (rat_den_lt_two_pow_ratBitSize α))
              (Nat.le_of_lt (rat_den_lt_two_pow_ratBitSize β))
        | _ => simp [ratStepScalarDenProd, ratStepScalarSize]
  exact haux π.steps

/-! ## Section 2: Cramer `2×2`-Minor Canonical Re-Parametrization -/

/-- Helper bounding a single `2×2` Cramer rational quotient `(c₁ b₂ - c₂ b₁) / (a₁ b₂ - a₂ b₁)`
evaluated at two distinct monomials `m₁ ≠ m₂`. -/
private theorem cramer_quot_bounds {σ : Type} {P Q R : MvPolynomial σ ℚ}
    {m₁ m₂ : σ →₀ Nat} (hne : m₁ ≠ m₂) {q : ℚ}
    (hdet : P.coeff m₁ * Q.coeff m₂ - P.coeff m₂ * Q.coeff m₁ ≠ 0)
    (hq : q = (R.coeff m₁ * Q.coeff m₂ - R.coeff m₂ * Q.coeff m₁) /
      (P.coeff m₁ * Q.coeff m₂ - P.coeff m₂ * Q.coeff m₁)) :
    q.num.natAbs ≤ 2 ^ (ratPolyBitSize P + ratPolyBitSize Q + ratPolyBitSize R + 1) ∧
    q.den ≤ 2 ^ (ratPolyBitSize P + ratPolyBitSize Q + ratPolyBitSize R + 1) ∧
    ratBitSize q ≤ 2 * (ratPolyBitSize P + ratPolyBitSize Q + ratPolyBitSize R) + 4 := by
  set a₁ := P.coeff m₁; set a₂ := P.coeff m₂
  set b₁ := Q.coeff m₁; set b₂ := Q.coeff m₂
  set c₁ := R.coeff m₁; set c₂ := R.coeff m₂
  let N : ℤ := (c₁.num * (c₂.den : ℤ) * b₂.num * (b₁.den : ℤ) -
    c₂.num * (c₁.den : ℤ) * b₁.num * (b₂.den : ℤ)) * ((a₁.den : ℤ) * (a₂.den : ℤ))
  let D : ℤ := (a₁.num * (a₂.den : ℤ) * b₂.num * (b₁.den : ℤ) -
    a₂.num * (a₁.den : ℤ) * b₁.num * (b₂.den : ℤ)) * ((c₁.den : ℤ) * (c₂.den : ℤ))
  have ha1d : (a₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a₁.den_nz
  have ha2d : (a₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a₂.den_nz
  have hb1d : (b₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b₁.den_nz
  have hb2d : (b₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b₂.den_nz
  have hc1d : (c₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c₁.den_nz
  have hc2d : (c₂.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr c₂.den_nz
  have ha1_mul : a₁ * (a₁.den : ℚ) = (a₁.num : ℚ) := by
    have h := div_mul_cancel₀ (a₁.num : ℚ) ha1d; rwa [Rat.num_div_den] at h
  have ha2_mul : a₂ * (a₂.den : ℚ) = (a₂.num : ℚ) := by
    have h := div_mul_cancel₀ (a₂.num : ℚ) ha2d; rwa [Rat.num_div_den] at h
  have hb1_mul : b₁ * (b₁.den : ℚ) = (b₁.num : ℚ) := by
    have h := div_mul_cancel₀ (b₁.num : ℚ) hb1d; rwa [Rat.num_div_den] at h
  have hb2_mul : b₂ * (b₂.den : ℚ) = (b₂.num : ℚ) := by
    have h := div_mul_cancel₀ (b₂.num : ℚ) hb2d; rwa [Rat.num_div_den] at h
  have hc1_mul : c₁ * (c₁.den : ℚ) = (c₁.num : ℚ) := by
    have h := div_mul_cancel₀ (c₁.num : ℚ) hc1d; rwa [Rat.num_div_den] at h
  have hc2_mul : c₂ * (c₂.den : ℚ) = (c₂.num : ℚ) := by
    have h := div_mul_cancel₀ (c₂.num : ℚ) hc2d; rwa [Rat.num_div_den] at h
  have hD_eq : (D : ℚ) = (a₁ * b₂ - a₂ * b₁) *
      ((a₁.den : ℚ) * (a₂.den : ℚ) * (b₁.den : ℚ) * (b₂.den : ℚ) * (c₁.den : ℚ) * (c₂.den : ℚ)) := by
    dsimp only [D]
    push_cast
    rw [← ha1_mul, ← ha2_mul, ← hb1_mul, ← hb2_mul]
    ring
  have hN_eq : (N : ℚ) = (c₁ * b₂ - c₂ * b₁) *
      ((a₁.den : ℚ) * (a₂.den : ℚ) * (b₁.den : ℚ) * (b₂.den : ℚ) * (c₁.den : ℚ) * (c₂.den : ℚ)) := by
    dsimp only [N]
    push_cast
    rw [← hc1_mul, ← hc2_mul, ← hb1_mul, ← hb2_mul]
    ring
  have hden_prod_ne : ((a₁.den : ℚ) * (a₂.den : ℚ) * (b₁.den : ℚ) * (b₂.den : ℚ) *
      (c₁.den : ℚ) * (c₂.den : ℚ)) ≠ 0 := by
    positivity
  have hDQ_ne : (D : ℚ) ≠ 0 := by
    rw [hD_eq]
    exact mul_ne_zero hdet hden_prod_ne
  have hD_ne : D ≠ 0 := by
    intro h0; apply hDQ_ne; simp [h0]
  have hq_div : q = (N : ℚ) / (D : ℚ) := by
    rw [hq, hN_eq, hD_eq, mul_div_mul_right _ _ hden_prod_ne]
  have hb := rat_div_bounds hD_ne hq_div
  have hS_P := effRatBitSize_pair_le_ratPolyBitSize P hne
  have hS_Q := effRatBitSize_pair_le_ratPolyBitSize Q hne
  have hS_R := effRatBitSize_pair_le_ratPolyBitSize R hne
  set S := ratPolyBitSize P + ratPolyBitSize Q + ratPolyBitSize R
  have hterm : ∀ (x₁ x₂ y₁ y₂ z₁ z₂ : Nat),
      x₁ ≤ 2 ^ effRatBitSize a₁ → x₂ ≤ 2 ^ effRatBitSize a₂ →
      y₁ ≤ 2 ^ effRatBitSize b₁ → y₂ ≤ 2 ^ effRatBitSize b₂ →
      z₁ ≤ 2 ^ effRatBitSize c₁ → z₂ ≤ 2 ^ effRatBitSize c₂ →
      x₁ * x₂ * y₁ * y₂ * z₁ * z₂ ≤ 2 ^ S := by
    intro x₁ x₂ y₁ y₂ z₁ z₂ hx1 hx2 hy1 hy2 hz1 hz2
    calc
      x₁ * x₂ * y₁ * y₂ * z₁ * z₂
        ≤ 2 ^ effRatBitSize a₁ * 2 ^ effRatBitSize a₂ * 2 ^ effRatBitSize b₁ *
            2 ^ effRatBitSize b₂ * 2 ^ effRatBitSize c₁ * 2 ^ effRatBitSize c₂ := by
          gcongr
      _ = 2 ^ ((effRatBitSize a₁ + effRatBitSize a₂) + (effRatBitSize b₁ + effRatBitSize b₂) +
            (effRatBitSize c₁ + effRatBitSize c₂)) := by
          simp only [pow_add]; ring
      _ ≤ 2 ^ S := Nat.pow_le_pow_right (by norm_num) (by dsimp only [a₁, a₂, b₁, b₂, c₁, c₂, S]; omega)
  have hN_le : N.natAbs ≤ 2 ^ (S + 1) := by
    have htri : N.natAbs ≤
        (c₁.num.natAbs * c₂.den * b₂.num.natAbs * b₁.den +
         c₂.num.natAbs * c₁.den * b₁.num.natAbs * b₂.den) * (a₁.den * a₂.den) := by
      dsimp only [N]
      rw [Int.natAbs_mul]
      apply Nat.mul_le_mul
      · calc
          (c₁.num * ↑c₂.den * b₂.num * ↑b₁.den - c₂.num * ↑c₁.den * b₁.num * ↑b₂.den).natAbs
            ≤ (c₁.num * ↑c₂.den * b₂.num * ↑b₁.den).natAbs +
              (c₂.num * ↑c₁.den * b₁.num * ↑b₂.den).natAbs := Int.natAbs_sub_le _ _
          _ = c₁.num.natAbs * c₂.den * b₂.num.natAbs * b₁.den +
              c₂.num.natAbs * c₁.den * b₁.num.natAbs * b₂.den := by
              simp [Int.natAbs_mul]
      · simp [Int.natAbs_mul]
    have ht1 : a₁.den * a₂.den * b₁.den * b₂.num.natAbs * c₁.num.natAbs * c₂.den ≤ 2 ^ S :=
      hterm _ _ _ _ _ _ (rat_bounds_le_two_pow_effRatBitSize a₁).2
        (rat_bounds_le_two_pow_effRatBitSize a₂).2 (rat_bounds_le_two_pow_effRatBitSize b₁).2
        (rat_bounds_le_two_pow_effRatBitSize b₂).1 (rat_bounds_le_two_pow_effRatBitSize c₁).1
        (rat_bounds_le_two_pow_effRatBitSize c₂).2
    have ht2 : a₁.den * a₂.den * b₁.num.natAbs * b₂.den * c₁.den * c₂.num.natAbs ≤ 2 ^ S :=
      hterm _ _ _ _ _ _ (rat_bounds_le_two_pow_effRatBitSize a₁).2
        (rat_bounds_le_two_pow_effRatBitSize a₂).2 (rat_bounds_le_two_pow_effRatBitSize b₁).1
        (rat_bounds_le_two_pow_effRatBitSize b₂).2 (rat_bounds_le_two_pow_effRatBitSize c₁).2
        (rat_bounds_le_two_pow_effRatBitSize c₂).1
    rw [pow_succ, mul_two]
    have hrearr : (c₁.num.natAbs * c₂.den * b₂.num.natAbs * b₁.den +
        c₂.num.natAbs * c₁.den * b₁.num.natAbs * b₂.den) * (a₁.den * a₂.den) =
        a₁.den * a₂.den * b₁.den * b₂.num.natAbs * c₁.num.natAbs * c₂.den +
        a₁.den * a₂.den * b₁.num.natAbs * b₂.den * c₁.den * c₂.num.natAbs := by ring
    omega
  have hD_le : D.natAbs ≤ 2 ^ (S + 1) := by
    have htri : D.natAbs ≤
        (a₁.num.natAbs * a₂.den * b₂.num.natAbs * b₁.den +
         a₂.num.natAbs * a₁.den * b₁.num.natAbs * b₂.den) * (c₁.den * c₂.den) := by
      dsimp only [D]
      rw [Int.natAbs_mul]
      apply Nat.mul_le_mul
      · calc
          (a₁.num * ↑a₂.den * b₂.num * ↑b₁.den - a₂.num * ↑a₁.den * b₁.num * ↑b₂.den).natAbs
            ≤ (a₁.num * ↑a₂.den * b₂.num * ↑b₁.den).natAbs +
              (a₂.num * ↑a₁.den * b₁.num * ↑b₂.den).natAbs := Int.natAbs_sub_le _ _
          _ = a₁.num.natAbs * a₂.den * b₂.num.natAbs * b₁.den +
              a₂.num.natAbs * a₁.den * b₁.num.natAbs * b₂.den := by
              simp [Int.natAbs_mul]
      · simp [Int.natAbs_mul]
    have ht1 : a₁.num.natAbs * a₂.den * b₁.den * b₂.num.natAbs * c₁.den * c₂.den ≤ 2 ^ S :=
      hterm _ _ _ _ _ _ (rat_bounds_le_two_pow_effRatBitSize a₁).1
        (rat_bounds_le_two_pow_effRatBitSize a₂).2 (rat_bounds_le_two_pow_effRatBitSize b₁).2
        (rat_bounds_le_two_pow_effRatBitSize b₂).1 (rat_bounds_le_two_pow_effRatBitSize c₁).2
        (rat_bounds_le_two_pow_effRatBitSize c₂).2
    have ht2 : a₁.den * a₂.num.natAbs * b₁.num.natAbs * b₂.den * c₁.den * c₂.den ≤ 2 ^ S :=
      hterm _ _ _ _ _ _ (rat_bounds_le_two_pow_effRatBitSize a₁).2
        (rat_bounds_le_two_pow_effRatBitSize a₂).1 (rat_bounds_le_two_pow_effRatBitSize b₁).1
        (rat_bounds_le_two_pow_effRatBitSize b₂).2 (rat_bounds_le_two_pow_effRatBitSize c₁).2
        (rat_bounds_le_two_pow_effRatBitSize c₂).2
    rw [pow_succ, mul_two]
    have hrearr : (a₁.num.natAbs * a₂.den * b₂.num.natAbs * b₁.den +
        a₂.num.natAbs * a₁.den * b₁.num.natAbs * b₂.den) * (c₁.den * c₂.den) =
        a₁.num.natAbs * a₂.den * b₁.den * b₂.num.natAbs * c₁.den * c₂.den +
        a₁.den * a₂.num.natAbs * b₁.num.natAbs * b₂.den * c₁.den * c₂.den := by ring
    omega
  have hnum_le : q.num.natAbs ≤ 2 ^ (S + 1) := le_trans hb.1 hN_le
  have hden_le : q.den ≤ 2 ^ (S + 1) := le_trans hb.2 hD_le
  have hlt_pow : ∀ x : Nat, x ≤ 2 ^ (S + 1) → natBitLen x ≤ S + 2 := by
    intro x hx
    apply natBitLen_le_of_lt_two_pow (by omega)
    calc
      x ≤ 2 ^ (S + 1) := hx
      _ < 2 ^ (S + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  refine ⟨hnum_le, hden_le, ?_⟩
  have h1 := hlt_pow q.num.natAbs hnum_le
  have h2 := hlt_pow q.den hden_le
  unfold ratBitSize
  omega

/-- Helper for rank-1 Cramer case (`R = c • P`, `R ≠ 0`). -/
private theorem cramer_rank1_bounds {σ : Type} {P R : MvPolynomial σ ℚ} {c : ℚ}
    (hR : R ≠ 0) (hc : MvPolynomial.C c * P = R) :
    c.num.natAbs ≤ 2 ^ (ratPolyBitSize P + ratPolyBitSize R) ∧
    c.den ≤ 2 ^ (ratPolyBitSize P + ratPolyBitSize R) ∧
    ratBitSize c ≤ 2 * (ratPolyBitSize P + ratPolyBitSize R) + 2 := by
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hR
  have hRm : R.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have hcm : c * P.coeff m = R.coeff m := by
    have h := congrArg (fun p : MvPolynomial σ ℚ => p.coeff m) hc
    simpa [MvPolynomial.coeff_C_mul] using h
  have hPm : P.coeff m ≠ 0 := fun h0 => hRm (by rw [← hcm, h0, mul_zero])
  have hc_eq : c = R.coeff m / P.coeff m := eq_div_of_mul_eq hPm hcm
  set a := P.coeff m; set b := R.coeff m
  have ha_num : a.num ≠ 0 := Rat.num_ne_zero.mpr hPm
  have hD_ne : (b.den : ℤ) * a.num ≠ 0 := mul_ne_zero (by exact_mod_cast b.den_nz) ha_num
  have hq_div : c = ((b.num * (a.den : ℤ) : ℤ) : ℚ) / (((b.den : ℤ) * a.num : ℤ) : ℚ) := by
    rw [hc_eq]
    have had : (a.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.den_nz
    have hbd : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.den_nz
    have han : (a.num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha_num
    nth_rw 1 [← Rat.num_div_den b, ← Rat.num_div_den a]
    push_cast
    field_simp [had, hbd, han]
  have hb := rat_div_bounds hD_ne hq_div
  have hSP : effRatBitSize a ≤ ratPolyBitSize P := effRatBitSize_coeff_le_ratPolyBitSize P m
  have hSR : effRatBitSize b ≤ ratPolyBitSize R := effRatBitSize_coeff_le_ratPolyBitSize R m
  have hnum_le : c.num.natAbs ≤ 2 ^ (ratPolyBitSize P + ratPolyBitSize R) := by
    calc
      c.num.natAbs ≤ (b.num * (a.den : ℤ)).natAbs := hb.1
      _ = b.num.natAbs * a.den := by simp [Int.natAbs_mul]
      _ ≤ 2 ^ effRatBitSize b * 2 ^ effRatBitSize a :=
          Nat.mul_le_mul (rat_bounds_le_two_pow_effRatBitSize b).1
            (rat_bounds_le_two_pow_effRatBitSize a).2
      _ = 2 ^ (effRatBitSize b + effRatBitSize a) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (ratPolyBitSize P + ratPolyBitSize R) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
  have hden_le : c.den ≤ 2 ^ (ratPolyBitSize P + ratPolyBitSize R) := by
    calc
      c.den ≤ ((b.den : ℤ) * a.num).natAbs := hb.2
      _ = b.den * a.num.natAbs := by simp [Int.natAbs_mul]
      _ ≤ 2 ^ effRatBitSize b * 2 ^ effRatBitSize a :=
          Nat.mul_le_mul (rat_bounds_le_two_pow_effRatBitSize b).2
            (rat_bounds_le_two_pow_effRatBitSize a).1
      _ = 2 ^ (effRatBitSize b + effRatBitSize a) := (pow_add 2 _ _).symm
      _ ≤ 2 ^ (ratPolyBitSize P + ratPolyBitSize R) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
  have h1 : natBitLen c.num.natAbs ≤ ratPolyBitSize P + ratPolyBitSize R + 1 :=
    natBitLen_le_of_lt_two_pow (by omega)
      (lt_of_le_of_lt hnum_le (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  have h2 : natBitLen c.den ≤ ratPolyBitSize P + ratPolyBitSize R + 1 :=
    natBitLen_le_of_lt_two_pow (by omega)
      (lt_of_le_of_lt hden_le (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  unfold ratBitSize
  exact ⟨hnum_le, hden_le, by omega⟩

/-- **Cramer `2×2`-Minor Canonical Re-Parametrization Lemma (`cramer_linComb_reparam`):**
Whenever `R = α P + β Q` over `ℚ[X]`, there exist canonical scalars `α', β' : ℚ` with
`R = α' P + β' Q`, zeroing to `(0, 0)` when `R = 0`, and satisfying BOTH:
1. `α'.den * β'.den ≤ 2 ^ (2 * (ratPolyBitSize P + ratPolyBitSize Q + ratPolyBitSize R) + 2)`,
2. `ratBitSize α' + ratBitSize β' ≤ 4 * (ratPolyBitSize P + ratPolyBitSize Q + ratPolyBitSize R) + 8`. -/
theorem cramer_linComb_reparam {σ : Type} (P Q R : MvPolynomial σ ℚ)
    (hcomb : ∃ α β : ℚ, MvPolynomial.C α * P + MvPolynomial.C β * Q = R) :
    ∃ α' β' : ℚ,
      MvPolynomial.C α' * P + MvPolynomial.C β' * Q = R ∧
      (R = 0 → α' = 0 ∧ β' = 0) ∧
      α'.den * β'.den ≤ 2 ^ (2 * (ratPolyBitSize P + ratPolyBitSize Q + ratPolyBitSize R) + 2) ∧
      ratBitSize α' + ratBitSize β' ≤
        4 * (ratPolyBitSize P + ratPolyBitSize Q + ratPolyBitSize R) + 8 := by
  classical
  by_cases hR : R = 0
  · refine ⟨0, 0, by simp [hR], fun _ => ⟨rfl, rfl⟩, ?_, ?_⟩
    · simp; exact Nat.one_le_pow _ _ (by norm_num)
    · simp
  · by_cases h1 : ∃ c : ℚ, MvPolynomial.C c * P = R
    · obtain ⟨c, hc⟩ := h1
      have hb := cramer_rank1_bounds hR hc
      refine ⟨c, 0, by simpa using hc, fun h0 => absurd h0 hR, ?_, ?_⟩
      · simp only [Rat.den_ofNat, mul_one]
        exact le_trans hb.2.1 (Nat.pow_le_pow_right (by norm_num) (by omega))
      · simp only [ratBitSize_zero]; omega
    · by_cases h2 : ∃ c : ℚ, MvPolynomial.C c * Q = R
      · obtain ⟨c, hc⟩ := h2
        have hb := cramer_rank1_bounds hR hc
        refine ⟨0, c, by simpa using hc, fun h0 => absurd h0 hR, ?_, ?_⟩
        · simp only [Rat.den_ofNat, one_mul]
          exact le_trans hb.2.1 (Nat.pow_le_pow_right (by norm_num) (by omega))
        · simp only [ratBitSize_zero]; omega
      · obtain ⟨α, β, hαβ⟩ := hcomb
        have hP : P ≠ 0 := by
          intro hP0; apply h2; exact ⟨β, by simpa [hP0] using hαβ⟩
        obtain ⟨m₁, hm₁⟩ := MvPolynomial.support_nonempty.mpr hP
        have ha₁ : P.coeff m₁ ≠ 0 := MvPolynomial.mem_support_iff.mp hm₁
        let ratio : ℚ := Q.coeff m₁ / P.coeff m₁
        let T := Q - MvPolynomial.C ratio * P
        have hT : T ≠ 0 := by
          intro hT0
          have hQP : Q = MvPolynomial.C ratio * P := sub_eq_zero.mp hT0
          apply h1
          refine ⟨α + β * ratio, ?_⟩
          rw [← hαβ, hQP, map_add, map_mul]
          ring
        obtain ⟨m₂, hm₂⟩ := MvPolynomial.support_nonempty.mpr hT
        have hTm₂ : T.coeff m₂ ≠ 0 := MvPolynomial.mem_support_iff.mp hm₂
        have hTm₁ : T.coeff m₁ = 0 := by
          dsimp only [T, ratio]
          rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, div_mul_cancel₀ _ ha₁, sub_self]
        have hne : m₁ ≠ m₂ := fun heq => hTm₂ (heq ▸ hTm₁)
        have hdet : P.coeff m₁ * Q.coeff m₂ - P.coeff m₂ * Q.coeff m₁ ≠ 0 := by
          have heq : P.coeff m₁ * T.coeff m₂ = P.coeff m₁ * Q.coeff m₂ - P.coeff m₂ * Q.coeff m₁ := by
            dsimp only [T, ratio]
            rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul]
            field_simp [ha₁]
          rw [← heq]
          exact mul_ne_zero ha₁ hTm₂
        have heq1 : α * P.coeff m₁ + β * Q.coeff m₁ = R.coeff m₁ := by
          have h := congrArg (fun p : MvPolynomial σ ℚ => p.coeff m₁) hαβ
          simpa [AddMonoidAlgebra.coeff_add, MvPolynomial.coeff_C_mul] using h
        have heq2 : α * P.coeff m₂ + β * Q.coeff m₂ = R.coeff m₂ := by
          have h := congrArg (fun p : MvPolynomial σ ℚ => p.coeff m₂) hαβ
          simpa [AddMonoidAlgebra.coeff_add, MvPolynomial.coeff_C_mul] using h
        have hα_eq : α = (R.coeff m₁ * Q.coeff m₂ - R.coeff m₂ * Q.coeff m₁) /
            (P.coeff m₁ * Q.coeff m₂ - P.coeff m₂ * Q.coeff m₁) := by
          apply eq_div_of_mul_eq hdet
          calc
            α * (P.coeff m₁ * Q.coeff m₂ - P.coeff m₂ * Q.coeff m₁)
              = (α * P.coeff m₁ + β * Q.coeff m₁) * Q.coeff m₂ -
                (α * P.coeff m₂ + β * Q.coeff m₂) * Q.coeff m₁ := by ring
            _ = R.coeff m₁ * Q.coeff m₂ - R.coeff m₂ * Q.coeff m₁ := by rw [heq1, heq2]
        have hdet_swap : Q.coeff m₁ * P.coeff m₂ - Q.coeff m₂ * P.coeff m₁ ≠ 0 := by
          intro h0; apply hdet; linarith
        have hβ_eq : β = (R.coeff m₁ * P.coeff m₂ - R.coeff m₂ * P.coeff m₁) /
            (Q.coeff m₁ * P.coeff m₂ - Q.coeff m₂ * P.coeff m₁) := by
          apply eq_div_of_mul_eq hdet_swap
          calc
            β * (Q.coeff m₁ * P.coeff m₂ - Q.coeff m₂ * P.coeff m₁)
              = (α * P.coeff m₁ + β * Q.coeff m₁) * P.coeff m₂ -
                (α * P.coeff m₂ + β * Q.coeff m₂) * P.coeff m₁ := by ring
            _ = R.coeff m₁ * P.coeff m₂ - R.coeff m₂ * P.coeff m₁ := by rw [heq1, heq2]
        have hbα := cramer_quot_bounds hne hdet hα_eq
        have hbβ := cramer_quot_bounds hne hdet_swap hβ_eq
        refine ⟨α, β, hαβ, fun h0 => absurd h0 hR, ?_, ?_⟩
        · calc
            α.den * β.den
              ≤ 2 ^ (ratPolyBitSize P + ratPolyBitSize Q + ratPolyBitSize R + 1) *
                  2 ^ (ratPolyBitSize Q + ratPolyBitSize P + ratPolyBitSize R + 1) :=
                  Nat.mul_le_mul hbα.2.1 hbβ.2.1
            _ = 2 ^ (2 * (ratPolyBitSize P + ratPolyBitSize Q + ratPolyBitSize R) + 2) := by
                  rw [← pow_add]; congr 1; omega
        · omega

-- Count of nonzero polynomials in a list, using `Classical.propDecidable`.
private noncomputable def countNonzeroPolys {σ : Type} (l : List (MvPolynomial σ ℚ)) : Nat := by
  classical
  exact l.countP (fun p => decide (p ≠ 0))

-- Re-parametrize a list of rational `ExtPCStep`s via `cramer_linComb_reparam`, keeping every
-- derived polynomial line identical while bounding all `linComb` scalar denominators in terms of
-- `ratSizeLines`.
private noncomputable def cramerReparamSteps {allowSqrt : Bool} {n m : Nat}
    (axioms : List (MvPolynomial (Fin n) ℚ))
    (extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) ℚ) :
    (acc : List (MvPolynomial (Fin n ⊕ Fin m) ℚ)) →
    (steps : List (ExtPCStep ℚ n m)) →
    extPCStepsValid allowSqrt axioms extDefs acc steps →
    { steps' : List (ExtPCStep ℚ n m) //
      extPCRun axioms extDefs acc steps' = extPCRun axioms extDefs acc steps ∧
      extPCStepsValid allowSqrt axioms extDefs acc steps' ∧
      ∀ (S : Nat),
        (∀ p ∈ extPCRun axioms extDefs acc steps, ratPolyBitSize p ≤ S) →
        (steps'.map ratStepScalarDenProd).prod ≤
          2 ^ (countNonzeroPolys ((extPCRun axioms extDefs acc steps).drop acc.length) *
            (6 * S + 2)) }
  | _, [], _ =>
      ⟨[], rfl, trivial, fun _ _ => by simp; exact Nat.one_le_pow _ _ (by norm_num)⟩
  | acc, s :: ss, ⟨hs, hss⟩ => by
      classical
      let line := extPCEvalStep axioms extDefs acc s
      let s' : ExtPCStep ℚ n m :=
        match s with
        | .linComb j k α β =>
            let h := cramer_linComb_reparam (acc.getD j 0) (acc.getD k 0)
              (MvPolynomial.C α * acc.getD j 0 + MvPolynomial.C β * acc.getD k 0) ⟨α, β, rfl⟩
            .linComb j k h.choose h.choose_spec.choose
        | s0 => s0
      have hs'_eval : extPCEvalStep axioms extDefs acc s' = line := by
        cases s with
        | origAxiom j => rfl
        | extAxiom k => rfl
        | mulVar v k => rfl
        | sqrt k p => rfl
        | linComb j k α β =>
            dsimp only [s', line, extPCEvalStep]
            exact (cramer_linComb_reparam (acc.getD j 0) (acc.getD k 0)
              (MvPolynomial.C α * acc.getD j 0 + MvPolynomial.C β * acc.getD k 0)
              ⟨α, β, rfl⟩).choose_spec.choose_spec.1
      have hs'_valid : extPCStepValid allowSqrt axioms acc s' := by
        cases s with
        | origAxiom j => exact hs
        | extAxiom k => exact hs
        | linComb j k α β => exact hs
        | mulVar v k => exact hs
        | sqrt k p => exact hs
      let rest := cramerReparamSteps axioms extDefs (acc ++ [line]) ss hss
      refine ⟨s' :: rest.val, ?_, ?_, ?_⟩
      · dsimp only [extPCRun]
        rw [hs'_eval]
        exact rest.property.1
      · dsimp only [extPCStepsValid]
        rw [hs'_eval]
        exact ⟨hs'_valid, rest.property.2.1⟩
      · intro S hS
        have hrun_eq : extPCRun axioms extDefs acc (s :: ss) =
            extPCRun axioms extDefs (acc ++ [line]) ss := rfl
        have hrest_bd := rest.property.2.2 S (by simpa [hrun_eq] using hS)
        have hdrop : (extPCRun axioms extDefs acc (s :: ss)).drop acc.length =
            line :: (extPCRun axioms extDefs (acc ++ [line]) ss).drop (acc ++ [line]).length := by
          have hpref : ∀ (ts : List (ExtPCStep ℚ n m)) (a : List (MvPolynomial (Fin n ⊕ Fin m) ℚ)),
              ∃ tail, extPCRun axioms extDefs a ts = a ++ tail := by
            intro ts
            induction ts with
            | nil => intro a; exact ⟨[], by simp [extPCRun]⟩
            | cons t tt iht =>
                intro a
                obtain ⟨tail, ht⟩ := iht (a ++ [extPCEvalStep axioms extDefs a t])
                exact ⟨extPCEvalStep axioms extDefs a t :: tail, by
                  dsimp only [extPCRun]; rw [ht, List.append_assoc]; rfl⟩
          obtain ⟨tail, htail⟩ := hpref ss (acc ++ [line])
          rw [hrun_eq, htail, List.append_assoc]
          simp
        have hcount :
            countNonzeroPolys ((extPCRun axioms extDefs acc (s :: ss)).drop acc.length) =
              (if line ≠ 0 then 1 else 0) +
                countNonzeroPolys
                  ((extPCRun axioms extDefs (acc ++ [line]) ss).drop (acc ++ [line]).length) := by
          unfold countNonzeroPolys
          rw [hdrop, List.countP_cons]
          by_cases hline : line ≠ 0 <;> simp [hline, Nat.add_comm]
        have hone_le : 1 ≤ 2 ^ ((if line ≠ 0 then 1 else 0) * (6 * S + 2)) :=
          Nat.one_le_pow _ _ (by norm_num)
        have hs'_den : ratStepScalarDenProd s' ≤ 2 ^ ((if line ≠ 0 then 1 else 0) * (6 * S + 2)) := by
          cases s with
          | origAxiom j => exact hone_le
          | extAxiom k => exact hone_le
          | mulVar v k => exact hone_le
          | sqrt k p => exact hone_le
          | linComb j k α β =>
              let hcr := cramer_linComb_reparam (acc.getD j 0) (acc.getD k 0)
                (MvPolynomial.C α * acc.getD j 0 + MvPolynomial.C β * acc.getD k 0) ⟨α, β, rfl⟩
              let α' := hcr.choose
              let β' := hcr.choose_spec.choose
              have hspec := hcr.choose_spec.choose_spec
              change α'.den * β'.den ≤ 2 ^ ((if line ≠ 0 then 1 else 0) * (6 * S + 2))
              by_cases hline0 : line = 0
              · have h00 : α' = 0 ∧ β' = 0 := hspec.2.1 hline0
                rw [h00.1, h00.2]
                simpa using hone_le
              · simp only [hline0, ne_eq, not_false_eq_true, ↓reduceIte, one_mul]
                have hmem_acc : ∀ (x : MvPolynomial (Fin n ⊕ Fin m) ℚ),
                    x ∈ acc ++ [line] → x ∈ extPCRun axioms extDefs (acc ++ [line]) ss := by
                  have hgen : ∀ (ts : List (ExtPCStep ℚ n m)) (a : List (MvPolynomial (Fin n ⊕ Fin m) ℚ))
                      (x : MvPolynomial (Fin n ⊕ Fin m) ℚ), x ∈ a → x ∈ extPCRun axioms extDefs a ts := by
                    intro ts
                    induction ts with
                    | nil => intro _ _ hx; exact hx
                    | cons t tt iht => intro a x hx; exact iht _ _ (List.mem_append_left _ hx)
                  exact fun x hx => hgen ss (acc ++ [line]) x hx
                have hjS : ratPolyBitSize (acc.getD j 0) ≤ S := by
                  have hj : j < acc.length := hs.1
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
                  exact hS _ (hmem_acc _ (List.mem_append_left _ (List.getElem_mem hj)))
                have hkS : ratPolyBitSize (acc.getD k 0) ≤ S := by
                  have hk : k < acc.length := hs.2
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
                  exact hS _ (hmem_acc _ (List.mem_append_left _ (List.getElem_mem hk)))
                have hlS : ratPolyBitSize (MvPolynomial.C α * acc.getD j 0 +
                    MvPolynomial.C β * acc.getD k 0) ≤ S :=
                  hS _ (hmem_acc _ (List.mem_append_right _ List.mem_cons_self))
                exact le_trans hspec.2.2.1 (Nat.pow_le_pow_right (by norm_num) (by omega))
        simp only [List.map_cons, List.prod_cons]
        rw [hcount, Nat.add_mul, pow_add]
        exact Nat.mul_le_mul hs'_den hrest_bd

/-- Re-parametrize an entire rational `ExtPCDeriv` via Cramer `2×2` minors without altering any
derived line (`cramerReparamDeriv`). -/
noncomputable def cramerReparamDeriv {allowSqrt : Bool} {n : Nat}
    {axioms : List (MvPolynomial (Fin n) ℚ)} {target : MvPolynomial (Fin n) ℚ}
    (π : ExtPCDeriv ℚ allowSqrt axioms target) : ExtPCDeriv ℚ allowSqrt axioms target where
  numExt := π.numExt
  extDefs := π.extDefs
  extAcyclic := π.extAcyclic
  steps := (cramerReparamSteps axioms π.extDefs [] π.steps π.valid).val
  valid := (cramerReparamSteps axioms π.extDefs [] π.steps π.valid).property.2.1
  last_eq := by
    rw [(cramerReparamSteps axioms π.extDefs [] π.steps π.valid).property.1]
    exact π.last_eq

/-- `cramerReparamDeriv` preserves all derived lines verbatim (hence `ratSizeLines` and `lineDenProd`). -/
theorem cramerReparamDeriv_lines {allowSqrt : Bool} {n : Nat}
    {axioms : List (MvPolynomial (Fin n) ℚ)} {target : MvPolynomial (Fin n) ℚ}
    (π : ExtPCDeriv ℚ allowSqrt axioms target) :
    (cramerReparamDeriv π).lines = π.lines :=
  (cramerReparamSteps axioms π.extDefs [] π.steps π.valid).property.1

/-- Count of nonzero lines in any list of rational polynomials is at most half the total bit-size. -/
private theorem two_mul_countNonzeroPolys_le_sum_ratPolyBitSize {σ : Type}
    (l : List (MvPolynomial σ ℚ)) :
    2 * countNonzeroPolys l ≤ (l.map ratPolyBitSize).sum := by
  classical
  unfold countNonzeroPolys
  induction l with
  | nil => simp
  | cons a tl ih =>
      simp only [List.countP_cons, List.map_cons, List.sum_cons]
      by_cases ha : a = 0
      · simp only [ha, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
          ratPolyBitSize_zero, zero_add]
        exact ih
      · have hge2 : 2 ≤ ratPolyBitSize a := ratPolyBitSize_ge_two_of_ne_zero ha
        have hdec : decide (a ≠ 0) = true := decide_eq_true ha
        rw [hdec]
        simp only [↓reduceIte]
        omega

/-- **Cramer Scalar Denominator Product Bound (`cramerReparamDeriv_scalarDenProd_le`):**
After Cramer re-parametrization, `scalarDenProd (cramerReparamDeriv π) ≤ 2 ^ (4 * π.ratSizeLines ^ 2)`. -/
theorem cramerReparamDeriv_scalarDenProd_le {allowSqrt : Bool} {n : Nat}
    {axioms : List (MvPolynomial (Fin n) ℚ)} {target : MvPolynomial (Fin n) ℚ}
    (π : ExtPCDeriv ℚ allowSqrt axioms target) :
    scalarDenProd (cramerReparamDeriv π) ≤ 2 ^ (4 * π.ratSizeLines ^ 2) := by
  have hbd := (cramerReparamSteps axioms π.extDefs [] π.steps π.valid).property.2.2 π.ratSizeLines
    (fun p hp => List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hp))
  simp only [List.length_nil, List.drop_zero] at hbd
  change ((cramerReparamDeriv π).steps.map ratStepScalarDenProd).prod ≤ _
  refine le_trans hbd (Nat.pow_le_pow_right (by norm_num) ?_)
  set c := countNonzeroPolys π.lines
  set S := π.ratSizeLines
  have hc : 2 * c ≤ S := two_mul_countNonzeroPolys_le_sum_ratPolyBitSize π.lines
  by_cases hS : S = 0
  · have hc0 : c = 0 := by omega
    change c * (6 * S + 2) ≤ 4 * S ^ 2
    simp [hc0]
  · have hS2 : 1 ≤ S := by omega
    have h6 : 6 * S + 2 ≤ 8 * S := by omega
    calc
      c * (6 * S + 2) ≤ c * (8 * S) := Nat.mul_le_mul_left c h6
      _ = 4 * (2 * c) * S := by ring
      _ ≤ 4 * S * S := Nat.mul_le_mul_right S (Nat.mul_le_mul_left 4 hc)
      _ = 4 * S ^ 2 := by ring

/-! ## Section 3: Prime-Support Divisibility & Integer Polynomial Clearing -/

/-- Positive natural `D` whose prime factors all divide `B`. -/
def SupportedOnPrimes (B D : Nat) : Prop :=
  0 < D ∧ ∀ p : Nat, p.Prime → p ∣ D → p ∣ B

/-- `1` is supported on any `B`. -/
theorem supportedOnPrimes_one (B : Nat) : SupportedOnPrimes B 1 :=
  ⟨Nat.one_pos, fun _ hp hd => absurd (Nat.dvd_one.mp hd) hp.ne_one⟩

/-- Products preserve `SupportedOnPrimes B`. -/
theorem supportedOnPrimes_mul {B D₁ D₂ : Nat}
    (h1 : SupportedOnPrimes B D₁) (h2 : SupportedOnPrimes B D₂) :
    SupportedOnPrimes B (D₁ * D₂) :=
  ⟨Nat.mul_pos h1.1 h2.1, fun p hp hd => by
    rcases hp.dvd_mul.mp hd with h | h
    · exact h1.2 p hp h
    · exact h2.2 p hp h⟩

/-- Powers preserve `SupportedOnPrimes B`. -/
theorem supportedOnPrimes_pow {B D : Nat} (h : SupportedOnPrimes B D) (e : Nat) :
    SupportedOnPrimes B (D ^ e) := by
  induction e with
  | zero => simpa using supportedOnPrimes_one B
  | succ k ih => rw [pow_succ]; exact supportedOnPrimes_mul ih h

/-- Any positive divisor of `B` satisfies `SupportedOnPrimes B`. -/
theorem supportedOnPrimes_of_dvd {B D : Nat} (hpos : 0 < D) (hdvd : D ∣ B) :
    SupportedOnPrimes B D :=
  ⟨hpos, fun _ _ hpD => dvd_trans hpD hdvd⟩

/-- Widening the base modulus `B ∣ B'` preserves `SupportedOnPrimes`. -/
theorem supportedOnPrimes_mono {B B' D : Nat} (hBB' : B ∣ B') (h : SupportedOnPrimes B D) :
    SupportedOnPrimes B' D :=
  ⟨h.1, fun p hp hd => dvd_trans (h.2 p hp hd) hBB'⟩

/-- Finite products preserve `SupportedOnPrimes B`. -/
theorem supportedOnPrimes_finset_prod {ι : Type} (s : Finset ι) {B : Nat} (f : ι → Nat)
    (hf : ∀ i ∈ s, SupportedOnPrimes B (f i)) :
    SupportedOnPrimes B (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using supportedOnPrimes_one B
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact supportedOnPrimes_mul (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Canonical embedding `ℤ[X] →+* ℚ[X]`. -/
noncomputable def intToRatPoly {σ : Type} : MvPolynomial σ ℤ →+* MvPolynomial σ ℚ :=
  MvPolynomial.map (Int.castRingHom ℚ)

/-- Injectivity of `intToRatPoly`. -/
theorem intToRatPoly_injective {σ : Type} : Function.Injective (intToRatPoly (σ := σ)) :=
  MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective

/-- `intToRatPoly` commutes with `MvPolynomial.rename`. -/
theorem intToRatPoly_rename {σ τ : Type} (f : σ → τ) (p : MvPolynomial σ ℤ) :
    intToRatPoly (MvPolynomial.rename f p) = MvPolynomial.rename f (intToRatPoly p) := by
  unfold intToRatPoly
  rw [MvPolynomial.map_rename]

/-- `intToRatPoly` on a constant `C c`. -/
@[simp] theorem intToRatPoly_C {σ : Type} (c : ℤ) :
    intToRatPoly (MvPolynomial.C c : MvPolynomial σ ℤ) = MvPolynomial.C (c : ℚ) := by
  unfold intToRatPoly
  exact MvPolynomial.map_C _ _

/-- `intToRatPoly` on a variable `X v`. -/
@[simp] theorem intToRatPoly_X {σ : Type} (v : σ) :
    intToRatPoly (MvPolynomial.X v : MvPolynomial σ ℤ) = MvPolynomial.X v := by
  unfold intToRatPoly
  exact MvPolynomial.map_X _ _

/-- `intToRatPoly` maps `bvpPoly ℤ n` to `bvpPoly ℚ n`. -/
theorem intToRatPoly_bvpPoly (n : Nat) : intToRatPoly (bvpPoly ℤ n) = bvpPoly ℚ n := by
  unfold bvpPoly
  simp only [map_add, map_one, map_sum, map_mul, intToRatPoly_C, intToRatPoly_X]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [Int.cast_pow]

/-- `intToRatPoly` maps `boolAxiomPoly ℤ i` to `boolAxiomPoly ℚ i`. -/
theorem intToRatPoly_boolAxiomPoly {n : Nat} (i : Fin n) :
    intToRatPoly (boolAxiomPoly ℤ i) = boolAxiomPoly ℚ i := by
  unfold boolAxiomPoly
  simp only [map_sub, map_pow, intToRatPoly_X]

/-- `(bvpAxioms ℤ n).map intToRatPoly = bvpAxioms ℚ n`. -/
theorem map_intToRatPoly_bvpAxioms (n : Nat) :
    (bvpAxioms ℤ n).map intToRatPoly = bvpAxioms ℚ n := by
  unfold bvpAxioms
  simp only [List.map_cons, List.map_map, intToRatPoly_bvpPoly]
  congr 1
  apply List.map_congr_left
  intro i _
  exact intToRatPoly_boolAxiomPoly i

/-- `(bvpSqAxioms ℤ n).map intToRatPoly = bvpSqAxioms ℚ n`. -/
theorem map_intToRatPoly_bvpSqAxioms (n : Nat) :
    (bvpSqAxioms ℤ n).map intToRatPoly = bvpSqAxioms ℚ n := by
  unfold bvpSqAxioms
  simp only [List.map_cons, List.map_map, map_pow, intToRatPoly_bvpPoly]
  congr 1
  apply List.map_congr_left
  intro i _
  exact intToRatPoly_boolAxiomPoly i

/-- Every rational polynomial `p` multiplied by any common multiple `D` of all its coefficient
denominators lifts to an integer polynomial `pZ` with `pZ.vars ⊆ p.vars`. -/
theorem exists_intPoly_clear_den {σ : Type} (p : MvPolynomial σ ℚ) (D : Nat)
    (hD : ∀ μ ∈ p.support, (p.coeff μ).den ∣ D) :
    ∃ pZ : MvPolynomial σ ℤ,
      intToRatPoly pZ = MvPolynomial.C (D : ℚ) * p ∧ pZ.vars ⊆ p.vars := by
  classical
  let pZ : MvPolynomial σ ℤ :=
    ∑ μ ∈ p.support, MvPolynomial.monomial μ ((p.coeff μ).num * ((D / (p.coeff μ).den : Nat) : ℤ))
  refine ⟨pZ, ?_, ?_⟩
  · unfold pZ intToRatPoly
    rw [map_sum]
    conv_rhs => rw [p.as_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro μ hμ
    rw [MvPolynomial.map_monomial, MvPolynomial.C_mul_monomial]
    congr 1
    have hdvd : (p.coeff μ).den ∣ D := hD μ hμ
    have hden_ne : ((p.coeff μ).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (p.coeff μ).den_nz
    have hmul : ((D / (p.coeff μ).den : Nat) : ℚ) * ((p.coeff μ).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel hdvd
    have hq : p.coeff μ * ((p.coeff μ).den : ℚ) = ((p.coeff μ).num : ℚ) := by
      have h := div_mul_cancel₀ ((p.coeff μ).num : ℚ) hden_ne; rwa [Rat.num_div_den] at h
    change (((p.coeff μ).num * ((D / (p.coeff μ).den : Nat) : ℤ) : ℤ) : ℚ) =
      (D : ℚ) * p.coeff μ
    rw [Int.cast_mul, Int.cast_natCast, ← hmul, ← hq]
    ring
  · intro v hv
    rw [MvPolynomial.mem_vars_iff_mem_support] at hv ⊢
    obtain ⟨μ, hμ, hvμ⟩ := hv
    have hcoeff : pZ.coeff μ ≠ 0 := MvPolynomial.mem_support_iff.mp hμ
    dsimp only [pZ] at hcoeff
    rw [MvPolynomial.coeff_sum] at hcoeff
    obtain ⟨μ', hμ', hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hcoeff
    rw [MvPolynomial.coeff_monomial] at hne
    by_cases heq : μ' = μ
    · subst heq; exact ⟨μ', hμ', hvμ⟩
    · simp [heq] at hne

/-! ## Section 4: Stage A — Scaling Isomorphism `Φ` (Alekseev Claim 12) -/

/-- Recursive positive integer scaling factors `T_0, ..., T_{m-1}` clearing denominators of
`Q_j(x, y'_0 / T_0, ..., y'_{j-1} / T_{j-1})`. -/
noncomputable def scaleFactorsAux {n m : Nat}
    (extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) ℚ) : (j : Nat) → j < m → Nat
  | j, hj =>
      let Qj := extDefs ⟨j, hj⟩
      ratPolyDenProd Qj *
        ∏ k : Fin m,
          if hlt : k.val < j then
            (scaleFactorsAux extDefs k.val (Nat.lt_trans hlt hj)) ^ Qj.totalDegree
          else 1
termination_by j => j

/-- Scaling factor `T j` for extension variable `y_j`. -/
noncomputable def scaleFactor {n m : Nat}
    (extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) ℚ) (j : Fin m) : Nat :=
  scaleFactorsAux extDefs j.val j.isLt

/-- Every `scaleFactor extDefs j` is supported on primes of `B` whenever every
`ratPolyDenProd (extDefs k)` is supported on primes of `B`. -/
theorem scaleFactor_supportedOnPrimes {n m B : Nat}
    (extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) ℚ)
    (hQ : ∀ j : Fin m, SupportedOnPrimes B (ratPolyDenProd (extDefs j))) :
    ∀ j : Fin m, SupportedOnPrimes B (scaleFactor extDefs j) := by
  have haux : ∀ (j : Nat) (hj : j < m), SupportedOnPrimes B (scaleFactorsAux extDefs j hj) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
        intro hj
        rw [scaleFactorsAux]
        apply supportedOnPrimes_mul (hQ ⟨j, hj⟩)
        apply supportedOnPrimes_finset_prod Finset.univ
        intro k _
        by_cases hlt : k.val < j
        · simp only [hlt, ↓reduceDIte]
          exact supportedOnPrimes_pow (ih k.val hlt (Nat.lt_trans hlt hj)) _
        · simp only [hlt, ↓reduceDIte]
          exact supportedOnPrimes_one B
  exact fun j => haux j.val j.isLt

/-- Scaling ring homomorphism `Φ_T(x_i) = x_i`, `Φ_T(y_k) = (1 / T_k) * y'_k` over `ℚ`. -/
noncomputable def scaleHom {n m : Nat} (T : Fin m → Nat) :
    MvPolynomial (Fin n ⊕ Fin m) ℚ →+* MvPolynomial (Fin n ⊕ Fin m) ℚ :=
  (MvPolynomial.aeval (Sum.elim
    (fun i : Fin n => MvPolynomial.X (Sum.inl i))
    (fun k : Fin m => MvPolynomial.C ((T k : ℚ)⁻¹) * MvPolynomial.X (Sum.inr k)))).toRingHom

/-- `scaleHom T` fixes every polynomial in the original variables `x_0, ..., x_{n-1}`. -/
theorem scaleHom_rename_inl {n m : Nat} (T : Fin m → Nat) (f : MvPolynomial (Fin n) ℚ) :
    scaleHom T (MvPolynomial.rename Sum.inl f) = MvPolynomial.rename Sum.inl f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
      simp only [MvPolynomial.rename_C]
      unfold scaleHom
      change MvPolynomial.aeval _ (MvPolynomial.C a) = MvPolynomial.C a
      simp
  | add p q ihp ihq =>
      simp only [map_add, ihp, ihq]
  | mul_X p i ihp =>
      simp only [map_mul, MvPolynomial.rename_X, ihp]
      congr 1
      unfold scaleHom
      change MvPolynomial.aeval _ (MvPolynomial.X (Sum.inl i)) = MvPolynomial.X (Sum.inl i)
      simp

/-- `scaleHom T` on a single monomial `monomial μ c`. -/
private theorem scaleHom_monomial {n m : Nat} (T : Fin m → Nat) (μ : (Fin n ⊕ Fin m) →₀ Nat)
    (c : ℚ) :
    scaleHom T (MvPolynomial.monomial μ c) =
      MvPolynomial.monomial μ (c * ∏ k : Fin m, ((T k : ℚ)⁻¹) ^ (μ (Sum.inr k))) := by
  classical
  unfold scaleHom
  change MvPolynomial.aeval _ (MvPolynomial.monomial μ c) = _
  rw [MvPolynomial.aeval_monomial, Finsupp.prod]
  have hsplit :
      ∏ v ∈ μ.support,
          (Sum.elim (fun i : Fin n => MvPolynomial.X (Sum.inl i))
            (fun k : Fin m => MvPolynomial.C ((T k : ℚ)⁻¹) * MvPolynomial.X (Sum.inr k)) v) ^ μ v =
        MvPolynomial.C (∏ k : Fin m, ((T k : ℚ)⁻¹) ^ (μ (Sum.inr k))) *
          MvPolynomial.monomial μ (1 : ℚ) := by
    have hmono : MvPolynomial.monomial μ (1 : ℚ) =
        ∏ v ∈ μ.support, (MvPolynomial.X v : MvPolynomial (Fin n ⊕ Fin m) ℚ) ^ μ v := by
      rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
    rw [hmono]
    have hprod_C :
        (MvPolynomial.C (∏ k : Fin m, ((T k : ℚ)⁻¹) ^ (μ (Sum.inr k))) :
            MvPolynomial (Fin n ⊕ Fin m) ℚ) =
          ∏ v ∈ μ.support,
            (match v with
              | Sum.inl _ => (1 : MvPolynomial (Fin n ⊕ Fin m) ℚ)
              | Sum.inr k => MvPolynomial.C ((T k : ℚ)⁻¹) ^ μ (Sum.inr k)) := by
      rw [map_prod]
      have h1 :
          (∏ k : Fin m, (MvPolynomial.C (((T k : ℚ)⁻¹) ^ (μ (Sum.inr k))) :
              MvPolynomial (Fin n ⊕ Fin m) ℚ)) =
          ∏ k ∈ Finset.univ.filter (fun k : Fin m => Sum.inr k ∈ μ.support),
            (MvPolynomial.C ((T k : ℚ)⁻¹) : MvPolynomial (Fin n ⊕ Fin m) ℚ) ^ μ (Sum.inr k) := by
        have hpow : ∀ k : Fin m,
            (MvPolynomial.C (((T k : ℚ)⁻¹) ^ (μ (Sum.inr k))) : MvPolynomial (Fin n ⊕ Fin m) ℚ) =
              (MvPolynomial.C ((T k : ℚ)⁻¹) : MvPolynomial (Fin n ⊕ Fin m) ℚ) ^ μ (Sum.inr k) :=
          fun k => map_pow _ _ _
        simp_rw [hpow]
        symm
        apply Finset.prod_subset (Finset.filter_subset _ _)
        intro k _ hk
        have h0 : μ (Sum.inr k) = 0 := by
          by_contra hne
          exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, Finsupp.mem_support_iff.mpr hne⟩)
        rw [h0, pow_zero]
      have h2 :
          ∏ v ∈ μ.support,
              (match v with
                | Sum.inl _ => (1 : MvPolynomial (Fin n ⊕ Fin m) ℚ)
                | Sum.inr k => MvPolynomial.C ((T k : ℚ)⁻¹) ^ μ (Sum.inr k)) =
            ∏ v ∈ μ.support.filter (fun v => match v with | Sum.inl _ => false | Sum.inr _ => true),
              (match v with
                | Sum.inl _ => (1 : MvPolynomial (Fin n ⊕ Fin m) ℚ)
                | Sum.inr k => MvPolynomial.C ((T k : ℚ)⁻¹) ^ μ (Sum.inr k)) := by
        symm
        apply Finset.prod_subset (Finset.filter_subset _ _)
        intro v hv hnot
        cases v with
        | inl i => rfl
        | inr k => exact absurd (Finset.mem_filter.mpr ⟨hv, by simp⟩) hnot
      rw [h1, h2]
      refine Finset.prod_bij (fun k _ => Sum.inr k) ?_ ?_ ?_ ?_
      · intro k hk
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).2, rfl⟩
      · intro _ _ _ _ h; exact Sum.inr.inj h
      · intro v hv
        have ⟨hv1, hv2⟩ := Finset.mem_filter.mp hv
        cases v with
        | inl i => simp at hv2
        | inr k => exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hv1⟩, rfl⟩
      · intro k _; rfl
    rw [hprod_C, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro v _
    cases v with
    | inl i => simp
    | inr k => rw [Sum.elim_inr, mul_pow]
  rw [hsplit, MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul, MvPolynomial.C_mul_monomial,
    mul_one]

/-- Coefficient formula for `scaleHom T p`: multiplying by `∏_k T_k^{μ(inr k)}` scales each
monomial coefficient without mixing distinct monomials. -/
theorem coeff_scaleHom {n m : Nat} (T : Fin m → Nat) (p : MvPolynomial (Fin n ⊕ Fin m) ℚ)
    (μ : (Fin n ⊕ Fin m) →₀ Nat) :
    (scaleHom T p).coeff μ = p.coeff μ * ∏ k : Fin m, ((T k : ℚ)⁻¹) ^ (μ (Sum.inr k)) := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ a ∈ p.support,
      (scaleHom T (MvPolynomial.monomial a (p.coeff a))).coeff μ =
        if a = μ then p.coeff μ * ∏ k : Fin m, ((T k : ℚ)⁻¹) ^ (μ (Sum.inr k)) else 0 := by
    intro a _
    rw [scaleHom_monomial, MvPolynomial.coeff_monomial]
    by_cases h : a = μ
    · subst h; simp
    · simp [h]
  rw [Finset.sum_congr rfl hterm]
  by_cases hμ : μ ∈ p.support
  · rw [Finset.sum_ite_eq' p.support μ]
    simp [hμ]
  · rw [Finset.sum_ite_eq' p.support μ]
    have h0 : p.coeff μ = 0 := by
      by_contra hne; exact hμ (MvPolynomial.mem_support_iff.mpr hne)
    simp [hμ, h0]

/-- Clearing lemma for `scaleHom T p`: multiplying `scaleHom T p` by
`D = ratPolyDenProd p * ∏_{k ∈ S} (T k) ^ p.totalDegree` (whenever every `Sum.inr k ∈ p.vars`
satisfies `k ∈ S`) produces an integer polynomial `pZ` with `pZ.vars ⊆ p.vars`. -/
theorem exists_intPoly_clear_scaleHom {n m : Nat} (T : Fin m → Nat) (hT : ∀ k, 0 < T k)
    (p : MvPolynomial (Fin n ⊕ Fin m) ℚ) (S : Finset (Fin m))
    (hS : ∀ k : Fin m, Sum.inr k ∈ p.vars → k ∈ S) :
    let D := ratPolyDenProd p * ∏ k ∈ S, (T k) ^ p.totalDegree
    ∃ pZ : MvPolynomial (Fin n ⊕ Fin m) ℤ,
      intToRatPoly pZ = MvPolynomial.C (D : ℚ) * scaleHom T p ∧ pZ.vars ⊆ p.vars := by
  classical
  intro D
  have hclear : ∀ μ ∈ (scaleHom T p).support, ((scaleHom T p).coeff μ).den ∣ D := by
    intro μ hμ
    have hne : (scaleHom T p).coeff μ ≠ 0 := MvPolynomial.mem_support_iff.mp hμ
    rw [coeff_scaleHom] at hne ⊢
    have hpμ : p.coeff μ ≠ 0 := left_ne_zero_of_mul hne
    have hμ_supp : μ ∈ p.support := MvPolynomial.mem_support_iff.mpr hpμ
    have hden_p : (p.coeff μ).den ∣ ratPolyDenProd p :=
      Finset.dvd_prod_of_mem (fun a => (p.coeff a).den) hμ_supp
    have hpow_dvd : (∏ k : Fin m, (T k) ^ (μ (Sum.inr k))) ∣ ∏ k ∈ S, (T k) ^ p.totalDegree := by
      have h1 : ∏ k : Fin m, (T k) ^ (μ (Sum.inr k)) = ∏ k ∈ S, (T k) ^ (μ (Sum.inr k)) := by
        symm
        apply Finset.prod_subset (Finset.subset_univ S)
        intro k _ hkS
        have h0 : μ (Sum.inr k) = 0 := by
          by_contra hne0
          have hv : Sum.inr k ∈ p.vars := by
            rw [MvPolynomial.mem_vars_iff_mem_support]
            exact ⟨μ, hμ_supp, Finsupp.mem_support_iff.mpr hne0⟩
          exact hkS (hS k hv)
        rw [h0, pow_zero]
      rw [h1]
      apply Finset.prod_dvd_prod_of_dvd
      intro k _
      have hdeg : μ (Sum.inr k) ≤ p.totalDegree := by
        have hle_sum : μ (Sum.inr k) ≤ μ.sum (fun _ e => e) := by
          by_cases h0 : μ (Sum.inr k) = 0
          · simp [h0]
          · exact Finset.single_le_sum (f := fun v => μ v) (fun _ _ => Nat.zero_le _)
              (Finsupp.mem_support_iff.mpr h0)
        exact le_trans hle_sum (Finset.le_sup (f := fun s : (Fin n ⊕ Fin m) →₀ Nat =>
          s.sum fun _ e => e) hμ_supp)
      exact Nat.pow_dvd_pow (T k) hdeg
    set P_k := ∏ k : Fin m, (T k) ^ (μ (Sum.inr k))
    have hPk_pos : 0 < P_k := Finset.prod_pos fun k _ => Nat.pow_pos (hT k)
    have hden_mul_pos : 0 < (p.coeff μ).den * P_k := Nat.mul_pos (p.coeff μ).den_pos hPk_pos
    have hq_eq : p.coeff μ * ∏ k : Fin m, ((T k : ℚ)⁻¹) ^ (μ (Sum.inr k)) =
        ((p.coeff μ).num : ℚ) / (((p.coeff μ).den * P_k : Nat) : ℚ) := by
      have hprod_inv : ∏ k : Fin m, ((T k : ℚ)⁻¹) ^ (μ (Sum.inr k)) = (P_k : ℚ)⁻¹ := by
        dsimp only [P_k]
        rw [Nat.cast_prod, ← Finset.prod_inv_distrib]
        apply Finset.prod_congr rfl
        intro k _
        rw [Nat.cast_pow, inv_pow]
      rw [hprod_inv]
      conv_lhs => rw [← Rat.num_div_den (p.coeff μ)]
      push_cast
      ring
    set q := p.coeff μ * ∏ k : Fin m, ((T k : ℚ)⁻¹) ^ (μ (Sum.inr k))
    have hmul : (q.num : ℚ) * (((p.coeff μ).den * P_k : Nat) : ℚ) =
        ((p.coeff μ).num : ℚ) * (q.den : ℚ) := by
      have h1 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have h2 : (((p.coeff μ).den * P_k : Nat) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt hden_mul_pos)
      have heq : (q.num : ℚ) / (q.den : ℚ) =
          ((p.coeff μ).num : ℚ) / (((p.coeff μ).den * P_k : Nat) : ℚ) := by
        rw [Rat.num_div_den]; exact hq_eq
      exact (div_eq_div_iff h1 h2).mp heq
    have hmulZ : q.num * (((p.coeff μ).den * P_k : Nat) : ℤ) = (p.coeff μ).num * (q.den : ℤ) := by
      exact_mod_cast hmul
    have habs : q.num.natAbs * ((p.coeff μ).den * P_k) = (p.coeff μ).num.natAbs * q.den := by
      have h := congrArg Int.natAbs hmulZ
      simpa [Int.natAbs_mul] using h
    have hq_dvd : q.den ∣ (p.coeff μ).den * P_k := by
      have hd : q.den ∣ q.num.natAbs * ((p.coeff μ).den * P_k) := by
        rw [habs]; exact dvd_mul_left _ _
      exact q.reduced.symm.dvd_of_dvd_mul_left hd
    exact dvd_trans hq_dvd (mul_dvd_mul hden_p hpow_dvd)
  obtain ⟨pZ, hpZ_eq, hpZ_vars⟩ := exists_intPoly_clear_den (scaleHom T p) D hclear
  refine ⟨pZ, hpZ_eq, fun v hv => ?_⟩
  have hv' := hpZ_vars hv
  rw [MvPolynomial.mem_vars_iff_mem_support] at hv' ⊢
  obtain ⟨μ, hμ, hvμ⟩ := hv'
  have hne := MvPolynomial.mem_support_iff.mp hμ
  rw [coeff_scaleHom] at hne
  exact ⟨μ, MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne), hvμ⟩

/-- Integer scaled extension definitions `Q'_j` satisfying `intToRatPoly Q'_j = T_j * Φ_T(Q_j)`
and preserving acyclicity. -/
theorem exists_scaled_intExtDefs {n m B : Nat}
    {extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) ℚ}
    (hacyc : ExtDefsAcyclic extDefs)
    (hQ : ∀ j : Fin m, SupportedOnPrimes B (ratPolyDenProd (extDefs j))) :
    let T := scaleFactor extDefs
    ∃ extDefsZ : Fin m → MvPolynomial (Fin n ⊕ Fin m) ℤ,
      ExtDefsAcyclic extDefsZ ∧
      ∀ j : Fin m,
        intToRatPoly (extDefsZ j) = MvPolynomial.C (T j : ℚ) * scaleHom T (extDefs j) := by
  classical
  intro T
  have hT_pos : ∀ k : Fin m, 0 < T k := fun k => (scaleFactor_supportedOnPrimes extDefs hQ k).1
  have hex : ∀ j : Fin m, ∃ QjZ : MvPolynomial (Fin n ⊕ Fin m) ℤ,
      intToRatPoly QjZ = MvPolynomial.C (T j : ℚ) * scaleHom T (extDefs j) ∧
      QjZ.vars ⊆ (extDefs j).vars := by
    intro j
    let S : Finset (Fin m) := Finset.univ.filter (fun k : Fin m => k.val < j.val)
    have hS : ∀ k : Fin m, Sum.inr k ∈ (extDefs j).vars → k ∈ S := fun k hk =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, hacyc j k hk⟩
    have hT_eq : T j = ratPolyDenProd (extDefs j) * ∏ k ∈ S, (T k) ^ (extDefs j).totalDegree := by
      dsimp only [T, scaleFactor]
      conv_lhs => rw [scaleFactorsAux]
      congr 1
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin m => k.val < j.val)]
      have h1 : ∏ k ∈ Finset.univ.filter (fun k : Fin m => k.val < j.val),
          (if hlt : k.val < j.val then (scaleFactorsAux extDefs k.val (Nat.lt_trans hlt j.isLt)) ^
            (extDefs j).totalDegree else 1) =
          ∏ k ∈ S, (scaleFactorsAux extDefs k.val k.isLt) ^ (extDefs j).totalDegree := by
        apply Finset.prod_congr rfl
        intro k hk
        have hlt : k.val < j.val := (Finset.mem_filter.mp hk).2
        simp only [hlt, ↓reduceDIte]
      have h2 : ∏ k ∈ Finset.univ.filter (fun k : Fin m => ¬ k.val < j.val),
          (if hlt : k.val < j.val then (scaleFactorsAux extDefs k.val (Nat.lt_trans hlt j.isLt)) ^
            (extDefs j).totalDegree else 1) = 1 := by
        apply Finset.prod_eq_one
        intro k hk
        have hnlt : ¬ k.val < j.val := (Finset.mem_filter.mp hk).2
        simp only [hnlt, ↓reduceDIte]
      rw [h1, h2, mul_one]
    rw [hT_eq]
    exact exists_intPoly_clear_scaleHom T hT_pos (extDefs j) S hS
  choose extDefsZ heq hvars using hex
  exact ⟨extDefsZ, fun j k hk => hacyc j k (hvars j hk), heq⟩

/-! ## Section 5: Stage B — Linear-Length Per-Line `D_r` Clearing Compiler (`≤ 2 * s` Lines) -/

/-- Helper: appending a single element places it at `getD l.length`. -/
private theorem getD_append_singleton {α : Type} (l : List α) (x d : α) :
    (l ++ [x]).getD l.length d = x := by
  simp [List.getD_eq_getElem?_getD]

/-- Direct combined compiler translating a rational `ExtPCDeriv` (with `allowSqrt` preserved!)
into a valid integer `Ext-PC_ℤ` derivation in a single pass with per-line multipliers `D_r`
(`SupportedOnPrimes B D_r`), achieving `≤ 2 * steps.length` lines and handling arbitrary
non-square `D_k` at `.sqrt` steps via `scale_sq = D_k * (M')^2`. -/
private theorem compile_rat_to_int_steps {allowSqrt : Bool} {n m B : Nat}
    (axiomsZ : List (MvPolynomial (Fin n) ℤ))
    (extDefs : Fin m → MvPolynomial (Fin n ⊕ Fin m) ℚ)
    (extDefsZ : Fin m → MvPolynomial (Fin n ⊕ Fin m) ℤ)
    (T : Fin m → Nat)
    (hT_supp : ∀ k : Fin m, SupportedOnPrimes B (T k))
    (hextZ : ∀ j : Fin m,
      intToRatPoly (extDefsZ j) = MvPolynomial.C (T j : ℚ) * scaleHom T (extDefs j)) :
    ∀ (steps : List (ExtPCStep ℚ n m))
      (rAcc : List (MvPolynomial (Fin n ⊕ Fin m) ℚ))
      (zAcc : List (MvPolynomial (Fin n ⊕ Fin m) ℤ))
      (pos mults : List Nat),
      extPCStepsValid allowSqrt (axiomsZ.map intToRatPoly) extDefs rAcc steps →
      (∀ p ∈ extPCRun (axiomsZ.map intToRatPoly) extDefs rAcc steps,
        SupportedOnPrimes B (ratPolyDenProd p)) →
      (∀ s ∈ steps, SupportedOnPrimes B (ratStepScalarDenProd s)) →
      (hplen : pos.length = rAcc.length) →
      (hmlen : mults.length = rAcc.length) →
      (∀ (i : Nat) (hi : i < rAcc.length),
        pos[i]'(by omega) < zAcc.length ∧
        SupportedOnPrimes B (mults[i]'(by omega)) ∧
        intToRatPoly (zAcc.getD (pos[i]'(by omega)) 0) =
          MvPolynomial.C ((mults[i]'(by omega) : Nat) : ℚ) * scaleHom T (rAcc.getD i 0)) →
      ∃ (zSteps : List (ExtPCStep ℤ n m)) (pos' mults' : List Nat),
        zSteps.length ≤ 2 * steps.length ∧
        extPCStepsValid allowSqrt axiomsZ extDefsZ zAcc zSteps ∧
        ∃ (hp' : pos'.length = (extPCRun (axiomsZ.map intToRatPoly) extDefs rAcc steps).length)
          (hm' : mults'.length = (extPCRun (axiomsZ.map intToRatPoly) extDefs rAcc steps).length),
          ∀ (i : Nat) (hi : i < (extPCRun (axiomsZ.map intToRatPoly) extDefs rAcc steps).length),
            pos'[i]'(by omega) < (extPCRun axiomsZ extDefsZ zAcc zSteps).length ∧
            SupportedOnPrimes B (mults'[i]'(by omega)) ∧
            intToRatPoly ((extPCRun axiomsZ extDefsZ zAcc zSteps).getD (pos'[i]'(by omega)) 0) =
              MvPolynomial.C ((mults'[i]'(by omega) : Nat) : ℚ) *
                scaleHom T ((extPCRun (axiomsZ.map intToRatPoly) extDefs rAcc steps).getD i 0) := by
  classical
  intro steps
  induction steps with
  | nil =>
      intro rAcc zAcc pos mults _ _ _ hplen hmlen hinv
      exact ⟨[], pos, mults, by simp, trivial, hplen, hmlen, hinv⟩
  | cons s ss ih =>
      intro rAcc zAcc pos mults hval hden hsc hplen hmlen hinv
      rcases hval with ⟨hs, hss⟩
      let rLine := extPCEvalStep (axiomsZ.map intToRatPoly) extDefs rAcc s
      have hrLine_mem : rLine ∈ extPCRun (axiomsZ.map intToRatPoly) extDefs (rAcc ++ [rLine]) ss := by
        have hgen : ∀ (ts : List (ExtPCStep ℚ n m)) (a : List (MvPolynomial (Fin n ⊕ Fin m) ℚ))
            (x : MvPolynomial (Fin n ⊕ Fin m) ℚ), x ∈ a →
            x ∈ extPCRun (axiomsZ.map intToRatPoly) extDefs a ts := by
          intro ts
          induction ts with
          | nil => intro _ _ hx; exact hx
          | cons t tt iht => intro a x hx; exact iht _ _ (List.mem_append_left _ hx)
        exact hgen ss (rAcc ++ [rLine]) rLine (List.mem_append_right _ List.mem_cons_self)
      have hrLine_den : SupportedOnPrimes B (ratPolyDenProd rLine) := hden rLine hrLine_mem
      have hs_sc : SupportedOnPrimes B (ratStepScalarDenProd s) := hsc s List.mem_cons_self
      have hstep : ∃ (emit : List (ExtPCStep ℤ n m)) (D_new : Nat),
          emit.length ≥ 1 ∧ emit.length ≤ 2 ∧
          extPCStepsValid allowSqrt axiomsZ extDefsZ zAcc emit ∧
          SupportedOnPrimes B D_new ∧
          intToRatPoly ((extPCRun axiomsZ extDefsZ zAcc emit).getD (zAcc.length + emit.length - 1) 0) =
            MvPolynomial.C (D_new : ℚ) * scaleHom T rLine := by
        cases s with
        | origAxiom j =>
            have hj : j < axiomsZ.length := by
              dsimp only [extPCStepValid] at hs
              rwa [List.length_map] at hs
            refine ⟨[.origAxiom j], 1, by simp, by simp, ?_, supportedOnPrimes_one B, ?_⟩
            · simp [extPCStepsValid, extPCStepValid, hj]
            · simp only [List.length_singleton, Nat.add_sub_cancel, extPCRun, getD_append_singleton,
                Nat.cast_one, map_one, one_mul]
              dsimp only [rLine, extPCEvalStep]
              have hax_eq : (axiomsZ.map intToRatPoly).getD j 0 = intToRatPoly (axiomsZ.getD j 0) := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hj]),
                  List.getElem_map, Option.getD_some, List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem hj, Option.getD_some]
              rw [hax_eq, intToRatPoly_rename, scaleHom_rename_inl]
        | extAxiom k =>
            refine ⟨[.extAxiom k], T k, by simp, by simp, by simp [extPCStepsValid, extPCStepValid],
              hT_supp k, ?_⟩
            simp only [List.length_singleton, Nat.add_sub_cancel, extPCRun, getD_append_singleton]
            dsimp only [rLine, extPCEvalStep, extAxiomPoly]
            rw [map_sub, map_sub, intToRatPoly_X, hextZ k]
            have hXk : scaleHom T (MvPolynomial.X (Sum.inr k : Fin n ⊕ Fin m)) =
                MvPolynomial.C ((T k : ℚ)⁻¹) * MvPolynomial.X (Sum.inr k : Fin n ⊕ Fin m) := by
              unfold scaleHom
              change MvPolynomial.aeval _ (MvPolynomial.X (Sum.inr k : Fin n ⊕ Fin m)) = _
              simp
            rw [hXk, mul_sub, ← mul_assoc, ← map_mul]
            have hTk_ne : (T k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hT_supp k).1)
            rw [mul_inv_cancel₀ hTk_ne, map_one, one_mul]
        | mulVar v k =>
            have hk : k < rAcc.length := hs
            have ⟨hpos_k, hDk_supp, hzk_eq⟩ := hinv k hk
            set pk := pos[k]'(by omega)
            set Dk := mults[k]'(by omega)
            cases v with
            | inl i =>
                refine ⟨[.mulVar (Sum.inl i) pk], Dk, by simp, by simp,
                  by simp [extPCStepsValid, extPCStepValid, hpos_k], hDk_supp, ?_⟩
                simp only [List.length_singleton, Nat.add_sub_cancel, extPCRun, getD_append_singleton]
                dsimp only [rLine, extPCEvalStep]
                rw [map_mul, map_mul, intToRatPoly_X, hzk_eq]
                have hXi_s : scaleHom T (MvPolynomial.X (Sum.inl i)) = MvPolynomial.X (Sum.inl i) := by
                  unfold scaleHom
                  change MvPolynomial.aeval _ (MvPolynomial.X (Sum.inl i)) = _
                  simp
                rw [hXi_s]; ring
            | inr j =>
                refine ⟨[.mulVar (Sum.inr j) pk], T j * Dk, by simp, by simp,
                  by simp [extPCStepsValid, extPCStepValid, hpos_k],
                  supportedOnPrimes_mul (hT_supp j) hDk_supp, ?_⟩
                simp only [List.length_singleton, Nat.add_sub_cancel, extPCRun, getD_append_singleton]
                dsimp only [rLine, extPCEvalStep]
                rw [map_mul, map_mul, intToRatPoly_X, hzk_eq]
                have hXj_s : scaleHom T (MvPolynomial.X (Sum.inr j : Fin n ⊕ Fin m)) =
                    MvPolynomial.C ((T j : ℚ)⁻¹) * MvPolynomial.X (Sum.inr j : Fin n ⊕ Fin m) := by
                  unfold scaleHom
                  change MvPolynomial.aeval _ (MvPolynomial.X (Sum.inr j : Fin n ⊕ Fin m)) = _
                  simp
                have hTj_ne : (T j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hT_supp j).1)
                rw [hXj_s, Nat.cast_mul, map_mul]
                calc
                  MvPolynomial.X (Sum.inr j) * (MvPolynomial.C (Dk : ℚ) * scaleHom T (rAcc.getD k 0))
                    = (MvPolynomial.C (T j : ℚ) * MvPolynomial.C ((T j : ℚ)⁻¹)) *
                        (MvPolynomial.X (Sum.inr j) * (MvPolynomial.C (Dk : ℚ) * scaleHom T (rAcc.getD k 0))) := by
                        rw [← map_mul, mul_inv_cancel₀ hTj_ne, map_one, one_mul]
                  _ = MvPolynomial.C (T j : ℚ) * MvPolynomial.C (Dk : ℚ) *
                        (MvPolynomial.C ((T j : ℚ)⁻¹) * MvPolynomial.X (Sum.inr j) *
                          scaleHom T (rAcc.getD k 0)) := by ring
        | linComb j k α β =>
            rcases hs with ⟨hj, hk⟩
            have ⟨hpos_j, hDj_supp, hzj_eq⟩ := hinv j hj
            have ⟨hpos_k, hDk_supp, hzk_eq⟩ := hinv k hk
            set pj := pos[j]'(by omega); set pk := pos[k]'(by omega)
            set Dj := mults[j]'(by omega); set Dk := mults[k]'(by omega)
            have hα_supp : SupportedOnPrimes B α.den :=
              ⟨α.den_pos, fun p hp hd => hs_sc.2 p hp (dvd_mul_of_dvd_left hd β.den)⟩
            have hβ_supp : SupportedOnPrimes B β.den :=
              ⟨β.den_pos, fun p hp hd => hs_sc.2 p hp (dvd_mul_of_dvd_right hd α.den)⟩
            let D_new := α.den * β.den * (Dj * Dk)
            let αZ : ℤ := α.num * (β.den : ℤ) * (Dk : ℤ)
            let βZ : ℤ := β.num * (α.den : ℤ) * (Dj : ℤ)
            refine ⟨[.linComb pj pk αZ βZ], D_new, by simp, by simp,
              by simp [extPCStepsValid, extPCStepValid, hpos_j, hpos_k],
              supportedOnPrimes_mul (supportedOnPrimes_mul hα_supp hβ_supp)
                (supportedOnPrimes_mul hDj_supp hDk_supp), ?_⟩
            simp only [List.length_singleton, Nat.add_sub_cancel, extPCRun, getD_append_singleton]
            dsimp only [rLine, extPCEvalStep]
            rw [map_add, map_mul intToRatPoly, map_mul intToRatPoly, intToRatPoly_C,
              intToRatPoly_C, hzj_eq, hzk_eq, map_add, map_mul (scaleHom T), map_mul (scaleHom T)]
            have hC_s : ∀ c : ℚ,
                scaleHom (n := n) T (MvPolynomial.C c) = MvPolynomial.C c := fun c => by
              unfold scaleHom
              change MvPolynomial.aeval _ (MvPolynomial.C c : MvPolynomial (Fin n ⊕ Fin m) ℚ) = _
              simp
            rw [hC_s α, hC_s β]
            have hα_mul : (αZ : ℚ) * (Dj : ℚ) = (D_new : ℚ) * α := by
              have hda : (α.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr α.den_nz
              have hαm : α * (α.den : ℚ) = (α.num : ℚ) := by
                have h := div_mul_cancel₀ (α.num : ℚ) hda; rwa [Rat.num_div_den] at h
              dsimp only [αZ, D_new]
              push_cast
              rw [← hαm]
              ring
            have hβ_mul : (βZ : ℚ) * (Dk : ℚ) = (D_new : ℚ) * β := by
              have hdb : (β.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr β.den_nz
              have hβm : β * (β.den : ℚ) = (β.num : ℚ) := by
                have h := div_mul_cancel₀ (β.num : ℚ) hdb; rwa [Rat.num_div_den] at h
              dsimp only [βZ, D_new]
              push_cast
              rw [← hβm]
              ring
            calc
              MvPolynomial.C (αZ : ℚ) * (MvPolynomial.C (Dj : ℚ) * scaleHom T (rAcc.getD j 0)) +
                  MvPolynomial.C (βZ : ℚ) * (MvPolynomial.C (Dk : ℚ) * scaleHom T (rAcc.getD k 0))
                = MvPolynomial.C ((αZ : ℚ) * (Dj : ℚ)) * scaleHom T (rAcc.getD j 0) +
                  MvPolynomial.C ((βZ : ℚ) * (Dk : ℚ)) * scaleHom T (rAcc.getD k 0) := by
                  simp only [map_mul]; ring
              _ = MvPolynomial.C ((D_new : ℚ) * α) * scaleHom T (rAcc.getD j 0) +
                  MvPolynomial.C ((D_new : ℚ) * β) * scaleHom T (rAcc.getD k 0) := by
                  rw [hα_mul, hβ_mul]
              _ = MvPolynomial.C (D_new : ℚ) *
                  (MvPolynomial.C α * scaleHom T (rAcc.getD j 0) +
                    MvPolynomial.C β * scaleHom T (rAcc.getD k 0)) := by
                  simp only [map_mul]; ring
        | sqrt k p =>
            rcases hs with ⟨hallow, hk, hsq⟩
            have ⟨hpos_k, hDk_supp, hzk_eq⟩ := hinv k hk
            set pk := pos[k]'(by omega)
            set Dk := mults[k]'(by omega)
            have hT_pos : ∀ j : Fin m, 0 < T j := fun j => (hT_supp j).1
            let M' := ratPolyDenProd p * ∏ j : Fin m, (T j) ^ p.totalDegree
            have hM'_supp : SupportedOnPrimes B M' :=
              supportedOnPrimes_mul hrLine_den
                (supportedOnPrimes_finset_prod Finset.univ _ fun j _ =>
                  supportedOnPrimes_pow (hT_supp j) _)
            obtain ⟨pZ, hpZ_eq, _⟩ :=
              exists_intPoly_clear_scaleHom T hT_pos p Finset.univ (fun j _ => Finset.mem_univ j)
            let scale_sq : ℤ := (Dk : ℤ) * (M' : ℤ) ^ 2
            let pZ_scaled : MvPolynomial (Fin n ⊕ Fin m) ℤ := MvPolynomial.C (Dk : ℤ) * pZ
            have hsq_int : pZ_scaled ^ 2 =
                MvPolynomial.C scale_sq * zAcc.getD pk 0 + MvPolynomial.C 0 * zAcc.getD pk 0 := by
              apply intToRatPoly_injective
              dsimp only [pZ_scaled]
              rw [map_pow, map_add, map_mul intToRatPoly, map_mul intToRatPoly,
                map_mul intToRatPoly, intToRatPoly_C, intToRatPoly_C, intToRatPoly_C,
                hpZ_eq, hzk_eq, ← hsq, map_pow]
              dsimp only [scale_sq, M']
              simp only [Int.cast_zero, map_zero, zero_mul, add_zero, Int.cast_mul, Int.cast_pow,
                Int.cast_natCast, map_mul, map_pow]
              ring
            refine ⟨[.linComb pk pk scale_sq 0, .sqrt zAcc.length pZ_scaled], Dk * M',
              by simp, by simp, ?_, supportedOnPrimes_mul hDk_supp hM'_supp, ?_⟩
            · simp only [extPCStepsValid, extPCStepValid, extPCEvalStep, List.length_append,
                List.length_singleton, hpos_k, hallow, and_true, true_and]
              refine ⟨by omega, ?_⟩
              rw [getD_append_singleton]
              exact hsq_int
            · simp only [List.length_cons, List.length_nil, extPCRun, extPCEvalStep]
              have hidx : zAcc.length + (0 + 1 + 1) - 1 = zAcc.length + 1 := by omega
              rw [hidx]
              have hlen1 : (zAcc ++ [MvPolynomial.C scale_sq * zAcc.getD pk 0 +
                  MvPolynomial.C 0 * zAcc.getD pk 0]).length = zAcc.length + 1 := by simp
              rw [← hlen1, getD_append_singleton]
              dsimp only [pZ_scaled, rLine, extPCEvalStep]
              rw [map_mul, intToRatPoly_C, hpZ_eq]
              dsimp only [M']
              simp only [Int.cast_natCast, Nat.cast_mul, map_mul]
              ring
      obtain ⟨emit, D_new, hemit_pos, hemit_le2, hemit_val, hD_new_supp, hD_new_eq⟩ := hstep
      let zAcc' := extPCRun axiomsZ extDefsZ zAcc emit
      let pos_next := pos ++ [zAcc.length + emit.length - 1]
      let mults_next := mults ++ [D_new]
      have hzAcc'_len : zAcc'.length = zAcc.length + emit.length :=
        extPCRun_length axiomsZ extDefsZ zAcc emit
      have hinv_next : ∀ (i : Nat) (hi : i < (rAcc ++ [rLine]).length),
          pos_next[i]'(by dsimp only [pos_next]; simp [hplen]; simpa using hi) < zAcc'.length ∧
          SupportedOnPrimes B (mults_next[i]'(by dsimp only [mults_next]; simp [hmlen]; simpa using hi)) ∧
          intToRatPoly (zAcc'.getD (pos_next[i]'(by dsimp only [pos_next]; simp [hplen]; simpa using hi)) 0) =
            MvPolynomial.C ((mults_next[i]'(by dsimp only [mults_next]; simp [hmlen]; simpa using hi) : Nat) : ℚ) *
              scaleHom T ((rAcc ++ [rLine]).getD i 0) := by
        intro i hi
        simp only [List.length_append, List.length_singleton] at hi
        by_cases hilt : i < rAcc.length
        · have ⟨hpi, hmi, heqi⟩ := hinv i hilt
          have hp_eq : pos_next[i]'(by dsimp only [pos_next]; simp [hplen]; omega) = pos[i]'(by omega) := by
            dsimp only [pos_next]
            rw [List.getElem_append_left (by omega)]
          have hm_eq : mults_next[i]'(by dsimp only [mults_next]; simp [hmlen]; omega) =
              mults[i]'(by omega) := by
            dsimp only [mults_next]
            rw [List.getElem_append_left (by omega)]
          rw [hp_eq, hm_eq]
          refine ⟨by omega, hmi, ?_⟩
          rw [extPCRun_getD_prefix axiomsZ extDefsZ zAcc emit hpi]
          have hr_eq : (rAcc ++ [rLine]).getD i 0 = rAcc.getD i 0 := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hilt]
          rw [hr_eq]
          exact heqi
        · have hieq : i = rAcc.length := by omega
          subst hieq
          have hp_eq : pos_next[rAcc.length]'(by dsimp only [pos_next]; simp [hplen]) =
              zAcc.length + emit.length - 1 := by
            dsimp only [pos_next]
            rw [List.getElem_append_right (by omega)]
            simp [hplen]
          have hm_eq : mults_next[rAcc.length]'(by dsimp only [mults_next]; simp [hmlen]) = D_new := by
            dsimp only [mults_next]
            rw [List.getElem_append_right (by omega)]
            simp [hmlen]
          rw [hp_eq, hm_eq]
          refine ⟨by omega, hD_new_supp, ?_⟩
          have hr_eq : (rAcc ++ [rLine]).getD rAcc.length 0 = rLine := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          rw [hr_eq]
          exact hD_new_eq
      obtain ⟨zRest, pos', mults', hrest_len, hrest_val, hp'_len, hm'_len, hrest_inv⟩ :=
        ih (rAcc ++ [rLine]) zAcc' pos_next mults_next hss hden
          (fun t ht => hsc t (List.mem_cons_of_mem _ ht))
          (by dsimp only [pos_next]; simp [hplen])
          (by dsimp only [mults_next]; simp [hmlen])
          hinv_next
      refine ⟨emit ++ zRest, pos', mults', ?_, ?_, hp'_len, hm'_len, ?_⟩
      · simp only [List.length_append, List.length_cons]
        omega
      · exact (extPCStepsValid_append axiomsZ extDefsZ zAcc emit zRest).mpr ⟨hemit_val, hrest_val⟩
      · intro i hi
        rw [extPCRun_append]
        exact hrest_inv i hi

/-- **Master Rational-to-Integer Clearing Theorem (`ratToInt_extPC_clearing`):**
Translates ANY rational `ExtPCDeriv ℚ allowSqrt (axiomsZ.map intToRatPoly) target` into an integer
`ExtPCDeriv ℤ allowSqrt axiomsZ` (same `allowSqrt`!) of length `≤ 2 * π.steps.length` deriving
`zTarget` with `intToRatPoly zTarget = C (D : ℚ) * rename Sum.inl target`, where `D > 0` is
supported strictly on primes dividing `lineDenProd π * scalarDenProd π`. -/
theorem ratToInt_extPC_clearing {allowSqrt : Bool} {n : Nat}
    {axiomsZ : List (MvPolynomial (Fin n) ℤ)} {target : MvPolynomial (Fin n) ℚ}
    (π : ExtPCDeriv ℚ allowSqrt (axiomsZ.map intToRatPoly) target) :
    ∃ (D : Nat) (m : Nat) (extDefsZ : Fin m → MvPolynomial (Fin n ⊕ Fin m) ℤ)
      (zSteps : List (ExtPCStep ℤ n m)) (zTarget : MvPolynomial (Fin n ⊕ Fin m) ℤ),
      SupportedOnPrimes (lineDenProd π * scalarDenProd π) D ∧
      ExtDefsAcyclic extDefsZ ∧
      zSteps.length ≤ 2 * π.steps.length ∧
      extPCStepsValid allowSqrt axiomsZ extDefsZ [] zSteps ∧
      (extPCRun axiomsZ extDefsZ [] zSteps).getLast? = some zTarget ∧
      intToRatPoly zTarget = MvPolynomial.C (D : ℚ) * MvPolynomial.rename Sum.inl target := by
  let π0 := zeroUnusedExtDeriv π
  have hlines0 : π0.lines = π.lines := zeroUnusedExtDeriv_lines π
  have hL0 : lineDenProd π0 = lineDenProd π := by simp only [lineDenProd, hlines0]; rfl
  let B := lineDenProd π * scalarDenProd π
  have hQ_supp : ∀ j : Fin π0.numExt, SupportedOnPrimes B (ratPolyDenProd (π0.extDefs j)) := by
    intro j
    have hdvd := zeroUnused_extDef_denProd_dvd_lineDenProd π j
    rw [hL0] at hdvd
    exact supportedOnPrimes_of_dvd (ratPolyDenProd_pos _) (dvd_mul_of_dvd_left hdvd _)
  let T := scaleFactor π0.extDefs
  have hT_supp : ∀ j : Fin π0.numExt, SupportedOnPrimes B (T j) :=
    scaleFactor_supportedOnPrimes π0.extDefs hQ_supp
  obtain ⟨extDefsZ, hacycZ, hextZ⟩ := exists_scaled_intExtDefs π0.extAcyclic hQ_supp
  have hden_all : ∀ p ∈ extPCRun (axiomsZ.map intToRatPoly) π0.extDefs [] π0.steps,
      SupportedOnPrimes B (ratPolyDenProd p) := by
    intro p hp
    have hdvd := ratPolyDenProd_dvd_lineDenProd π0 hp
    rw [hL0] at hdvd
    exact supportedOnPrimes_of_dvd (ratPolyDenProd_pos p) (dvd_mul_of_dvd_left hdvd _)
  have hsc_all : ∀ s ∈ π0.steps, SupportedOnPrimes B (ratStepScalarDenProd s) := by
    intro s hs
    have hpos : 0 < ratStepScalarDenProd s := by
      cases s with
      | linComb _ _ α β => exact Nat.mul_pos α.den_pos β.den_pos
      | _ => exact Nat.one_pos
    have hdvd : ratStepScalarDenProd s ∣ scalarDenProd π :=
      List.dvd_prod (List.mem_map_of_mem hs)
    exact supportedOnPrimes_of_dvd hpos (dvd_mul_of_dvd_right hdvd _)
  obtain ⟨zSteps, pos', mults', hzlen, hzval, hp'_len, hm'_len, hinv⟩ :=
    compile_rat_to_int_steps axiomsZ π0.extDefs extDefsZ T hT_supp hextZ
      π0.steps [] [] [] [] π0.valid hden_all hsc_all rfl rfl (fun _ hi => nomatch hi)
  have hr_nonempty : 0 < (extPCRun (axiomsZ.map intToRatPoly) π0.extDefs [] π0.steps).length := by
    have hlast := π0.last_eq
    cases h : extPCRun (axiomsZ.map intToRatPoly) π0.extDefs [] π0.steps with
    | nil => rw [h] at hlast; simp at hlast
    | cons _ _ => simp
  let lastIdx := (extPCRun (axiomsZ.map intToRatPoly) π0.extDefs [] π0.steps).length - 1
  have hlast_lt : lastIdx < (extPCRun (axiomsZ.map intToRatPoly) π0.extDefs [] π0.steps).length := by
    omega
  have ⟨hpos_last, hD_supp, hz_last_eq⟩ := hinv lastIdx hlast_lt
  let pLast := pos'[lastIdx]'(by omega)
  let D := mults'[lastIdx]'(by omega)
  -- Trim `zSteps` to end exactly at `pLast` (or append one identity `linComb` step? Even simpler:
  -- since `pLast < zRun.length`, emit `zSteps` + `[.linComb pLast pLast 1 0]` if needed, or note
  -- `pLast = zRun.length - 1`! Let's check: in fact appending 0 lines isn't even needed if we just
  -- take `zSteps.take (pLast + 1)` — wait: `pLast < zRun.length = zSteps.length`, so `take`
  -- preserves `zSteps.length ≤ 2 * π.steps.length`!).
  have htake : ∀ (ts : List (ExtPCStep ℤ n π0.numExt)) (k : Nat),
      k < ts.length →
      extPCStepsValid allowSqrt axiomsZ extDefsZ [] ts →
      extPCStepsValid allowSqrt axiomsZ extDefsZ [] (ts.take (k + 1)) ∧
      (extPCRun axiomsZ extDefsZ [] (ts.take (k + 1))).getLast? =
        some ((extPCRun axiomsZ extDefsZ [] ts).getD k 0) := by
    intro ts k hk hts_val
    have hsplit : ts = ts.take (k + 1) ++ ts.drop (k + 1) := (List.take_append_drop (k + 1) ts).symm
    have hval_split : extPCStepsValid allowSqrt axiomsZ extDefsZ [] (ts.take (k + 1)) := by
      rw [hsplit] at hts_val
      exact ((extPCStepsValid_append axiomsZ extDefsZ [] _ _).mp hts_val).1
    have hrun_len : (extPCRun axiomsZ extDefsZ [] (ts.take (k + 1))).length = k + 1 := by
      rw [extPCRun_length, List.length_nil, zero_add, List.length_take]
      omega
    have hget_eq : (extPCRun axiomsZ extDefsZ [] ts).getD k 0 =
        (extPCRun axiomsZ extDefsZ [] (ts.take (k + 1))).getD k 0 := by
      conv_lhs => rw [hsplit, extPCRun_append]
      exact extPCRun_getD_prefix axiomsZ extDefsZ _ _ (by omega)
    refine ⟨hval_split, ?_⟩
    rw [hget_eq]
    set L := extPCRun axiomsZ extDefsZ [] (ts.take (k + 1))
    have hL_ne : L ≠ [] := by
      intro h0; rw [h0] at hrun_len; simp at hrun_len
    rw [List.getLast?_eq_some_getLast hL_ne, List.getLast_eq_getElem, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
    congr 2
    omega
  have hzlen_eq : (extPCRun axiomsZ extDefsZ [] zSteps).length = zSteps.length := by
    rw [extPCRun_length, List.length_nil, zero_add]
  have hpLast_lt : pLast < zSteps.length := by rw [← hzlen_eq]; exact hpos_last
  obtain ⟨htake_val, htake_last⟩ := htake zSteps pLast hpLast_lt hzval
  have hr_last_getD :
      (extPCRun (axiomsZ.map intToRatPoly) π0.extDefs [] π0.steps).getD lastIdx 0 =
        MvPolynomial.rename Sum.inl target := by
    set R := extPCRun (axiomsZ.map intToRatPoly) π0.extDefs [] π0.steps
    have hR_ne : R ≠ [] := by
      intro h0; rw [h0] at hr_nonempty; simp at hr_nonempty
    have hlast := π0.last_eq
    change R.getLast? = some (MvPolynomial.rename Sum.inl target) at hlast
    rw [List.getLast?_eq_some_getLast hR_ne, Option.some.injEq] at hlast
    rw [← hlast, List.getLast_eq_getElem, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hlast_lt, Option.getD_some]
  rw [hr_last_getD, scaleHom_rename_inl] at hz_last_eq
  have htake_len : (zSteps.take (pLast + 1)).length ≤ 2 * π.steps.length := by
    rw [List.length_take]
    exact le_trans (Nat.min_le_right _ _) hzlen
  refine ⟨D, π0.numExt, extDefsZ, zSteps.take (pLast + 1),
    (extPCRun axiomsZ extDefsZ [] zSteps).getD pLast 0,
    hD_supp, hacycZ, htake_len, htake_val, htake_last, hz_last_eq⟩

/-! ## Section 6: Alekseev Theorem 11 (`Ext-PC_ℚ^sqrt`) & Theorem 22 (No-`√` `BVP_n^2 → BVP_n`) -/

/-- Helper extracting an integer constant `M_Z` from `intToRatPoly z = C q`. -/
private theorem exists_int_const_of_intToRatPoly_eq_C {σ : Type} {z : MvPolynomial σ ℤ} {q : ℚ}
    (h : intToRatPoly z = MvPolynomial.C q) :
    ∃ M : ℤ, z = MvPolynomial.C M ∧ (M : ℚ) = q := by
  classical
  let M : ℤ := z.coeff 0
  have hM : (M : ℚ) = q := by
    have hc := congrArg (fun p : MvPolynomial σ ℚ => p.coeff 0) h
    unfold intToRatPoly at hc
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C] at hc
    simpa [M] using hc
  refine ⟨M, ?_, hM⟩
  apply intToRatPoly_injective
  rw [h, ← hM, intToRatPoly_C]

/-- Transport an `ExtPCDeriv` along an equality of axiom lists. -/
private def castDerivAxioms {R : Type} [CommRing R] {allowSqrt : Bool} {n : Nat}
    {ax₁ ax₂ : List (MvPolynomial (Fin n) R)} {target : MvPolynomial (Fin n) R}
    (h : ax₁ = ax₂) (π : ExtPCDeriv R allowSqrt ax₁ target) :
    ExtPCDeriv R allowSqrt ax₂ target := by
  subst h; exact π

private theorem castDerivAxioms_denProds {allowSqrt : Bool} {n : Nat}
    {ax₁ ax₂ : List (MvPolynomial (Fin n) ℚ)} {target : MvPolynomial (Fin n) ℚ}
    (h : ax₁ = ax₂) (π : ExtPCDeriv ℚ allowSqrt ax₁ target) :
    lineDenProd (castDerivAxioms h π) = lineDenProd π ∧
    scalarDenProd (castDerivAxioms h π) = scalarDenProd π := by
  subst h; exact ⟨rfl, rfl⟩

private theorem le_of_sq_le_sq {a b : Nat} (h : a ^ 2 ≤ b ^ 2) : a ≤ b := by
  by_contra hgt
  have hge : b + 1 ≤ a := Nat.lt_of_not_ge hgt
  nlinarith

/-- **Alekseev Theorem 11 (`alekseev21_thm11_extPCRat_sqrt_bvp_lb`):**
For EVERY `n ≥ 1` and EVERY `Ext-PC_ℚ^sqrt` refutation `π` of `BVP_n`:
1. **Charged-scalar lower bound:** `2 ^ (n - 1) ≤ π.ratSizeFull`,
2. **Uncharged line-only lower bound (via Cramer `2×2`-minor re-parametrization):**
   `2 ^ (n - 1) ≤ 5 * π.ratSizeLines ^ 2` and `2 ^ ((n - 1) / 2) ≤ 3 * π.ratSizeLines`. -/
theorem alekseev21_thm11_extPCRat_sqrt_bvp_lb {n : Nat} (hn : 1 ≤ n)
    (π : ExtPCRefutation ℚ true (bvpAxioms ℚ n)) :
    2 ^ (n - 1) ≤ π.ratSizeFull ∧
    2 ^ (n - 1) ≤ 5 * π.ratSizeLines ^ 2 ∧
    2 ^ ((n - 1) / 2) ≤ 3 * π.ratSizeLines := by
  have hcore : ∀ (ρ : ExtPCRefutation ℚ true (bvpAxioms ℚ n)),
      2 ^ (2 ^ (n - 1)) ≤ ρ.finalConst.num.natAbs * lineDenProd ρ.deriv * scalarDenProd ρ.deriv := by
    intro ρ
    let ρd := castDerivAxioms (map_intToRatPoly_bvpAxioms n).symm ρ.deriv
    have ⟨hLd, hSd⟩ := castDerivAxioms_denProds (map_intToRatPoly_bvpAxioms n).symm ρ.deriv
    obtain ⟨D, m, extDefsZ, zSteps, zTarget, hD_supp, hacycZ, _, hzval, hzlast, hzeq⟩ :=
      ratToInt_extPC_clearing ρd
    rw [MvPolynomial.rename_C, ← map_mul] at hzeq
    obtain ⟨MZ, hzTarget_eq, hMZ_eq⟩ := exists_int_const_of_intToRatPoly_eq_C hzeq
    have hMZ_ne : MZ ≠ 0 := by
      intro h0
      rw [h0, Int.cast_zero] at hMZ_eq
      have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD_supp.1)
      exact mul_ne_zero hD_ne ρ.finalConst_ne_zero hMZ_eq.symm
    let πZ : ExtPCRefutation ℤ true (bvpAxioms ℤ n) :=
      { finalConst := MZ
        finalConst_ne_zero := hMZ_ne
        deriv :=
          { numExt := m
            extDefs := extDefsZ
            extAcyclic := hacycZ
            steps := zSteps
            valid := hzval
            last_eq := by rw [hzlast, hzTarget_eq, MvPolynomial.rename_C] } }
    have hpr_dvd : ∀ p : Nat, p.Prime → p ≤ 2 ^ n →
        p ∣ ρ.finalConst.num.natAbs * lineDenProd ρ.deriv * scalarDenProd ρ.deriv := by
      intro p hp hple
      have hpMZ : p ∣ MZ.natAbs := extPCInt_bvp_prime_dvd_natAbs πZ hp hple
      have hmulZ : MZ * (ρ.finalConst.den : ℤ) = (D : ℤ) * ρ.finalConst.num := by
        have h1 : (MZ : ℚ) * (ρ.finalConst.den : ℚ) = (D : ℚ) * (ρ.finalConst.num : ℚ) := by
          have hdn : (ρ.finalConst.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr ρ.finalConst.den_nz
          have hr : ρ.finalConst * (ρ.finalConst.den : ℚ) = (ρ.finalConst.num : ℚ) := by
            have h := div_mul_cancel₀ (ρ.finalConst.num : ℚ) hdn; rwa [Rat.num_div_den] at h
          rw [hMZ_eq, mul_assoc, hr]
        exact_mod_cast h1
      have habs : MZ.natAbs * ρ.finalConst.den = D * ρ.finalConst.num.natAbs := by
        have h := congrArg Int.natAbs hmulZ
        simpa [Int.natAbs_mul] using h
      have hp_prod : p ∣ D * ρ.finalConst.num.natAbs := by
        rw [← habs]; exact dvd_mul_of_dvd_left hpMZ _
      rcases hp.dvd_mul.mp hp_prod with hpD | hpNum
      · have hpB : p ∣ lineDenProd ρ.deriv * scalarDenProd ρ.deriv := by
          rw [← hLd, ← hSd]; exact hD_supp.2 p hp hpD
        rw [mul_assoc]
        exact dvd_mul_of_dvd_right hpB _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpNum _) _
    have hprim_dvd : primorial (2 ^ n) ∣
        ρ.finalConst.num.natAbs * lineDenProd ρ.deriv * scalarDenProd ρ.deriv :=
      primorial_dvd_of_forall_prime_dvd hpr_dvd
    have hpos : 0 < ρ.finalConst.num.natAbs * lineDenProd ρ.deriv * scalarDenProd ρ.deriv :=
      Nat.mul_pos (Nat.mul_pos (Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr ρ.finalConst_ne_zero))
        (lineDenProd_pos ρ.deriv)) (scalarDenProd_pos ρ.deriv)
    exact le_trans (two_pow_half_pow_le_primorial hn) (Nat.le_of_dvd hpos hprim_dvd)
  have hpart1 : 2 ^ (n - 1) ≤ π.ratSizeFull := by
    have hpow : 2 ^ (2 ^ (n - 1)) ≤ 2 ^ π.ratSizeFull := by
      calc
        2 ^ (2 ^ (n - 1))
          ≤ π.finalConst.num.natAbs * lineDenProd π.deriv * scalarDenProd π.deriv := hcore π
        _ ≤ 2 ^ π.ratSizeLines * 2 ^ (π.deriv.steps.map ratStepScalarSize).sum :=
            Nat.mul_le_mul (num_mul_lineDenProd_le_two_pow_ratSizeLines π)
              (scalarDenProd_le_two_pow_scalarSize π.deriv)
        _ = 2 ^ π.ratSizeFull := (pow_add 2 _ _).symm
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp hpow
  let πc : ExtPCRefutation ℚ true (bvpAxioms ℚ n) :=
    { finalConst := π.finalConst
      finalConst_ne_zero := π.finalConst_ne_zero
      deriv := cramerReparamDeriv π.deriv }
  have hlines_c : πc.ratSizeLines = π.ratSizeLines := by
    change ((cramerReparamDeriv π.deriv).lines.map ratPolyBitSize).sum =
      (π.deriv.lines.map ratPolyBitSize).sum
    rw [cramerReparamDeriv_lines π.deriv]; rfl
  have hpart2 : 2 ^ (n - 1) ≤ 5 * π.ratSizeLines ^ 2 := by
    have hpow : 2 ^ (2 ^ (n - 1)) ≤ 2 ^ (π.ratSizeLines + 4 * π.ratSizeLines ^ 2) := by
      calc
        2 ^ (2 ^ (n - 1))
          ≤ πc.finalConst.num.natAbs * lineDenProd πc.deriv * scalarDenProd πc.deriv := hcore πc
        _ ≤ 2 ^ πc.ratSizeLines * 2 ^ (4 * π.ratSizeLines ^ 2) :=
            Nat.mul_le_mul (num_mul_lineDenProd_le_two_pow_ratSizeLines πc)
              (cramerReparamDeriv_scalarDenProd_le π.deriv)
        _ = 2 ^ (π.ratSizeLines + 4 * π.ratSizeLines ^ 2) := by rw [hlines_c, ← pow_add]
    have hexp : 2 ^ (n - 1) ≤ π.ratSizeLines + 4 * π.ratSizeLines ^ 2 :=
      (Nat.pow_le_pow_iff_right (by norm_num)).mp hpow
    have hsq : π.ratSizeLines ≤ π.ratSizeLines ^ 2 := by
      rw [sq]; exact Nat.le_mul_self _
    omega
  have hpart3 : 2 ^ ((n - 1) / 2) ≤ 3 * π.ratSizeLines := by
    apply le_of_sq_le_sq
    calc
      (2 ^ ((n - 1) / 2)) ^ 2 = 2 ^ (2 * ((n - 1) / 2)) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ 5 * π.ratSizeLines ^ 2 := hpart2
      _ ≤ 9 * π.ratSizeLines ^ 2 := by omega
      _ = (3 * π.ratSizeLines) ^ 2 := by ring
  exact ⟨hpart1, hpart2, hpart3⟩

/-- **Alekseev Theorem 22 (`alekseev21_thm22_extPCRat_noSqrt_bvpSq_to_bvp_lb`):**
For EVERY `n ≥ 1` and EVERY square-root-free `Ext-PC_ℚ` derivation `π` of `BVP_n` from `(BVP_n)^2`
and Boolean axioms:
1. `2 ^ (n - 1) ≤ π.ratSizeFull`,
2. `2 ^ (n - 1) ≤ 5 * π.ratSizeLines ^ 2` and `2 ^ ((n - 1) / 2) ≤ 3 * π.ratSizeLines`. -/
theorem alekseev21_thm22_extPCRat_noSqrt_bvpSq_to_bvp_lb {n : Nat} (hn : 1 ≤ n)
    (π : ExtPCDeriv ℚ false (bvpSqAxioms ℚ n) (bvpPoly ℚ n)) :
    2 ^ (n - 1) ≤ π.ratSizeFull ∧
    2 ^ (n - 1) ≤ 5 * π.ratSizeLines ^ 2 ∧
    2 ^ ((n - 1) / 2) ≤ 3 * π.ratSizeLines := by
  have hcore : ∀ (ρ : ExtPCDeriv ℚ false (bvpSqAxioms ℚ n) (bvpPoly ℚ n)),
      2 ^ (2 ^ (n - 1)) ≤ lineDenProd ρ * scalarDenProd ρ := by
    intro ρ
    let ρd := castDerivAxioms (map_intToRatPoly_bvpSqAxioms n).symm ρ
    have ⟨hLd, hSd⟩ := castDerivAxioms_denProds (map_intToRatPoly_bvpSqAxioms n).symm ρ
    obtain ⟨D, m, extDefsZ, zSteps, zTarget, hD_supp, hacycZ, _, hzval, hzlast, hzeq⟩ :=
      ratToInt_extPC_clearing ρd
    have hzTarget_eq : zTarget = MvPolynomial.rename Sum.inl (MvPolynomial.C (D : ℤ) * bvpPoly ℤ n) := by
      apply intToRatPoly_injective
      rw [hzeq, intToRatPoly_rename, map_mul, intToRatPoly_C, intToRatPoly_bvpPoly, map_mul,
        MvPolynomial.rename_C, Int.cast_natCast]
    let πZ : ExtPCDeriv ℤ false (bvpSqAxioms ℤ n) (MvPolynomial.C (D : ℤ) * bvpPoly ℤ n) :=
      { numExt := m
        extDefs := extDefsZ
        extAcyclic := hacycZ
        steps := zSteps
        valid := hzval
        last_eq := by rw [hzlast, hzTarget_eq] }
    have hpr_dvd : ∀ p : Nat, p.Prime → p ≤ 2 ^ n → p ∣ lineDenProd ρ * scalarDenProd ρ := by
      intro p hp hple
      have hpD : p ∣ D := by
        have hZ := extPCInt_noSqrt_bvpSq_dvd_mult πZ hp.one_le hple
        exact Int.natCast_dvd_natCast.mp hZ
      rw [← hLd, ← hSd]
      exact hD_supp.2 p hp hpD
    have hprim_dvd : primorial (2 ^ n) ∣ lineDenProd ρ * scalarDenProd ρ :=
      primorial_dvd_of_forall_prime_dvd hpr_dvd
    exact le_trans (two_pow_half_pow_le_primorial hn)
      (Nat.le_of_dvd (Nat.mul_pos (lineDenProd_pos ρ) (scalarDenProd_pos ρ)) hprim_dvd)
  have hpart1 : 2 ^ (n - 1) ≤ π.ratSizeFull := by
    have hpow : 2 ^ (2 ^ (n - 1)) ≤ 2 ^ π.ratSizeFull := by
      calc
        2 ^ (2 ^ (n - 1))
          ≤ lineDenProd π * scalarDenProd π := hcore π
        _ ≤ 2 ^ π.ratSizeLines * 2 ^ (π.steps.map ratStepScalarSize).sum :=
            Nat.mul_le_mul (lineDenProd_le_two_pow_ratSizeLines π)
              (scalarDenProd_le_two_pow_scalarSize π)
        _ = 2 ^ π.ratSizeFull := (pow_add 2 _ _).symm
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp hpow
  let πc := cramerReparamDeriv π
  have hlines_c : πc.ratSizeLines = π.ratSizeLines := by
    change ((cramerReparamDeriv π).lines.map ratPolyBitSize).sum =
      (π.lines.map ratPolyBitSize).sum
    rw [cramerReparamDeriv_lines π]; rfl
  have hpart2 : 2 ^ (n - 1) ≤ 5 * π.ratSizeLines ^ 2 := by
    have hpow : 2 ^ (2 ^ (n - 1)) ≤ 2 ^ (π.ratSizeLines + 4 * π.ratSizeLines ^ 2) := by
      calc
        2 ^ (2 ^ (n - 1))
          ≤ lineDenProd πc * scalarDenProd πc := hcore πc
        _ ≤ 2 ^ πc.ratSizeLines * 2 ^ (4 * π.ratSizeLines ^ 2) :=
            Nat.mul_le_mul (lineDenProd_le_two_pow_ratSizeLines πc)
              (cramerReparamDeriv_scalarDenProd_le π)
        _ = 2 ^ (π.ratSizeLines + 4 * π.ratSizeLines ^ 2) := by rw [hlines_c, ← pow_add]
    have hexp : 2 ^ (n - 1) ≤ π.ratSizeLines + 4 * π.ratSizeLines ^ 2 :=
      (Nat.pow_le_pow_iff_right (by norm_num)).mp hpow
    have hsq : π.ratSizeLines ≤ π.ratSizeLines ^ 2 := by rw [sq]; exact Nat.le_mul_self _
    omega
  have hpart3 : 2 ^ ((n - 1) / 2) ≤ 3 * π.ratSizeLines := by
    apply le_of_sq_le_sq
    calc
      (2 ^ ((n - 1) / 2)) ^ 2 = 2 ^ (2 * ((n - 1) / 2)) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ 5 * π.ratSizeLines ^ 2 := hpart2
      _ ≤ 9 * π.ratSizeLines ^ 2 := by omega
      _ = (3 * π.ratSizeLines) ^ 2 := by ring
  exact ⟨hpart1, hpart2, hpart3⟩

/-- **Contrast Upper Bound WITH Square Root (`bvpSq_to_bvp_sqrt_two_step_deriv`):**
With the square-root rule (`Ext-PC_ℚ^sqrt`), deriving `BVP_n` from `(BVP_n)^2` takes literally
**2 steps** (`.origAxiom 0`, `.sqrt 0 (bvpPoly ℚ n)`), contrasting exponentially with Theorem 22! -/
noncomputable def bvpSq_to_bvp_sqrt_two_step_deriv (n : Nat) :
    ExtPCDeriv ℚ true (bvpSqAxioms ℚ n) (bvpPoly ℚ n) where
  numExt := 0
  extDefs := fun k => Fin.elim0 k
  extAcyclic := fun k => Fin.elim0 k
  steps := [.origAxiom 0, .sqrt 0 (MvPolynomial.rename Sum.inl (bvpPoly ℚ n))]
  valid := by
    simp [extPCStepsValid, extPCStepValid, extPCEvalStep, bvpSqAxioms, map_pow]
  last_eq := by
    simp [extPCRun, extPCEvalStep]

/-- Step count and polynomial bit-size upper bound for `bvpSq_to_bvp_sqrt_two_step_deriv`. -/
theorem bvpSq_to_bvp_sqrt_two_step_size (n : Nat) :
    (bvpSq_to_bvp_sqrt_two_step_deriv n).steps.length = 2 ∧
    (bvpSq_to_bvp_sqrt_two_step_deriv n).ratSizeFull =
      ratPolyBitSize (bvpPoly ℚ n ^ 2) + ratPolyBitSize (bvpPoly ℚ n) := by
  refine ⟨rfl, ?_⟩
  unfold ExtPCDeriv.ratSizeFull ExtPCDeriv.ratSizeLines ExtPCDeriv.lines
    bvpSq_to_bvp_sqrt_two_step_deriv
  simp only [extPCRun, extPCEvalStep, bvpSqAxioms, List.getD_cons_zero, List.nil_append,
    List.cons_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    ratStepScalarSize, add_zero]
  rw [ratPolyBitSize_rename_eq Sum.inl_injective, ratPolyBitSize_rename_eq Sum.inl_injective]

end PNP.Alekseev21RationalToIntClearingLB
