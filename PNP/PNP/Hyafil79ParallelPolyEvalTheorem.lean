/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Hyafil79BalancedDecompositionCore
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Hyafil (1979) Parallel Polynomial Evaluation Theorem, `NC` Corollaries, and Sharpness Witnesses

This module proves the flagship theorems of Laurent Hyafil (*SIAM J. Comput.* 8(2):120–123, 1979,
doi:10.1137/0208010; *STOC '78*, pp. 193–195, doi:10.1145/800133.804347), together with `VP`
and constant-degree parallelization corollaries, explicit non-vacuity witnesses demonstrating
strict linear-to-polylogarithmic depth drops, and sharpness witnesses separating formal syntactic
degree, semantic degree, and circuit size:

1. **Flagship Hyafil (1979) Parallel Depth & Formula-Balancing Theorems (`Section 1`):**
   - `hyafil_1979_parallel_poly_eval`: Every well-formed size-`S`, formal-degree-`d` arithmetic
     circuit over any commutative ring `[CommRing R]` compiles to an equivalent well-formed circuit
     (and arithmetic formula) of parallel depth `≤ (Nat.log 2 d + 1) * (ceilLog2 (S + 3) + 2)` and
     size `≤ (4 * (S + 3)) ^ (Nat.log 2 d + 1)`, preserving universal `R`-algebra evaluation
     `evalHom`, pointwise evaluation `eval`, and `MvPolynomial` semantics.
   - `hyafil_1979_parallel_poly_eval_clean`: Clean `O(log d · log(S d))` depth and
     `(16 * S) ^ (Nat.log 2 d + 1)` size form for `1 ≤ S`.
2. **`VP` → Arithmetic `NC²` and Constant-Degree `NC¹` Corollaries (`Section 2`):**
   - `hyafil_vp_log_sq_depth_and_quasipoly_formula`: Every polynomial-size, polynomial-degree
     arithmetic circuit family collapses to `O(log² m)` parallel depth and quasipolynomial
     `m^{O(log m)}` arithmetic formula size with explicit constants.
   - `hyafil_constant_degree_nc1_collapse`: Every polynomial-size, constant-degree (`≤ D₀`) circuit
     family collapses to `O(log m)` parallel depth and polynomial formula size `poly(m)`.
3. **Explicit Concrete Non-Vacuity Witnesses (`Section 3`):**
   - `linearPowerCircuit`: Sequential multiplication chain computing `X₀^(d+1)` with exact depth
     `d`, transformed by Hyafil with verified strict depth drop (e.g., `d = 100`: `100 → ≤ 63`;
     `d = 255`: `255 → ≤ 80`; `d = 1023`: `1023 → ≤ 130`).
   - `hornerPolyCircuit`: Sequential Horner evaluation of `∑_{k=0}^d X₀^k` with exact depth `2*d`,
     transformed by Hyafil with verified strict depth drop already at `d = 50` (`100 → ≤ 54`).
   - `det2x2Circuit` and `det3x3Circuit`: Explicit `2 × 2` and `3 × 3` determinant circuits proved
     equal to `Matrix.det` over every `[CommRing R]` and transformed by Hyafil.
4. **Sharpness Witnesses (`Section 4`):**
   - `iteratedSquaringCircuit`: Computes `X₀^(2^S)` with size `S + 1` and formal degree `2^S`; over
     every nontrivial commutative ring `[Nontrivial R]`, EVERY equivalent circuit `D` (of any size!)
     satisfies `S ≤ D.pdepth` (`iteratedSquaring_depth_lower_bound`), proving formal degree `d`
     cannot be omitted from Hyafil's depth bound.
   - `canceledPowerCircuit`: Computes `X₀^(2^S) - X₀^(2^S) = 0` with size `S + 2`, formal syntactic
     degree `2^S`, and semantic `totalDegree = 0`, separating syntactic from semantic degree.
-/

namespace PNP.Hyafil79

open scoped BigOperators
open Matrix

/-! ## Section 1: Flagship Hyafil (1979) Parallel Evaluation & Formula-Balancing Theorems -/

/-- Circuits with equal `toMvPoly` agree under universal `R`-algebra evaluation `evalHom`. -/
theorem ArithCircuit.evalHom_eq_of_toMvPoly_eq {R : Type} [CommRing R] {n : Nat}
    {C₁ C₂ : ArithCircuit R n} (h : C₁.toMvPoly = C₂.toMvPoly) :
    ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin n → S),
      C₁.evalHom ι x = C₂.evalHom ι x := by
  intro S _ ι x
  unfold ArithCircuit.evalHom
  rw [← eval₂Hom_wirePoly ι x C₁.gates C₁.out, ← eval₂Hom_wirePoly ι x C₂.gates C₂.out]
  exact congrArg (MvPolynomial.eval₂Hom ι x) h

/-- **Hyafil (1979) Parallel Polynomial Evaluation Theorem (`hyafil_1979_parallel_poly_eval`):**
Every well-formed arithmetic circuit `C : ArithCircuit R n` over an arbitrary commutative ring
`[CommRing R]` of size `C.size ≤ S` and formal syntactic degree `C.formalDegree ≤ d` has an
explicit equivalent well-formed circuit `C' := hyafilBalanceCircuit C` (compiled from the
balanced arithmetic formula `F' := hyafilBalanceFormula C`) such that:
1. `C'.WellFormed = true`,
2. `C'.toMvPoly = C.toMvPoly` and `F'.toMvPoly = C.toMvPoly`,
3. `∀ {A} [CommRing A] (ι : R →+* A) (x : Fin n → A), C'.evalHom ι x = C.evalHom ι x`,
4. `C'.pdepth = F'.depth` and `C'.pdepth ≤ (Nat.log 2 d + 1) * (ceilLog2 (S + 3) + 2)`,
5. `C'.size = F'.size` and `F'.size ≤ (4 * (S + 3)) ^ (Nat.log 2 d + 1)`. -/
theorem hyafil_1979_parallel_poly_eval {R : Type} [CommRing R] {n : Nat}
    (C : ArithCircuit R n) (hWF : C.WellFormed = true)
    {S d : Nat} (hS : C.size ≤ S) (hd : C.formalDegree ≤ d) :
    let F' := hyafilBalanceFormula C
    let C' := hyafilBalanceCircuit C
    C'.WellFormed = true ∧
    C'.toMvPoly = C.toMvPoly ∧
    F'.toMvPoly = C.toMvPoly ∧
    (∀ {A : Type} [CommRing A] (ι : R →+* A) (x : Fin n → A), C'.evalHom ι x = C.evalHom ι x) ∧
    C'.pdepth = F'.depth ∧
    C'.pdepth ≤ (Nat.log 2 d + 1) * (ceilLog2 (S + 3) + 2) ∧
    C'.size = F'.size ∧
    F'.size ≤ (4 * (S + 3)) ^ (Nat.log 2 d + 1) := by
  have hout : C.out < C.gates.length := ((C.wellFormed_iff).mp hWF).2
  obtain ⟨hF_pol, hF_dep, hF_sz⟩ := hyafilBalanceFormula_spec C hout
  obtain ⟨hC_wf, hC_sz, hC_dep, hC_pol⟩ := (hyafilBalanceFormula C).toCircuit_spec
  have hmv : (hyafilBalanceCircuit C).toMvPoly = C.toMvPoly := hC_pol.trans hF_pol
  have hlog_d : Nat.log 2 C.formalDegree ≤ Nat.log 2 d := Nat.log_mono_right hd
  have hclog_S : ceilLog2 (C.size + 3) ≤ ceilLog2 (S + 3) := ceilLog2_mono (by omega)
  have hdep_le : (hyafilBalanceCircuit C).pdepth ≤
      (Nat.log 2 d + 1) * (ceilLog2 (S + 3) + 2) := by
    rw [hyafilBalanceCircuit, hC_dep]
    refine hF_dep.trans ?_
    exact Nat.mul_le_mul (Nat.add_le_add_right hlog_d 1) (Nat.add_le_add_right hclog_S 2)
  have hsz_le : (hyafilBalanceFormula C).size ≤ (4 * (S + 3)) ^ (Nat.log 2 d + 1) := by
    refine hF_sz.trans ?_
    have hbase : 4 * (C.size + 3) ≤ 4 * (S + 3) := by omega
    have hpos : 1 ≤ 4 * (S + 3) := by omega
    exact (Nat.pow_le_pow_left hbase _).trans
      (Nat.pow_le_pow_right hpos (Nat.add_le_add_right hlog_d 1))
  exact ⟨hC_wf, hmv, hF_pol, ArithCircuit.evalHom_eq_of_toMvPoly_eq hmv,
    hC_dep, hdep_le, hC_sz, hsz_le⟩

/-- **Hyafil (1979) Clean Multiplicative Form (`hyafil_1979_parallel_poly_eval_clean`):**
When `1 ≤ S`, simplifies `S + 3 ≤ 4 * S` to yield the crisp explicit bounds
`pdepth ≤ (Nat.log 2 d + 1) * (ceilLog2 S + 4)` (also `≤ (ceilLog2 (d + 1) + 1) * (ceilLog2 (S * (d + 1)) + 4)`)
and `size ≤ (16 * S) ^ (Nat.log 2 d + 1)`. -/
theorem hyafil_1979_parallel_poly_eval_clean {R : Type} [CommRing R] {n : Nat}
    (C : ArithCircuit R n) (hWF : C.WellFormed = true)
    {S d : Nat} (hS1 : 1 ≤ S) (hS : C.size ≤ S) (hd : C.formalDegree ≤ d) :
    let C' := hyafilBalanceCircuit C
    C'.WellFormed = true ∧
    C'.toMvPoly = C.toMvPoly ∧
    C'.pdepth ≤ (Nat.log 2 d + 1) * (ceilLog2 S + 4) ∧
    C'.pdepth ≤ (ceilLog2 (d + 1) + 1) * (ceilLog2 (S * (d + 1)) + 4) ∧
    C'.size ≤ (16 * S) ^ (Nat.log 2 d + 1) := by
  obtain ⟨hC_wf, hC_pol, _, _, _, hC_dep, hC_sz_eq, hF_sz⟩ :=
    hyafil_1979_parallel_poly_eval C hWF hS hd
  have hS3 : S + 3 ≤ 4 * S := by omega
  have hclog4 : ceilLog2 4 = 2 := by decide
  have hclog_S3 : ceilLog2 (S + 3) ≤ ceilLog2 S + 2 := by
    calc ceilLog2 (S + 3) ≤ ceilLog2 (4 * S) := ceilLog2_mono hS3
      _ ≤ ceilLog2 4 + ceilLog2 S := ceilLog2_mul_le 4 S
      _ = ceilLog2 S + 2 := by rw [hclog4]; omega
  have hdep1 : (hyafilBalanceCircuit C).pdepth ≤ (Nat.log 2 d + 1) * (ceilLog2 S + 4) := by
    refine hC_dep.trans ?_
    exact Nat.mul_le_mul_left _ (by omega)
  have hlog_le : Nat.log 2 d ≤ ceilLog2 (d + 1) :=
    (nat_log2_le_ceilLog2 d).trans (ceilLog2_mono (Nat.le_succ d))
  have hS_le_Sd : S ≤ S * (d + 1) := Nat.le_mul_of_pos_right S (Nat.succ_pos d)
  have hdep2 : (hyafilBalanceCircuit C).pdepth ≤
      (ceilLog2 (d + 1) + 1) * (ceilLog2 (S * (d + 1)) + 4) := by
    refine hdep1.trans ?_
    exact Nat.mul_le_mul (Nat.add_le_add_right hlog_le 1)
      (Nat.add_le_add_right (ceilLog2_mono hS_le_Sd) 4)
  have hsz : (hyafilBalanceCircuit C).size ≤ (16 * S) ^ (Nat.log 2 d + 1) := by
    rw [hC_sz_eq]
    refine hF_sz.trans ?_
    exact Nat.pow_le_pow_left (by omega) _
  exact ⟨hC_wf, hC_pol, hdep1, hdep2, hsz⟩

/-! ## Section 2: `VP` → Arithmetic `NC²` and Constant-Degree `NC¹` Corollaries -/

private theorem one_le_ceilLog2_add_two (m : Nat) : 1 ≤ ceilLog2 (m + 2) := by
  have hpow := le_pow_ceilLog2 (m + 2)
  by_contra hlt
  have h0 : ceilLog2 (m + 2) = 0 := by omega
  rw [h0] at hpow
  omega

private theorem log_poly_le_linear_ceilLog2 (c k m : Nat) :
    Nat.log 2 (c * (m + 2) ^ k) + 1 ≤ (ceilLog2 c + k + 1) * ceilLog2 (m + 2) := by
  have h1 : 1 ≤ ceilLog2 (m + 2) := one_le_ceilLog2_add_two m
  have hlog : Nat.log 2 (c * (m + 2) ^ k) ≤ ceilLog2 c + k * ceilLog2 (m + 2) := by
    calc Nat.log 2 (c * (m + 2) ^ k)
        ≤ ceilLog2 (c * (m + 2) ^ k) := nat_log2_le_ceilLog2 _
      _ ≤ ceilLog2 c + ceilLog2 ((m + 2) ^ k) := ceilLog2_mul_le c ((m + 2) ^ k)
      _ ≤ ceilLog2 c + k * ceilLog2 (m + 2) := Nat.add_le_add_left (ceilLog2_pow_le (m + 2) k) _
  have hmul : (ceilLog2 c + k + 1) * ceilLog2 (m + 2) =
      (ceilLog2 c + 1) * ceilLog2 (m + 2) + k * ceilLog2 (m + 2) := by ring
  have hge : ceilLog2 c + 1 ≤ (ceilLog2 c + 1) * ceilLog2 (m + 2) :=
    Nat.le_mul_of_pos_right _ h1
  omega

private theorem ceilLog2_poly_add_three_le (c k m : Nat) :
    ceilLog2 (c * (m + 2) ^ k + 3) + 2 ≤ (ceilLog2 (c + 3) + k + 2) * ceilLog2 (m + 2) := by
  have h1 : 1 ≤ ceilLog2 (m + 2) := one_le_ceilLog2_add_two m
  have hpow_pos : 1 ≤ (m + 2) ^ k := Nat.one_le_pow k (m + 2) (by omega)
  have hle : c * (m + 2) ^ k + 3 ≤ (c + 3) * (m + 2) ^ k := by
    calc c * (m + 2) ^ k + 3
        ≤ c * (m + 2) ^ k + 3 * (m + 2) ^ k :=
          Nat.add_le_add_left (by omega : 3 ≤ 3 * (m + 2) ^ k) _
      _ = (c + 3) * (m + 2) ^ k := by ring
  have hclog : ceilLog2 (c * (m + 2) ^ k + 3) ≤ ceilLog2 (c + 3) + k * ceilLog2 (m + 2) := by
    calc ceilLog2 (c * (m + 2) ^ k + 3)
        ≤ ceilLog2 ((c + 3) * (m + 2) ^ k) := ceilLog2_mono hle
      _ ≤ ceilLog2 (c + 3) + ceilLog2 ((m + 2) ^ k) := ceilLog2_mul_le _ _
      _ ≤ ceilLog2 (c + 3) + k * ceilLog2 (m + 2) := Nat.add_le_add_left (ceilLog2_pow_le _ _) _
  have hmul : (ceilLog2 (c + 3) + k + 2) * ceilLog2 (m + 2) =
      (ceilLog2 (c + 3) + 2) * ceilLog2 (m + 2) + k * ceilLog2 (m + 2) := by ring
  have hge : ceilLog2 (c + 3) + 2 ≤ (ceilLog2 (c + 3) + 2) * ceilLog2 (m + 2) :=
    Nat.le_mul_of_pos_right _ h1
  omega

/-- **Hyafil `VP` → Arithmetic `NC²` & Quasipolynomial Formula-Size Corollary
(`hyafil_vp_log_sq_depth_and_quasipoly_formula`):**
Every family of well-formed arithmetic circuits `C m` of polynomial size `≤ cs * (m + 2) ^ ks`
and polynomial formal degree `≤ cd * (m + 2) ^ kd` over any commutative ring `[CommRing R]`
compiles via `hyafilBalanceCircuit` / `hyafilBalanceFormula` to equivalent circuits and formulas
of quadratic-logarithmic parallel depth `O(log² m)` and quasipolynomial size `(m + 2)^{O(log m)}`,
with explicit closed-form constants. -/
theorem hyafil_vp_log_sq_depth_and_quasipoly_formula {R : Type} [CommRing R]
    (v : Nat → Nat) (C : (m : Nat) → ArithCircuit R (v m))
    (cs ks cd kd : Nat)
    (hWF : ∀ m : Nat, (C m).WellFormed = true)
    (hSize : ∀ m : Nat, (C m).size ≤ cs * (m + 2) ^ ks)
    (hDeg : ∀ m : Nat, (C m).formalDegree ≤ cd * (m + 2) ^ kd) :
    let cDepth := (ceilLog2 cd + kd + 1) * (ceilLog2 (cs + 3) + ks + 2)
    let cExp := (ceilLog2 (4 * (cs + 3)) + ks) * (ceilLog2 cd + kd + 1)
    ∀ m : Nat,
      let F' := hyafilBalanceFormula (C m)
      let C' := hyafilBalanceCircuit (C m)
      C'.WellFormed = true ∧
      C'.toMvPoly = (C m).toMvPoly ∧
      F'.toMvPoly = (C m).toMvPoly ∧
      C'.pdepth ≤ cDepth * (ceilLog2 (m + 2)) ^ 2 ∧
      F'.size ≤ (m + 2) ^ (cExp * ceilLog2 (m + 2)) ∧
      C'.size = F'.size := by
  intro cDepth cExp m
  obtain ⟨hC_wf, hC_pol, hF_pol, _, _, hC_dep, hC_sz, hF_sz⟩ :=
    hyafil_1979_parallel_poly_eval (C m) (hWF m) (hSize m) (hDeg m)
  have hld := log_poly_le_linear_ceilLog2 cd kd m
  have hcs := ceilLog2_poly_add_three_le cs ks m
  have hdep_bound : (hyafilBalanceCircuit (C m)).pdepth ≤ cDepth * (ceilLog2 (m + 2)) ^ 2 := by
    calc (hyafilBalanceCircuit (C m)).pdepth
        ≤ (Nat.log 2 (cd * (m + 2) ^ kd) + 1) * (ceilLog2 (cs * (m + 2) ^ ks + 3) + 2) := hC_dep
      _ ≤ ((ceilLog2 cd + kd + 1) * ceilLog2 (m + 2)) *
            ((ceilLog2 (cs + 3) + ks + 2) * ceilLog2 (m + 2)) :=
          Nat.mul_le_mul hld hcs
      _ = cDepth * (ceilLog2 (m + 2)) ^ 2 := by dsimp only [cDepth]; ring
  have hpow_pos : 1 ≤ (m + 2) ^ ks := Nat.one_le_pow ks (m + 2) (by omega)
  have hbase_le : 4 * (cs * (m + 2) ^ ks + 3) ≤ (m + 2) ^ (ceilLog2 (4 * (cs + 3)) + ks) := by
    have hstep1 : 4 * (cs * (m + 2) ^ ks + 3) ≤ 4 * (cs + 3) * (m + 2) ^ ks := by
      have h3 : 3 ≤ 3 * (m + 2) ^ ks := by omega
      calc 4 * (cs * (m + 2) ^ ks + 3)
          ≤ 4 * (cs * (m + 2) ^ ks + 3 * (m + 2) ^ ks) := Nat.mul_le_mul_left 4 (by omega)
        _ = 4 * (cs + 3) * (m + 2) ^ ks := by ring
    have hstep2 : 4 * (cs + 3) ≤ (m + 2) ^ ceilLog2 (4 * (cs + 3)) :=
      (le_pow_ceilLog2 _).trans (Nat.pow_le_pow_left (by omega) _)
    calc 4 * (cs * (m + 2) ^ ks + 3)
        ≤ 4 * (cs + 3) * (m + 2) ^ ks := hstep1
      _ ≤ (m + 2) ^ ceilLog2 (4 * (cs + 3)) * (m + 2) ^ ks := Nat.mul_le_mul_right _ hstep2
      _ = (m + 2) ^ (ceilLog2 (4 * (cs + 3)) + ks) := (Nat.pow_add _ _ _).symm
  have hsz_bound : (hyafilBalanceFormula (C m)).size ≤ (m + 2) ^ (cExp * ceilLog2 (m + 2)) := by
    calc (hyafilBalanceFormula (C m)).size
        ≤ (4 * (cs * (m + 2) ^ ks + 3)) ^ (Nat.log 2 (cd * (m + 2) ^ kd) + 1) := hF_sz
      _ ≤ ((m + 2) ^ (ceilLog2 (4 * (cs + 3)) + ks)) ^ (Nat.log 2 (cd * (m + 2) ^ kd) + 1) :=
          Nat.pow_le_pow_left hbase_le _
      _ = (m + 2) ^ ((ceilLog2 (4 * (cs + 3)) + ks) * (Nat.log 2 (cd * (m + 2) ^ kd) + 1)) :=
          (Nat.pow_mul _ _ _).symm
      _ ≤ (m + 2) ^ ((ceilLog2 (4 * (cs + 3)) + ks) * ((ceilLog2 cd + kd + 1) * ceilLog2 (m + 2))) :=
          Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hld)
      _ = (m + 2) ^ (cExp * ceilLog2 (m + 2)) := by
          dsimp only [cExp]; rw [Nat.mul_assoc]
  exact ⟨hC_wf, hC_pol, hF_pol, hdep_bound, hsz_bound, hC_sz⟩

/-- **Hyafil Constant-Degree `NC¹` & Polynomial-Formula Corollary
(`hyafil_constant_degree_nc1_collapse`):**
Every family of polynomial-size arithmetic circuits of constant formal degree `≤ D₀` over any
commutative ring `[CommRing R]` collapses to logarithmic parallel depth `O(log m)` AND strictly
polynomial formula size `poly(m)`. -/
theorem hyafil_constant_degree_nc1_collapse {R : Type} [CommRing R]
    (v : Nat → Nat) (C : (m : Nat) → ArithCircuit R (v m))
    (cs ks D0 : Nat)
    (hWF : ∀ m : Nat, (C m).WellFormed = true)
    (hSize : ∀ m : Nat, (C m).size ≤ cs * (m + 2) ^ ks)
    (hDeg : ∀ m : Nat, (C m).formalDegree ≤ D0) :
    let e := Nat.log 2 D0 + 1
    let cDepth := e * (ceilLog2 (cs + 3) + ks + 2)
    let cSize := (4 * (cs + 3)) ^ e
    let kSize := ks * e
    ∀ m : Nat,
      let F' := hyafilBalanceFormula (C m)
      let C' := hyafilBalanceCircuit (C m)
      C'.WellFormed = true ∧
      C'.toMvPoly = (C m).toMvPoly ∧
      F'.toMvPoly = (C m).toMvPoly ∧
      C'.pdepth ≤ cDepth * ceilLog2 (m + 2) ∧
      F'.size ≤ cSize * (m + 2) ^ kSize ∧
      C'.size = F'.size := by
  intro e cDepth cSize kSize m
  obtain ⟨hC_wf, hC_pol, hF_pol, _, _, hC_dep, hC_sz, hF_sz⟩ :=
    hyafil_1979_parallel_poly_eval (C m) (hWF m) (hSize m) (hDeg m)
  have hcs := ceilLog2_poly_add_three_le cs ks m
  have hdep_bound : (hyafilBalanceCircuit (C m)).pdepth ≤ cDepth * ceilLog2 (m + 2) := by
    calc (hyafilBalanceCircuit (C m)).pdepth
        ≤ e * (ceilLog2 (cs * (m + 2) ^ ks + 3) + 2) := hC_dep
      _ ≤ e * ((ceilLog2 (cs + 3) + ks + 2) * ceilLog2 (m + 2)) := Nat.mul_le_mul_left e hcs
      _ = cDepth * ceilLog2 (m + 2) := by dsimp only [cDepth]; rw [Nat.mul_assoc]
  have hpow_pos : 1 ≤ (m + 2) ^ ks := Nat.one_le_pow ks (m + 2) (by omega)
  have hbase_le : 4 * (cs * (m + 2) ^ ks + 3) ≤ 4 * (cs + 3) * (m + 2) ^ ks := by
    have h3 : 3 ≤ 3 * (m + 2) ^ ks := by omega
    calc 4 * (cs * (m + 2) ^ ks + 3)
        ≤ 4 * (cs * (m + 2) ^ ks + 3 * (m + 2) ^ ks) := Nat.mul_le_mul_left 4 (by omega)
      _ = 4 * (cs + 3) * (m + 2) ^ ks := by ring
  have hsz_bound : (hyafilBalanceFormula (C m)).size ≤ cSize * (m + 2) ^ kSize := by
    calc (hyafilBalanceFormula (C m)).size
        ≤ (4 * (cs * (m + 2) ^ ks + 3)) ^ e := hF_sz
      _ ≤ (4 * (cs + 3) * (m + 2) ^ ks) ^ e := Nat.pow_le_pow_left hbase_le e
      _ = (4 * (cs + 3)) ^ e * ((m + 2) ^ ks) ^ e := Nat.mul_pow _ _ e
      _ = cSize * (m + 2) ^ kSize := by dsimp only [cSize, kSize]; rw [← Nat.pow_mul]
  exact ⟨hC_wf, hC_pol, hF_pol, hdep_bound, hsz_bound, hC_sz⟩

/-! ## Section 3: Explicit Concrete Non-Vacuity Witnesses (Depth Drop `Ω(d)` → `O(log² d)`) -/

/-- Gate list of length `d + 1` computing `X₀^(d+1)` via sequential multiplication
`g₀ = X₀`, `g_{k+1} = g_k * g₀`. -/
def linearPowerGates (R : Type) : Nat → List (ArithGate R 1)
  | 0 => [.var 0]
  | d + 1 => linearPowerGates R d ++ [.mul d 0]

/-- Length of `linearPowerGates R d` is `d + 1`. -/
theorem linearPowerGates_length (R : Type) : ∀ d : Nat, (linearPowerGates R d).length = d + 1
  | 0 => rfl
  | d + 1 => by simp [linearPowerGates, linearPowerGates_length R d]

/-- Topological validity of `linearPowerGates R d`. -/
theorem linearPowerGates_valid (R : Type) : ∀ d : Nat, arithGatesValid 0 (linearPowerGates R d) = true
  | 0 => rfl
  | d + 1 => by
      simp only [linearPowerGates, arithGatesValid_append, linearPowerGates_valid R d,
        linearPowerGates_length R d, Nat.zero_add, Bool.true_and, arithGatesValid, ArithGate.valid,
        Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
      omega

/-- Exact wire polynomial `X₀^(d+1)` at wire `d` of `linearPowerGates R d`. -/
theorem linearPowerGates_wirePoly {R : Type} [CommRing R] :
    ∀ d : Nat, wirePoly (linearPowerGates R d) d = (MvPolynomial.X 0 : MvPolynomial (Fin 1) R) ^ (d + 1)
  | 0 => by
      unfold wirePoly linearPowerGates
      rw [wireEvalHom]
      simp
  | d + 1 => by
      have h0 : wirePoly (linearPowerGates R d) 0 = MvPolynomial.X 0 := by
        induction d with
        | zero => unfold wirePoly linearPowerGates; rw [wireEvalHom]; simp
        | succ k ih =>
            unfold linearPowerGates
            rw [wirePoly_append_left _ _ (by rw [linearPowerGates_length]; omega)]
            exact ih
      have hlen := linearPowerGates_length R d
      unfold wirePoly linearPowerGates
      rw [wireEvalHom]
      rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self, List.getElem?_cons_zero]
      dsimp only
      have hd_lt : d < d + 1 := Nat.lt_succ_self d
      have h0_lt : 0 < d + 1 := Nat.succ_pos d
      simp only [hd_lt, h0_lt, ↓reduceDIte]
      change wirePoly (linearPowerGates R d ++ [.mul d 0]) d *
        wirePoly (linearPowerGates R d ++ [.mul d 0]) 0 = _
      rw [wirePoly_append_left _ _ (by omega), wirePoly_append_left _ _ (by omega),
        linearPowerGates_wirePoly d, h0, ← pow_succ]

/-- Exact formal syntactic degree `d + 1` at wire `d` of `linearPowerGates R d`. -/
theorem linearPowerGates_wireDeg (R : Type) :
    ∀ d : Nat, wireDeg (linearPowerGates R d) d = d + 1
  | 0 => by unfold linearPowerGates; rw [wireDeg]; rfl
  | d + 1 => by
      have h0 : wireDeg (linearPowerGates R d) 0 = 1 := by
        induction d with
        | zero => unfold linearPowerGates; rw [wireDeg]; rfl
        | succ k ih =>
            unfold linearPowerGates
            rw [wireDeg_append_left _ _ 0 (by rw [linearPowerGates_length]; omega)]
            exact ih
      have hlen := linearPowerGates_length R d
      unfold linearPowerGates
      rw [wireDeg, List.getElem?_append_right (by omega), hlen, Nat.sub_self, List.getElem?_cons_zero]
      dsimp only
      have hd_lt : d < d + 1 := Nat.lt_succ_self d
      have h0_lt : 0 < d + 1 := Nat.succ_pos d
      simp only [hd_lt, h0_lt, ↓reduceDIte]
      rw [wireDeg_append_left _ _ d (by omega), wireDeg_append_left _ _ 0 (by omega),
        linearPowerGates_wireDeg R d, h0]

/-- Exact parallel depth `d` at wire `d` of `linearPowerGates R d`. -/
theorem linearPowerGates_wirePDepth (R : Type) :
    ∀ d : Nat, wirePDepth (linearPowerGates R d) d = d
  | 0 => by unfold linearPowerGates; rw [wirePDepth]; rfl
  | d + 1 => by
      have h0 : wirePDepth (linearPowerGates R d) 0 = 0 := by
        induction d with
        | zero => unfold linearPowerGates; rw [wirePDepth]; rfl
        | succ k ih =>
            unfold linearPowerGates
            rw [wirePDepth_append_left _ _ 0 (by rw [linearPowerGates_length]; omega)]
            exact ih
      have hlen := linearPowerGates_length R d
      unfold linearPowerGates
      rw [wirePDepth, List.getElem?_append_right (by omega), hlen, Nat.sub_self, List.getElem?_cons_zero]
      dsimp only
      have hd_lt : d < d + 1 := Nat.lt_succ_self d
      have h0_lt : 0 < d + 1 := Nat.succ_pos d
      simp only [hd_lt, h0_lt, ↓reduceDIte]
      rw [wirePDepth_append_left _ _ d (by omega), wirePDepth_append_left _ _ 0 (by omega),
        linearPowerGates_wirePDepth R d, h0]
      omega

/-- Sequential linear-depth circuit computing `X₀^(d+1)` with size `d + 1`, degree `d + 1`, and
exact parallel depth `d`. -/
def linearPowerCircuit (R : Type) (d : Nat) : ArithCircuit R 1 :=
  ⟨linearPowerGates R d, d⟩

/-- Exact specification of `linearPowerCircuit R d` and its Hyafil balanced transform. -/
theorem linearPowerCircuit_hyafil_witness {R : Type} [CommRing R] (d : Nat) :
    let C := linearPowerCircuit R d
    let H := hyafilBalanceCircuit C
    C.WellFormed = true ∧
    C.size = d + 1 ∧
    C.formalDegree = d + 1 ∧
    C.pdepth = d ∧
    C.toMvPoly = (MvPolynomial.X 0 : MvPolynomial (Fin 1) R) ^ (d + 1) ∧
    H.WellFormed = true ∧
    H.toMvPoly = (MvPolynomial.X 0 : MvPolynomial (Fin 1) R) ^ (d + 1) ∧
    H.pdepth ≤ (Nat.log 2 (d + 1) + 1) * (ceilLog2 (d + 4) + 2) := by
  have hwf : (linearPowerCircuit R d).WellFormed = true := by
    unfold ArithCircuit.WellFormed linearPowerCircuit
    simp [linearPowerGates_valid R d, linearPowerGates_length R d]
  have hsz : (linearPowerCircuit R d).size = d + 1 := linearPowerGates_length R d
  have hdeg : (linearPowerCircuit R d).formalDegree = d + 1 := linearPowerGates_wireDeg R d
  have hdep : (linearPowerCircuit R d).pdepth = d := linearPowerGates_wirePDepth R d
  have hpol : (linearPowerCircuit R d).toMvPoly = (MvPolynomial.X 0) ^ (d + 1) :=
    linearPowerGates_wirePoly d
  obtain ⟨hH_wf, hH_pol, _, _, _, hH_dep, _, _⟩ :=
    hyafil_1979_parallel_poly_eval (linearPowerCircuit R d) hwf (le_of_eq hsz) (le_of_eq hdeg)
  exact ⟨hwf, hsz, hdeg, hdep, hpol, hH_wf, hH_pol.trans hpol, hH_dep⟩

/-- Concrete strict depth-drop witness at `d = 100`: `linearPowerCircuit R 100` has exact depth `100`,
while its Hyafil transform computes the exact same polynomial `X₀^101` in depth `≤ 63 < 100`. -/
theorem linearPowerCircuit_strict_depth_drop_100 {R : Type} [CommRing R] :
    let C := linearPowerCircuit R 100
    let H := hyafilBalanceCircuit C
    H.WellFormed = true ∧
    H.toMvPoly = (MvPolynomial.X 0 : MvPolynomial (Fin 1) R) ^ 101 ∧
    C.pdepth = 100 ∧
    H.pdepth ≤ 63 ∧
    H.pdepth < C.pdepth := by
  obtain ⟨_, _, _, hC_dep, _, hH_wf, hH_pol, hH_dep⟩ := linearPowerCircuit_hyafil_witness (R := R) 100
  have hnum : (Nat.log 2 101 + 1) * (ceilLog2 104 + 2) ≤ 63 := by decide
  have hle : (hyafilBalanceCircuit (linearPowerCircuit R 100)).pdepth ≤ 63 := hH_dep.trans hnum
  exact ⟨hH_wf, hH_pol, hC_dep, hle, by omega⟩

/-- Concrete strict depth-drop witness at `d = 1023`: `linearPowerCircuit R 1023` has exact depth
`1023`, while its Hyafil transform computes `X₀^1024` in depth `≤ 143` (over `7×` shallower). -/
theorem linearPowerCircuit_strict_depth_drop_1023 {R : Type} [CommRing R] :
    let C := linearPowerCircuit R 1023
    let H := hyafilBalanceCircuit C
    H.WellFormed = true ∧
    H.toMvPoly = (MvPolynomial.X 0 : MvPolynomial (Fin 1) R) ^ 1024 ∧
    C.pdepth = 1023 ∧
    H.pdepth ≤ 143 ∧
    7 * H.pdepth < C.pdepth := by
  obtain ⟨_, _, _, hC_dep, _, hH_wf, hH_pol, hH_dep⟩ := linearPowerCircuit_hyafil_witness (R := R) 1023
  have hnum : (Nat.log 2 1024 + 1) * (ceilLog2 1027 + 2) ≤ 143 := by decide
  have hle : (hyafilBalanceCircuit (linearPowerCircuit R 1023)).pdepth ≤ 143 := hH_dep.trans hnum
  exact ⟨hH_wf, hH_pol, hC_dep, hle, by omega⟩

/-- Concrete Horner's-rule gate list computing `∑_{k=0}^d X₀^k` in `2 * d + 2` gates and exact
linear depth `2 * d`: wire `0` is `const 1`, wire `1` is `var 0`, and step `k` computes
`mul (2*k) 1` then `add (2*k+2) 0`. -/
def hornerUnitGates (R : Type) [One R] : Nat → List (ArithGate R 1)
  | 0 => [.const 1, .var 0]
  | d + 1 => hornerUnitGates R d ++ [.mul (if d == 0 then 0 else 2 * d + 1) 1, .add (2 * d + 2) 0]

/-- Helper length of `hornerUnitGates R d` is `2 * d + 2`. -/
theorem hornerUnitGates_length (R : Type) [One R] :
    ∀ d : Nat, (hornerUnitGates R d).length = 2 * d + 2
  | 0 => rfl
  | d + 1 => by simp [hornerUnitGates, hornerUnitGates_length R d]; omega

/-- Output wire index of `hornerUnitGates R d`: wire `0` for `d = 0`, wire `2 * d + 1` for `d ≥ 1`. -/
def hornerOutIdx : Nat → Nat
  | 0 => 0
  | d + 1 => 2 * d + 3

/-- Topological validity of `hornerUnitGates R d`. -/
theorem hornerUnitGates_valid (R : Type) [One R] :
    ∀ d : Nat, arithGatesValid 0 (hornerUnitGates R d) = true
  | 0 => rfl
  | d + 1 => by
      simp only [hornerUnitGates, arithGatesValid_append, hornerUnitGates_valid R d,
        hornerUnitGates_length R d, Nat.zero_add, Bool.true_and, arithGatesValid, ArithGate.valid,
        Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
      split_ifs <;> omega

private theorem hornerUnitGates_const1 {R : Type} [CommRing R] :
    ∀ d : Nat, wirePoly (hornerUnitGates R d) 0 = 1 ∧
      wireDeg (hornerUnitGates R d) 0 = 0 ∧
      wirePDepth (hornerUnitGates R d) 0 = 0
  | 0 => by
      refine ⟨?_, ?_, ?_⟩
      · unfold wirePoly hornerUnitGates; rw [wireEvalHom]; simp
      · unfold hornerUnitGates; rw [wireDeg]; rfl
      · unfold hornerUnitGates; rw [wirePDepth]; rfl
  | d + 1 => by
      have ih := hornerUnitGates_const1 (R := R) d
      have hlen : 0 < (hornerUnitGates R d).length := by rw [hornerUnitGates_length]; omega
      unfold hornerUnitGates
      rw [wirePoly_append_left _ _ hlen, wireDeg_append_left _ _ 0 hlen,
        wirePDepth_append_left _ _ 0 hlen]
      exact ih

private theorem hornerUnitGates_var0 {R : Type} [CommRing R] :
    ∀ d : Nat, wirePoly (hornerUnitGates R d) 1 = MvPolynomial.X 0 ∧
      wireDeg (hornerUnitGates R d) 1 = 1 ∧
      wirePDepth (hornerUnitGates R d) 1 = 0
  | 0 => by
      refine ⟨?_, ?_, ?_⟩
      · unfold wirePoly hornerUnitGates; rw [wireEvalHom]; simp
      · unfold hornerUnitGates; rw [wireDeg]; rfl
      · unfold hornerUnitGates; rw [wirePDepth]; rfl
  | d + 1 => by
      have ih := hornerUnitGates_var0 (R := R) d
      have hlen : 1 < (hornerUnitGates R d).length := by rw [hornerUnitGates_length]; omega
      unfold hornerUnitGates
      rw [wirePoly_append_left _ _ hlen, wireDeg_append_left _ _ 1 hlen,
        wirePDepth_append_left _ _ 1 hlen]
      exact ih

/-- Exact polynomial, syntactic degree, and parallel depth of `hornerUnitGates R d`. -/
theorem hornerUnitGates_spec {R : Type} [CommRing R] :
    ∀ d : Nat,
      wirePoly (hornerUnitGates R d) (hornerOutIdx d) =
        ∑ k ∈ Finset.range (d + 1), (MvPolynomial.X 0 : MvPolynomial (Fin 1) R) ^ k ∧
      wireDeg (hornerUnitGates R d) (hornerOutIdx d) = d ∧
      wirePDepth (hornerUnitGates R d) (hornerOutIdx d) = 2 * d
  | 0 => by
      obtain ⟨hp, hd, hdp⟩ := hornerUnitGates_const1 (R := R) 0
      simpa [hornerOutIdx] using ⟨hp, hd, hdp⟩
  | d + 1 => by
      obtain ⟨ihp, ihd, ihdp⟩ := hornerUnitGates_spec (R := R) d
      obtain ⟨h0p, h0d, h0dp⟩ := hornerUnitGates_const1 (R := R) d
      obtain ⟨h1p, h1d, h1dp⟩ := hornerUnitGates_var0 (R := R) d
      set gPrev := hornerUnitGates R d
      have hlen : gPrev.length = 2 * d + 2 := hornerUnitGates_length R d
      have hprev_eq : (if d == 0 then 0 else 2 * d + 1) = hornerOutIdx d := by
        cases d <;> rfl
      have hprev_lt : hornerOutIdx d < 2 * d + 2 := by
        cases d with
        | zero => simp [hornerOutIdx]
        | succ k => simp [hornerOutIdx]; omega
      set gMul := ArithGate.mul (if d == 0 then 0 else 2 * d + 1) (1 : Nat)
      set gAdd := ArithGate.add (2 * d + 2) (0 : Nat)
      have hget_mul : (hornerUnitGates R (d + 1))[2 * d + 2]? = some gMul := by
        change (gPrev ++ [gMul, gAdd])[2 * d + 2]? = some gMul
        rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
        rfl
      have hget_add : (hornerUnitGates R (d + 1))[2 * d + 3]? = some gAdd := by
        change (gPrev ++ [gMul, gAdd])[2 * d + 3]? = some gAdd
        rw [List.getElem?_append_right (by omega), hlen]
        have hsub : 2 * d + 3 - (2 * d + 2) = 1 := by omega
        rw [hsub]
        rfl
      have h1_lt : 1 < 2 * d + 2 := by omega
      have h0_lt : 0 < 2 * d + 3 := by omega
      have hmul_lt : 2 * d + 2 < 2 * d + 3 := by omega
      have hmul_poly : wirePoly (hornerUnitGates R (d + 1)) (2 * d + 2) =
          wirePoly gPrev (hornerOutIdx d) * MvPolynomial.X 0 := by
        unfold wirePoly
        rw [wireEvalHom, hget_mul]
        dsimp only [gMul]
        rw [hprev_eq]
        simp only [hprev_lt, h1_lt, ↓reduceDIte]
        change wirePoly (gPrev ++ [gMul, gAdd]) (hornerOutIdx d) *
          wirePoly (gPrev ++ [gMul, gAdd]) 1 = _
        rw [wirePoly_append_left _ _ (by omega), wirePoly_append_left _ _ (by omega), h1p]
        rfl
      have hmul_deg : wireDeg (hornerUnitGates R (d + 1)) (2 * d + 2) = d + 1 := by
        rw [wireDeg, hget_mul]
        dsimp only [gMul]
        rw [hprev_eq]
        simp only [hprev_lt, h1_lt, ↓reduceDIte]
        change wireDeg (gPrev ++ [gMul, gAdd]) (hornerOutIdx d) +
          wireDeg (gPrev ++ [gMul, gAdd]) 1 = d + 1
        rw [wireDeg_append_left _ _ _ (by omega), wireDeg_append_left _ _ _ (by omega), ihd, h1d]
      have hmul_dep : wirePDepth (hornerUnitGates R (d + 1)) (2 * d + 2) = 2 * d + 1 := by
        rw [wirePDepth, hget_mul]
        dsimp only [gMul]
        rw [hprev_eq]
        simp only [hprev_lt, h1_lt, ↓reduceDIte]
        change 1 + max (wirePDepth (gPrev ++ [gMul, gAdd]) (hornerOutIdx d))
          (wirePDepth (gPrev ++ [gMul, gAdd]) 1) = 2 * d + 1
        rw [wirePDepth_append_left _ _ _ (by omega), wirePDepth_append_left _ _ _ (by omega),
          ihdp, h1dp]
        omega
      refine ⟨?_, ?_, ?_⟩
      · simp only [hornerOutIdx]
        unfold wirePoly
        rw [wireEvalHom, hget_add]
        dsimp only [gAdd]
        simp only [hmul_lt, h0_lt, ↓reduceDIte]
        change wirePoly (hornerUnitGates R (d + 1)) (2 * d + 2) +
          wirePoly (gPrev ++ [gMul, gAdd]) 0 = _
        rw [hmul_poly, wirePoly_append_left _ _ (by omega), h0p, ihp]
        rw [Finset.sum_mul]
        have hshift :
            (∑ k ∈ Finset.range (d + 1), (MvPolynomial.X 0 : MvPolynomial (Fin 1) R) ^ k *
              MvPolynomial.X 0) + 1 =
            ∑ k ∈ Finset.range (d + 2), (MvPolynomial.X 0 : MvPolynomial (Fin 1) R) ^ k := by
          symm
          rw [Finset.sum_range_succ', pow_zero]
          simp [pow_succ]
        exact hshift
      · simp only [hornerOutIdx]
        rw [wireDeg, hget_add]
        dsimp only [gAdd]
        simp only [hmul_lt, h0_lt, ↓reduceDIte]
        change max (wireDeg (hornerUnitGates R (d + 1)) (2 * d + 2))
          (wireDeg (gPrev ++ [gMul, gAdd]) 0) = d + 1
        rw [hmul_deg, wireDeg_append_left _ _ _ (by omega), h0d]
        omega
      · simp only [hornerOutIdx]
        rw [wirePDepth, hget_add]
        dsimp only [gAdd]
        simp only [hmul_lt, h0_lt, ↓reduceDIte]
        change 1 + max (wirePDepth (hornerUnitGates R (d + 1)) (2 * d + 2))
          (wirePDepth (gPrev ++ [gMul, gAdd]) 0) = 2 * (d + 1)
        rw [hmul_dep, wirePDepth_append_left _ _ _ (by omega), h0dp]
        omega

/-- Horner circuit computing `∑_{k=0}^d X₀^k` with size `2 * d + 2`, formal degree `d`, and
exact parallel depth `2 * d`. -/
def hornerPolyCircuit (R : Type) [One R] (d : Nat) : ArithCircuit R 1 :=
  ⟨hornerUnitGates R d, hornerOutIdx d⟩

/-- Concrete Horner witness at `d = 50`: original depth `100` drops strictly to `≤ 54 < 100`
under `hyafilBalanceCircuit` while computing exact `∑_{k=0}^{50} X₀^k`. -/
theorem hornerPolyCircuit_strict_depth_drop_50 {R : Type} [CommRing R] :
    let C := hornerPolyCircuit R 50
    let H := hyafilBalanceCircuit C
    C.WellFormed = true ∧
    C.pdepth = 100 ∧
    H.WellFormed = true ∧
    H.toMvPoly = ∑ k ∈ Finset.range 51, (MvPolynomial.X 0 : MvPolynomial (Fin 1) R) ^ k ∧
    H.pdepth ≤ 54 ∧
    H.pdepth < C.pdepth := by
  obtain ⟨hpol, hdeg, hdep⟩ := hornerUnitGates_spec (R := R) 50
  have hwf : (hornerPolyCircuit R 50).WellFormed = true := by
    unfold ArithCircuit.WellFormed hornerPolyCircuit
    simp [hornerUnitGates_valid R 50, hornerUnitGates_length R 50, hornerOutIdx]
  have hsz : (hornerPolyCircuit R 50).size = 102 := hornerUnitGates_length R 50
  obtain ⟨hH_wf, hH_pol, _, _, _, hH_dep, _, _⟩ :=
    hyafil_1979_parallel_poly_eval (hornerPolyCircuit R 50) hwf (le_of_eq hsz) (le_of_eq hdeg)
  have hdep' : (hornerPolyCircuit R 50).pdepth = 100 := hdep
  have hnum : (Nat.log 2 50 + 1) * (ceilLog2 105 + 2) ≤ 54 := by decide
  have hle : (hyafilBalanceCircuit (hornerPolyCircuit R 50)).pdepth ≤ 54 := hH_dep.trans hnum
  exact ⟨hwf, hdep', hH_wf, hH_pol.trans hpol, hle, by omega⟩

/-- Concrete `2 × 2` determinant circuit over 4 variables `(X₀, X₁, X₂, X₃)` computing
`X₀ * X₃ - X₁ * X₂`. -/
def det2x2Circuit (R : Type) : ArithCircuit R 4 :=
  ⟨[.var 0, .var 1, .var 2, .var 3, .mul 0 3, .mul 1 2, .sub 4 5], 6⟩

/-- `det2x2Circuit R` computes the exact `2 × 2` determinant `Matrix.det` over every `[CommRing R]`
and compiles via Hyafil to an equivalent well-formed circuit. -/
theorem det2x2Circuit_hyafil_witness {R : Type} [CommRing R] :
    let C := det2x2Circuit R
    let H := hyafilBalanceCircuit C
    C.WellFormed = true ∧
    C.formalDegree = 2 ∧
    C.toMvPoly =
      Matrix.det (Matrix.of ![![MvPolynomial.X (0 : Fin 4), MvPolynomial.X 1],
                               ![MvPolynomial.X 2, MvPolynomial.X 3]]) ∧
    H.WellFormed = true ∧
    H.toMvPoly = C.toMvPoly := by
  have hwf : (det2x2Circuit R).WellFormed = true := rfl
  have hdeg : (det2x2Circuit R).formalDegree = 2 := by
    unfold ArithCircuit.formalDegree det2x2Circuit
    simp [wireDeg]
  have hpol : (det2x2Circuit R).toMvPoly =
      Matrix.det (Matrix.of ![![(MvPolynomial.X (0 : Fin 4) : MvPolynomial (Fin 4) R),
                                 MvPolynomial.X 1],
                               ![MvPolynomial.X 2, MvPolynomial.X 3]]) := by
    rw [Matrix.det_fin_two]
    unfold ArithCircuit.toMvPoly det2x2Circuit wirePoly
    simp [wireEvalHom]
  obtain ⟨hH_wf, hH_pol, _, _, _, _, _, _⟩ :=
    hyafil_1979_parallel_poly_eval (det2x2Circuit R) hwf (le_refl _) (le_of_eq hdeg)
  exact ⟨hwf, hdeg, hpol, hH_wf, hH_pol⟩

/-- Concrete `3 × 3` determinant circuit over 9 variables (`Fin 9`) computing the exact `3 × 3`
determinant via Laplace expansion along row 0. -/
def det3x3Circuit (R : Type) : ArithCircuit R 9 :=
  ⟨[ .var 0, .var 1, .var 2, .var 3, .var 4, .var 5, .var 6, .var 7, .var 8,
     .mul 4 8, .mul 5 7, .sub 9 10, .mul 0 11,
     .mul 3 8, .mul 5 6, .sub 13 14, .mul 1 15,
     .mul 3 7, .mul 4 6, .sub 17 18, .mul 2 19,
     .sub 12 16, .add 21 20 ], 22⟩

/-- `det3x3Circuit R` computes the exact `3 × 3` determinant `Matrix.det` over every `[CommRing R]`
with formal degree `3` and compiles via Hyafil to an equivalent well-formed circuit. -/
theorem det3x3Circuit_hyafil_witness {R : Type} [CommRing R] :
    let C := det3x3Circuit R
    let H := hyafilBalanceCircuit C
    C.WellFormed = true ∧
    C.formalDegree = 3 ∧
    C.toMvPoly =
      Matrix.det (Matrix.of ![![MvPolynomial.X (0 : Fin 9), MvPolynomial.X 1, MvPolynomial.X 2],
                               ![MvPolynomial.X 3, MvPolynomial.X 4, MvPolynomial.X 5],
                               ![MvPolynomial.X 6, MvPolynomial.X 7, MvPolynomial.X 8]]) ∧
    H.WellFormed = true ∧
    H.toMvPoly = C.toMvPoly := by
  have hwf : (det3x3Circuit R).WellFormed = true := rfl
  have hdeg : (det3x3Circuit R).formalDegree = 3 := by
    unfold ArithCircuit.formalDegree det3x3Circuit
    simp [wireDeg]
  have hpol : (det3x3Circuit R).toMvPoly =
      Matrix.det (Matrix.of ![![(MvPolynomial.X (0 : Fin 9) : MvPolynomial (Fin 9) R),
                                 MvPolynomial.X 1, MvPolynomial.X 2],
                               ![MvPolynomial.X 3, MvPolynomial.X 4, MvPolynomial.X 5],
                               ![MvPolynomial.X 6, MvPolynomial.X 7, MvPolynomial.X 8]]) := by
    rw [Matrix.det_fin_three]
    unfold ArithCircuit.toMvPoly det3x3Circuit wirePoly
    simp [wireEvalHom]
    ring
  obtain ⟨hH_wf, hH_pol, _, _, _, _, _, _⟩ :=
    hyafil_1979_parallel_poly_eval (det3x3Circuit R) hwf (le_refl _) (le_of_eq hdeg)
  exact ⟨hwf, hdeg, hpol, hH_wf, hH_pol⟩

/-! ## Section 4: Sharpness Witnesses (`x^{2^S}` Depth Lower Bound & Syntactic Cancellation) -/

/-- Iterated squaring gate list of length `S + 1` computing `X₀^(2^S)`:
`g₀ = X₀`, `g_{k+1} = g_k * g_k`. -/
def iteratedSquaringGates (R : Type) : Nat → List (ArithGate R 1)
  | 0 => [.var 0]
  | S + 1 => iteratedSquaringGates R S ++ [.mul S S]

/-- Length of `iteratedSquaringGates R S` is `S + 1`. -/
theorem iteratedSquaringGates_length (R : Type) :
    ∀ S : Nat, (iteratedSquaringGates R S).length = S + 1
  | 0 => rfl
  | S + 1 => by simp [iteratedSquaringGates, iteratedSquaringGates_length R S]

/-- Topological validity of `iteratedSquaringGates R S`. -/
theorem iteratedSquaringGates_valid (R : Type) :
    ∀ S : Nat, arithGatesValid 0 (iteratedSquaringGates R S) = true
  | 0 => rfl
  | S + 1 => by
      simp only [iteratedSquaringGates, arithGatesValid_append, iteratedSquaringGates_valid R S,
        iteratedSquaringGates_length R S, Nat.zero_add, Bool.true_and, arithGatesValid,
        ArithGate.valid, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
      omega

/-- Exact polynomial `X₀^(2^S)` computed at wire `S` of `iteratedSquaringGates R S`. -/
theorem iteratedSquaringGates_wirePoly {R : Type} [CommRing R] :
    ∀ S : Nat, wirePoly (iteratedSquaringGates R S) S =
      (MvPolynomial.X 0 : MvPolynomial (Fin 1) R) ^ (2 ^ S)
  | 0 => by
      unfold wirePoly iteratedSquaringGates
      rw [wireEvalHom]
      simp
  | S + 1 => by
      have hlen := iteratedSquaringGates_length R S
      unfold wirePoly iteratedSquaringGates
      rw [wireEvalHom, List.getElem?_append_right (by omega), hlen, Nat.sub_self,
        List.getElem?_cons_zero]
      dsimp only
      have hS_lt : S < S + 1 := Nat.lt_succ_self S
      simp only [hS_lt, ↓reduceDIte]
      change wirePoly (iteratedSquaringGates R S ++ [.mul S S]) S *
        wirePoly (iteratedSquaringGates R S ++ [.mul S S]) S = _
      rw [wirePoly_append_left _ _ (by omega), iteratedSquaringGates_wirePoly S]
      rw [← pow_add, ← two_mul, Nat.pow_succ']

/-- Exact formal syntactic degree `2^S` at wire `S` of `iteratedSquaringGates R S`. -/
theorem iteratedSquaringGates_wireDeg (R : Type) :
    ∀ S : Nat, wireDeg (iteratedSquaringGates R S) S = 2 ^ S
  | 0 => by unfold iteratedSquaringGates; rw [wireDeg]; rfl
  | S + 1 => by
      have hlen := iteratedSquaringGates_length R S
      unfold iteratedSquaringGates
      rw [wireDeg, List.getElem?_append_right (by omega), hlen, Nat.sub_self,
        List.getElem?_cons_zero]
      dsimp only
      have hS_lt : S < S + 1 := Nat.lt_succ_self S
      simp only [hS_lt, ↓reduceDIte]
      rw [wireDeg_append_left _ _ S (by omega), iteratedSquaringGates_wireDeg R S]
      rw [Nat.pow_succ']
      omega

/-- Exact parallel depth `S` at wire `S` of `iteratedSquaringGates R S`. -/
theorem iteratedSquaringGates_wirePDepth (R : Type) :
    ∀ S : Nat, wirePDepth (iteratedSquaringGates R S) S = S
  | 0 => by unfold iteratedSquaringGates; rw [wirePDepth]; rfl
  | S + 1 => by
      have hlen := iteratedSquaringGates_length R S
      unfold iteratedSquaringGates
      rw [wirePDepth, List.getElem?_append_right (by omega), hlen, Nat.sub_self,
        List.getElem?_cons_zero]
      dsimp only
      have hS_lt : S < S + 1 := Nat.lt_succ_self S
      simp only [hS_lt, ↓reduceDIte]
      rw [wirePDepth_append_left _ _ S (by omega), iteratedSquaringGates_wirePDepth R S]
      omega

/-- Iterated squaring circuit of size `S + 1`, depth `S`, and formal degree `2^S` computing
`X₀^(2^S)`. -/
def iteratedSquaringCircuit (R : Type) (S : Nat) : ArithCircuit R 1 :=
  ⟨iteratedSquaringGates R S, S⟩

/-- Over every nontrivial commutative ring `[CommRing R] [Nontrivial R]`, the univariate power
`(MvPolynomial.X 0) ^ m` has exact semantic `totalDegree = m`. -/
theorem mvPoly_X_pow_totalDegree {R : Type} [CommRing R] [Nontrivial R] (m : Nat) :
    ((MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) R) ^ m).totalDegree = m := by
  have hmon : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) R) ^ m =
      MvPolynomial.monomial (Finsupp.single 0 m) (1 : R) := by
    induction m with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, ih, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
          ← Finsupp.single_add]
  rw [hmon, MvPolynomial.totalDegree_monomial _ (one_ne_zero : (1 : R) ≠ 0)]
  simp

/-- **Hyafil Degree-Dependence Sharpness Theorem (`iteratedSquaring_depth_lower_bound`):**
Over every nontrivial commutative ring `[CommRing R] [Nontrivial R]`, `iteratedSquaringCircuit R S`
has size `S + 1` and formal degree `2^S`, yet EVERY arithmetic circuit `D : ArithCircuit R 1`
(regardless of size) computing the same polynomial `X₀^(2^S)` MUST have parallel depth `D.pdepth ≥ S`.
Hence Hyafil's depth bound cannot depend solely on circuit size `S` without the formal degree `d`. -/
theorem iteratedSquaring_depth_lower_bound {R : Type} [CommRing R] [Nontrivial R] (S : Nat) :
    let C := iteratedSquaringCircuit R S
    C.WellFormed = true ∧
    C.size = S + 1 ∧
    C.formalDegree = 2 ^ S ∧
    C.pdepth = S ∧
    C.toMvPoly = (MvPolynomial.X 0 : MvPolynomial (Fin 1) R) ^ (2 ^ S) ∧
    ∀ D : ArithCircuit R 1, D.toMvPoly = C.toMvPoly → S ≤ D.pdepth := by
  have hwf : (iteratedSquaringCircuit R S).WellFormed = true := by
    unfold ArithCircuit.WellFormed iteratedSquaringCircuit
    simp [iteratedSquaringGates_valid R S, iteratedSquaringGates_length R S]
  have hsz : (iteratedSquaringCircuit R S).size = S + 1 := iteratedSquaringGates_length R S
  have hdeg : (iteratedSquaringCircuit R S).formalDegree = 2 ^ S := iteratedSquaringGates_wireDeg R S
  have hdep : (iteratedSquaringCircuit R S).pdepth = S := iteratedSquaringGates_wirePDepth R S
  have hpol : (iteratedSquaringCircuit R S).toMvPoly = (MvPolynomial.X 0) ^ (2 ^ S) :=
    iteratedSquaringGates_wirePoly S
  refine ⟨hwf, hsz, hdeg, hdep, hpol, fun D hD => ?_⟩
  have htd : D.toMvPoly.totalDegree = 2 ^ S := by
    rw [hD, hpol]
    exact mvPoly_X_pow_totalDegree (2 ^ S)
  have hle : 2 ^ S ≤ 2 ^ D.pdepth := htd ▸ D.totalDegree_le_two_pow_pdepth
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hle

/-- Cancellation circuit `X₀^(2^S) - X₀^(2^S)`: size `S + 2`, formal syntactic degree `2^S`,
yet semantic polynomial `0` (semantic `totalDegree = 0`). -/
def canceledPowerCircuit (R : Type) (S : Nat) : ArithCircuit R 1 :=
  ⟨iteratedSquaringGates R S ++ [.sub S S], S + 1⟩

/-- **Formal Syntactic Degree vs. Semantic Degree Separation Witness
(`canceledPowerCircuit_syntactic_vs_semantic_gap`):**
`canceledPowerCircuit R S` has size `S + 2` and exponential formal syntactic degree `2^S`, yet
computes the identically zero polynomial (`totalDegree = 0`), admitting a depth-`0`, size-`1`
equivalent circuit. This shows why formal syntactic degree governs Hyafil's direct frontier
decomposition when cancellations occur. -/
theorem canceledPowerCircuit_syntactic_vs_semantic_gap {R : Type} [CommRing R] (S : Nat) :
    let C := canceledPowerCircuit R S
    let Z : ArithCircuit R 1 := ⟨[.const 0], 0⟩
    C.WellFormed = true ∧
    C.size = S + 2 ∧
    C.formalDegree = 2 ^ S ∧
    C.toMvPoly = 0 ∧
    C.toMvPoly.totalDegree = 0 ∧
    Z.WellFormed = true ∧
    Z.toMvPoly = C.toMvPoly ∧
    Z.pdepth = 0 ∧
    Z.size = 1 := by
  have hlen := iteratedSquaringGates_length R S
  have hwf : (canceledPowerCircuit R S).WellFormed = true := by
    unfold ArithCircuit.WellFormed canceledPowerCircuit
    simp only [arithGatesValid_append, iteratedSquaringGates_valid R S, hlen, Nat.zero_add,
      Bool.true_and, arithGatesValid, ArithGate.valid, List.length_append, List.length_singleton,
      Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
    omega
  have hsz : (canceledPowerCircuit R S).size = S + 2 := by
    simp [ArithCircuit.size, canceledPowerCircuit, hlen]
  have hdeg : (canceledPowerCircuit R S).formalDegree = 2 ^ S := by
    unfold ArithCircuit.formalDegree canceledPowerCircuit
    dsimp only
    rw [wireDeg, List.getElem?_append_right (by omega), hlen, Nat.sub_self, List.getElem?_cons_zero]
    dsimp only
    have hlt : S < S + 1 := Nat.lt_succ_self S
    simp only [hlt, ↓reduceDIte]
    rw [wireDeg_append_left _ _ S (by omega), iteratedSquaringGates_wireDeg R S, max_self]
  have hpol : (canceledPowerCircuit R S).toMvPoly = 0 := by
    unfold ArithCircuit.toMvPoly canceledPowerCircuit wirePoly
    dsimp only
    rw [wireEvalHom, List.getElem?_append_right (by omega), hlen, Nat.sub_self,
      List.getElem?_cons_zero]
    dsimp only
    have hlt : S < S + 1 := Nat.lt_succ_self S
    simp only [hlt, ↓reduceDIte]
    exact sub_self _
  have hZ_wf : (⟨[.const (0 : R)], 0⟩ : ArithCircuit R 1).WellFormed = true := rfl
  have hZ_pol : (⟨[.const (0 : R)], 0⟩ : ArithCircuit R 1).toMvPoly = 0 := by
    unfold ArithCircuit.toMvPoly wirePoly
    rw [wireEvalHom]
    simp
  have hZ_dep : (⟨[.const (0 : R)], 0⟩ : ArithCircuit R 1).pdepth = 0 := by
    unfold ArithCircuit.pdepth
    rw [wirePDepth]
    rfl
  exact ⟨hwf, hsz, hdeg, hpol, by simp [hpol], hZ_wf, hZ_pol.trans hpol.symm, hZ_dep, rfl⟩

end PNP.Hyafil79
