/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ABSRWGeneratorTautologyCore
import PNP.AlekhnovichRazborovExpanderPC

/-!
# ABSRW Polynomial Calculus (`PC_F` & `PCR_F`) Lower Bounds & `PC_{𝔽₂}` Dichotomy

Establishes the Polynomial Calculus (`PC_F`) and Polynomial Calculus with Resolution (`PCR_F`)
degree and exponential monomial-size lower bounds for Nisan–Wigderson generator tautologies
`tauPolySys F G f b` and `tauCNF G f b`, together with the sharp linear-versus-nonlinear `PC_{𝔽₂}`
dichotomy (Alekhnovich–Ben-Sasson–Razborov–Wigderson, *FOCS* 2000 / *SIAM J. Comput.* 2004;
Buss–Grigoriev–Impagliazzo–Pitassi, *JCSS* 2001; Alekhnovich–Razborov, *FOCS* 2001):

1. **Characteristic `≠ 2` Linear `NW_{XOR}` Lower Bounds (`Section 1`):**
   - Evaluates `tauPolySys F G xor b` in the `ZMod 2` group algebra `ZModGroupAlg F 2 n` via
     `mod2Gen F`, proving exact `Z^{row_i}` eigen-behavior for every forbidding clause
     `forbidLocalClause (G.nbr i) v`.
   - Applies `pc_deg_lb_of_groupAlg_R` to prove `absrw_nw_xor_pc_pcr_deg_lb` (`Ω(r)` degree for
     every `b : Fin m → Bool` over every `[Field F]` with `(2 : F) ≠ 0`), and instantiates on
     `explicitNWGenGraph n hn` with `pcr_degree_to_monomial_size_lb_nodup` to obtain unconditional
     `Ω(n)` degree and `2^{Ω(n)}` monomial-size lower bounds (`absrw_explicit_nw_xor_pc_pcr_exp_lb`).

2. **Constant-Degree `PC_{𝔽₂}` Collapse of Linear `NW_{XOR}` (`Section 2`):**
   - Proves the exact polynomial identity `localEqPoly (ZMod 2) G xor b i = ∑ X + b_i` over `𝔽₂`.
   - Uses `f2_inconsistent_has_dual_cert` to construct an explicit constant-degree (`≤ d`, i.e.,
     `≤ 8` on `explicitNWGenGraph`) `PCProof (ZMod 2)` refuting `tauPolySys (ZMod 2) G xor b`
     for **every** non-output `b ∉ range(NW_{G, xor})` (`absrw_nw_xor_pc_f2_const_deg_ub`).

3. **Non-Linear `MOD_3` NW Generator (`char F ≠ 3`, including `𝔽₂`) & All-Field NW Generator
   (`Section 3`):**
   - Formalizes the ternary `MOD_3` NW generator (`nwMod3Eval`, `InNWMod3Range`, `tauMod3CNF`,
     `tauMod3PolySys`) on any `BipartiteGenGraph m n d`, proving `Ω(n)` `PC_F`/`PCR_F` degree and
     `2^{Ω(n)}` `PCR_F` monomial-size lower bounds over every `[Field F]` with `(3 : F) ≠ 0` —
     in particular over `𝔽₂` (`absrw_nw_mod3_pc_pcr_deg_lb`, `absrw_explicit_nw_mod3_pc_pcr_exp_lb`).
   - Constructs the selector-guarded all-field NW generator tautology `tauAllFieldNWCNF G b2 b3`
     and `PCProof` variable-substitution projection `projectPCProof`, proving uniform
     field-independent `Ω(n)` `PC_F`/`PCR_F` degree and `2^{Ω(n)}` `PCR_F` monomial-size lower
     bounds over **every** `[Field F]` simultaneously (`absrw_explicit_nw_all_fields_pc_pcr_exp_lb`).

4. **Linear-vs.-Non-Linear `PC_{𝔽₂}` Dichotomy (`Section 4`):**
   - Packages `absrw_pc_f2_linear_vs_nonlinear_dichotomy`: on the exact same explicit `(n / 604, 2)`
     boundary expander `explicitNWGenGraph n hn`, linear `NW_{XOR}` collapses to degree `≤ 8` in
     `PC_{𝔽₂}` whereas non-linear `NW_{MOD_3}` requires `Ω(n)` degree and `2^{Ω(n)}` size in
     `PC_{𝔽₂}` / `PCR_{𝔽₂}`.

## References

- Michael Alekhnovich, Eli Ben-Sasson, Alexander A. Razborov, and Avi Wigderson (2004),
  *"Pseudorandom generators in propositional proof complexity"*, SIAM J. Comput. 34(1):67–88,
  `doi:10.1137/s0097539701389944` (*FOCS* 2000, pp. 43–53, `doi:10.1109/sfcs.2000.892064`).
- Sam Buss, Dima Grigoriev, Russell Impagliazzo, and Toniann Pitassi (2001), *"Linear gaps between
  degrees for the polynomial calculus modulo distinct primes"*, J. Comput. Syst. Sci. 62(2):267–289.
- Michael Alekhnovich and Alexander A. Razborov (2001), *"Lower bounds for polynomial calculus:
  non-binomial case"*, *FOCS* 2001, pp. 290–299.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ABSRWNWPolynomialCalculusLB

open Classical in
attribute [local instance] Classical.propDecidable

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.ExtendedFregeTFNPWitnessing (F2Matrix f2Dot f2MatVec)
open PNP.AC02FregeWRPBarrier (rowSupport)
open PNP.ABSRWGenerator hiding Word
open PNP.BoundaryExpanderKCNFCore
open PNP.BSWWidthSizeAndExpanderRes (litFixedTrue clauseFixedTrue projClause
  univToMod2VarMap univToMod3VarMap)
open PNP.AlgebraicProofCore
open PNP.PCRSizeDegreeTradeoff (projectPCRProof projectPCRProof_deg_and_size_le)
open PNP.ExpanderCosetROperatorCore
open PNP.AlekhnovichRazborovExpanderPC
open PNP.ABSRWGeneratorTautologyCore

/-! ## Section 1: `char(F) ≠ 2` Linear `NW_{XOR}` `PC_F` & `PCR_F` Lower Bounds -/

private noncomputable def evalMod2Hom (F : Type) [Field F] (n : Nat) :
    MvPolynomial (Fin n) F →+* ZModGroupAlg F 2 n :=
  MvPolynomial.eval₂Hom ((ZModGroupAlg.ofScalar F 2 n).comp (RingHom.id F)) (mod2Gen F)

private theorem mod2Gen_expand_local {F : Type} [Field F] {n : Nat} (j : Fin n) :
    mod2Gen F j =
      (2 : F)⁻¹ • (1 : ZModGroupAlg F 2 n) +
        (-(2 : F)⁻¹) • ZModGroupAlg.basis (zmodUnitVec j 1) := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  dsimp only [mod2Gen]
  rw [huniv, Finset.sum_insert (by decide), Finset.sum_singleton]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp [mod2GenCoeffs, h10]

private theorem basis_zmod2_sq {F : Type} [CommRing F] {n : Nat} (j : Fin n) :
    (ZModGroupAlg.basis (zmodUnitVec j (1 : ZMod 2)) : ZModGroupAlg F 2 n) *
      ZModGroupAlg.basis (zmodUnitVec j 1) = 1 := by
  rw [ZModGroupAlg.basis_mul_basis, zmodUnitVec_add]
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  rw [h11, zmodUnitVec_zero, ZModGroupAlg.basis_zero]

private theorem mod2Gen_idemp_local {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n : Nat} (j : Fin n) :
    mod2Gen F j ^ 2 = mod2Gen F j := by
  rw [sq, mod2Gen_expand_local]
  let Z := (ZModGroupAlg.basis (zmodUnitVec j (1 : ZMod 2)) : ZModGroupAlg F 2 n)
  change ((2 : F)⁻¹ • (1 : ZModGroupAlg F 2 n) + (-(2 : F)⁻¹) • Z) *
      ((2 : F)⁻¹ • 1 + (-(2 : F)⁻¹) • Z) =
    (2 : F)⁻¹ • 1 + (-(2 : F)⁻¹) • Z
  have hZ2 : Z * Z = 1 := basis_zmod2_sq j
  have hprod : (((2 : F)⁻¹ • (1 : ZModGroupAlg F 2 n) + (-(2 : F)⁻¹) • Z) *
      ((2 : F)⁻¹ • 1 + (-(2 : F)⁻¹) • Z)) =
      ((2 : F)⁻¹ * (2 : F)⁻¹ + (-(2 : F)⁻¹) * (-(2 : F)⁻¹)) • (1 : ZModGroupAlg F 2 n) +
        ((2 : F)⁻¹ * (-(2 : F)⁻¹) + (-(2 : F)⁻¹) * (2 : F)⁻¹) • Z := by
    rw [add_mul, mul_add, mul_add, ZModGroupAlg.smul_mul_assoc_alg,
      ZModGroupAlg.mul_smul_comm_alg, one_mul, ZModGroupAlg.smul_mul_assoc_alg,
      ZModGroupAlg.mul_smul_comm_alg, one_mul, ZModGroupAlg.smul_mul_assoc_alg,
      ZModGroupAlg.mul_smul_comm_alg, mul_one, ZModGroupAlg.smul_mul_assoc_alg,
      ZModGroupAlg.mul_smul_comm_alg, hZ2, smul_smul, smul_smul, smul_smul, smul_smul]
    ext w
    simp only [ZModGroupAlg.coeff_add, ZModGroupAlg.coeff_smul]
    ring
  rw [hprod]
  have hc1 : (2 : F)⁻¹ * (2 : F)⁻¹ + (-(2 : F)⁻¹) * (-(2 : F)⁻¹) = (2 : F)⁻¹ := by
    calc (2 : F)⁻¹ * (2 : F)⁻¹ + (-(2 : F)⁻¹) * (-(2 : F)⁻¹)
        = (2 * (2 : F)⁻¹) * (2 : F)⁻¹ := by ring
      _ = 1 * (2 : F)⁻¹ := by rw [mul_inv_cancel₀ h2]
      _ = (2 : F)⁻¹ := one_mul _
  have hc2 : (2 : F)⁻¹ * (-(2 : F)⁻¹) + (-(2 : F)⁻¹) * (2 : F)⁻¹ = -(2 : F)⁻¹ := by
    calc (2 : F)⁻¹ * (-(2 : F)⁻¹) + (-(2 : F)⁻¹) * (2 : F)⁻¹
        = -((2 * (2 : F)⁻¹) * (2 : F)⁻¹) := by ring
      _ = -(1 * (2 : F)⁻¹) := by rw [mul_inv_cancel₀ h2]
      _ = -(2 : F)⁻¹ := by ring
  rw [hc1, hc2]

private theorem basis_mul_evalMod2Hom_lit {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n : Nat}
    (j : Fin n) (s : Bool) :
    (ZModGroupAlg.basis (zmodUnitVec j (1 : ZMod 2)) : ZModGroupAlg F 2 n) *
        evalMod2Hom F n (litPoly F ⟨j, s⟩) =
      (if s then (1 : F) else -1) • evalMod2Hom F n (litPoly F ⟨j, s⟩) := by
  let Z := (ZModGroupAlg.basis (zmodUnitVec j (1 : ZMod 2)) : ZModGroupAlg F 2 n)
  have hZ2 : Z * Z = 1 := basis_zmod2_sq j
  have hX : evalMod2Hom F n (MvPolynomial.X j) = mod2Gen F j := by
    dsimp only [evalMod2Hom]; exact MvPolynomial.eval₂Hom_X' _ _ j
  cases s with
  | false =>
      change Z * evalMod2Hom F n (MvPolynomial.X j) = (-1 : F) • evalMod2Hom F n (MvPolynomial.X j)
      rw [hX, mod2Gen_expand_local]
      change Z * ((2 : F)⁻¹ • 1 + (-(2 : F)⁻¹) • Z) =
        (-1 : F) • ((2 : F)⁻¹ • 1 + (-(2 : F)⁻¹) • Z)
      rw [mul_add, ZModGroupAlg.mul_smul_comm_alg, ZModGroupAlg.mul_smul_comm_alg,
        mul_one, hZ2, smul_add, smul_smul, smul_smul]
      ext w
      simp only [ZModGroupAlg.coeff_add, ZModGroupAlg.coeff_smul]
      ring
  | true =>
      change Z * evalMod2Hom F n (1 - MvPolynomial.X j) =
        (1 : F) • evalMod2Hom F n (1 - MvPolynomial.X j)
      rw [map_sub, map_one, hX, mod2Gen_expand_local, one_smul]
      have h1m : (1 : ZModGroupAlg F 2 n) - ((2 : F)⁻¹ • 1 + (-(2 : F)⁻¹) • Z) =
          (2 : F)⁻¹ • 1 + (2 : F)⁻¹ • Z := by
        have hhalf : (1 : F) - (2 : F)⁻¹ = (2 : F)⁻¹ := by
          calc (1 : F) - (2 : F)⁻¹ = 2 * (2 : F)⁻¹ - (2 : F)⁻¹ := by rw [mul_inv_cancel₀ h2]
            _ = (2 : F)⁻¹ := by ring
        ext w
        simp only [ZModGroupAlg.coeff_sub, ZModGroupAlg.coeff_add, ZModGroupAlg.coeff_smul]
        calc (1 : ZModGroupAlg F 2 n).coeff w - ((2 : F)⁻¹ * (1 : ZModGroupAlg F 2 n).coeff w +
                -(2 : F)⁻¹ * Z.coeff w)
            = ((1 : F) - (2 : F)⁻¹) * (1 : ZModGroupAlg F 2 n).coeff w +
                (2 : F)⁻¹ * Z.coeff w := by ring
          _ = (2 : F)⁻¹ * (1 : ZModGroupAlg F 2 n).coeff w + (2 : F)⁻¹ * Z.coeff w := by
                rw [hhalf]
      change Z * ((1 : ZModGroupAlg F 2 n) - ((2 : F)⁻¹ • 1 + (-(2 : F)⁻¹) • Z)) =
        (1 : ZModGroupAlg F 2 n) - ((2 : F)⁻¹ • 1 + (-(2 : F)⁻¹) • Z)
      rw [h1m, mul_add, ZModGroupAlg.mul_smul_comm_alg, ZModGroupAlg.mul_smul_comm_alg,
        mul_one, hZ2, add_comm]

private theorem evalMod2Hom_lit_wt {F : Type} [Field F] {n : Nat} (l : Lit n) :
    ZModGroupAlg.algSupportWtLe 1 (evalMod2Hom F n (litPoly F l)) := by
  have hX : evalMod2Hom F n (MvPolynomial.X l.var) = mod2Gen F l.var := by
    dsimp only [evalMod2Hom]; exact MvPolynomial.eval₂Hom_X' _ _ l.var
  have hgen_wt : ZModGroupAlg.algSupportWtLe 1 (mod2Gen F l.var) := by
    rw [mod2Gen_expand_local]
    exact ZModGroupAlg.algSupportWtLe_add
      (ZModGroupAlg.algSupportWtLe_smul _ (ZModGroupAlg.algSupportWtLe_one 1))
      (ZModGroupAlg.algSupportWtLe_smul _
        (ZModGroupAlg.algSupportWtLe_basis (zmodWt_unitVec_le l.var 1)))
  dsimp only [litPoly]
  cases l.sign with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hX]; exact hgen_wt
  | true =>
      simp only [↓reduceIte, map_sub, map_one, hX]
      rw [sub_eq_add_neg]
      exact ZModGroupAlg.algSupportWtLe_add (ZModGroupAlg.algSupportWtLe_one 1)
        (by
          have : -(mod2Gen F l.var) = (-1 : F) • mod2Gen F l.var := by
            ext w; simp [ZModGroupAlg.coeff_smul]
          rw [this]
          exact ZModGroupAlg.algSupportWtLe_smul _ hgen_wt)

private theorem evalMod2Hom_clause_wt {F : Type} [Field F] {n : Nat} :
    ∀ (c : Clause n), ZModGroupAlg.algSupportWtLe c.length (evalMod2Hom F n (clausePoly F c))
  | [] => by
      simp only [clausePoly, List.map_nil, List.prod_nil, map_one, List.length_nil]
      exact ZModGroupAlg.algSupportWtLe_one 0
  | l :: ls => by
      simp only [clausePoly, List.map_cons, List.prod_cons, map_mul, List.length_cons]
      have h := ZModGroupAlg.algSupportWtLe_mul (evalMod2Hom_lit_wt (F := F) l)
        (evalMod2Hom_clause_wt (F := F) ls)
      rwa [Nat.add_comm] at h

private theorem nbrList_basis_prod {K_alg : Type} [CommRing K_alg] {q m n d : Nat} [NeZero q]
    (G : BipartiteGenGraph m n d) (i : Fin m) (s : ZMod q) :
    ((G.nbrList i).map fun j =>
        (ZModGroupAlg.basis (zmodUnitVec j s) : ZModGroupAlg K_alg q n)).prod =
      ZModGroupAlg.basis (rowZModVec G.toF2Matrix i s) := by
  have hsum : ∀ (vs : List (Fin n)), vs.Nodup →
      ((vs.map fun j =>
          (ZModGroupAlg.basis (zmodUnitVec j s) : ZModGroupAlg K_alg q n)).prod) =
        ZModGroupAlg.basis (fun j => if j ∈ vs then s else 0) := by
    intro vs
    induction vs with
    | nil =>
        intro _
        simp only [List.map_nil, List.prod_nil, List.not_mem_nil, ↓reduceIte]
        exact ZModGroupAlg.basis_zero.symm
    | cons v vs ih =>
        intro hnd
        obtain ⟨hv_nin, hvs_nd⟩ := List.nodup_cons.mp hnd
        rw [List.map_cons, List.prod_cons, ih hvs_nd, ZModGroupAlg.basis_mul_basis]
        congr 1; funext j
        dsimp only [zmodUnitVec, Pi.add_apply]
        by_cases hjv : j = v
        · subst hjv; simp [hv_nin]
        · simp [hjv]
  rw [hsum (G.nbrList i) (G.nbrList_nodup i)]
  congr 1; funext j
  simp [G.mem_nbrList_iff, rowZModVec]

private theorem forbidLocalClause_evalMod2Hom_eigen {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    {m n d : Nat} (G : BipartiteGenGraph m n d) (i : Fin m) (v : Fin d → Bool) :
    (ZModGroupAlg.basis (rowZModVec G.toF2Matrix i (1 : ZMod 2)) : ZModGroupAlg F 2 n) *
        evalMod2Hom F n (clausePoly F (forbidLocalClause (G.nbr i) v)) =
      (if xorPred d v then (-1 : F) else 1) •
        evalMod2Hom F n (clausePoly F (forbidLocalClause (G.nbr i) v)) := by
  have hfold_init : ∀ (l : List (Fin d)) (init : Bool),
      l.foldl (fun acc p => xor acc (v p)) init =
        xor init (l.foldl (fun acc p => xor acc (v p)) false) := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons p ps ih =>
        intro init
        simp only [List.foldl_cons, Bool.false_xor]
        rw [ih (xor init (v p)), ih (v p), Bool.xor_assoc]
  have hgen : ∀ (l : List (Fin d)),
      ((l.map fun p => (ZModGroupAlg.basis (zmodUnitVec (G.nbr i p) (1 : ZMod 2)) :
          ZModGroupAlg F 2 n)).prod) *
        evalMod2Hom F n (clausePoly F (l.map fun p => ⟨G.nbr i p, !(v p)⟩)) =
      (if l.foldl (fun acc p => xor acc (v p)) false then (-1 : F) else 1) •
        evalMod2Hom F n (clausePoly F (l.map fun p => ⟨G.nbr i p, !(v p)⟩)) := by
    intro l
    induction l with
    | nil =>
        simp [clausePoly]
    | cons p ps ih =>
        simp only [List.map_cons, List.prod_cons, clausePoly, map_mul, List.foldl_cons,
          Bool.false_xor, List.map_map, Function.comp_def] at ih ⊢
        rw [hfold_init ps (v p)]
        have heig_p := basis_mul_evalMod2Hom_lit h2 (G.nbr i p) (!(v p))
        calc (ZModGroupAlg.basis (zmodUnitVec (G.nbr i p) 1) *
              (ps.map fun q => ZModGroupAlg.basis (zmodUnitVec (G.nbr i q) 1)).prod) *
              (evalMod2Hom F n (litPoly F ⟨G.nbr i p, !(v p)⟩) *
                evalMod2Hom F n ((ps.map fun q => litPoly F ⟨G.nbr i q, !(v q)⟩).prod))
            = (ZModGroupAlg.basis (zmodUnitVec (G.nbr i p) 1) *
                evalMod2Hom F n (litPoly F ⟨G.nbr i p, !(v p)⟩)) *
              ((ps.map fun q => ZModGroupAlg.basis (zmodUnitVec (G.nbr i q) 1)).prod *
                evalMod2Hom F n ((ps.map fun q => litPoly F ⟨G.nbr i q, !(v q)⟩).prod)) := by ring
          _ = ((if !(v p) then (1 : F) else -1) •
                evalMod2Hom F n (litPoly F ⟨G.nbr i p, !(v p)⟩)) *
              ((if ps.foldl (fun acc q => xor acc (v q)) false then (-1 : F) else 1) •
                evalMod2Hom F n ((ps.map fun q => litPoly F ⟨G.nbr i q, !(v q)⟩).prod)) := by
                rw [heig_p, ih]
          _ = ((if !(v p) then (1 : F) else -1) *
                (if ps.foldl (fun acc q => xor acc (v q)) false then (-1 : F) else 1)) •
              (evalMod2Hom F n (litPoly F ⟨G.nbr i p, !(v p)⟩) *
                evalMod2Hom F n ((ps.map fun q => litPoly F ⟨G.nbr i q, !(v q)⟩).prod)) := by
                rw [ZModGroupAlg.smul_mul_assoc_alg, ZModGroupAlg.mul_smul_comm_alg, smul_smul]
          _ = (if xor (v p) (ps.foldl (fun acc q => xor acc (v q)) false) then (-1 : F) else 1) •
              (evalMod2Hom F n (litPoly F ⟨G.nbr i p, !(v p)⟩) *
                evalMod2Hom F n ((ps.map fun q => litPoly F ⟨G.nbr i q, !(v q)⟩).prod)) := by
                congr 1
                cases v p <;> cases ps.foldl (fun acc q => xor acc (v q)) false <;> simp
  have hprod_eq : ((List.finRange d).map fun p =>
      (ZModGroupAlg.basis (zmodUnitVec (G.nbr i p) (1 : ZMod 2)) : ZModGroupAlg F 2 n)).prod =
      ZModGroupAlg.basis (rowZModVec G.toF2Matrix i (1 : ZMod 2)) := by
    rw [← nbrList_basis_prod G i (1 : ZMod 2)]
    dsimp only [BipartiteGenGraph.nbrList]
    rw [List.map_map]
    rfl
  rw [← hprod_eq]
  exact hgen (List.finRange d)

/-- **ABSRW Characteristic `≠ 2` Linear `NW_{XOR}` `PC_F` & `PCR_F` Degree Lower Bound
(`absrw_nw_xor_pc_pcr_deg_lb`):**
over any `[Field F]` with `(2 : F) ≠ 0`, for any `(r, 2)`-boundary-expanding `BipartiteGenGraph m n d`
and any target `b : Fin m → Bool`, whenever `1 ≤ K`, `3 * K ≤ r`, `D_Z + 1 < K`, and `2 * d < K`,
every `PCProof F (tauPolySys F G (fun _ => xorPred d) b)` and every
`PCRProof F (tauCNF G (fun _ => xorPred d) b)` has degree strictly greater than `D_Z`. -/
theorem absrw_nw_xor_pc_pcr_deg_lb {F : Type} [Field F] (h2 : (2 : F) ≠ 0)
    {m n d r K D_Z : Nat} (G : BipartiteGenGraph m n d) (b : Fin m → Bool)
    (hexp : HasBoundaryExpansion G r 2)
    (hK1 : 1 ≤ K) (h3K : 3 * K ≤ r) (hD1 : D_Z + 1 < K) (h2d : 2 * d < K) :
    (∀ π : PCProof F (tauPolySys F G (fun _ => xorPred d) b), D_Z < π.deg) ∧
    (∀ π : PCRProof F (tauCNF G (fun _ => xorPred d) b), D_Z < π.deg) := by
  let bZ : Fin m → ZMod 2 := fun i => if b i then 1 else 0
  have hwt : HasBoundedRowWeight G.toF2Matrix d := G.toF2Matrix_hasBoundedRowWeight
  have hpc : ∀ π : PCProof F (tauPolySys F G (fun _ => xorPred d) b), D_Z < π.deg := by
    intro π
    refine pc_deg_lb_of_groupAlg_R G.toF2Matrix hexp bZ (mod2SignPow_zero F) (mod2SignPow_add F)
      hK1 h3K hD1 (RingHom.id F) (mod2Gen F) id (mod2GenCoeffs F)
      (fun _ => rfl) (mod2Gen_idemp_local h2) ?_ π
    intro ax hax
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hax
    obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hc
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hci
    have hv_ne : xorPred d v ≠ b i := of_decide_eq_true (List.mem_filter.mp hv).2
    let g := evalMod2Hom F n (clausePoly F (forbidLocalClause (G.nbr i) v))
    have hg_wt : ZModGroupAlg.algSupportWtLe d g := by
      have h := evalMod2Hom_clause_wt (F := F) (forbidLocalClause (G.nbr i) v)
      simpa only [forbidLocalClause_length] using h
    have hshift := cosetROp_row_shift G.toF2Matrix hexp hwt bZ (mod2SignPow_add F)
      hK1 h3K (by omega : d + d < K) i 1 hg_wt
    have heig := forbidLocalClause_evalMod2Hom_eigen h2 G i v
    change cosetROp G.toF2Matrix bZ (mod2SignPow F) K g = 0
    have heq : (if xorPred d v then (-1 : F) else 1) •
        cosetROp G.toF2Matrix bZ (mod2SignPow F) K g =
        mod2SignPow F (1 * bZ i) • cosetROp G.toF2Matrix bZ (mod2SignPow F) K g := by
      rw [← cosetROp_smul, ← heig]
      exact hshift
    let X := cosetROp G.toF2Matrix bZ (mod2SignPow F) K g
    have hdiff : ((if xorPred d v then (-1 : F) else 1) - mod2SignPow F (1 * bZ i)) • X = 0 := by
      rw [sub_smul, heq, sub_self]
    cases hxv : xorPred d v <;> cases hbi : b i
    · exact False.elim (hv_ne (by rw [hxv, hbi]))
    · have hcoeff : ((if false then (-1 : F) else 1) - mod2SignPow F (1 * bZ i)) = (2 : F) := by
        dsimp only [bZ]; rw [hbi]; simp; ring
      rw [hxv] at hdiff; rw [hcoeff] at hdiff
      have hmul := congrArg ((2 : F)⁻¹ • ·) hdiff
      rw [smul_zero, smul_smul, inv_mul_cancel₀ h2, one_smul] at hmul
      exact hmul
    · have hcoeff : ((if true then (-1 : F) else 1) - mod2SignPow F (1 * bZ i)) = -(2 : F) := by
        dsimp only [bZ]; rw [hbi]; simp; ring
      rw [hxv] at hdiff; rw [hcoeff] at hdiff
      have hmul := congrArg ((-(2 : F)⁻¹) • ·) hdiff
      rw [smul_zero, smul_smul] at hmul
      have hinv : -(2 : F)⁻¹ * -(2 : F) = 1 := by
        calc -(2 : F)⁻¹ * -(2 : F) = 2 * (2 : F)⁻¹ := by ring
          _ = 1 := mul_inv_cancel₀ h2
      rw [hinv, one_smul] at hmul
      exact hmul
    · exact False.elim (hv_ne (by rw [hxv, hbi]))
  refine ⟨hpc, fun π => ?_⟩
  obtain ⟨π', hdeg_le, _⟩ := pcr_to_pc (fun _ : Fin n => (0 : Fin 1)) π
  exact Nat.lt_of_lt_of_le (hpc π') hdeg_le

private theorem exp_div_pc_lb {n : Nat} (hn : 240500000 ≤ n) :
    n / 240500000 ≤ ((n / 604) / 3 - 18) ^ 2 / (16 * n) ∧
    n / 240500000 ≤ ((n / 604) / 3 - 10) ^ 2 / (8 * n) := by
  let q := n / 1850
  have hq_lb : 130000 ≤ q := by dsimp only [q]; omega
  have hw3 : q ≤ (n / 604) / 3 - 18 := by dsimp only [q]; omega
  have hw2 : q ≤ (n / 604) / 3 - 10 := by omega
  have hn_ub : 16 * n ≤ 130000 * q := by
    have hdm := Nat.div_add_mod n 1850
    have hmod := Nat.mod_lt n (by decide : 0 < 1850)
    dsimp only [q] at hdm ⊢
    omega
  have hdiv_eq : n / 240500000 = q / 130000 := by
    dsimp only [q]
    rw [Nat.div_div_eq_div_mul]
  have hmul3 : (n / 240500000) * (16 * n) ≤ ((n / 604) / 3 - 18) ^ 2 := by
    calc (n / 240500000) * (16 * n)
        ≤ (q / 130000) * (130000 * q) := by
          rw [hdiv_eq]; exact Nat.mul_le_mul_left _ hn_ub
      _ = ((q / 130000) * 130000) * q := by ring
      _ ≤ q * q := Nat.mul_le_mul_right q (Nat.div_mul_le_self q 130000)
      _ ≤ ((n / 604) / 3 - 18) ^ 2 := by
          rw [Nat.pow_two]; exact Nat.mul_le_mul hw3 hw3
  have hb3 : n / 240500000 ≤ ((n / 604) / 3 - 18) ^ 2 / (16 * n) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr hmul3
  have hb2 : ((n / 604) / 3 - 18) ^ 2 / (16 * n) ≤ ((n / 604) / 3 - 10) ^ 2 / (8 * n) := by
    have hnum : ((n / 604) / 3 - 18) ^ 2 ≤ ((n / 604) / 3 - 10) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    exact Nat.le_trans (Nat.div_le_div_right hnum) (Nat.div_le_div_left (by omega) (by omega))
  exact ⟨hb3, Nat.le_trans hb3 hb2⟩

/-- **Unconditional `char(F) ≠ 2` Explicit `NW_{XOR}` `PC_F` & `PCR_F` Lower Bounds
(`absrw_explicit_nw_xor_pc_pcr_exp_lb`):**
there exists a field-independent constant `C ≥ 8` such that for **every** `[Field F]` with
`(2 : F) ≠ 0`, every `n ≥ C`, and **every** non-output `b ∉ range(NW_{G, xor})` of
`G = explicitNWGenGraph n hn`, every `PCProof F (tauPolySys F G xor b)` has degree `> n / C`, and
every `PCRProof F (tauCNF G xor b)` has degree `> n / C` and monomial size `≥ 2 ^ (n / C)`. -/
theorem absrw_explicit_nw_xor_pc_pcr_exp_lb :
    ∃ C : Nat, ∃ _ : 8 ≤ C, ∀ (F : Type) [Field F], (2 : F) ≠ 0 →
      ∀ (n : Nat) (hn : C ≤ n),
        let G := explicitNWGenGraph n (by omega)
        let f : Fin (2 * n) → (Fin 8 → Bool) → Bool := fun _ => xorPred 8
        (∃ b : Fin (2 * n) → Bool, ¬ InNWRange G f b) ∧
        ∀ b : Fin (2 * n) → Bool, ¬ InNWRange G f b →
          (∀ π : PCProof F (tauPolySys F G f b), n / C < π.deg) ∧
          (∀ π : PCRProof F (tauCNF G f b), n / C < π.deg ∧ 2 ^ (n / C) ≤ π.size) := by
  let C := 240500000
  refine ⟨C, by decide, fun F _ h2 n hn => ?_⟩
  dsimp only
  let G := explicitNWGenGraph n (by omega)
  let f : Fin (2 * n) → (Fin 8 → Bool) → Bool := fun _ => xorPred 8
  refine ⟨exists_nonOutput_of_lt (by omega) G f, fun b _ => ?_⟩
  let r := n / 604
  let K := r / 3
  let D_Z := K - 2
  have hexp : HasBoundaryExpansion G r 2 := explicitNWGenGraph_boundary_expansion n (by omega)
  obtain ⟨hpc_lt, hpcr_lt⟩ := absrw_nw_xor_pc_pcr_deg_lb h2 (K := K) (D_Z := D_Z)
    G b hexp (by dsimp only [K, r]; omega) (by dsimp only [K, r]; omega)
    (by dsimp only [D_Z, K, r]; omega) (by dsimp only [K, r]; omega)
  have hd_gt : n / C < D_Z + 1 := by
    dsimp only [D_Z, K, r, C] at hn ⊢
    omega
  have hpcr_ge : ∀ π : PCRProof F (tauCNF G f b), (n / 604) / 3 - 1 ≤ π.deg := fun π => by
    have := hpcr_lt π
    dsimp only [D_Z, K, r] at this
    omega
  have hcw : cnfWidth (tauCNF G f b) ≤ 8 := tauCNF_cnfWidth_le G f b
  have hnd : ∀ c ∈ tauCNF G f b, c.Nodup := tauCNF_nodup G f b
  obtain ⟨_, hb2⟩ := exp_div_pc_lb hn
  refine ⟨fun π => Nat.lt_of_lt_of_le hd_gt (hpc_lt π), fun π => ?_⟩
  have hsize_raw := pcr_degree_to_monomial_size_lb_nodup hnd hpcr_ge π
  have hexp_mono : ((n / 604) / 3 - 10) ^ 2 / (8 * n) ≤
      ((n / 604) / 3 - 1 - (cnfWidth (tauCNF G f b) + 1)) ^ 2 / (8 * n) :=
    Nat.div_le_div_right (Nat.pow_le_pow_left (by omega) 2)
  exact ⟨Nat.lt_of_lt_of_le hd_gt (hpcr_lt π),
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_trans hb2 hexp_mono)) hsize_raw⟩

/-! ## Section 2: Constant-Degree `PC_{𝔽₂}` Collapse of Linear `NW_{XOR}` -/

private theorem zmod2_add_self {n : Nat} (p : MvPolynomial (Fin n) (ZMod 2)) :
    p + p = 0 := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  calc p + p = (2 : ZMod 2) • p := by rw [two_smul]
    _ = 0 := by rw [h2, zero_smul]

private theorem xorPred_indicator_sum_zmod2 {n : Nat} :
    ∀ (d : Nat) (g : Fin d → Fin n),
      (((allBoolTuples d).filter fun v => decide (xorPred d v = true)).map
        fun v => clausePoly (ZMod 2) (forbidLocalClause g v)).sum =
        ((List.finRange d).map fun p => (MvPolynomial.X (g p) : MvPolynomial (Fin n) (ZMod 2))).sum ∧
      (((allBoolTuples d).filter fun v => decide (xorPred d v = false)).map
        fun v => clausePoly (ZMod 2) (forbidLocalClause g v)).sum =
        1 + ((List.finRange d).map fun p =>
          (MvPolynomial.X (g p) : MvPolynomial (Fin n) (ZMod 2))).sum
  | 0, g => by
      have h0 : xorPred 0 (fun i => Fin.elim0 i) = false := rfl
      simp [allBoolTuples, forbidLocalClause, clausePoly, h0]
  | d + 1, g => by
      let g' : Fin d → Fin n := fun p => g p.succ
      let x0 : MvPolynomial (Fin n) (ZMod 2) := MvPolynomial.X (g 0)
      obtain ⟨ihT, ihF⟩ := xorPred_indicator_sum_zmod2 d g'
      have hfold_init : ∀ {α : Type} (h : α → Bool) (l : List α) (init : Bool),
          l.foldl (fun acc a => xor acc (h a)) init =
            xor init (l.foldl (fun acc a => xor acc (h a)) false) := by
        intro α h l
        induction l with
        | nil => intro init; simp
        | cons a as ih =>
            intro init
            simp only [List.foldl_cons, Bool.false_xor]
            rw [ih (xor init (h a)), ih (h a), Bool.xor_assoc]
      have hxor_cons : ∀ (b0 : Bool) (v : Fin d → Bool),
          xorPred (d + 1) (Fin.cons b0 v : Fin (d + 1) → Bool) = xor b0 (xorPred d v) := by
        intro b0 v
        dsimp only [xorPred]
        rw [List.finRange_succ, List.foldl_cons, Bool.false_xor]
        have hmap : ∀ (l : List (Fin d)) (init : Bool),
            (l.map Fin.succ).foldl (fun acc p => xor acc ((Fin.cons b0 v : Fin (d + 1) → Bool) p)) init =
              l.foldl (fun acc p => xor acc (v p)) init := by
          intro l
          induction l with
          | nil => intro _; rfl
          | cons a as ih =>
              intro init
              simp only [List.map_cons, List.foldl_cons, Fin.cons_succ]
              exact ih _
        rw [hmap (List.finRange d) ((Fin.cons b0 v : Fin (d + 1) → Bool) 0)]
        simp only [Fin.cons_zero]
        exact hfold_init v (List.finRange d) b0
      have hcl_cons : ∀ (b0 : Bool) (v : Fin d → Bool),
          clausePoly (ZMod 2) (forbidLocalClause g (Fin.cons b0 v : Fin (d + 1) → Bool)) =
            (if b0 then x0 else 1 + x0) * clausePoly (ZMod 2) (forbidLocalClause g' v) := by
        intro b0 v
        dsimp only [forbidLocalClause, clausePoly]
        rw [List.finRange_succ, List.map_cons, List.map_cons, List.prod_cons, Fin.cons_zero]
        have htail : ((List.finRange d).map Fin.succ).map
            (fun pos => (⟨g pos, !((Fin.cons b0 v : Fin (d + 1) → Bool) pos)⟩ : Lit n)) =
            (List.finRange d).map (fun pos => (⟨g' pos, !(v pos)⟩ : Lit n)) := by
          rw [List.map_map]
          refine List.map_congr_left fun p _ => ?_
          simp [g']
        rw [htail]
        congr 1
        cases b0 with
        | false =>
            simp only [Bool.not_false, litPoly, ↓reduceIte, Bool.false_eq_true, x0]
            have hneg : -MvPolynomial.X (g 0) = (MvPolynomial.X (g 0) : MvPolynomial (Fin n) (ZMod 2)) :=
              neg_eq_iff_add_eq_zero.mpr (zmod2_add_self _)
            rw [sub_eq_add_neg, hneg]
        | true =>
            simp [litPoly, x0]
      have hsum_mul : ∀ (c : MvPolynomial (Fin n) (ZMod 2)) (l : List (MvPolynomial (Fin n) (ZMod 2))),
          (l.map (fun p => c * p)).sum = c * l.sum := by
        intro c l
        induction l with
        | nil => simp
        | cons p ps ih => rw [List.map_cons, List.sum_cons, List.sum_cons, mul_add, ih]
      have hsplit_sum : ∀ (target : Bool),
          (((allBoolTuples (d + 1)).filter fun v => decide (xorPred (d + 1) v = target)).map
            fun v => clausePoly (ZMod 2) (forbidLocalClause g v)).sum =
          (1 + x0) * (((allBoolTuples d).filter fun v => decide (xorPred d v = target)).map
            fun v => clausePoly (ZMod 2) (forbidLocalClause g' v)).sum +
          x0 * (((allBoolTuples d).filter fun v => decide (xorPred d v = !target)).map
            fun v => clausePoly (ZMod 2) (forbidLocalClause g' v)).sum := by
        intro target
        dsimp only [allBoolTuples]
        rw [List.filter_append, List.map_append, List.sum_append]
        rw [List.filter_map, List.filter_map, List.map_map, List.map_map]
        have hf1 : (fun v : Fin d → Bool => decide (xorPred (d + 1) (Fin.cons false v) = target)) =
            (fun v : Fin d → Bool => decide (xorPred d v = target)) := by
          funext v; rw [hxor_cons false v, Bool.false_xor]
        have hf2 : (fun v : Fin d → Bool => decide (xorPred (d + 1) (Fin.cons true v) = target)) =
            (fun v : Fin d → Bool => decide (xorPred d v = !target)) := by
          funext v; rw [hxor_cons true v, Bool.true_xor]
          cases xorPred d v <;> cases target <;> rfl
        have hm1 : ((fun v => clausePoly (ZMod 2) (forbidLocalClause g v)) ∘
            (fun v => Fin.cons false v)) =
            (fun v => (1 + x0) * clausePoly (ZMod 2) (forbidLocalClause g' v)) := by
          funext v; exact hcl_cons false v
        have hm2 : ((fun v => clausePoly (ZMod 2) (forbidLocalClause g v)) ∘
            (fun v => Fin.cons true v)) =
            (fun v => x0 * clausePoly (ZMod 2) (forbidLocalClause g' v)) := by
          funext v; exact hcl_cons true v
        change ((List.filter (fun v => decide (xorPred (d + 1) (Fin.cons false v) = target))
            (allBoolTuples d)).map ((fun v => clausePoly (ZMod 2) (forbidLocalClause g v)) ∘
              fun v => Fin.cons false v)).sum +
          ((List.filter (fun v => decide (xorPred (d + 1) (Fin.cons true v) = target))
            (allBoolTuples d)).map ((fun v => clausePoly (ZMod 2) (forbidLocalClause g v)) ∘
              fun v => Fin.cons true v)).sum = _
        rw [hf1, hf2, hm1, hm2]
        have hcomp1 : ∀ l : List (Fin d → Bool),
            (l.map fun v => (1 + x0) * clausePoly (ZMod 2) (forbidLocalClause g' v)).sum =
              (1 + x0) * (l.map fun v => clausePoly (ZMod 2) (forbidLocalClause g' v)).sum := by
          intro l
          rw [← hsum_mul (1 + x0), List.map_map]; rfl
        have hcomp2 : ∀ l : List (Fin d → Bool),
            (l.map fun v => x0 * clausePoly (ZMod 2) (forbidLocalClause g' v)).sum =
              x0 * (l.map fun v => clausePoly (ZMod 2) (forbidLocalClause g' v)).sum := by
          intro l
          rw [← hsum_mul x0, List.map_map]; rfl
        rw [hcomp1, hcomp2]
      have hfin_sum : ((List.finRange (d + 1)).map fun p =>
          (MvPolynomial.X (g p) : MvPolynomial (Fin n) (ZMod 2))).sum =
          x0 + ((List.finRange d).map fun p =>
            (MvPolynomial.X (g' p) : MvPolynomial (Fin n) (ZMod 2))).sum := by
        rw [List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
        rfl
      let S := ((List.finRange d).map fun p =>
        (MvPolynomial.X (g' p) : MvPolynomial (Fin n) (ZMod 2))).sum
      rw [hfin_sum]
      constructor
      · rw [hsplit_sum true]
        simp only [Bool.not_true]
        rw [ihT, ihF]
        change (1 + x0) * S + x0 * (1 + S) = x0 + S
        have h2xS : x0 * S + x0 * S = 0 := zmod2_add_self (x0 * S)
        calc (1 + x0) * S + x0 * (1 + S)
            = x0 + S + (x0 * S + x0 * S) := by ring
          _ = x0 + S := by rw [h2xS, add_zero]
      · rw [hsplit_sum false]
        simp only [Bool.not_false]
        rw [ihF, ihT]
        change (1 + x0) * (1 + S) + x0 * S = 1 + (x0 + S)
        have h2xS : x0 * S + x0 * S = 0 := zmod2_add_self (x0 * S)
        calc (1 + x0) * (1 + S) + x0 * S
            = 1 + (x0 + S) + (x0 * S + x0 * S) := by ring
          _ = 1 + (x0 + S) := by rw [h2xS, add_zero]

/-- **Exact `𝔽₂` Linear-Equation Identity (`localEqPoly_xor_zmod2`):**
over `ZMod 2`, the sum of forbidding-clause polynomials `localEqPoly (ZMod 2) G xor b i` equals
the degree-`1` linear equation `∑_{pos} X (G.nbr i pos) + (if b i then 1 else 0)` identically. -/
theorem localEqPoly_xor_zmod2 {m n d : Nat} (G : BipartiteGenGraph m n d)
    (b : Fin m → Bool) (i : Fin m) :
    localEqPoly (ZMod 2) G (fun _ => xorPred d) b i =
      ((G.nbrList i).map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) (ZMod 2))).sum +
        (if b i then 1 else 0) := by
  obtain ⟨hT, hF⟩ := xorPred_indicator_sum_zmod2 d (G.nbr i)
  have hmap : localEqPoly (ZMod 2) G (fun _ => xorPred d) b i =
      (((allBoolTuples d).filter fun v => decide (xorPred d v ≠ b i)).map
        fun v => clausePoly (ZMod 2) (forbidLocalClause (G.nbr i) v)).sum := by
    dsimp only [localEqPoly, tauRowClauses]
    rw [List.map_map]; rfl
  have hnbr_sum : ((G.nbrList i).map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) (ZMod 2))).sum =
      ((List.finRange d).map fun p => (MvPolynomial.X (G.nbr i p) : MvPolynomial (Fin n) (ZMod 2))).sum := by
    dsimp only [BipartiteGenGraph.nbrList]
    rw [List.map_map]; rfl
  rw [hmap, hnbr_sum]
  cases hbi : b i with
  | false =>
      have hf : (fun v : Fin d → Bool => decide (xorPred d v ≠ false)) =
          (fun v : Fin d → Bool => decide (xorPred d v = true)) := by
        funext v; cases xorPred d v <;> rfl
      rw [hf, hT]
      simp
  | true =>
      have hf : (fun v : Fin d → Bool => decide (xorPred d v ≠ true)) =
          (fun v : Fin d → Bool => decide (xorPred d v = false)) := by
        funext v; cases xorPred d v <;> rfl
      rw [hf, hF]
      simp [add_comm]

private theorem foldl_max_le_of_all {α : Type} (f : α → Nat) (D : Nat) :
    ∀ (l : List α) (acc : Nat), acc ≤ D → (∀ a ∈ l, f a ≤ D) →
      (l.map f).foldl max acc ≤ D
  | [], acc, hacc, _ => hacc
  | a :: as, acc, hacc, hall => by
      simp only [List.map_cons, List.foldl_cons]
      exact foldl_max_le_of_all f D as (max acc (f a))
        (Nat.max_le.mpr ⟨hacc, hall a (List.mem_cons_self ..)⟩)
        (fun x hx => hall x (List.mem_cons_of_mem a hx))

/-- Construct a `PCProof R axioms` from any list of axiom indices whose sum equals `1`, with
degree bounded by the maximum degree of `axioms`. -/
private theorem pcProof_of_axiom_sum_eq_one {R : Type} [CommRing R] {n D : Nat}
    {axioms : List (MvPolynomial (Fin n) R)}
    (hdeg : ∀ p ∈ axioms, polyDeg p ≤ D)
    (idxs : List Nat)
    (hsum : (idxs.map fun k => axioms.getD k 0).sum = 1) :
    ∃ π : PCProof R axioms, π.deg ≤ D := by
  have hget_deg : ∀ k : Nat, polyDeg (axioms.getD k 0) ≤ D := by
    intro k
    by_cases hk : k < axioms.length
    · rw [List.getD_eq_getElem _ _ hk]
      exact hdeg _ (List.getElem_mem hk)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]
      change MvPolynomial.totalDegree (0 : MvPolynomial (Fin n) R) ≤ D
      simp
  -- Build a `PCStep` sequence whose final line is `(l.map fun k => axioms.getD k 0).sum` and
  -- every line has degree `≤ D`.
  have hbuild : ∀ (l : List Nat),
      ∃ (steps : List (PCStep R n)),
        (pcLines axioms steps).getLast? = some (l.map fun k => axioms.getD k 0).sum ∧
        ∀ p ∈ pcLines axioms steps, polyDeg p ≤ D := by
    intro l
    induction l with
    | nil =>
        refine ⟨[.lincomb 0 0 0 0], ?_, ?_⟩
        · simp [pcLines, pcLinesAux, pcEvalStep]
        · intro p hp
          simp only [pcLines, pcLinesAux, pcEvalStep, List.nil_append, zero_smul, add_zero,
            List.mem_singleton] at hp
          subst hp
          change MvPolynomial.totalDegree (0 : MvPolynomial (Fin n) R) ≤ D
          simp
    | cons k ks ih =>
        obtain ⟨ss, hlast, hdeg_ss⟩ := ih
        have hlen_pos : 0 < (pcLines axioms ss).length := by
          cases hpl : pcLines axioms ss with
          | nil => rw [hpl] at hlast; simp at hlast
          | cons _ _ => simp
        let L := (pcLines axioms ss).length
        let s1 : PCStep R n := .axiomStep k
        let s2 : PCStep R n := .lincomb 1 L 1 (L - 1)
        let steps' := ss ++ [s1, s2]
        have hlines' : pcLines axioms steps' =
            pcLines axioms ss ++
              [axioms.getD k 0,
               axioms.getD k 0 + (ks.map fun j => axioms.getD j 0).sum] := by
          dsimp only [steps', pcLines]
          rw [pcLinesAux_append]
          change pcLinesAux axioms (pcLines axioms ss) [s1, s2] = _
          dsimp only [pcLinesAux, pcEvalStep, s1, s2]
          have hgetL : (pcLines axioms ss ++ [axioms.getD k 0]).getD L 0 = axioms.getD k 0 := by
            have hlt : L < (pcLines axioms ss ++ [axioms.getD k 0]).length := by
              simp [L]
            rw [List.getD_eq_getElem _ _ hlt, List.getElem_append_right (Nat.le_refl L)]
            simp [L]
          have hgetPrev : (pcLines axioms ss ++ [axioms.getD k 0]).getD (L - 1) 0 =
              (ks.map fun j => axioms.getD j 0).sum := by
            let pl := pcLines axioms ss
            have hlt : L - 1 < pl.length := by dsimp only [L, pl]; omega
            have hlt2 : L - 1 < (pl ++ [axioms.getD k 0]).length := by
              simp only [List.length_append, List.length_singleton]; omega
            change (pl ++ [axioms.getD k 0]).getD (L - 1) 0 = _
            rw [List.getD_eq_getElem _ _ hlt2, List.getElem_append_left hlt]
            have hgl : pl.getLast? = pl[L - 1]? := List.getLast?_eq_getElem?
            have hlast' : pl.getLast? = some (ks.map fun j => axioms.getD j 0).sum := hlast
            rw [hlast'] at hgl
            have hge : pl[L - 1]? = some pl[L - 1] := List.getElem?_eq_getElem hlt
            rw [hge] at hgl
            exact Option.some.inj hgl.symm
          change (pcLines axioms ss ++ [axioms.getD k 0]) ++
              [(1 : R) • (pcLines axioms ss ++ [axioms.getD k 0]).getD L 0 +
               (1 : R) • (pcLines axioms ss ++ [axioms.getD k 0]).getD (L - 1) 0] = _
          rw [hgetL, hgetPrev, one_smul, one_smul, List.append_assoc]
          rfl
        refine ⟨steps', ?_, ?_⟩
        · rw [hlines']
          simp [List.getLast?_append]
        · intro p hp
          rw [hlines'] at hp
          rcases List.mem_append.mp hp with hp1 | hp2
          · exact hdeg_ss p hp1
          · rcases List.mem_cons.mp hp2 with rfl | hp3
            · exact hget_deg k
            · obtain rfl := List.mem_singleton.mp hp3
              have hprev_mem : (ks.map fun j => axioms.getD j 0).sum ∈ pcLines axioms ss :=
                List.mem_of_getLast? hlast
              exact Nat.le_trans (MvPolynomial.totalDegree_add _ _)
                (Nat.max_le.mpr ⟨hget_deg k, hdeg_ss _ hprev_mem⟩)
  obtain ⟨steps, hlast, hdeg_all⟩ := hbuild idxs
  refine ⟨⟨steps, by rw [hlast, hsum]⟩, ?_⟩
  exact foldl_max_le_of_all polyDeg D (pcLines axioms steps) 0 (Nat.zero_le D) hdeg_all

/-- **Constant-Degree `PC_{𝔽₂}` Collapse of Linear `NW_{XOR}` (`absrw_nw_xor_pc_f2_const_deg_ub`):**
for ANY `G : BipartiteGenGraph m n d` and ANY non-output `b ∉ range(NW_{G, xor})`,
`tauPolySys (ZMod 2) G (fun _ => xorPred d) b` admits a `PCProof (ZMod 2)` of degree at most `d`
(independent of `n` and `m`). -/
theorem absrw_nw_xor_pc_f2_const_deg_ub {m n d : Nat}
    (G : BipartiteGenGraph m n d) (b : Fin m → Bool)
    (hnot : ¬ InNWRange G (fun _ => xorPred d) b) :
    ∃ π : PCProof (ZMod 2) (tauPolySys (ZMod 2) G (fun _ => xorPred d) b), π.deg ≤ d := by
  have hunsat_mat : ∀ x : Fin n → Bool, f2MatVec G.toF2Matrix x ≠ b := by
    intro x hx
    apply hnot
    refine ⟨x, ?_⟩
    funext i
    rw [nwEval, nwRowEval_xorPred_eq_f2MatVec, hx]
  obtain ⟨u, hker, hrhs⟩ := f2_inconsistent_has_dual_cert G.toF2Matrix b hunsat_mat
  -- By `localEqPoly_xor_zmod2`, summing `u i • localEqPoly ... i` equals `1` in `MvPolynomial (Fin n) (ZMod 2)`.
  have hrow_perm : ∀ i : Fin m,
      ((G.nbrList i).map (MvPolynomial.X : Fin n → MvPolynomial (Fin n) (ZMod 2))).sum =
        ((rowSupport G.toF2Matrix i).map
          (MvPolynomial.X : Fin n → MvPolynomial (Fin n) (ZMod 2))).sum := by
    intro i
    have hperm : (G.nbrList i).Perm (rowSupport G.toF2Matrix i) := by
      refine (List.perm_ext_iff_of_nodup (G.nbrList_nodup i)
        (rowSupport_nodup G.toF2Matrix i)).mpr fun j => ?_
      rw [G.mem_nbrList_iff, mem_rowSupport_iff]
    exact (hperm.map MvPolynomial.X).sum_eq
  have hlin_sum_one :
      ((List.finRange m).map fun i =>
        if u i then localEqPoly (ZMod 2) G (fun _ => xorPred d) b i else 0).sum = 1 := by
    have hrew : ((List.finRange m).map fun i =>
          if u i then localEqPoly (ZMod 2) G (fun _ => xorPred d) b i else 0) =
        ((List.finRange m).map fun i =>
          (if u i then (1 : MvPolynomial (Fin n) (ZMod 2)) else 0) *
            (((rowSupport G.toF2Matrix i).map MvPolynomial.X).sum + (if b i then 1 else 0))) := by
      refine List.map_congr_left fun i _ => ?_
      rw [localEqPoly_xor_zmod2, hrow_perm i]
      cases u i <;> simp
    rw [hrew]
    -- Split sum into variable part (vanishes by `hker`) and constant part (`= 1` by `hrhs`).
    have hsplit : ∀ l : List (Fin m),
        (l.map fun i =>
          (if u i then (1 : MvPolynomial (Fin n) (ZMod 2)) else 0) *
            (((rowSupport G.toF2Matrix i).map MvPolynomial.X).sum + (if b i then 1 else 0))).sum =
        (l.map fun i =>
          (if u i then (1 : MvPolynomial (Fin n) (ZMod 2)) else 0) *
            ((rowSupport G.toF2Matrix i).map MvPolynomial.X).sum).sum +
        (l.map fun i =>
          (if u i then (1 : MvPolynomial (Fin n) (ZMod 2)) else 0) *
            (if b i then 1 else 0)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons i is ih =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
            List.map_cons, List.sum_cons, mul_add, ih]
          abel
    rw [hsplit (List.finRange m)]
    have hrow_eq_finset : ∀ i : Fin m,
        ((rowSupport G.toF2Matrix i).map
            (MvPolynomial.X : Fin n → MvPolynomial (Fin n) (ZMod 2))).sum =
          ∑ j : Fin n, if G.toF2Matrix i j then MvPolynomial.X j else 0 := by
      intro i
      dsimp only [rowSupport]
      have hfilt : ∀ (l : List (Fin n)), l.Nodup →
          ((l.filter fun j => G.toF2Matrix i j).map
            (MvPolynomial.X : Fin n → MvPolynomial (Fin n) (ZMod 2))).sum =
          (l.map fun j => if G.toF2Matrix i j then MvPolynomial.X j else 0).sum := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons j js ih =>
            intro hnd
            obtain ⟨_, hjs_nd⟩ := List.nodup_cons.mp hnd
            rw [List.filter_cons, List.map_cons, List.sum_cons]
            cases hM : G.toF2Matrix i j <;> simp [ih hjs_nd]
      rw [hfilt (List.finRange n) (List.nodup_finRange n), Fin.sum_univ_def]
    have hbool_xor_sum : ∀ (p : Fin m → Bool),
        ((List.finRange m).map fun i => if p i then (1 : ZMod 2) else 0).sum =
          if (List.finRange m).foldl (fun acc i => xor acc (p i)) false then 1 else 0 := by
      intro p
      have hfold_init : ∀ (l : List (Fin m)) (init : Bool),
          l.foldl (fun acc i => xor acc (p i)) init =
            xor init (l.foldl (fun acc i => xor acc (p i)) false) := by
        intro l
        induction l with
        | nil => intro init; simp
        | cons a as ih =>
            intro init
            simp only [List.foldl_cons, Bool.false_xor]
            rw [ih (xor init (p a)), ih (p a), Bool.xor_assoc]
      suffices hgen : ∀ l : List (Fin m),
          (l.map fun i => if p i then (1 : ZMod 2) else 0).sum =
            if l.foldl (fun acc i => xor acc (p i)) false then 1 else 0 from
        hgen (List.finRange m)
      intro l
      induction l with
      | nil => simp
      | cons a as ih =>
          simp only [List.map_cons, List.sum_cons, List.foldl_cons, Bool.false_xor]
          rw [hfold_init as (p a), ih]
          cases p a <;> cases as.foldl (fun acc i => xor acc (p i)) false <;> decide
    have hcol_zero : ((List.finRange m).map fun i =>
          (if u i then (1 : MvPolynomial (Fin n) (ZMod 2)) else 0) *
            ((rowSupport G.toF2Matrix i).map MvPolynomial.X).sum).sum = 0 := by
      rw [← Fin.sum_univ_def]
      simp_rw [hrow_eq_finset, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hfactor : (∑ i : Fin m,
          (if u i then (1 : MvPolynomial (Fin n) (ZMod 2)) else 0) *
            (if G.toF2Matrix i j then MvPolynomial.X j else 0)) =
          MvPolynomial.C (∑ i : Fin m, if (u i && G.toF2Matrix i j) then (1 : ZMod 2) else 0) *
            MvPolynomial.X j := by
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        cases u i <;> cases G.toF2Matrix i j <;> simp
      rw [hfactor]
      have hsum_z : (∑ i : Fin m, if (u i && G.toF2Matrix i j) then (1 : ZMod 2) else 0) = 0 := by
        rw [Fin.sum_univ_def, hbool_xor_sum (fun i => u i && G.toF2Matrix i j)]
        have hk := hker j
        dsimp only [f2Dot] at hk
        rw [hk]; rfl
      rw [hsum_z, map_zero, zero_mul]
    have hrhs_one : ((List.finRange m).map fun i =>
          (if u i then (1 : MvPolynomial (Fin n) (ZMod 2)) else 0) *
            (if b i then 1 else 0)).sum = 1 := by
      have hmap_C : ((List.finRange m).map fun i =>
            (if u i then (1 : MvPolynomial (Fin n) (ZMod 2)) else 0) *
              (if b i then 1 else 0)) =
          ((List.finRange m).map fun i =>
            MvPolynomial.C (if (u i && b i) then (1 : ZMod 2) else 0)) := by
        refine List.map_congr_left fun i _ => ?_
        cases u i <;> cases b i <;> simp
      have hlist_C : ∀ xs : List (ZMod 2),
          (xs.map (MvPolynomial.C : ZMod 2 → MvPolynomial (Fin n) (ZMod 2))).sum =
            MvPolynomial.C xs.sum := by
        intro xs
        induction xs with
        | nil => simp
        | cons x xs ih => rw [List.map_cons, List.sum_cons, List.sum_cons, map_add, ih]
      have hcomp : ((List.finRange m).map fun i =>
            MvPolynomial.C (if (u i && b i) then (1 : ZMod 2) else 0)) =
          (((List.finRange m).map fun i => if (u i && b i) then (1 : ZMod 2) else 0).map
            (MvPolynomial.C : ZMod 2 → MvPolynomial (Fin n) (ZMod 2))) := by
        rw [List.map_map]; rfl
      rw [hmap_C, hcomp, hlist_C, hbool_xor_sum (fun i => u i && b i)]
      dsimp only [f2Dot] at hrhs
      rw [hrhs]; simp
    rw [hcol_zero, hrhs_one, zero_add]
  -- Extract the exact list of axiom indices corresponding to rows with `u i = true`.
  let axioms := tauPolySys (ZMod 2) G (fun _ => xorPred d) b
  have hex_idxs : ∀ (l : List (MvPolynomial (Fin n) (ZMod 2))),
      (∀ p ∈ l, p ∈ axioms) →
      ∃ idxs : List Nat, (idxs.map fun k => axioms.getD k 0).sum = l.sum := by
    intro l
    induction l with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons p ps ih =>
        intro hall
        have hp : p ∈ axioms := hall p (List.mem_cons_self ..)
        obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hp
        obtain ⟨ks, hks⟩ := ih (fun q hq => hall q (List.mem_cons_of_mem p hq))
        refine ⟨k :: ks, ?_⟩
        rw [List.map_cons, List.sum_cons, List.sum_cons, List.getD_eq_getElem _ _ hk, hget, hks]
  let selected : List (MvPolynomial (Fin n) (ZMod 2)) :=
    ((List.finRange m).filter fun i => u i).flatMap
      (fun i => (tauRowClauses G (fun _ => xorPred d) b i).map (clausePoly (ZMod 2)))
  have hsel_mem : ∀ p ∈ selected, p ∈ axioms := by
    intro p hp
    obtain ⟨i, _, hpi⟩ := List.mem_flatMap.mp hp
    obtain ⟨c, hci, rfl⟩ := List.mem_map.mp hpi
    exact List.mem_map.mpr ⟨c, List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hci⟩, rfl⟩
  have hsel_sum : selected.sum = 1 := by
    have hgen : ∀ l : List (Fin m),
        ((l.filter fun i => u i).flatMap
          (fun i => (tauRowClauses G (fun _ => xorPred d) b i).map (clausePoly (ZMod 2)))).sum =
        (l.map fun i => if u i then localEqPoly (ZMod 2) G (fun _ => xorPred d) b i else 0).sum := by
      intro l
      induction l with
      | nil => simp
      | cons i is ih =>
          rw [List.filter_cons, List.map_cons, List.sum_cons]
          cases hui : u i with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
              exact ih
          | true =>
              simp only [↓reduceIte, List.flatMap_cons, List.sum_append]
              rw [ih]
              rfl
    rw [hgen (List.finRange m)]
    exact hlin_sum_one
  obtain ⟨idxs, hidxs⟩ := hex_idxs selected hsel_mem
  exact pcProof_of_axiom_sum_eq_one (tauPolySys_deg_le (ZMod 2) G (fun _ => xorPred d) b) idxs
    (hidxs.trans hsel_sum)

/-! ## Section 3: Non-Linear `MOD_3` NW Generator (`char ≠ 3`, incl. `𝔽₂`) & All-Field NW Generator -/

/-- Evaluation of the ternary `MOD_3` Nisan–Wigderson generator on `G : BipartiteGenGraph m n d`. -/
def nwMod3Eval {m n d : Nat} (G : BipartiteGenGraph m n d)
    (x : Fin n → ZMod 3) (i : Fin m) : ZMod 3 :=
  zmodRowEval G.toF2Matrix x i

/-- Membership of a ternary target `b : Fin m → ZMod 3` in the range of `nwMod3Eval G`. -/
def InNWMod3Range {m n d : Nat} (G : BipartiteGenGraph m n d) (b : Fin m → ZMod 3) : Prop :=
  ∃ x : Fin n → ZMod 3, nwMod3Eval G x = b

/-- **Ternary Pigeonhole Non-Surjectivity (`exists_mod3_nonOutput_of_lt`):**
whenever `n < m`, `nwMod3Eval G : (Fin n → ZMod 3) → (Fin m → ZMod 3)` misses at least one target
`b ∉ range(NW^{MOD_3}_G)`. -/
theorem exists_mod3_nonOutput_of_lt {m n d : Nat} (hnm : n < m)
    (G : BipartiteGenGraph m n d) :
    ∃ b : Fin m → ZMod 3, ¬ InNWMod3Range G b := by
  by_contra hall
  push Not at hall
  have hsurj : Function.Surjective (nwMod3Eval G) := fun b => hall b
  have hle : Fintype.card (Fin m → ZMod 3) ≤ Fintype.card (Fin n → ZMod 3) :=
    Fintype.card_le_of_surjective (nwMod3Eval G) hsurj
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin] at hle
  have hlt : 3 ^ n < 3 ^ m := Nat.pow_lt_pow_right (by decide : 1 < 3) hnm
  omega

/-- Propositional CNF encoding `tauMod3CNF G b` of the `MOD_3` NW generator tautology over `2 * n`
Boolean variables (each ternary seed digit encoded by `(mod3VarU j, mod3VarV j)` with pairwise
exclusion `[¬u_j, ¬v_j]`). -/
def tauMod3CNF {m n d : Nat} (G : BipartiteGenGraph m n d) (b : Fin m → ZMod 3) : CNF (2 * n) :=
  mod3LinearSystemCNF G.toF2Matrix b

/-- Polynomial-system encoding `tauMod3PolySys F G b` of the `MOD_3` NW generator tautology over
any commutative ring `F`. -/
noncomputable def tauMod3PolySys (F : Type) [CommRing F] {m n d : Nat}
    (G : BipartiteGenGraph m n d) (b : Fin m → ZMod 3) :
    List (MvPolynomial (Fin (2 * n)) F) :=
  (tauMod3CNF G b).map (clausePoly F)

/-- Exact unsatisfiability criterion for `tauMod3CNF G b`: unsatisfiable iff `b ∉ range(NW^{MOD_3}_G)`. -/
theorem tauMod3CNF_unsat_iff {m n d : Nat} (G : BipartiteGenGraph m n d) (b : Fin m → ZMod 3) :
    (tauMod3CNF G b).Unsatisfiable ↔ ¬ InNWMod3Range G b := by
  constructor
  · rintro hunsat ⟨x, hx⟩
    let a : Assignment (2 * n) := fun w =>
      if w.val % 2 = 0
        then (encodeZMod3Pair (x ⟨w.val / 2, by omega⟩)).1
        else (encodeZMod3Pair (x ⟨w.val / 2, by omega⟩)).2
    have hval : Mod3ValidAssign a := by
      intro j
      have hU : a (mod3VarU j) = (encodeZMod3Pair (x j)).1 := by
        dsimp only [a, mod3VarU]
        have hm : (2 * j.val) % 2 = 0 := by omega
        have hd : (⟨(2 * j.val) / 2, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
        simp [hm, hd]
      have hV : a (mod3VarV j) = (encodeZMod3Pair (x j)).2 := by
        dsimp only [a, mod3VarV]
        have hm : (2 * j.val + 1) % 2 ≠ 0 := by omega
        have hd : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
        simp [hm, hd]
      rw [hU, hV]
      have hz3 : ∀ t : ZMod 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
      rcases hz3 (x j) with ht | ht | ht <;> (rw [ht]; decide)
    have hcol : mod3ColVal a = x := by
      funext j
      have hU : a (mod3VarU j) = (encodeZMod3Pair (x j)).1 := by
        dsimp only [a, mod3VarU]
        have hm : (2 * j.val) % 2 = 0 := by omega
        have hd : (⟨(2 * j.val) / 2, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
        simp [hm, hd]
      have hV : a (mod3VarV j) = (encodeZMod3Pair (x j)).2 := by
        dsimp only [a, mod3VarV]
        have hm : (2 * j.val + 1) % 2 ≠ 0 := by omega
        have hd : (⟨(2 * j.val + 1) / 2, by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
        simp [hm, hd]
      dsimp only [mod3ColVal]
      rw [hU, hV]
      have hz3 : ∀ t : ZMod 3, t = 0 ∨ t = 1 ∨ t = 2 := by decide
      rcases hz3 (x j) with ht | ht | ht <;> (rw [ht]; decide)
    have hsat : CNF.eval (tauMod3CNF G b) a = true := by
      rw [tauMod3CNF, mod3LinearSystemCNF_eval_iff]
      refine ⟨hval, ?_⟩
      rw [hcol]
      exact hx
    have hf := hunsat a
    rw [hsat] at hf; cases hf
  · intro hnot a
    cases hev : CNF.eval (tauMod3CNF G b) a with
    | false => rfl
    | true =>
        rw [tauMod3CNF, mod3LinearSystemCNF_eval_iff] at hev
        exact False.elim (hnot ⟨mod3ColVal a, hev.2⟩)

/-- **ABSRW Non-Linear `MOD_3` NW Generator `PC_F` & `PCR_F` Degree Lower Bound
(`absrw_nw_mod3_pc_pcr_deg_lb`):**
over ANY `[Field F]` with `(3 : F) ≠ 0` (including `𝔽₂` and `ℚ`!), for ANY `(r, 2)`-boundary
expander `G : BipartiteGenGraph m n d` and ANY target `b : Fin m → ZMod 3`, whenever `1 ≤ K`,
`3 * K ≤ r`, `D_Z + 1 < K`, and `2 * d < K`, every `PCProof F (tauMod3PolySys F G b)` and every
`PCRProof F (tauMod3CNF G b)` has degree strictly greater than `D_Z`. -/
theorem absrw_nw_mod3_pc_pcr_deg_lb {F : Type} [Field F] (h3 : (3 : F) ≠ 0)
    {m n d r K D_Z : Nat} (G : BipartiteGenGraph m n d) (b : Fin m → ZMod 3)
    (hexp : HasBoundaryExpansion G r 2)
    (hK1 : 1 ≤ K) (h3K : 3 * K ≤ r) (hD1 : D_Z + 1 < K) (h2d : 2 * d < K) :
    (∀ π : PCProof F (tauMod3PolySys F G b), D_Z < π.deg) ∧
    (∀ π : PCRProof F (tauMod3CNF G b), D_Z < π.deg) :=
  mod3LinearSystem_pc_pcr_deg_lb h3 G.toF2Matrix b hexp G.toF2Matrix_hasBoundedRowWeight
    hK1 h3K hD1 h2d

/-- **Unconditional `char(F) ≠ 3` (incl. `𝔽₂`!) Explicit `NW_{MOD_3}` `PC_F` & `PCR_F` Lower Bounds
(`absrw_explicit_nw_mod3_pc_pcr_exp_lb`):**
there exists a field-independent constant `C ≥ 8` such that for **every** `[Field F]` with
`(3 : F) ≠ 0` (including `𝔽₂`), every `n ≥ C`, and **every** non-output `b ∉ range(NW^{MOD_3}_G)`
of `G = explicitNWGenGraph n hn`, every `PCProof F (tauMod3PolySys F G b)` has degree `> n / C`,
and every `PCRProof F (tauMod3CNF G b)` has degree `> n / C` and monomial size `≥ 2 ^ (n / C)`. -/
theorem absrw_explicit_nw_mod3_pc_pcr_exp_lb :
    ∃ C : Nat, ∃ _ : 8 ≤ C, ∀ (F : Type) [Field F], (3 : F) ≠ 0 →
      ∀ (n : Nat) (hn : C ≤ n),
        let G := explicitNWGenGraph n (by omega)
        (∃ b : Fin (2 * n) → ZMod 3, ¬ InNWMod3Range G b) ∧
        ∀ b : Fin (2 * n) → ZMod 3, ¬ InNWMod3Range G b →
          (tauMod3CNF G b).Unsatisfiable ∧
          (∀ π : PCProof F (tauMod3PolySys F G b), n / C < π.deg) ∧
          (∀ π : PCRProof F (tauMod3CNF G b), n / C < π.deg ∧ 2 ^ (n / C) ≤ π.size) := by
  let C := 240500000
  refine ⟨C, by decide, fun F _ h3 n hn => ?_⟩
  dsimp only
  let G := explicitNWGenGraph n (by omega)
  refine ⟨exists_mod3_nonOutput_of_lt (by omega) G, fun b hnot => ?_⟩
  have hunsat : (tauMod3CNF G b).Unsatisfiable := (tauMod3CNF_unsat_iff G b).mpr hnot
  let r := n / 604
  let K := r / 3
  let D_Z := K - 2
  have hexp : HasBoundaryExpansion G r 2 := explicitNWGenGraph_boundary_expansion n (by omega)
  obtain ⟨hpc_lt, hpcr_lt⟩ := absrw_nw_mod3_pc_pcr_deg_lb h3 (K := K) (D_Z := D_Z)
    G b hexp (by dsimp only [K, r]; omega) (by dsimp only [K, r]; omega)
    (by dsimp only [D_Z, K, r]; omega) (by dsimp only [K, r]; omega)
  have hd_gt : n / C < D_Z + 1 := by
    dsimp only [D_Z, K, r, C] at hn ⊢
    omega
  have hpcr_ge : ∀ π : PCRProof F (tauMod3CNF G b), (n / 604) / 3 - 1 ≤ π.deg := fun π => by
    have := hpcr_lt π
    dsimp only [D_Z, K, r] at this
    omega
  obtain ⟨hnd, hcw, _⟩ := mod3LinearSystemCNF_props G.toF2Matrix b G.toF2Matrix_hasBoundedRowWeight
  have hcw' : cnfWidth (tauMod3CNF G b) ≤ 16 := by
    change cnfWidth (mod3LinearSystemCNF G.toF2Matrix b) ≤ 16
    omega
  obtain ⟨hb3, _⟩ := exp_div_pc_lb hn
  refine ⟨hunsat, fun π => Nat.lt_of_lt_of_le hd_gt (hpc_lt π), fun π => ?_⟩
  have hsize_raw := pcr_degree_to_monomial_size_lb_nodup hnd hpcr_ge π
  have hexp_mono : ((n / 604) / 3 - 18) ^ 2 / (16 * n) ≤
      ((n / 604) / 3 - 1 - (cnfWidth (tauMod3CNF G b) + 1)) ^ 2 / (8 * (2 * n)) := by
    have hmul : 8 * (2 * n) = 16 * n := by ring
    rw [hmul]
    exact Nat.div_le_div_right (Nat.pow_le_pow_left (by omega) 2)
  exact ⟨Nat.lt_of_lt_of_le hd_gt (hpcr_lt π),
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_trans hb3 hexp_mono)) hsize_raw⟩

/-- **Selector-Guarded All-Field NW Generator Tautology (`tauAllFieldNWCNF G b2 b3`):**
combines `tauCNF G (fun _ => xorPred d) b2` (when selector `z = true`, hard for `char F ≠ 2`)
and `tauMod3CNF G b3` (when selector `z = false`, hard for `char F ≠ 3`, including `char F = 2`)
over `3 * n + 1` variables. -/
def tauAllFieldNWCNF {m n d : Nat} (G : BipartiteGenGraph m n d)
    (b2 : Fin m → Bool) (b3 : Fin m → ZMod 3) : CNF (3 * n + 1) :=
  ((tauCNF G (fun _ => xorPred d) b2).map fun c =>
    ⟨univSelVar n, false⟩ :: c.map fun l => ⟨univMod2Var l.var, l.sign⟩) ++
  ((tauMod3CNF G b3).map fun c =>
    ⟨univSelVar n, true⟩ :: c.map fun l => ⟨univMod3Var l.var, l.sign⟩)

/-- Polynomial-system encoding `tauAllFieldNWPolySys F G b2 b3` over any commutative ring `F`. -/
noncomputable def tauAllFieldNWPolySys (F : Type) [CommRing F] {m n d : Nat}
    (G : BipartiteGenGraph m n d) (b2 : Fin m → Bool) (b3 : Fin m → ZMod 3) :
    List (MvPolynomial (Fin (3 * n + 1)) F) :=
  (tauAllFieldNWCNF G b2 b3).map (clausePoly F)

/-- `tauAllFieldNWCNF G b2 b3` is unsatisfiable whenever both `b2 ∉ range(NW^{XOR}_G)` and
`b3 ∉ range(NW^{MOD_3}_G)`. -/
theorem tauAllFieldNWCNF_unsat {m n d : Nat} (G : BipartiteGenGraph m n d)
    (b2 : Fin m → Bool) (b3 : Fin m → ZMod 3)
    (h2 : ¬ InNWRange G (fun _ => xorPred d) b2)
    (h3 : ¬ InNWMod3Range G b3) :
    (tauAllFieldNWCNF G b2 b3).Unsatisfiable := by
  intro a
  cases hz : a (univSelVar n) with
  | true =>
      have hu2 : (tauCNF G (fun _ => xorPred d) b2).Unsatisfiable :=
        (tauCNF_unsat_iff G (fun _ => xorPred d) b2).mpr h2
      let a2 : Assignment n := fun j => a (univMod2Var j)
      have hf2 := hu2 a2
      have hex : ∃ c ∈ tauCNF G (fun _ => xorPred d) b2, Clause.eval c a2 = false := by
        by_contra hall
        push Not at hall
        have ht : CNF.eval (tauCNF G (fun _ => xorPred d) b2) a2 = true :=
          (CNF.eval_eq_true_iff _ a2).mpr fun c hc => by
            cases hce : Clause.eval c a2 with
            | true => rfl
            | false => exact False.elim (hall c hc hce)
        rw [ht] at hf2; cases hf2
      obtain ⟨c, hc, hcf⟩ := hex
      let c' : Clause (3 * n + 1) :=
        ⟨univSelVar n, false⟩ :: c.map fun l => ⟨univMod2Var l.var, l.sign⟩
      have hc'_mem : c' ∈ tauAllFieldNWCNF G b2 b3 :=
        List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
      have hc'_false : Clause.eval c' a = false := by
        have hmap : ∀ ls : Clause n,
            (ls.map fun l => (⟨univMod2Var l.var, l.sign⟩ : Lit (3 * n + 1))).any
              (fun l => l.eval a) = ls.any (fun l => l.eval a2) := by
          intro ls; induction ls with
          | nil => rfl
          | cons l ls ih =>
              rw [List.map_cons, List.any_cons, List.any_cons, ih]
              rfl
        dsimp only [c', Clause.eval]
        rw [List.any_cons, hmap c]
        have hsel : (⟨univSelVar n, false⟩ : Lit (3 * n + 1)).eval a = false := by
          simp [Lit.eval, hz]
        rw [hsel, Bool.false_or]
        exact hcf
      cases hcnf : CNF.eval (tauAllFieldNWCNF G b2 b3) a with
      | false => rfl
      | true =>
          have hct := (CNF.eval_eq_true_iff _ a).mp hcnf c' hc'_mem
          rw [hc'_false] at hct; cases hct
  | false =>
      have hu3 : (tauMod3CNF G b3).Unsatisfiable := (tauMod3CNF_unsat_iff G b3).mpr h3
      let a3 : Assignment (2 * n) := fun k => a (univMod3Var k)
      have hf3 := hu3 a3
      have hex : ∃ c ∈ tauMod3CNF G b3, Clause.eval c a3 = false := by
        by_contra hall
        push Not at hall
        have ht : CNF.eval (tauMod3CNF G b3) a3 = true :=
          (CNF.eval_eq_true_iff _ a3).mpr fun c hc => by
            cases hce : Clause.eval c a3 with
            | true => rfl
            | false => exact False.elim (hall c hc hce)
        rw [ht] at hf3; cases hf3
      obtain ⟨c, hc, hcf⟩ := hex
      let c' : Clause (3 * n + 1) :=
        ⟨univSelVar n, true⟩ :: c.map fun l => ⟨univMod3Var l.var, l.sign⟩
      have hc'_mem : c' ∈ tauAllFieldNWCNF G b2 b3 :=
        List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
      have hc'_false : Clause.eval c' a = false := by
        have hmap : ∀ ls : Clause (2 * n),
            (ls.map fun l => (⟨univMod3Var l.var, l.sign⟩ : Lit (3 * n + 1))).any
              (fun l => l.eval a) = ls.any (fun l => l.eval a3) := by
          intro ls; induction ls with
          | nil => rfl
          | cons l ls ih =>
              rw [List.map_cons, List.any_cons, List.any_cons, ih]
              rfl
        dsimp only [c', Clause.eval]
        rw [List.any_cons, hmap c]
        have hsel : (⟨univSelVar n, true⟩ : Lit (3 * n + 1)).eval a = false := by
          simp [Lit.eval, hz]
        rw [hsel, Bool.false_or]
        exact hcf
      cases hcnf : CNF.eval (tauAllFieldNWCNF G b2 b3) a with
      | false => rfl
      | true =>
          have hct := (CNF.eval_eq_true_iff _ a).mp hcnf c' hc'_mem
          rw [hc'_false] at hct; cases hct

-- Variable-substitution homomorphism `projPCHom R varMap` for `PCProof` projections.
private noncomputable def projPCHom (R : Type) [CommRing R] {N₁ N₂ : Nat}
    (varMap : Fin N₁ → Sum Bool (Fin N₂)) :
    MvPolynomial (Fin N₁) R →+* MvPolynomial (Fin N₂) R :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun v =>
    match varMap v with
    | Sum.inl true => 1
    | Sum.inl false => 0
    | Sum.inr j => MvPolynomial.X j

private theorem polyDeg_projPCHom_le {R : Type} [CommRing R] {N₁ N₂ : Nat}
    (varMap : Fin N₁ → Sum Bool (Fin N₂)) (p : MvPolynomial (Fin N₁) R) :
    polyDeg (projPCHom R varMap p) ≤ polyDeg p := by
  have hvar : ∀ v : Fin N₁,
      polyDeg (match varMap v with
        | Sum.inl true => (1 : MvPolynomial (Fin N₂) R)
        | Sum.inl false => 0
        | Sum.inr j => MvPolynomial.X j) ≤ 1 := by
    intro v
    cases varMap v with
    | inl b =>
        cases b
        · change MvPolynomial.totalDegree (0 : MvPolynomial (Fin N₂) R) ≤ 1; simp
        · change MvPolynomial.totalDegree (1 : MvPolynomial (Fin N₂) R) ≤ 1; simp
    | inr j => exact polyDeg_X_le j
  let r : Fin N₁ → MvPolynomial (Fin N₂) R := fun v => match varMap v with
    | Sum.inl true => 1
    | Sum.inl false => 0
    | Sum.inr j => MvPolynomial.X j
  have hbind : projPCHom R varMap p = MvPolynomial.bind₁ r p := rfl
  rw [hbind]
  have hsup : (Finset.univ.sup fun v : Fin N₁ => polyDeg (r v)) ≤ 1 :=
    Finset.sup_le fun v _ => hvar v
  exact Nat.le_trans (polyDeg_bind₁_le r p)
    (by simpa using Nat.mul_le_mul_left (polyDeg p) hsup)

private theorem projPCHom_clausePoly {R : Type} [CommRing R] {N₁ N₂ : Nat}
    (varMap : Fin N₁ → Sum Bool (Fin N₂)) :
    ∀ c : Clause N₁,
      projPCHom R varMap (clausePoly R c) =
        match clauseFixedTrue varMap c with
        | true => 0
        | false => clausePoly R (projClause varMap c)
  | [] => by simp [clausePoly, clauseFixedTrue, projClause]
  | l :: ls => by
      have hlit : projPCHom R varMap (litPoly R l) =
          match varMap l.var with
          | Sum.inl b => if b == l.sign then 0 else 1
          | Sum.inr j => litPoly R ⟨j, l.sign⟩ := by
        dsimp only [litPoly, projPCHom]
        cases hvm : varMap l.var with
        | inl b =>
            cases b <;> cases hs : l.sign <;> simp [hvm]
        | inr j =>
            cases hs : l.sign <;> simp [hvm]
      have ih := projPCHom_clausePoly (R := R) varMap ls
      simp only [clausePoly, List.map_cons, List.prod_cons, map_mul] at ih ⊢
      rw [hlit, ih]
      simp only [clauseFixedTrue, litFixedTrue, projClause, List.any_cons, List.filterMap_cons]
      cases hvm : varMap l.var with
      | inl b =>
          cases hb : (b == l.sign) with
          | true => simp only [hb, ↓reduceIte, zero_mul, Bool.true_or]
          | false => simp only [hb, Bool.false_eq_true, ↓reduceIte, one_mul, Bool.false_or]
      | inr j =>
          simp only [Bool.false_or]
          cases hft : ls.any (litFixedTrue varMap) with
          | true => simp
          | false => simp [clausePoly]

private noncomputable def projPCSteps {R : Type} [CommRing R] {N₁ N₂ : Nat}
    (varMap : Fin N₁ → Sum Bool (Fin N₂))
    (cnf₁ : CNF N₁) (cnf₂ : CNF N₂) (hax : ∀ c ∈ cnf₁, clauseFixedTrue varMap c = false → projClause varMap c ∈ cnf₂) :
    Nat → List (PCStep R N₁) → List (PCStep R N₂)
  | _, [] => []
  | prevLen, s :: rest =>
      let adj : Nat → Nat := fun idx => if idx < prevLen then idx + 1 else 0
      let s' : PCStep R N₂ :=
        match s with
        | .axiomStep j =>
            if hj : j < cnf₁.length then
              let c := cnf₁[j]
              if hft : clauseFixedTrue varMap c = false then
                let hmem := hax c (List.getElem_mem hj) hft
                .axiomStep (Classical.choose (List.mem_iff_getElem.mp hmem))
              else .lincomb 0 0 0 0
            else .lincomb 0 0 0 0
        | .boolStep v =>
            match varMap v with
            | Sum.inl _ => .lincomb 0 0 0 0
            | Sum.inr w => .boolStep w
        | .lincomb a i₁ b i₂ => .lincomb a (adj i₁) b (adj i₂)
        | .mulVar i v =>
            match varMap v with
            | Sum.inl false => .lincomb 0 0 0 0
            | Sum.inl true => .lincomb 1 (adj i) 0 0
            | Sum.inr w => .mulVar (adj i) w
      s' :: projPCSteps varMap cnf₁ cnf₂ hax (prevLen + 1) rest

/-- **Degree-Preserving `PCProof` Projection (`projectPCProof_deg_le`):**
any variable restriction `varMap : Fin N₁ → Sum Bool (Fin N₂)` mapping surviving clauses of `cnf₁`
into `cnf₂` projects any `π : PCProof R (cnf₁.map (clausePoly R))` to a `PCProof R (cnf₂.map (clausePoly R))`
of degree at most `π.deg`. -/
theorem projectPCProof_deg_le {R : Type} [CommRing R] {N₁ N₂ : Nat}
    {cnf₁ : CNF N₁} {cnf₂ : CNF N₂}
    (varMap : Fin N₁ → Sum Bool (Fin N₂))
    (hax : ∀ c ∈ cnf₁, clauseFixedTrue varMap c = false → projClause varMap c ∈ cnf₂)
    (π : PCProof R (cnf₁.map (clausePoly R))) :
    ∃ π' : PCProof R (cnf₂.map (clausePoly R)), π'.deg ≤ π.deg := by
  let ax₁ := cnf₁.map (clausePoly R)
  let ax₂ := cnf₂.map (clausePoly R)
  let φ := projPCHom R varMap
  have hloop : ∀ (ss : List (PCStep R N₁)) (acc : List (MvPolynomial (Fin N₁) R)),
      pcLinesAux ax₂ (0 :: acc.map φ) (projPCSteps varMap cnf₁ cnf₂ hax acc.length ss) =
        0 :: (pcLinesAux ax₁ acc ss).map φ := by
    intro ss
    induction ss with
    | nil => intro acc; rfl
    | cons s rest ih =>
        intro acc
        dsimp only [projPCSteps, pcLinesAux]
        have hget_adj : ∀ idx : Nat,
            (0 :: acc.map φ).getD (if idx < acc.length then idx + 1 else 0) 0 =
              φ (acc.getD idx 0) := by
          intro idx
          by_cases hlt : idx < acc.length
          · simp only [hlt, ↓reduceIte]
            have hlt' : idx + 1 < (0 :: acc.map φ).length := by simp [hlt]
            rw [List.getD_eq_getElem _ _ hlt', List.getD_eq_getElem _ _ hlt]
            simp
          · simp only [hlt, ↓reduceIte]
            rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt), map_zero]
            rfl
        have hstep_eq : pcEvalStep ax₂ (0 :: acc.map φ)
            (match s with
            | .axiomStep j =>
                if hj : j < cnf₁.length then
                  let c := cnf₁[j]
                  if hft : clauseFixedTrue varMap c = false then
                    let hmem := hax c (List.getElem_mem hj) hft
                    .axiomStep (Classical.choose (List.mem_iff_getElem.mp hmem))
                  else .lincomb 0 0 0 0
                else .lincomb 0 0 0 0
            | .boolStep v =>
                match varMap v with
                | Sum.inl _ => .lincomb 0 0 0 0
                | Sum.inr w => .boolStep w
            | .lincomb a i₁ b i₂ =>
                .lincomb a (if i₁ < acc.length then i₁ + 1 else 0)
                  b (if i₂ < acc.length then i₂ + 1 else 0)
            | .mulVar i v =>
                match varMap v with
                | Sum.inl false => .lincomb 0 0 0 0
                | Sum.inl true => .lincomb 1 (if i < acc.length then i + 1 else 0) 0 0
                | Sum.inr w => .mulVar (if i < acc.length then i + 1 else 0) w) =
            φ (pcEvalStep ax₁ acc s) := by
          cases s with
          | axiomStep j =>
              by_cases hj : j < cnf₁.length
              · have hj1 : j < ax₁.length := by simpa [ax₁] using hj
                have hget1 : ax₁.getD j 0 = clausePoly R cnf₁[j] := by
                  rw [List.getD_eq_getElem _ _ hj1]
                  simp [ax₁]
                by_cases hft : clauseFixedTrue varMap cnf₁[j] = false
                · have hrhs : φ (ax₁.getD j 0) = clausePoly R (projClause varMap cnf₁[j]) := by
                    rw [hget1, projPCHom_clausePoly, hft]
                  dsimp only
                  simp only [hj, hft, ↓reduceDIte, pcEvalStep]
                  rw [hrhs]
                  let hmem := hax cnf₁[j] (List.getElem_mem hj) hft
                  let k := Classical.choose (List.mem_iff_getElem.mp hmem)
                  obtain ⟨hk_lt, hk_eq⟩ := Classical.choose_spec (List.mem_iff_getElem.mp hmem)
                  have hk2 : k < ax₂.length := by simpa [ax₂] using hk_lt
                  change ax₂.getD k 0 = clausePoly R (projClause varMap cnf₁[j])
                  rw [List.getD_eq_getElem _ _ hk2]
                  simp only [ax₂, List.getElem_map]
                  exact congrArg (clausePoly R) hk_eq
                · have hft_t : clauseFixedTrue varMap cnf₁[j] = true := by
                    cases hc : clauseFixedTrue varMap cnf₁[j] with
                    | true => rfl
                    | false => exact False.elim (hft hc)
                  have hrhs : φ (ax₁.getD j 0) = 0 := by
                    rw [hget1, projPCHom_clausePoly, hft_t]
                  dsimp only
                  split_ifs
                  simp only [pcEvalStep, zero_smul, add_zero, hrhs]
              · have hj1 : ax₁.length ≤ j := by simpa [ax₁] using Nat.le_of_not_lt hj
                dsimp only
                simp only [hj, ↓reduceDIte, pcEvalStep, zero_smul, add_zero]
                rw [List.getD_eq_default _ _ hj1, map_zero]
          | boolStep v =>
              dsimp only [pcEvalStep]
              cases hvm : varMap v with
              | inl b =>
                  simp only [pcEvalStep, zero_smul, add_zero]
                  have hXv : φ (MvPolynomial.X v) = if b then 1 else 0 := by
                    dsimp only [φ, projPCHom]
                    rw [MvPolynomial.eval₂Hom_X']
                    cases b <;> simp [hvm]
                  rw [map_sub, map_pow, hXv]
                  cases b <;> simp
              | inr w =>
                  simp only [pcEvalStep]
                  have hXv : φ (MvPolynomial.X v) = MvPolynomial.X w := by
                    dsimp only [φ, projPCHom]
                    rw [MvPolynomial.eval₂Hom_X', hvm]
                  rw [map_sub, map_pow, hXv]
          | lincomb a i₁ b i₂ =>
              dsimp only [pcEvalStep]
              have hsmul : ∀ (r : R) (p : MvPolynomial (Fin N₁) R), φ (r • p) = r • φ p := by
                intro r p
                rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.smul_eq_C_mul]
                congr 1
                dsimp only [φ, projPCHom]
                exact MvPolynomial.eval₂Hom_C _ _ r
              rw [hget_adj i₁, hget_adj i₂, map_add, hsmul, hsmul]
          | mulVar i v =>
              dsimp only [pcEvalStep]
              cases hvm : varMap v with
              | inl b =>
                  have hXv : φ (MvPolynomial.X v) = if b then 1 else 0 := by
                    dsimp only [φ, projPCHom]
                    rw [MvPolynomial.eval₂Hom_X']
                    cases b <;> simp [hvm]
                  cases b with
                  | false =>
                      simp only [pcEvalStep, zero_smul, add_zero, map_mul, hXv,
                        Bool.false_eq_true, ↓reduceIte, zero_mul]
                  | true =>
                      simp only [pcEvalStep, one_smul, zero_smul, add_zero, map_mul, hXv,
                        ↓reduceIte, one_mul]
                      exact hget_adj i
              | inr w =>
                  simp only [pcEvalStep, map_mul]
                  have hXv : φ (MvPolynomial.X v) = MvPolynomial.X w := by
                    dsimp only [φ, projPCHom]
                    rw [MvPolynomial.eval₂Hom_X', hvm]
                  rw [hXv, hget_adj i]
        rw [hstep_eq]
        have happ : (0 :: acc.map φ) ++ [φ (pcEvalStep ax₁ acc s)] =
            0 :: (acc ++ [pcEvalStep ax₁ acc s]).map φ := by
          simp
        rw [happ]
        have hlen_eq : acc.length + 1 = (acc ++ [pcEvalStep ax₁ acc s]).length := by simp
        rw [hlen_eq]
        exact ih (acc ++ [pcEvalStep ax₁ acc s])
  let steps' := .lincomb 0 0 0 0 :: projPCSteps varMap cnf₁ cnf₂ hax 0 π.steps
  have hlines' : pcLines ax₂ steps' = 0 :: (pcLines ax₁ π.steps).map φ := by
    dsimp only [steps', pcLines, pcLinesAux, pcEvalStep]
    simp only [zero_smul, add_zero]
    exact hloop π.steps []
  have hlast' : (pcLines ax₂ steps').getLast? = some 1 := by
    rw [hlines']
    cases hpl : pcLines ax₁ π.steps with
    | nil =>
        have h := π.last_one
        change (pcLines ax₁ π.steps).getLast? = some 1 at h
        rw [hpl] at h; simp at h
    | cons p ps =>
        have h := π.last_one
        change (pcLines ax₁ π.steps).getLast? = some 1 at h
        rw [hpl] at h
        have hgl : ((0 : MvPolynomial (Fin N₂) R) :: ((p :: ps).map φ)).getLast? =
            ((p :: ps).map φ).getLast? := by simp
        rw [hgl, List.getLast?_map, h]
        simp
  refine ⟨⟨steps', hlast'⟩, ?_⟩
  dsimp only [PCProof.deg]
  rw [hlines']
  have h0deg : polyDeg (0 : MvPolynomial (Fin N₂) R) = 0 := by
    change MvPolynomial.totalDegree (0 : MvPolynomial (Fin N₂) R) = 0; simp
  simp only [List.map_cons, h0deg, List.foldl_cons, Nat.max_self]
  have hfold_mono : ∀ (l : List (MvPolynomial (Fin N₁) R)) (a b : Nat),
      a ≤ b →
      ((l.map φ).map polyDeg).foldl max a ≤ (l.map polyDeg).foldl max b := by
    intro l
    induction l with
    | nil => intro a b hab; exact hab
    | cons p ps ih =>
        intro a b hab
        simp only [List.map_cons, List.foldl_cons]
        exact ih _ _ (Nat.max_le.mpr
          ⟨Nat.le_trans hab (Nat.le_max_left _ _),
           Nat.le_trans (polyDeg_projPCHom_le varMap p) (Nat.le_max_right _ _)⟩)
  exact hfold_mono (pcLines ax₁ π.steps) 0 0 (Nat.le_refl 0)

private theorem univToMod2_tauAllField_ok {m n d : Nat} (G : BipartiteGenGraph m n d)
    (b2 : Fin m → Bool) (b3 : Fin m → ZMod 3) :
    ∀ c ∈ tauAllFieldNWCNF G b2 b3,
      clauseFixedTrue (univToMod2VarMap n) c = false →
      projClause (univToMod2VarMap n) c ∈ tauCNF G (fun _ => xorPred d) b2 := by
  intro c hc hnot
  rcases List.mem_append.mp hc with hm2 | hm3
  · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hm2
    have hsel : univToMod2VarMap n (univSelVar n) = Sum.inl true := by
      dsimp only [univToMod2VarMap, univSelVar]; simp
    have hmod2 : ∀ j : Fin n, univToMod2VarMap n (univMod2Var j) = Sum.inr j := by
      intro j
      dsimp only [univToMod2VarMap, univMod2Var]
      have h1 : j.val + 1 ≠ 0 := by omega
      have h2 : j.val + 1 < n + 1 := by omega
      simp [h1, h2]
    have hproj : projClause (univToMod2VarMap n)
        (⟨univSelVar n, false⟩ :: c₀.map fun l => ⟨univMod2Var l.var, l.sign⟩) = c₀ := by
      dsimp only [projClause]
      rw [List.filterMap_cons, hsel]
      have htl : ∀ ls : Clause n,
          (ls.map fun l => (⟨univMod2Var l.var, l.sign⟩ : Lit (3 * n + 1))).filterMap
            (fun l => match univToMod2VarMap n l.var with
              | Sum.inl _ => none
              | Sum.inr w => some ⟨w, l.sign⟩) = ls := by
        intro ls
        induction ls with
        | nil => rfl
        | cons l ls ih => simp [hmod2, ih]
      exact htl c₀
    rw [hproj]; exact hc₀
  · obtain ⟨c₀, _, rfl⟩ := List.mem_map.mp hm3
    have hsel : univToMod2VarMap n (univSelVar n) = Sum.inl true := by
      dsimp only [univToMod2VarMap, univSelVar]; simp
    have hft : clauseFixedTrue (univToMod2VarMap n)
        (⟨univSelVar n, true⟩ :: c₀.map fun l => ⟨univMod3Var l.var, l.sign⟩) = true := by
      simp [clauseFixedTrue, litFixedTrue, hsel]
    rw [hft] at hnot; cases hnot

private theorem univToMod3_tauAllField_ok {m n d : Nat} (G : BipartiteGenGraph m n d)
    (b2 : Fin m → Bool) (b3 : Fin m → ZMod 3) :
    ∀ c ∈ tauAllFieldNWCNF G b2 b3,
      clauseFixedTrue (univToMod3VarMap n) c = false →
      projClause (univToMod3VarMap n) c ∈ tauMod3CNF G b3 := by
  intro c hc hnot
  rcases List.mem_append.mp hc with hm2 | hm3
  · obtain ⟨c₀, _, rfl⟩ := List.mem_map.mp hm2
    have hsel : univToMod3VarMap n (univSelVar n) = Sum.inl false := by
      dsimp only [univToMod3VarMap, univSelVar]; simp
    have hft : clauseFixedTrue (univToMod3VarMap n)
        (⟨univSelVar n, false⟩ :: c₀.map fun l => ⟨univMod2Var l.var, l.sign⟩) = true := by
      simp [clauseFixedTrue, litFixedTrue, hsel]
    rw [hft] at hnot; cases hnot
  · obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hm3
    have hsel : univToMod3VarMap n (univSelVar n) = Sum.inl false := by
      dsimp only [univToMod3VarMap, univSelVar]; simp
    have hmod3 : ∀ k : Fin (2 * n), univToMod3VarMap n (univMod3Var k) = Sum.inr k := by
      intro k
      dsimp only [univToMod3VarMap, univMod3Var]
      have h1 : ¬ (n + 1 + k.val < n + 1) := by omega
      simp [h1]
    have hproj : projClause (univToMod3VarMap n)
        (⟨univSelVar n, true⟩ :: c₀.map fun l => ⟨univMod3Var l.var, l.sign⟩) = c₀ := by
      dsimp only [projClause]
      rw [List.filterMap_cons, hsel]
      have htl : ∀ ls : Clause (2 * n),
          projClause (univToMod3VarMap n)
            (ls.map fun l => (⟨univMod3Var l.var, l.sign⟩ : Lit (3 * n + 1))) = ls := by
        intro ls
        induction ls with
        | nil => rfl
        | cons l ls ih =>
            dsimp only [projClause] at ih ⊢
            rw [List.map_cons, List.filterMap_cons]
            simp [hmod3, ih]
      exact htl c₀
    rw [hproj]; exact hc₀

/-- **Unconditional All-Field `NW` Generator `PC_F` & `PCR_F` Lower Bound
(`absrw_explicit_nw_all_fields_pc_pcr_exp_lb`):**
there exists a single field-independent constant `C ≥ 8` such that for **EVERY `[Field F]`**
(characteristic `0`, `2`, `3`, or any prime `p`), every `n ≥ C`, and **every** pair of non-outputs
`(b2, b3)` (`b2 ∉ range(NW^{XOR}_G)`, `b3 ∉ range(NW^{MOD_3}_G)`) on `G = explicitNWGenGraph n hn`:
1. `tauAllFieldNWCNF G b2 b3` is unsatisfiable,
2. every `PCProof F (tauAllFieldNWPolySys F G b2 b3)` has degree `> n / C`, and
3. every `PCRProof F (tauAllFieldNWCNF G b2 b3)` has degree `> n / C` and monomial size `≥ 2 ^ (n / C)`. -/
theorem absrw_explicit_nw_all_fields_pc_pcr_exp_lb :
    ∃ C : Nat, ∃ _ : 8 ≤ C, ∀ (F : Type) [Field F] (n : Nat) (hn : C ≤ n),
      let G := explicitNWGenGraph n (by omega)
      (∃ b2 : Fin (2 * n) → Bool, ¬ InNWRange G (fun _ => xorPred 8) b2) ∧
      (∃ b3 : Fin (2 * n) → ZMod 3, ¬ InNWMod3Range G b3) ∧
      ∀ (b2 : Fin (2 * n) → Bool) (b3 : Fin (2 * n) → ZMod 3),
        ¬ InNWRange G (fun _ => xorPred 8) b2 →
        ¬ InNWMod3Range G b3 →
        (tauAllFieldNWCNF G b2 b3).Unsatisfiable ∧
        (∀ π : PCProof F (tauAllFieldNWPolySys F G b2 b3), n / C < π.deg) ∧
        (∀ π : PCRProof F (tauAllFieldNWCNF G b2 b3),
          n / C < π.deg ∧ 2 ^ (n / C) ≤ π.size) := by
  let C := 240500000
  refine ⟨C, by decide, fun F _ n hn => ?_⟩
  dsimp only
  let G := explicitNWGenGraph n (by omega)
  refine ⟨exists_nonOutput_of_lt (by omega) G (fun _ => xorPred 8),
    exists_mod3_nonOutput_of_lt (by omega) G, fun b2 b3 hb2 hb3 => ?_⟩
  have hunsat := tauAllFieldNWCNF_unsat G b2 b3 hb2 hb3
  let r := n / 604
  let K := r / 3
  let D_Z := K - 2
  have hexp : HasBoundaryExpansion G r 2 := explicitNWGenGraph_boundary_expansion n (by omega)
  have hd_gt : n / C < D_Z + 1 := by
    dsimp only [D_Z, K, r, C] at hn ⊢
    omega
  obtain ⟨hb3_exp, hb2_exp⟩ := exp_div_pc_lb hn
  refine ⟨hunsat, fun π => ?_, fun π => ?_⟩
  · by_cases h2 : (2 : F) = 0
    · have h3 : (3 : F) ≠ 0 := by
        have h3_eq : (3 : F) = (2 : F) + 1 := by ring
        rw [h3_eq, h2, zero_add]
        exact one_ne_zero
      obtain ⟨π', hdeg_le⟩ :=
        projectPCProof_deg_le (univToMod3VarMap n) (univToMod3_tauAllField_ok G b2 b3) π
      obtain ⟨hpc_lt, _⟩ := absrw_nw_mod3_pc_pcr_deg_lb h3 (K := K) (D_Z := D_Z)
        G b3 hexp (by dsimp only [K, r]; omega) (by dsimp only [K, r]; omega)
        (by dsimp only [D_Z, K, r]; omega) (by dsimp only [K, r]; omega)
      exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hd_gt (hpc_lt π')) hdeg_le
    · obtain ⟨π', hdeg_le⟩ :=
        projectPCProof_deg_le (univToMod2VarMap n) (univToMod2_tauAllField_ok G b2 b3) π
      obtain ⟨hpc_lt, _⟩ := absrw_nw_xor_pc_pcr_deg_lb h2 (K := K) (D_Z := D_Z)
        G b2 hexp (by dsimp only [K, r]; omega) (by dsimp only [K, r]; omega)
        (by dsimp only [D_Z, K, r]; omega) (by dsimp only [K, r]; omega)
      exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hd_gt (hpc_lt π')) hdeg_le
  · by_cases h2 : (2 : F) = 0
    · have h3 : (3 : F) ≠ 0 := by
        have h3_eq : (3 : F) = (2 : F) + 1 := by ring
        rw [h3_eq, h2, zero_add]
        exact one_ne_zero
      let π' := projectPCRProof (univToMod3VarMap n) (univToMod3_tauAllField_ok G b2 b3) π
      obtain ⟨hdeg_le, hsize_le⟩ :=
        projectPCRProof_deg_and_size_le (univToMod3VarMap n) (univToMod3_tauAllField_ok G b2 b3) π
      obtain ⟨_, hpcr_lt⟩ := absrw_nw_mod3_pc_pcr_deg_lb h3 (K := K) (D_Z := D_Z)
        G b3 hexp (by dsimp only [K, r]; omega) (by dsimp only [K, r]; omega)
        (by dsimp only [D_Z, K, r]; omega) (by dsimp only [K, r]; omega)
      have hpcr_ge : ∀ π3 : PCRProof F (tauMod3CNF G b3), (n / 604) / 3 - 1 ≤ π3.deg := fun π3 => by
        have := hpcr_lt π3; dsimp only [D_Z, K, r] at this; omega
      obtain ⟨hnd, hcw, _⟩ := mod3LinearSystemCNF_props G.toF2Matrix b3 G.toF2Matrix_hasBoundedRowWeight
      have hcw' : cnfWidth (tauMod3CNF G b3) ≤ 16 := by
        change cnfWidth (mod3LinearSystemCNF G.toF2Matrix b3) ≤ 16
        omega
      have hsize_raw := pcr_degree_to_monomial_size_lb_nodup hnd hpcr_ge π'
      have hexp_mono : ((n / 604) / 3 - 18) ^ 2 / (16 * n) ≤
          ((n / 604) / 3 - 1 - (cnfWidth (tauMod3CNF G b3) + 1)) ^ 2 / (8 * (2 * n)) := by
        have hmul : 8 * (2 * n) = 16 * n := by ring
        rw [hmul]
        exact Nat.div_le_div_right (Nat.pow_le_pow_left (by omega) 2)
      exact ⟨Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hd_gt (hpcr_lt π')) hdeg_le,
        Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_trans hb3_exp hexp_mono))
          (Nat.le_trans hsize_raw hsize_le)⟩
    · let π' := projectPCRProof (univToMod2VarMap n) (univToMod2_tauAllField_ok G b2 b3) π
      obtain ⟨hdeg_le, hsize_le⟩ :=
        projectPCRProof_deg_and_size_le (univToMod2VarMap n) (univToMod2_tauAllField_ok G b2 b3) π
      obtain ⟨_, hpcr_lt⟩ := absrw_nw_xor_pc_pcr_deg_lb h2 (K := K) (D_Z := D_Z)
        G b2 hexp (by dsimp only [K, r]; omega) (by dsimp only [K, r]; omega)
        (by dsimp only [D_Z, K, r]; omega) (by dsimp only [K, r]; omega)
      have hpcr_ge : ∀ π2 : PCRProof F (tauCNF G (fun _ => xorPred 8) b2),
          (n / 604) / 3 - 1 ≤ π2.deg := fun π2 => by
        have := hpcr_lt π2; dsimp only [D_Z, K, r] at this; omega
      have hcw := tauCNF_cnfWidth_le G (fun _ => xorPred 8) b2
      have hnd := tauCNF_nodup G (fun _ => xorPred 8) b2
      have hsize_raw := pcr_degree_to_monomial_size_lb_nodup hnd hpcr_ge π'
      have hexp_mono : ((n / 604) / 3 - 10) ^ 2 / (8 * n) ≤
          ((n / 604) / 3 - 1 - (cnfWidth (tauCNF G (fun _ => xorPred 8) b2) + 1)) ^ 2 / (8 * n) :=
        Nat.div_le_div_right (Nat.pow_le_pow_left (by omega) 2)
      exact ⟨Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hd_gt (hpcr_lt π')) hdeg_le,
        Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_trans hb2_exp hexp_mono))
          (Nat.le_trans hsize_raw hsize_le)⟩

/-! ## Section 4: The Linear-vs.-Non-Linear `PC_{𝔽₂}` Dichotomy -/

/-- **Linear-vs.-Non-Linear `PC_{𝔽₂}` Dichotomy (`absrw_pc_f2_linear_vs_nonlinear_dichotomy`):**
on the exact same explicit `(n / 604, 2)`-boundary expander `G = explicitNWGenGraph n hn`, there
exists `C ≥ 8` such that for every `n ≥ C`, non-outputs `b2 ∉ range(NW^{XOR}_G)` and
`b3 ∉ range(NW^{MOD_3}_G)` exist, and for EVERY such pair `(b2, b3)`:
1. **Linear `XOR` collapses in `PC_{𝔽₂}`:** `tauPolySys (ZMod 2) G xor b2` admits a
   `PCProof (ZMod 2)` of constant degree `≤ 8` (independent of `n`).
2. **Non-linear `MOD_3` remains `Ω(n)`-degree / `2^{Ω(n)}`-size hard in `PC_{𝔽₂}` & `PCR_{𝔽₂}`:**
   every `PCProof (ZMod 2)` of `tauMod3PolySys (ZMod 2) G b3` requires degree `> n / C`, and every
   `PCRProof (ZMod 2)` of `tauMod3CNF G b3` requires degree `> n / C` and monomial size `≥ 2 ^ (n / C)`. -/
theorem absrw_pc_f2_linear_vs_nonlinear_dichotomy :
    ∃ C : Nat, ∃ _ : 8 ≤ C, ∀ (n : Nat) (hn : C ≤ n),
      let G := explicitNWGenGraph n (by omega)
      (∃ b2 : Fin (2 * n) → Bool, ¬ InNWRange G (fun _ => xorPred 8) b2) ∧
      (∃ b3 : Fin (2 * n) → ZMod 3, ¬ InNWMod3Range G b3) ∧
      (∀ b2 : Fin (2 * n) → Bool, ¬ InNWRange G (fun _ => xorPred 8) b2 →
        ∃ π : PCProof (ZMod 2) (tauPolySys (ZMod 2) G (fun _ => xorPred 8) b2), π.deg ≤ 8) ∧
      (∀ b3 : Fin (2 * n) → ZMod 3, ¬ InNWMod3Range G b3 →
        (∀ π : PCProof (ZMod 2) (tauMod3PolySys (ZMod 2) G b3), n / C < π.deg) ∧
        (∀ π : PCRProof (ZMod 2) (tauMod3CNF G b3),
          n / C < π.deg ∧ 2 ^ (n / C) ≤ π.size)) := by
  obtain ⟨C, hC, hmod3⟩ := absrw_explicit_nw_mod3_pc_pcr_exp_lb
  have h3_zmod2 : (3 : ZMod 2) ≠ 0 := by decide
  refine ⟨C, hC, fun n hn => ?_⟩
  dsimp only
  let G := explicitNWGenGraph n (by omega)
  obtain ⟨hex3, hlb3⟩ := hmod3 (ZMod 2) h3_zmod2 n hn
  refine ⟨exists_nonOutput_of_lt (by omega) G (fun _ => xorPred 8), hex3,
    fun b2 hb2 => absrw_nw_xor_pc_f2_const_deg_ub G b2 hb2,
    fun b3 hb3 => let h := hlb3 b3 hb3; ⟨h.2.1, h.2.2⟩⟩

end PNP.ABSRWNWPolynomialCalculusLB
