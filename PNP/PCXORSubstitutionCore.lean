/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AlgebraicProofCore
import PNP.AlgebraicProofSimulations
import PNP.PCRMultilinearizationCore

/-!
# XOR-Substitution, `{±1}` Fourier Polynomial Calculus, and Monomial-Size Expansion

This module formalizes the core algebraic foundations of Filmus, Lauria, Mikša, Nordström, and
Vinyals (*Towards an Understanding of Polynomial Calculus: New Separations and Lower Bounds*,
*Theory of Computing* **21**(4):1–48, 2025, `doi:10.4086/toc.2025.v021a004`; preliminary version
*ICALP 2013*):

1. **CNF XOR-Substitution (`F[⊕_2]`):** Replaces every Boolean variable `x_v` (`v : Fin n`) by the
   parity `x_{L, v} ⊕ x_{R, v}` over `Fin (2 * n)`, expanding each clause `c` into `2 ^ c.length`
   clauses of length `2 * c.length` (`xorSubstClause`, `xorSubstCNF`), with exact semantic
   preservation (`eval_xorSubstCNF`, `xorSubst_sat_iff`, `xorSubst_unsat_iff`).
2. **`{±1}` Fourier Basis (`y_i = 1 - 2 x_i`) over `char(F) ≠ 2`:** Defines the exact mutually
   inverse `F`-algebra homomorphisms `boolToFourierHom` (`x_i ↦ (1 - y_i) / 2`) and
   `fourierToBoolHom` (`y_i ↦ 1 - 2 x_i`) forming `boolFourierEquiv`, proves exact polynomial
   degree preservation (`polyDeg_boolToFourierHom`, `polyDeg_fourierToBoolHom`), proves the exact
   XOR-to-product identity `fourierAssign F (xorEval α) v = fourierAssign F α (xorL v) *
   fourierAssign F α (xorR v)`, and proves the exact polynomial identity equating the sum of
   Fourier clause polynomials of `xorSubstClause c` with the XOR-substituted Fourier clause
   polynomial `xorFourierSubstHom F n (fourierClausePoly F c)`.
3. **Fourier Polynomial Calculus (`FourierPCProof`) & Exact Degree Equivalence:** Formalizes
   Polynomial Calculus in the `{±1}` basis (`Y_i ^ 2 - 1 = 0`), proves unconditional soundness,
   and constructs bidirectional degree-preserving compilers (`pc_to_fourierPC_deg_le`,
   `fourierPC_to_pc_deg_le`), establishing exact refutation degree equivalence
   `pc_degree_eq_fourierPC_degree` over every field `F` with `(2 : F) ≠ 0`.
4. **XOR-Lifting Degree Pullback & Exact Monomial-Size Expansion:** Proves that `PC`, `PCR`,
   `FourierPC`, and `AlgNS` refutation degrees of `xorSubstCNF F` are bounded below by the
   corresponding refutation degrees of `F` (via specialization `x_{R, v} := 0` / `y_{R, v} := 1`),
   and proves the exact monomial-size expansion theorems:
   - every degree-`d` multilinear `{±1}` Fourier monomial expands to `2 ^ d` Boolean `{0, 1}`
     monomials (`fourier_mono_bool_size_eq_two_pow`);
   - every degree-`d` XOR-block Fourier monomial `∏_{v ∈ S} y_{L, v} y_{R, v}` expands to
     `2 ^ (2 * d)` Boolean `{0, 1}` monomials (`xor_fourier_mono_bool_size_eq_four_pow`);
   - every duplicate-free positive clause of length `k` has size `1` in `PCR` yet `2 ^ k`
     monomials in `PC` without twin variables (`posClause_pcr_size_eq_one`,
     `posClause_pc_size_eq_two_pow`).
-/

set_option autoImplicit false

namespace PNP.PCXORSubstitutionCore

open Classical in
attribute [local instance] Classical.propDecidable

open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BussFregePHP (cnfSize)
open PNP.AlgebraicProofCore
open PNP.PCRMultilinearizationCore (cnfMaxLen cnfMaxLen_le_of_all length_le_cnfMaxLen)

/-! ## Section 1: XOR-Variable Indexing, Semantic Evaluation, and CNF Substitution `F[⊕_2]` -/

section XORSubstitution

/-- Left variable `x_{L, v} = 2 * v` of the XOR pair replacing original variable `v : Fin n`. -/
def xorL {n : Nat} (v : Fin n) : Fin (2 * n) :=
  ⟨2 * v.val, by omega⟩

/-- Right variable `x_{R, v} = 2 * v + 1` of the XOR pair replacing original variable `v : Fin n`. -/
def xorR {n : Nat} (v : Fin n) : Fin (2 * n) :=
  ⟨2 * v.val + 1, by omega⟩

/-- Original variable `v : Fin n` owned by an XOR-substituted variable `u : Fin (2 * n)`. -/
def xorPairOf {n : Nat} (u : Fin (2 * n)) : Fin n :=
  ⟨u.val / 2, by omega⟩

/-- Side bit of an XOR-substituted variable: `false` for `xorL v` (even), `true` for `xorR v` (odd). -/
def xorSide {n : Nat} (u : Fin (2 * n)) : Bool :=
  u.val % 2 == 1

/-- Injectivity of `xorL`. -/
theorem xorL_injective {n : Nat} : Function.Injective (@xorL n) := by
  intro u v h
  apply Fin.ext
  have hv := congrArg Fin.val h
  dsimp only [xorL] at hv
  omega

/-- Injectivity of `xorR`. -/
theorem xorR_injective {n : Nat} : Function.Injective (@xorR n) := by
  intro u v h
  apply Fin.ext
  have hv := congrArg Fin.val h
  dsimp only [xorR] at hv
  omega

/-- Left and right XOR variables are always distinct. -/
@[simp] theorem xorL_ne_xorR {n : Nat} (u v : Fin n) : xorL u ≠ xorR v := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [xorL, xorR] at hv
  omega

/-- Right and left XOR variables are always distinct. -/
@[simp] theorem xorR_ne_xorL {n : Nat} (u v : Fin n) : xorR u ≠ xorL v :=
  fun h => xorL_ne_xorR v u h.symm

/-- `xorPairOf (xorL v) = v`. -/
@[simp] theorem xorPairOf_xorL {n : Nat} (v : Fin n) : xorPairOf (xorL v) = v := by
  apply Fin.ext
  dsimp only [xorPairOf, xorL]
  omega

/-- `xorPairOf (xorR v) = v`. -/
@[simp] theorem xorPairOf_xorR {n : Nat} (v : Fin n) : xorPairOf (xorR v) = v := by
  apply Fin.ext
  dsimp only [xorPairOf, xorR]
  omega

/-- `xorSide (xorL v) = false`. -/
@[simp] theorem xorSide_xorL {n : Nat} (v : Fin n) : xorSide (xorL v) = false := by
  dsimp only [xorSide, xorL]
  simp

/-- `xorSide (xorR v) = true`. -/
@[simp] theorem xorSide_xorR {n : Nat} (v : Fin n) : xorSide (xorR v) = true := by
  dsimp only [xorSide, xorR]
  simp [Nat.add_mod]

/-- Reconstruction of any `u : Fin (2 * n)` from `xorPairOf u` and `xorSide u`. -/
theorem xor_reconstruct {n : Nat} (u : Fin (2 * n)) :
    (if xorSide u then xorR (xorPairOf u) else xorL (xorPairOf u)) = u := by
  dsimp only [xorSide, xorR, xorL, xorPairOf]
  apply Fin.ext
  by_cases h : u.val % 2 = 1 <;> simp [h] <;> omega

/-- Parity projection `α ↦ (v ↦ α (xorL v) ⊕ α (xorR v))` from `2 * n` Boolean variables to `n`. -/
def xorEval {n : Nat} (α : Fin (2 * n) → Bool) : Fin n → Bool :=
  fun v => (α (xorL v)) != (α (xorR v))

/-- Canonical embedding of an `n`-variable Boolean assignment into `2 * n` variables with all right
coordinates set to `false`. -/
def xorEmbed {n : Nat} (β : Fin n → Bool) : Fin (2 * n) → Bool :=
  fun u => if xorSide u then false else β (xorPairOf u)

/-- `xorEval (xorEmbed β) = β`. -/
@[simp] theorem xorEval_xorEmbed {n : Nat} (β : Fin n → Bool) :
    xorEval (xorEmbed β) = β := by
  funext v
  simp [xorEval, xorEmbed]

/-- `2`-XOR CNF substitution of a single clause `c : Clause n`: replaces each literal `⟨v, s⟩` by
the two-branch CNF expansion of `x_{L, v} ⊕ x_{R, v} = s`. -/
def xorSubstClause {n : Nat} : Clause n → CNF (2 * n)
  | [] => [[]]
  | l :: ls =>
      (xorSubstClause ls).map (fun d => ⟨xorL l.var, true⟩ :: ⟨xorR l.var, l.sign⟩ :: d) ++
      (xorSubstClause ls).map (fun d => ⟨xorL l.var, false⟩ :: ⟨xorR l.var, !l.sign⟩ :: d)

/-- `2`-XOR CNF substitution `F[⊕_2]` of an entire CNF formula `F : CNF n`. -/
def xorSubstCNF {n : Nat} (F : CNF n) : CNF (2 * n) :=
  F.flatMap xorSubstClause

/-- Number of clauses produced by `xorSubstClause c` is exactly `2 ^ c.length`. -/
theorem xorSubstClause_length {n : Nat} (c : Clause n) :
    (xorSubstClause c).length = 2 ^ c.length := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [xorSubstClause, List.length_append, List.length_map, ih, List.length_cons,
        Nat.pow_succ]
      omega

/-- Every clause `d ∈ xorSubstClause c` has length exactly `2 * c.length`. -/
theorem xorSubstClause_clause_length {n : Nat} {c : Clause n} {d : Clause (2 * n)}
    (hd : d ∈ xorSubstClause c) : d.length = 2 * c.length := by
  induction c generalizing d with
  | nil =>
      simp only [xorSubstClause, List.mem_singleton] at hd
      subst hd
      rfl
  | cons l ls ih =>
      simp only [xorSubstClause, List.mem_append, List.mem_map] at hd
      rcases hd with ⟨d', hd', rfl⟩ | ⟨d', hd', rfl⟩ <;>
      · have hlen := ih hd'
        simp only [List.length_cons]
        omega

/-- Maximum clause length of `xorSubstCNF F` is at most `2 * cnfMaxLen F`. -/
theorem cnfMaxLen_xorSubstCNF_le {n : Nat} (F : CNF n) :
    cnfMaxLen (xorSubstCNF F) ≤ 2 * cnfMaxLen F := by
  apply cnfMaxLen_le_of_all
  intro d hd
  rcases List.mem_flatMap.mp hd with ⟨c, hc, hdc⟩
  rw [xorSubstClause_clause_length hdc]
  exact Nat.mul_le_mul_left 2 (length_le_cnfMaxLen hc)

/-- Deduplicated clause width of `xorSubstCNF F` is at most `2 * cnfMaxLen F`. -/
theorem cnfWidth_xorSubstCNF_le {n : Nat} (F : CNF n) :
    cnfWidth (xorSubstCNF F) ≤ 2 * cnfMaxLen F := by
  apply cnfWidth_le_of_all
  intro d hd
  exact le_trans (length_dedupLits_le d) (le_trans (length_le_cnfMaxLen hd) (cnfMaxLen_xorSubstCNF_le F))

/-- Clause count bound for `xorSubstCNF F`: at most `F.length * 2 ^ cnfMaxLen F`. -/
theorem length_xorSubstCNF_le {n : Nat} (F : CNF n) :
    (xorSubstCNF F).length ≤ F.length * 2 ^ cnfMaxLen F := by
  dsimp only [xorSubstCNF]
  rw [List.length_flatMap]
  have hgen : ∀ (G : CNF n) (W : Nat), (∀ c ∈ G, c.length ≤ W) →
      (G.map fun c => (xorSubstClause c).length).sum ≤ G.length * 2 ^ W := by
    intro G W hW
    induction G with
    | nil => simp
    | cons c cs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        rw [Nat.add_mul, Nat.one_mul]
        have h1 : (xorSubstClause c).length ≤ 2 ^ W := by
          rw [xorSubstClause_length]
          exact Nat.pow_le_pow_right (by decide) (hW c List.mem_cons_self)
        have h2 := ih (fun c' hc' => hW c' (List.mem_cons_of_mem c hc'))
        omega
  exact hgen F (cnfMaxLen F) (fun _ hc => length_le_cnfMaxLen hc)

/-- Total CNF size bound for `xorSubstCNF F`. -/
theorem cnfSize_xorSubstCNF_le {n : Nat} (F : CNF n) :
    cnfSize (xorSubstCNF F) ≤ F.length * 2 ^ cnfMaxLen F * (2 * cnfMaxLen F + 1) := by
  have hbound : ∀ (G : CNF (2 * n)) (W : Nat), (∀ d ∈ G, d.length ≤ W) →
      cnfSize G ≤ G.length * (W + 1) := by
    intro G W hW
    induction G with
    | nil => simp [cnfSize]
    | cons d ds ih =>
        simp only [cnfSize, List.length_cons] at ih ⊢
        rw [Nat.add_mul, Nat.one_mul]
        have h1 := hW d List.mem_cons_self
        have h2 := ih (fun d' hd' => hW d' (List.mem_cons_of_mem d hd'))
        omega
  have h1 := hbound (xorSubstCNF F) (2 * cnfMaxLen F) (fun d hd =>
    le_trans (length_le_cnfMaxLen hd) (cnfMaxLen_xorSubstCNF_le F))
  exact le_trans h1 (Nat.mul_le_mul_right _ (length_xorSubstCNF_le F))

/-- Exact semantic evaluation of `xorSubstClause c` under any Boolean assignment `α`:
`(xorSubstClause c).eval α = c.eval (xorEval α)`. -/
theorem eval_xorSubstClause {n : Nat} (c : Clause n) (α : Fin (2 * n) → Bool) :
    (xorSubstClause c).eval α = c.eval (xorEval α) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [xorSubstClause, CNF.eval, List.all_append, List.all_map, Clause.eval,
        List.any_cons] at ih ⊢
      have hbranch : ∀ (a b : Bool),
          ((xorSubstClause ls).all fun x => (a || (b || x.any fun y => y.eval α))) =
          (a || b || (xorSubstClause ls).all fun x => x.any fun y => y.eval α) := by
        intro a b
        cases a <;> cases b <;> simp
      have h1 := hbranch ((⟨xorL l.var, true⟩ : Lit (2 * n)).eval α)
        ((⟨xorR l.var, l.sign⟩ : Lit (2 * n)).eval α)
      have h2 := hbranch ((⟨xorL l.var, false⟩ : Lit (2 * n)).eval α)
        ((⟨xorR l.var, !l.sign⟩ : Lit (2 * n)).eval α)
      simp only [Function.comp_def, List.any_cons]
      rw [h1, h2, ih]
      cases hL : α (xorL l.var) <;> cases hR : α (xorR l.var) <;> cases hs : l.sign <;>
        cases hrest : ls.any (fun x => x.eval (xorEval α)) <;>
        simp [Lit.eval, xorEval, hL, hR, hs]

/-- Exact semantic evaluation of `xorSubstCNF F` under any Boolean assignment `α`:
`(xorSubstCNF F).eval α = F.eval (xorEval α)`. -/
theorem eval_xorSubstCNF {n : Nat} (F : CNF n) (α : Fin (2 * n) → Bool) :
    (xorSubstCNF F).eval α = F.eval (xorEval α) := by
  induction F with
  | nil => rfl
  | cons c cs ih =>
      simp only [xorSubstCNF, List.flatMap_cons, CNF.eval, List.all_append, List.all_cons] at ih ⊢
      rw [← CNF.eval, eval_xorSubstClause, ih]

/-- Exact satisfiability equivalence between `xorSubstCNF F` and `F`. -/
theorem xorSubst_sat_iff {n : Nat} (F : CNF n) :
    (∃ α : Fin (2 * n) → Bool, (xorSubstCNF F).eval α = true) ↔
    (∃ β : Fin n → Bool, F.eval β = true) := by
  constructor
  · rintro ⟨α, hα⟩
    exact ⟨xorEval α, by rwa [eval_xorSubstCNF] at hα⟩
  · rintro ⟨β, hβ⟩
    refine ⟨xorEmbed β, ?_⟩
    rw [eval_xorSubstCNF, xorEval_xorEmbed]
    exact hβ

/-- Exact unsatisfiability transfer: `xorSubstCNF F` is unsatisfiable if and only if `F` is. -/
theorem xorSubst_unsat_iff {n : Nat} (F : CNF n) :
    (xorSubstCNF F).Unsatisfiable ↔ F.Unsatisfiable := by
  constructor
  · intro hu β
    have h := hu (xorEmbed β)
    rw [eval_xorSubstCNF, xorEval_xorEmbed] at h
    exact h
  · intro hu α
    rw [eval_xorSubstCNF]
    exact hu (xorEval α)

end XORSubstitution

/-! ## Section 2: `{±1}` Fourier Basis (`y_i = 1 - 2 x_i`) & Exact Algebra Isomorphism -/

section FourierBasis

/-- Change-of-basis algebra homomorphism from `{0, 1}` Boolean variables `x_i` to `{±1}` Fourier
variables `y_i`, sending `x_i ↦ (1 - y_i) / 2`. -/
noncomputable def boolToFourierHom (F : Type) [Field F] (m : Nat) :
    MvPolynomial (Fin m) F →ₐ[F] MvPolynomial (Fin m) F :=
  MvPolynomial.aeval fun i => (2⁻¹ : F) • (1 - MvPolynomial.X i)

/-- Inverse change-of-basis algebra homomorphism from `{±1}` Fourier variables `y_i` to `{0, 1}`
Boolean variables `x_i`, sending `y_i ↦ 1 - 2 x_i`. -/
noncomputable def fourierToBoolHom (F : Type) [Field F] (m : Nat) :
    MvPolynomial (Fin m) F →ₐ[F] MvPolynomial (Fin m) F :=
  MvPolynomial.aeval fun i => 1 - (2 : F) • MvPolynomial.X i

/-- Action of `boolToFourierHom` on a single variable `X i`. -/
@[simp] theorem boolToFourierHom_X (F : Type) [Field F] {m : Nat} (i : Fin m) :
    boolToFourierHom F m (MvPolynomial.X i) = (2⁻¹ : F) • (1 - MvPolynomial.X i) := by
  simp [boolToFourierHom]

/-- Action of `fourierToBoolHom` on a single variable `X i`. -/
@[simp] theorem fourierToBoolHom_X (F : Type) [Field F] {m : Nat} (i : Fin m) :
    fourierToBoolHom F m (MvPolynomial.X i) = 1 - (2 : F) • MvPolynomial.X i := by
  simp [fourierToBoolHom]

/-- Over any field `F` with `(2 : F) ≠ 0`, `fourierToBoolHom ∘ boolToFourierHom = id`. -/
theorem fourierToBoolHom_comp_boolToFourierHom {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {m : Nat}
    (p : MvPolynomial (Fin m) F) :
    fourierToBoolHom F m (boolToFourierHom F m p) = p := by
  have hcomp : (fourierToBoolHom F m).comp (boolToFourierHom F m) = AlgHom.id F _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply, boolToFourierHom_X, map_smul, map_sub, map_one,
      fourierToBoolHom_X]
    rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
    have hinv : (MvPolynomial.C (2⁻¹ : F) * MvPolynomial.C (2 : F) : MvPolynomial (Fin m) F) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ h2, map_one]
    calc
      MvPolynomial.C (2⁻¹ : F) * (1 - (1 - MvPolynomial.C (2 : F) * MvPolynomial.X i))
          = (MvPolynomial.C (2⁻¹ : F) * MvPolynomial.C (2 : F)) * MvPolynomial.X i := by ring
      _ = MvPolynomial.X i := by rw [hinv, one_mul]
  exact AlgHom.congr_fun hcomp p

/-- Over any field `F` with `(2 : F) ≠ 0`, `boolToFourierHom ∘ fourierToBoolHom = id`. -/
theorem boolToFourierHom_comp_fourierToBoolHom {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {m : Nat}
    (p : MvPolynomial (Fin m) F) :
    boolToFourierHom F m (fourierToBoolHom F m p) = p := by
  have hcomp : (boolToFourierHom F m).comp (fourierToBoolHom F m) = AlgHom.id F _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply, fourierToBoolHom_X, map_sub, map_one, map_smul,
      boolToFourierHom_X]
    rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
    have hinv : (MvPolynomial.C (2 : F) * MvPolynomial.C (2⁻¹ : F) : MvPolynomial (Fin m) F) = 1 := by
      rw [← map_mul, mul_inv_cancel₀ h2, map_one]
    calc
      1 - MvPolynomial.C (2 : F) * (MvPolynomial.C (2⁻¹ : F) * (1 - MvPolynomial.X i))
          = 1 - (MvPolynomial.C (2 : F) * MvPolynomial.C (2⁻¹ : F)) * (1 - MvPolynomial.X i) := by
              ring
      _ = MvPolynomial.X i := by rw [hinv, one_mul]; ring
  exact AlgHom.congr_fun hcomp p

/-- Exact `F`-algebra equivalence between `{0, 1}` Boolean polynomials and `{±1}` Fourier
polynomials whenever `(2 : F) ≠ 0`. -/
noncomputable def boolFourierEquiv (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (m : Nat) :
    MvPolynomial (Fin m) F ≃ₐ[F] MvPolynomial (Fin m) F :=
  AlgEquiv.ofAlgHom (boolToFourierHom F m) (fourierToBoolHom F m)
    (by
      apply MvPolynomial.algHom_ext
      intro i
      exact boolToFourierHom_comp_fourierToBoolHom h2 (MvPolynomial.X i))
    (by
      apply MvPolynomial.algHom_ext
      intro i
      exact fourierToBoolHom_comp_boolToFourierHom h2 (MvPolynomial.X i))

/-- `boolToFourierHom` never increases polynomial total degree. -/
theorem polyDeg_boolToFourierHom_le (F : Type) [Field F] {m : Nat}
    (p : MvPolynomial (Fin m) F) :
    polyDeg (boolToFourierHom F m p) ≤ polyDeg p := by
  let r : Fin m → MvPolynomial (Fin m) F := fun i => (2⁻¹ : F) • (1 - MvPolynomial.X i)
  have heq : boolToFourierHom F m = MvPolynomial.bind₁ r := by
    apply MvPolynomial.algHom_ext
    intro i; simp [boolToFourierHom, r]
  rw [heq]
  refine le_trans (polyDeg_bind₁_le r p) ?_
  have hsup : (Finset.univ.sup fun i : Fin m => polyDeg (r i)) ≤ 1 := by
    apply Finset.sup_le
    intro i _
    dsimp only [r, polyDeg]
    rw [MvPolynomial.smul_eq_C_mul]
    refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
    rw [MvPolynomial.totalDegree_C, zero_add, sub_eq_add_neg]
    refine le_trans (MvPolynomial.totalDegree_add 1 _) ?_
    have h1 : (1 : MvPolynomial (Fin m) F).totalDegree = 0 := MvPolynomial.totalDegree_one
    have hX : polyDeg (-MvPolynomial.X i : MvPolynomial (Fin m) F) ≤ 1 := by
      rw [polyDeg_neg]; exact polyDeg_X_le i
    dsimp only [polyDeg] at hX
    omega
  calc polyDeg p * (Finset.univ.sup fun i => polyDeg (r i)) ≤ polyDeg p * 1 :=
        Nat.mul_le_mul_left _ hsup
    _ = polyDeg p := Nat.mul_one _

/-- `fourierToBoolHom` never increases polynomial total degree. -/
theorem polyDeg_fourierToBoolHom_le (F : Type) [Field F] {m : Nat}
    (p : MvPolynomial (Fin m) F) :
    polyDeg (fourierToBoolHom F m p) ≤ polyDeg p := by
  let r : Fin m → MvPolynomial (Fin m) F := fun i => 1 - (2 : F) • MvPolynomial.X i
  have heq : fourierToBoolHom F m = MvPolynomial.bind₁ r := by
    apply MvPolynomial.algHom_ext
    intro i; simp [fourierToBoolHom, r]
  rw [heq]
  refine le_trans (polyDeg_bind₁_le r p) ?_
  have hsup : (Finset.univ.sup fun i : Fin m => polyDeg (r i)) ≤ 1 := by
    apply Finset.sup_le
    intro i _
    dsimp only [r, polyDeg]
    rw [sub_eq_add_neg]
    refine le_trans (MvPolynomial.totalDegree_add 1 _) ?_
    have h1 : (1 : MvPolynomial (Fin m) F).totalDegree = 0 := MvPolynomial.totalDegree_one
    have h2X : polyDeg (-((2 : F) • MvPolynomial.X i) : MvPolynomial (Fin m) F) ≤ 1 := by
      rw [polyDeg_neg]
      dsimp only [polyDeg]
      rw [MvPolynomial.smul_eq_C_mul]
      refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact polyDeg_X_le i
    dsimp only [polyDeg] at h2X
    omega
  calc polyDeg p * (Finset.univ.sup fun i => polyDeg (r i)) ≤ polyDeg p * 1 :=
        Nat.mul_le_mul_left _ hsup
    _ = polyDeg p := Nat.mul_one _

/-- **Exact Degree Preservation (`boolToFourierHom`):** Over any field `F` with `(2 : F) ≠ 0`,
changing from `{0, 1}` to `{±1}` coordinates preserves polynomial total degree exactly. -/
theorem polyDeg_boolToFourierHom {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {m : Nat}
    (p : MvPolynomial (Fin m) F) :
    polyDeg (boolToFourierHom F m p) = polyDeg p := by
  apply le_antisymm (polyDeg_boolToFourierHom_le F p)
  have hback := polyDeg_fourierToBoolHom_le F (boolToFourierHom F m p)
  rwa [fourierToBoolHom_comp_boolToFourierHom h2] at hback

/-- **Exact Degree Preservation (`fourierToBoolHom`):** Over any field `F` with `(2 : F) ≠ 0`,
changing from `{±1}` to `{0, 1}` coordinates preserves polynomial total degree exactly. -/
theorem polyDeg_fourierToBoolHom {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {m : Nat}
    (p : MvPolynomial (Fin m) F) :
    polyDeg (fourierToBoolHom F m p) = polyDeg p := by
  apply le_antisymm (polyDeg_fourierToBoolHom_le F p)
  have hback := polyDeg_boolToFourierHom_le F (fourierToBoolHom F m p)
  rwa [boolToFourierHom_comp_fourierToBoolHom h2] at hback

/-- Under `boolToFourierHom`, the Boolean axiom `X i ^ 2 - X i` transforms into
`(4⁻¹ : F) • (Y i ^ 2 - 1)`. -/
theorem boolToFourierHom_boolAx {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {m : Nat} (i : Fin m) :
    boolToFourierHom F m (MvPolynomial.X i ^ 2 - MvPolynomial.X i) =
      ((4 : F)⁻¹) • (MvPolynomial.X i ^ 2 - 1) := by
  simp only [map_sub, map_pow, boolToFourierHom_X, MvPolynomial.smul_eq_C_mul]
  have hc2 : (MvPolynomial.C (2 : F) : MvPolynomial (Fin m) F) = 2 := map_ofNat MvPolynomial.C 2
  have hc4 : (MvPolynomial.C ((4 : F)⁻¹) : MvPolynomial (Fin m) F) =
      MvPolynomial.C (2⁻¹ : F) * MvPolynomial.C (2⁻¹ : F) := by
    rw [← map_mul, ← mul_inv]; norm_num
  have h2inv : (MvPolynomial.C (2⁻¹ : F) * 2 : MvPolynomial (Fin m) F) = 1 := by
    rw [← hc2, ← map_mul, inv_mul_cancel₀ h2, map_one]
  calc
    (MvPolynomial.C (2⁻¹ : F) * (1 - MvPolynomial.X i)) ^ 2 -
        MvPolynomial.C (2⁻¹ : F) * (1 - MvPolynomial.X i)
        = (MvPolynomial.C (2⁻¹ : F) * MvPolynomial.C (2⁻¹ : F)) * (MvPolynomial.X i ^ 2 - 1) +
            MvPolynomial.C (2⁻¹ : F) * (MvPolynomial.C (2⁻¹ : F) * 2 - 1) *
              (1 - MvPolynomial.X i) := by ring
    _ = MvPolynomial.C ((4 : F)⁻¹) * (MvPolynomial.X i ^ 2 - 1) := by
          rw [h2inv, hc4]; ring

/-- Under `fourierToBoolHom`, the `{±1}` axiom `Y i ^ 2 - 1` transforms into
`(4 : F) • (X i ^ 2 - X i)`. -/
theorem fourierToBoolHom_fourierAx (F : Type) [Field F] {m : Nat} (i : Fin m) :
    fourierToBoolHom F m (MvPolynomial.X i ^ 2 - 1) =
      (4 : F) • (MvPolynomial.X i ^ 2 - MvPolynomial.X i) := by
  simp only [map_sub, map_pow, map_one, fourierToBoolHom_X, MvPolynomial.smul_eq_C_mul]
  have h4 : (MvPolynomial.C (4 : F) : MvPolynomial (Fin m) F) =
      MvPolynomial.C (2 : F) * MvPolynomial.C (2 : F) := by
    rw [← map_mul]; norm_num
  have h2add : (MvPolynomial.C (2 : F) + MvPolynomial.C (2 : F) : MvPolynomial (Fin m) F) =
      MvPolynomial.C (4 : F) := by
    rw [← map_add]; norm_num
  calc
    (1 - MvPolynomial.C (2 : F) * MvPolynomial.X i) ^ 2 - 1
        = (MvPolynomial.C (2 : F) * MvPolynomial.C (2 : F)) * MvPolynomial.X i ^ 2 -
            (MvPolynomial.C (2 : F) + MvPolynomial.C (2 : F)) * MvPolynomial.X i := by ring
    _ = MvPolynomial.C (4 : F) * (MvPolynomial.X i ^ 2 - MvPolynomial.X i) := by
          rw [← h4, h2add]; ring

/-- `{±1}` Fourier embedding of a Boolean assignment `α : Fin m → Bool`: `true ↦ -1`, `false ↦ 1`. -/
def fourierAssign (R : Type) [CommRing R] {m : Nat} (α : Fin m → Bool) : Fin m → R :=
  fun i => if α i then -1 else 1

/-- Evaluation of `boolToFourierHom F m p` at `fourierAssign F α` equals evaluation of `p` at
`boolAssign F α`. -/
theorem eval_boolToFourierHom {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {m : Nat}
    (α : Fin m → Bool) (p : MvPolynomial (Fin m) F) :
    MvPolynomial.eval (fourierAssign F α) (boolToFourierHom F m p) =
      MvPolynomial.eval (boolAssign F α) p := by
  have hcomp : (MvPolynomial.aeval (fourierAssign F α)).comp (boolToFourierHom F m) =
      MvPolynomial.aeval (boolAssign F α) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, boolToFourierHom_X, map_smul, map_sub, map_one,
      MvPolynomial.aeval_X, fourierAssign, boolAssign]
    cases α i
    · simp
    · simp only [↓reduceIte, sub_neg_eq_add, smul_eq_mul]
      have h11 : (1 : F) + 1 = 2 := by norm_num
      rw [h11, inv_mul_cancel₀ h2]
  exact AlgHom.congr_fun hcomp p

/-- Evaluation of `fourierToBoolHom F m p` at `boolAssign F α` equals evaluation of `p` at
`fourierAssign F α`. -/
theorem eval_fourierToBoolHom (F : Type) [Field F] {m : Nat}
    (α : Fin m → Bool) (p : MvPolynomial (Fin m) F) :
    MvPolynomial.eval (boolAssign F α) (fourierToBoolHom F m p) =
      MvPolynomial.eval (fourierAssign F α) p := by
  have hcomp : (MvPolynomial.aeval (boolAssign F α)).comp (fourierToBoolHom F m) =
      MvPolynomial.aeval (fourierAssign F α) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, fourierToBoolHom_X, map_sub, map_one, map_smul,
      MvPolynomial.aeval_X, fourierAssign, boolAssign]
    cases α i
    · simp
    · simp only [↓reduceIte, smul_eq_mul, mul_one]
      ring
  exact AlgHom.congr_fun hcomp p

/-- **Exact XOR-to-Product Law in the `{±1}` Fourier Basis (`fourierAssign_xorEval`):**
`y(x_{L, v} ⊕ x_{R, v}) = y_{L, v} · y_{R, v}` over every commutative ring `R`. -/
theorem fourierAssign_xorEval (R : Type) [CommRing R] {n : Nat}
    (α : Fin (2 * n) → Bool) (v : Fin n) :
    fourierAssign R (xorEval α) v =
      fourierAssign R α (xorL v) * fourierAssign R α (xorR v) := by
  dsimp only [fourierAssign, xorEval]
  by_cases hL : α (xorL v) = true <;> by_cases hR : α (xorR v) = true <;> simp [hL, hR]

/-- `{±1}` Fourier literal polynomial: `(1 + Y_v) / 2` for positive literal `+v`, `(1 - Y_v) / 2`
for negative literal `¬v`. -/
noncomputable def fourierLitPoly (F : Type) [Field F] {n : Nat} (l : Lit n) :
    MvPolynomial (Fin n) F :=
  (2⁻¹ : F) • (1 + (if l.sign then (1 : F) else -1) • MvPolynomial.X l.var)

/-- `{±1}` Fourier clause polynomial: product of `fourierLitPoly F l` over `l ∈ c`. -/
noncomputable def fourierClausePoly (F : Type) [Field F] {n : Nat} (c : Clause n) :
    MvPolynomial (Fin n) F :=
  (c.map (fourierLitPoly F)).prod

/-- `boolToFourierHom` maps `litPoly F l` exactly to `fourierLitPoly F l`. -/
theorem boolToFourierHom_litPoly {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n : Nat} (l : Lit n) :
    boolToFourierHom F n (litPoly F l) = fourierLitPoly F l := by
  dsimp only [litPoly, fourierLitPoly]
  cases l.sign
  · simp only [Bool.false_eq_true, ↓reduceIte, boolToFourierHom_X, neg_smul, one_smul]
    rw [sub_eq_add_neg]
  · simp only [↓reduceIte, map_sub, map_one, boolToFourierHom_X, one_smul,
      MvPolynomial.smul_eq_C_mul]
    have h2eq : (1 : MvPolynomial (Fin n) F) =
        MvPolynomial.C (2⁻¹ : F) * MvPolynomial.C (2 : F) := by
      rw [← map_mul, inv_mul_cancel₀ h2, map_one]
    have hc2 : (MvPolynomial.C (2 : F) : MvPolynomial (Fin n) F) = 2 := map_ofNat MvPolynomial.C 2
    calc
      1 - MvPolynomial.C (2⁻¹ : F) * (1 - MvPolynomial.X l.var)
          = MvPolynomial.C (2⁻¹ : F) * 2 -
              MvPolynomial.C (2⁻¹ : F) * (1 - MvPolynomial.X l.var) := by
                nth_rw 1 [h2eq, hc2]
      _ = MvPolynomial.C (2⁻¹ : F) * (1 + MvPolynomial.X l.var) := by ring

/-- `boolToFourierHom` maps `clausePoly F c` exactly to `fourierClausePoly F c`. -/
theorem boolToFourierHom_clausePoly {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n : Nat}
    (c : Clause n) :
    boolToFourierHom F n (clausePoly F c) = fourierClausePoly F c := by
  dsimp only [clausePoly, fourierClausePoly]
  rw [map_list_prod, List.map_map]
  congr 1
  apply List.map_congr_left
  intro l _
  exact boolToFourierHom_litPoly h2 l

/-- Fourier XOR-substitution homomorphism `Y_v ↦ Y_{L, v} · Y_{R, v}` over `{±1}` coordinates. -/
noncomputable def xorFourierSubstHom (R : Type) [CommRing R] (n : Nat) :
    MvPolynomial (Fin n) R →ₐ[R] MvPolynomial (Fin (2 * n)) R :=
  MvPolynomial.aeval fun v => MvPolynomial.X (xorL v) * MvPolynomial.X (xorR v)

/-- Action of `xorFourierSubstHom` on `fourierLitPoly F l`. -/
theorem xorFourierSubstHom_fourierLitPoly (F : Type) [Field F] {n : Nat} (l : Lit n) :
    xorFourierSubstHom F n (fourierLitPoly F l) =
      (2⁻¹ : F) • (1 + (if l.sign then (1 : F) else -1) •
        (MvPolynomial.X (xorL l.var) * MvPolynomial.X (xorR l.var))) := by
  cases h : l.sign <;> simp [xorFourierSubstHom, fourierLitPoly, h]

/-- **Exact Fourier XOR Clause-Sum Identity (`sum_boolToFourierHom_xorSubstClause`):**
Over any field `F` with `(2 : F) ≠ 0`, summing the Fourier clause polynomials over all `2 ^ |c|`
clauses of `xorSubstClause c` equals `xorFourierSubstHom F n (fourierClausePoly F c)` identically
in `MvPolynomial (Fin (2 * n)) F`. -/
theorem sum_boolToFourierHom_xorSubstClause {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n : Nat}
    (c : Clause n) :
    ((xorSubstClause c).map fun d => boolToFourierHom F (2 * n) (clausePoly F d)).sum =
      xorFourierSubstHom F n (fourierClausePoly F c) := by
  induction c with
  | nil =>
      simp [xorSubstClause, clausePoly, fourierClausePoly]
  | cons l ls ih =>
      simp only [xorSubstClause, List.map_append, List.sum_append, List.map_map, fourierClausePoly,
        List.map_cons, List.prod_cons, map_mul]
      have hfactor : ∀ (a b : Lit (2 * n)),
          ((xorSubstClause ls).map fun d =>
              boolToFourierHom F (2 * n) (clausePoly F (a :: b :: d))).sum =
            (fourierLitPoly F a * fourierLitPoly F b) *
              ((xorSubstClause ls).map fun d => boolToFourierHom F (2 * n) (clausePoly F d)).sum := by
        intro a b
        have hstep : ∀ (xs : List (Clause (2 * n))),
            (xs.map fun d => boolToFourierHom F (2 * n) (clausePoly F (a :: b :: d))).sum =
              (fourierLitPoly F a * fourierLitPoly F b) *
                (xs.map fun d => boolToFourierHom F (2 * n) (clausePoly F d)).sum := by
          intro xs
          induction xs with
          | nil => simp
          | cons d ds ihd =>
              simp only [List.map_cons, List.sum_cons, ihd, mul_add]
              congr 1
              simp only [clausePoly, List.map_cons, List.prod_cons, map_mul,
                boolToFourierHom_litPoly h2]
              ring
        exact hstep (xorSubstClause ls)
      change
        ((xorSubstClause ls).map fun d =>
          boolToFourierHom F (2 * n)
            (clausePoly F (⟨xorL l.var, true⟩ :: ⟨xorR l.var, l.sign⟩ :: d))).sum +
        ((xorSubstClause ls).map fun d =>
          boolToFourierHom F (2 * n)
            (clausePoly F (⟨xorL l.var, false⟩ :: ⟨xorR l.var, !l.sign⟩ :: d))).sum = _
      rw [hfactor, hfactor, ← add_mul, ih]
      congr 1
      rw [xorFourierSubstHom_fourierLitPoly]
      dsimp only [fourierLitPoly]
      have h2inv : (MvPolynomial.C (2⁻¹ : F) * MvPolynomial.C (2⁻¹ : F) * (1 + 1) :
          MvPolynomial (Fin (2 * n)) F) = MvPolynomial.C (2⁻¹ : F) := by
        have h11 : (1 : MvPolynomial (Fin (2 * n)) F) + 1 = MvPolynomial.C (2 : F) := by
          have hc2 : (MvPolynomial.C (2 : F) : MvPolynomial (Fin (2 * n)) F) = 2 :=
            map_ofNat MvPolynomial.C 2
          rw [hc2]; ring
        rw [h11, mul_assoc, ← map_mul, inv_mul_cancel₀ h2, map_one, mul_one]
      cases l.sign
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, one_smul, neg_smul,
          MvPolynomial.smul_eq_C_mul]
        calc
          MvPolynomial.C (2⁻¹ : F) * (1 + MvPolynomial.X (xorL l.var)) *
              (MvPolynomial.C (2⁻¹ : F) * (1 + -MvPolynomial.X (xorR l.var))) +
            MvPolynomial.C (2⁻¹ : F) * (1 + -MvPolynomial.X (xorL l.var)) *
              (MvPolynomial.C (2⁻¹ : F) * (1 + MvPolynomial.X (xorR l.var)))
              = (MvPolynomial.C (2⁻¹ : F) * MvPolynomial.C (2⁻¹ : F) * (1 + 1)) *
                  (1 + -(MvPolynomial.X (xorL l.var) * MvPolynomial.X (xorR l.var))) := by ring
          _ = MvPolynomial.C (2⁻¹ : F) *
                (1 + -(MvPolynomial.X (xorL l.var) * MvPolynomial.X (xorR l.var))) := by
                  rw [h2inv]
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, one_smul, neg_smul,
          MvPolynomial.smul_eq_C_mul]
        calc
          MvPolynomial.C (2⁻¹ : F) * (1 + MvPolynomial.X (xorL l.var)) *
              (MvPolynomial.C (2⁻¹ : F) * (1 + MvPolynomial.X (xorR l.var))) +
            MvPolynomial.C (2⁻¹ : F) * (1 + -MvPolynomial.X (xorL l.var)) *
              (MvPolynomial.C (2⁻¹ : F) * (1 + -MvPolynomial.X (xorR l.var)))
              = (MvPolynomial.C (2⁻¹ : F) * MvPolynomial.C (2⁻¹ : F) * (1 + 1)) *
                  (1 + MvPolynomial.X (xorL l.var) * MvPolynomial.X (xorR l.var)) := by ring
          _ = MvPolynomial.C (2⁻¹ : F) *
                (1 + MvPolynomial.X (xorL l.var) * MvPolynomial.X (xorR l.var)) := by
                  rw [h2inv]

end FourierBasis

/-! ## Section 3: `{±1}` Fourier Polynomial Calculus (`FourierPCProof`) & Degree Equivalence -/

section FourierPC

/-- Direct derivation step in `{±1}` Fourier Polynomial Calculus (`FourierPC`): identical to
`PCStep` except Boolean axioms take the `{±1}` form `Y_i ^ 2 - 1`. -/
inductive FourierPCStep (R : Type) (m : Nat) where
  -- Introduce axiom polynomial at index `j` (or `0` if out of bounds).
  | axiomStep (j : Nat)
  -- Introduce the `{±1}` Boolean axiom `Y_i ^ 2 - 1`.
  | fourierBoolStep (i : Fin m)
  -- Form linear combination `a • p_{idx₁} + b • p_{idx₂}` of earlier lines.
  | lincomb (a : R) (idx₁ : Nat) (b : R) (idx₂ : Nat)
  -- Multiply an earlier line by Fourier variable `Y_v`.
  | mulVar (idx : Nat) (v : Fin m)

/-- Evaluate one `FourierPCStep` given `axioms` and the prefix `prev` of previously derived lines. -/
noncomputable def fourierPcEvalStep {R : Type} [CommRing R] {m : Nat}
    (axioms : List (MvPolynomial (Fin m) R)) (prev : List (MvPolynomial (Fin m) R)) :
    FourierPCStep R m → MvPolynomial (Fin m) R
  | .axiomStep j => axioms.getD j 0
  | .fourierBoolStep i => MvPolynomial.X i ^ 2 - 1
  | .lincomb a idx₁ b idx₂ => a • prev.getD idx₁ 0 + b • prev.getD idx₂ 0
  | .mulVar idx v => MvPolynomial.X v * prev.getD idx 0

/-- Accumulate derived lines of a `FourierPC` derivation. -/
noncomputable def fourierPcLinesAux {R : Type} [CommRing R] {m : Nat}
    (axioms : List (MvPolynomial (Fin m) R)) (acc : List (MvPolynomial (Fin m) R)) :
    List (FourierPCStep R m) → List (MvPolynomial (Fin m) R)
  | [] => acc
  | s :: ss => fourierPcLinesAux axioms (acc ++ [fourierPcEvalStep axioms acc s]) ss

/-- Full list of derived polynomials of a `FourierPC` derivation from `axioms`. -/
noncomputable def fourierPcLines {R : Type} [CommRing R] {m : Nat}
    (axioms : List (MvPolynomial (Fin m) R)) (steps : List (FourierPCStep R m)) :
    List (MvPolynomial (Fin m) R) :=
  fourierPcLinesAux axioms [] steps

/-- A `{±1}` Fourier Polynomial Calculus refutation of `axioms` over `R`. -/
structure FourierPCProof (R : Type) [CommRing R] {m : Nat}
    (axioms : List (MvPolynomial (Fin m) R)) where
  steps : List (FourierPCStep R m)
  last_one : (fourierPcLines axioms steps).getLast? = some 1

/-- Monomial size of a `FourierPCProof`: sum of `polySize` across all lines, plus `1`. -/
noncomputable def FourierPCProof.size {R : Type} [CommRing R] {m : Nat}
    {axioms : List (MvPolynomial (Fin m) R)} (π : FourierPCProof R axioms) : Nat :=
  ((fourierPcLines axioms π.steps).map polySize).sum + 1

/-- Degree of a `FourierPCProof`: maximum `polyDeg` across all derived lines. -/
noncomputable def FourierPCProof.deg {R : Type} [CommRing R] {m : Nat}
    {axioms : List (MvPolynomial (Fin m) R)} (π : FourierPCProof R axioms) : Nat :=
  ((fourierPcLines axioms π.steps).map polyDeg).foldl max 0

/-- Soundness invariant for `fourierPcLinesAux`. -/
theorem fourierPcLinesAux_sound {R : Type} [CommRing R] {m : Nat}
    (axioms : List (MvPolynomial (Fin m) R)) (y : Fin m → R)
    (hax : ∀ f ∈ axioms, MvPolynomial.eval y f = 0)
    (hbool : ∀ i : Fin m, y i ^ 2 - 1 = 0) :
    ∀ (steps : List (FourierPCStep R m)) (acc : List (MvPolynomial (Fin m) R)),
      (∀ p ∈ acc, MvPolynomial.eval y p = 0) →
      ∀ p ∈ fourierPcLinesAux axioms acc steps, MvPolynomial.eval y p = 0 := by
  intro steps
  induction steps with
  | nil => intro acc hacc p hp; exact hacc p hp
  | cons s ss ih =>
      intro acc hacc p hp
      apply ih (acc ++ [fourierPcEvalStep axioms acc s]) _ p hp
      intro q hq
      rcases List.mem_append.mp hq with hq_acc | hq_last
      · exact hacc q hq_acc
      · rw [List.mem_singleton] at hq_last
        subst hq_last
        cases s with
        | axiomStep j =>
            dsimp only [fourierPcEvalStep]
            by_cases hj : j < axioms.length
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
              exact hax _ (List.getElem_mem hj)
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj),
                Option.getD_none, map_zero]
        | fourierBoolStep i =>
            simpa [fourierPcEvalStep] using hbool i
        | lincomb a idx₁ b idx₂ =>
            dsimp only [fourierPcEvalStep]
            have hget : ∀ idx, MvPolynomial.eval y (acc.getD idx 0) = 0 := fun idx => by
              by_cases hidx : idx < acc.length
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
                exact hacc _ (List.getElem_mem hidx)
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hidx),
                  Option.getD_none, map_zero]
            simp only [map_add, Algebra.smul_def, map_mul, hget, mul_zero, add_zero]
        | mulVar idx v =>
            dsimp only [fourierPcEvalStep]
            have hget : MvPolynomial.eval y (acc.getD idx 0) = 0 := by
              by_cases hidx : idx < acc.length
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx, Option.getD_some]
                exact hacc _ (List.getElem_mem hidx)
              · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hidx),
                  Option.getD_none, map_zero]
            rw [map_mul, hget, mul_zero]

/-- Unconditional soundness of `FourierPCProof` over any nontrivial commutative ring `R`. -/
theorem fourierPC_sound {R : Type} [CommRing R] [Nontrivial R] {m : Nat}
    {axioms : List (MvPolynomial (Fin m) R)} (π : FourierPCProof R axioms)
    (y : Fin m → R) (hax : ∀ f ∈ axioms, MvPolynomial.eval y f = 0)
    (hbool : ∀ i : Fin m, y i ^ 2 - 1 = 0) : False := by
  have hmem : (1 : MvPolynomial (Fin m) R) ∈ fourierPcLines axioms π.steps :=
    List.mem_of_getLast? π.last_one
  have hev := fourierPcLinesAux_sound axioms y hax hbool π.steps [] (fun _ h => nomatch h) 1 hmem
  rw [map_one] at hev
  exact one_ne_zero hev

/-- Unconditional CNF soundness of `FourierPCProof` over any field `F` with `(2 : F) ≠ 0`. -/
theorem fourierPC_cnf_sound {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n : Nat} {cnf : CNF n}
    (π : FourierPCProof F (cnf.map (fourierClausePoly F))) : cnf.Unsatisfiable := by
  intro α
  by_contra hne
  have hsat : cnf.eval α = true := Bool.eq_true_of_not_eq_false hne
  apply fourierPC_sound π (fourierAssign F α)
  · intro f hf
    rcases List.mem_map.mp hf with ⟨c, hc, rfl⟩
    have hc_ev : c.eval α = true := by
      simp only [CNF.eval, List.all_eq_true] at hsat
      exact hsat c hc
    rw [← boolToFourierHom_clausePoly h2, eval_boolToFourierHom h2, eval_clausePoly, hc_ev]
    simp
  · intro i
    dsimp only [fourierAssign]
    cases α i <;> simp

-- Shared list / foldl helpers for degree-preserving proof compilers.
private theorem foldl_max_ge (xs : List Nat) (a : Nat) : a ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => exact Nat.le_refl a
  | cons x rest ih => exact le_trans (le_max_left a x) (ih (max a x))

private theorem foldl_max_mem {xs : List Nat} {x a : Nat} (hx : x ∈ xs) : x ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => cases hx
  | cons y rest ih =>
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact le_trans (le_max_right a x) (foldl_max_ge rest (max a x))
      · exact ih hrest

private theorem foldl_max_all_le (xs : List Nat) {M a : Nat} (ha : a ≤ M)
    (h : ∀ x ∈ xs, x ≤ M) : xs.foldl max a ≤ M := by
  induction xs generalizing a with
  | nil => exact ha
  | cons x rest ih =>
      exact ih (max_le ha (h x List.mem_cons_self)) (fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem pc_line_deg_le {R : Type} [CommRing R] {m : Nat}
    {axioms : List (MvPolynomial (Fin m) R)} (π : PCProof R axioms)
    {p : MvPolynomial (Fin m) R} (hp : p ∈ pcLines axioms π.steps) :
    polyDeg p ≤ π.deg :=
  foldl_max_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)

private theorem fourierPC_line_deg_le {R : Type} [CommRing R] {m : Nat}
    {axioms : List (MvPolynomial (Fin m) R)} (π : FourierPCProof R axioms)
    {p : MvPolynomial (Fin m) R} (hp : p ∈ fourierPcLines axioms π.steps) :
    polyDeg p ≤ π.deg :=
  foldl_max_mem (List.mem_map.mpr ⟨p, hp, rfl⟩)

private theorem fourierPcLinesAux_append {R : Type} [CommRing R] {m : Nat}
    (axioms acc : List (MvPolynomial (Fin m) R)) (s₁ s₂ : List (FourierPCStep R m)) :
    fourierPcLinesAux axioms acc (s₁ ++ s₂) =
      fourierPcLinesAux axioms (fourierPcLinesAux axioms acc s₁) s₂ := by
  induction s₁ generalizing acc with
  | nil => rfl
  | cons a as ih => exact ih _

private theorem fourierPcLinesAux_prefix_mem {R : Type} [CommRing R] {m : Nat}
    (axioms acc : List (MvPolynomial (Fin m) R)) (s : List (FourierPCStep R m)) :
    ∀ q ∈ acc, q ∈ fourierPcLinesAux axioms acc s := by
  induction s generalizing acc with
  | nil => intro q hq; exact hq
  | cons a as ih => intro q hq; exact ih _ q (List.mem_append_left _ hq)

private theorem fourierPcLinesAux_length {R : Type} [CommRing R] {m : Nat}
    (axioms acc : List (MvPolynomial (Fin m) R)) (s : List (FourierPCStep R m)) :
    (fourierPcLinesAux axioms acc s).length = acc.length + s.length := by
  induction s generalizing acc with
  | nil => simp [fourierPcLinesAux]
  | cons a as ih =>
      dsimp only [fourierPcLinesAux]
      rw [ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem fourierPcLinesAux_getD_lt {R : Type} [CommRing R] {m : Nat}
    (axioms acc : List (MvPolynomial (Fin m) R)) (s : List (FourierPCStep R m))
    (j : Nat) (hj : j < acc.length) :
    (fourierPcLinesAux axioms acc s).getD j 0 = acc.getD j 0 := by
  induction s generalizing acc with
  | nil => rfl
  | cons a as ih =>
      dsimp only [fourierPcLinesAux]
      have hj' : j < (acc ++ [fourierPcEvalStep axioms acc a]).length := by simp; omega
      rw [ih _ hj', List.getD_eq_getElem?_getD, List.getElem?_append_left hj,
        ← List.getD_eq_getElem?_getD]

private theorem polyDeg_mul_X_le_of_nonzero {F : Type} [Field F] {m : Nat}
    (v : Fin m) (p : MvPolynomial (Fin m) F) :
    polyDeg (MvPolynomial.X v * p) = if p = 0 then 0 else polyDeg p + 1 := by
  by_cases hp : p = 0
  · subst hp; simp [polyDeg]
  · simp only [hp, ↓reduceIte]
    apply le_antisymm
    · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
      have hx := polyDeg_X_le (R := F) v
      dsimp only [polyDeg] at hx ⊢
      omega
    · have hp_ne : p.support.Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro he; exact hp (MvPolynomial.support_eq_empty.mp he)
      obtain ⟨mStar, hmStar, hmdeg⟩ := Finset.exists_mem_eq_sup p.support hp_ne
        (fun s : Fin m →₀ Nat => s.sum fun _ e => e)
      have hmem : mStar + Finsupp.single v 1 ∈ (MvPolynomial.X v * p).support := by
        rw [MvPolynomial.mem_support_iff, mul_comm, MvPolynomial.coeff_mul_X]
        exact MvPolynomial.mem_support_iff.mp hmStar
      dsimp only [polyDeg, MvPolynomial.totalDegree]
      rw [hmdeg]
      have hsum : (mStar + Finsupp.single v 1).sum (fun _ e => e) =
          (mStar.sum fun _ e => e) + 1 := by
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl]
      rw [← hsum]
      exact Finset.le_sup (f := fun s : Fin m →₀ Nat => s.sum fun _ e => e) hmem

private theorem pcLinesAux_length {R : Type} [CommRing R] {m : Nat}
    (axioms acc : List (MvPolynomial (Fin m) R)) (s : List (PCStep R m)) :
    (pcLinesAux axioms acc s).length = acc.length + s.length := by
  induction s generalizing acc with
  | nil => simp [pcLinesAux]
  | cons a as ih =>
      dsimp only [pcLinesAux]
      rw [ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem list_getD_append_singleton_last {α : Type} (d : α) (xs : List α) (x : α) :
    (xs ++ [x]).getD xs.length d = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

private theorem list_getD_append_left {α : Type} (d : α) (xs ys : List α) {k : Nat}
    (hk : k < xs.length) : (xs ++ ys).getD k d = xs.getD k d := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hk, ← List.getD_eq_getElem?_getD]

/-- **Constructive Degree-Preserving Compiler `PC_F → FourierPC_F` (`pc_to_fourierPC_deg_le`):**
Over any field `F` with `(2 : F) ≠ 0`, every `PCProof F axioms` compiles to a
`FourierPCProof F (axioms.map (boolToFourierHom F m))` of degree at most `π.deg`. -/
theorem pc_to_fourierPC_deg_le {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {m : Nat}
    {axioms : List (MvPolynomial (Fin m) F)} (π : PCProof F axioms) :
    ∃ π' : FourierPCProof F (axioms.map (boolToFourierHom F m)), π'.deg ≤ π.deg := by
  let fAx := axioms.map (boolToFourierHom F m)
  let D := π.deg
  have hsim : ∀ (ss : List (PCStep F m))
      (origAcc : List (MvPolynomial (Fin m) F))
      (fAcc : List (MvPolynomial (Fin m) F))
      (idxMap : List Nat),
      idxMap.length = origAcc.length →
      (∀ i < origAcc.length, idxMap.getD i 0 < fAcc.length ∧
        fAcc.getD (idxMap.getD i 0) 0 = boolToFourierHom F m (origAcc.getD i 0)) →
      (∀ p ∈ pcLinesAux axioms origAcc ss, polyDeg p ≤ D) →
      (∀ q ∈ fAcc, polyDeg q ≤ D) →
      ∃ out : List (FourierPCStep F m) × List Nat,
        let fOut := fourierPcLinesAux fAx fAcc out.1
        out.2.length = (pcLinesAux axioms origAcc ss).length ∧
        (∀ i < (pcLinesAux axioms origAcc ss).length,
          out.2.getD i 0 < fOut.length ∧
          fOut.getD (out.2.getD i 0) 0 =
            boolToFourierHom F m ((pcLinesAux axioms origAcc ss).getD i 0)) ∧
        (∀ q ∈ fOut, polyDeg q ≤ D) := by
    intro ss
    induction ss with
    | nil =>
        intro origAcc fAcc idxMap hlen hinv _ hfdeg
        exact ⟨([], idxMap), hlen, hinv, hfdeg⟩
    | cons s rest ih =>
        intro origAcc fAcc idxMap hlen hinv hodeg hfdeg
        let p_new := pcEvalStep axioms origAcc s
        let origAcc' := origAcc ++ [p_new]
        have hp_mem : p_new ∈ pcLinesAux axioms origAcc (s :: rest) :=
          pcLinesAux_prefix_mem axioms origAcc' rest p_new (by simp [origAcc'])
        have hp_deg : polyDeg p_new ≤ D := hodeg p_new hp_mem
        have hstep_sim : ∃ (chunk : List (FourierPCStep F m)) (newIdx : Nat),
            let fAcc' := fourierPcLinesAux fAx fAcc chunk
            newIdx < fAcc'.length ∧
            fAcc'.getD newIdx 0 = boolToFourierHom F m p_new ∧
            (∀ q ∈ fAcc', polyDeg q ≤ D) := by
          cases s with
          | axiomStep j =>
              refine ⟨[.axiomStep j], fAcc.length, ?_, ?_, ?_⟩
              · simp [fourierPcLinesAux]
              · simp only [fourierPcLinesAux, list_getD_append_singleton_last, fourierPcEvalStep,
                  p_new, pcEvalStep, fAx]
                by_cases hj : j < axioms.length
                · rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                    List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some,
                    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
                · rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                    List.getElem?_eq_none (Nat.le_of_not_lt hj), Option.map_none, Option.getD_none,
                    List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj),
                    Option.getD_none, map_zero]
              · intro q hq
                simp only [fourierPcLinesAux, List.mem_append, List.mem_singleton] at hq
                rcases hq with hq0 | rfl
                · exact hfdeg q hq0
                · have heq : fourierPcEvalStep fAx fAcc (.axiomStep j) =
                      boolToFourierHom F m p_new := by
                    simp only [fourierPcEvalStep, p_new, pcEvalStep, fAx]
                    by_cases hj : j < axioms.length
                    · rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                        List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some,
                        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
                    · rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                        List.getElem?_eq_none (Nat.le_of_not_lt hj), Option.map_none,
                        Option.getD_none, List.getD_eq_getElem?_getD,
                        List.getElem?_eq_none (Nat.le_of_not_lt hj), Option.getD_none, map_zero]
                  rw [heq, polyDeg_boolToFourierHom h2]
                  exact hp_deg
          | boolStep i =>
              let s1 : FourierPCStep F m := .fourierBoolStep i
              let s2 : FourierPCStep F m := .lincomb ((4 : F)⁻¹) fAcc.length 0 fAcc.length
              have hdeg2 : polyDeg (MvPolynomial.X i ^ 2 - 1 : MvPolynomial (Fin m) F) ≤ D := by
                have h4 : (4 : F) ≠ 0 := by
                  have h4eq : (4 : F) = 2 * 2 := by norm_num
                  rw [h4eq]; exact mul_ne_zero h2 h2
                have hdeg_ax : polyDeg (MvPolynomial.X i ^ 2 - MvPolynomial.X i :
                    MvPolynomial (Fin m) F) ≤ D := hp_deg
                have hdeg_f := polyDeg_boolToFourierHom h2
                  (MvPolynomial.X i ^ 2 - MvPolynomial.X i : MvPolynomial (Fin m) F)
                rw [boolToFourierHom_boolAx h2 i] at hdeg_f
                have hsmul : polyDeg (((4 : F)⁻¹) • (MvPolynomial.X i ^ 2 - 1 :
                    MvPolynomial (Fin m) F)) =
                    polyDeg (MvPolynomial.X i ^ 2 - 1 : MvPolynomial (Fin m) F) := by
                  have hsupp : (((4 : F)⁻¹) • (MvPolynomial.X i ^ 2 - 1 :
                      MvPolynomial (Fin m) F)).support =
                      (MvPolynomial.X i ^ 2 - 1 : MvPolynomial (Fin m) F).support := by
                    ext μ
                    simp [MvPolynomial.mem_support_iff, inv_ne_zero h4]
                  dsimp only [polyDeg, MvPolynomial.totalDegree]
                  rw [hsupp]
                omega
              refine ⟨[s1, s2], fAcc.length + 1, ?_, ?_, ?_⟩
              · simp [fourierPcLinesAux]
              · simp only [fourierPcLinesAux]
                have hlen1 : (fAcc ++ [fourierPcEvalStep fAx fAcc s1]).length = fAcc.length + 1 := by
                  simp
                rw [← hlen1, list_getD_append_singleton_last]
                simp only [s2, s1, fourierPcEvalStep, list_getD_append_singleton_last, zero_smul,
                  add_zero, p_new, pcEvalStep, boolToFourierHom_boolAx h2 i]
              · intro q hq
                simp only [fourierPcLinesAux, List.mem_append, List.mem_singleton] at hq
                rcases hq with (hq0 | rfl) | rfl
                · exact hfdeg q hq0
                · exact hdeg2
                · simp only [s2, s1, fourierPcEvalStep, list_getD_append_singleton_last, zero_smul,
                    add_zero, ← boolToFourierHom_boolAx h2 i, polyDeg_boolToFourierHom h2]
                  exact hp_deg
          | lincomb a idx₁ b idx₂ =>
              let j₁ := if idx₁ < origAcc.length then idxMap.getD idx₁ 0 else fAcc.length
              let j₂ := if idx₂ < origAcc.length then idxMap.getD idx₂ 0 else fAcc.length
              have hval : ∀ idx, fAcc.getD (if idx < origAcc.length then idxMap.getD idx 0
                  else fAcc.length) 0 = boolToFourierHom F m (origAcc.getD idx 0) := by
                intro idx
                by_cases hi : idx < origAcc.length
                · simp only [hi, ↓reduceIte]
                  exact (hinv idx hi).2
                · simp only [hi, ↓reduceIte]
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_refl _),
                    Option.getD_none, List.getD_eq_getElem?_getD,
                    List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none, map_zero]
              refine ⟨[.lincomb a j₁ b j₂], fAcc.length, ?_, ?_, ?_⟩
              · simp [fourierPcLinesAux]
              · simp only [fourierPcLinesAux, list_getD_append_singleton_last, fourierPcEvalStep,
                  j₁, j₂, hval, p_new, pcEvalStep, map_add, map_smul]
              · intro q hq
                simp only [fourierPcLinesAux, List.mem_append, List.mem_singleton] at hq
                rcases hq with hq0 | rfl
                · exact hfdeg q hq0
                · have heq : fourierPcEvalStep fAx fAcc (.lincomb a j₁ b j₂) =
                      boolToFourierHom F m p_new := by
                    simp only [fourierPcEvalStep, j₁, j₂, hval, p_new, pcEvalStep, map_add,
                      map_smul]
                  rw [heq, polyDeg_boolToFourierHom h2]
                  exact hp_deg
          | mulVar idx v =>
              by_cases hi : idx < origAcc.length
              · let j := idxMap.getD idx 0
                have hj_lt : j < fAcc.length := (hinv idx hi).1
                have hj_val : fAcc.getD j 0 = boolToFourierHom F m (origAcc.getD idx 0) :=
                  (hinv idx hi).2
                let s1 : FourierPCStep F m := .mulVar j v
                let s2 : FourierPCStep F m := .lincomb (2⁻¹ : F) j (-(2⁻¹ : F)) fAcc.length
                have hdeg_s1 : polyDeg (MvPolynomial.X v * fAcc.getD j 0) ≤ D := by
                  rw [hj_val, polyDeg_mul_X_le_of_nonzero]
                  by_cases h0 : origAcc.getD idx 0 = 0
                  · rw [h0, map_zero]; simp
                  · have hne : boolToFourierHom F m (origAcc.getD idx 0) ≠ 0 := by
                      intro hfz
                      have := congrArg (fourierToBoolHom F m) hfz
                      rw [fourierToBoolHom_comp_boolToFourierHom h2, map_zero] at this
                      exact h0 this
                    simp only [hne, ↓reduceIte, polyDeg_boolToFourierHom h2]
                    have hmul_deg := polyDeg_mul_X_le_of_nonzero v (origAcc.getD idx 0)
                    simp only [h0, ↓reduceIte] at hmul_deg
                    have hp' : polyDeg (MvPolynomial.X v * origAcc.getD idx 0) ≤ D := hp_deg
                    omega
                have hlin_eq : (2⁻¹ : F) • fAcc.getD j 0 +
                    (-(2⁻¹ : F)) • (MvPolynomial.X v * fAcc.getD j 0) =
                    boolToFourierHom F m (MvPolynomial.X v * origAcc.getD idx 0) := by
                  rw [hj_val, map_mul, boolToFourierHom_X, MvPolynomial.smul_eq_C_mul,
                    MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul]
                  simp only [map_neg]
                  ring
                refine ⟨[s1, s2], fAcc.length + 1, ?_, ?_, ?_⟩
                · simp [fourierPcLinesAux]
                · simp only [fourierPcLinesAux]
                  have hlen1 : (fAcc ++ [fourierPcEvalStep fAx fAcc s1]).length =
                      fAcc.length + 1 := by simp
                  rw [← hlen1, list_getD_append_singleton_last]
                  simp only [s2, fourierPcEvalStep, list_getD_append_left 0 fAcc _ hj_lt,
                    list_getD_append_singleton_last, s1, hlin_eq, p_new, pcEvalStep]
                · intro q hq
                  simp only [fourierPcLinesAux, List.mem_append, List.mem_singleton] at hq
                  rcases hq with (hq0 | rfl) | rfl
                  · exact hfdeg q hq0
                  · exact hdeg_s1
                  · simp only [s2, fourierPcEvalStep, list_getD_append_left 0 fAcc _ hj_lt,
                      list_getD_append_singleton_last, s1, hlin_eq, polyDeg_boolToFourierHom h2]
                    exact hp_deg
              · refine ⟨[.lincomb 0 fAcc.length 0 fAcc.length], fAcc.length, ?_, ?_, ?_⟩
                · simp [fourierPcLinesAux]
                · simp only [fourierPcLinesAux, list_getD_append_singleton_last, fourierPcEvalStep,
                    zero_smul, add_zero, p_new, pcEvalStep]
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
                    Option.getD_none, mul_zero, map_zero]
                · intro q hq
                  simp only [fourierPcLinesAux, List.mem_append, List.mem_singleton] at hq
                  rcases hq with hq0 | rfl
                  · exact hfdeg q hq0
                  · simp [fourierPcEvalStep, polyDeg]
        obtain ⟨chunk, newIdx, hnew_lt, hnew_val, hdeg'⟩ := hstep_sim
        let fAcc' := fourierPcLinesAux fAx fAcc chunk
        let idxMap' := idxMap ++ [newIdx]
        have hlen' : idxMap'.length = origAcc'.length := by simp [idxMap', origAcc', hlen]
        have hinv' : ∀ i < origAcc'.length, idxMap'.getD i 0 < fAcc'.length ∧
            fAcc'.getD (idxMap'.getD i 0) 0 = boolToFourierHom F m (origAcc'.getD i 0) := by
          intro i hi
          rw [List.length_append, List.length_singleton] at hi
          by_cases hilt : i < origAcc.length
          · have h1 := hinv i hilt
            have hi_m : i < idxMap.length := by omega
            rw [list_getD_append_left 0 idxMap [newIdx] hi_m,
              list_getD_append_left 0 origAcc [p_new] hilt]
            refine ⟨by dsimp only [fAcc']; rw [fourierPcLinesAux_length]; omega, ?_⟩
            dsimp only [fAcc']
            rw [fourierPcLinesAux_getD_lt fAx fAcc chunk _ h1.1, h1.2]
          · have heq : i = origAcc.length := by omega
            subst heq
            rw [← hlen, list_getD_append_singleton_last, hlen, list_getD_append_singleton_last]
            exact ⟨hnew_lt, hnew_val⟩
        obtain ⟨⟨restOut, outMap⟩, hout_len, hout_inv, hout_deg⟩ :=
          ih origAcc' fAcc' idxMap' hlen' hinv' hodeg hdeg'
        refine ⟨(chunk ++ restOut, outMap), ?_, ?_, ?_⟩
        · simpa [origAcc', pcLinesAux] using hout_len
        · simpa [fAcc', origAcc', fourierPcLinesAux_append, pcLinesAux] using hout_inv
        · simpa [fAcc', fourierPcLinesAux_append] using hout_deg
  obtain ⟨⟨steps', outMap⟩, hout_len, hout_inv, hout_deg⟩ :=
    hsim π.steps [] [] [] rfl (fun _ h => nomatch h) (fun p hp => pc_line_deg_le π hp)
      (fun _ h => nomatch h)
  have hne_orig : pcLines axioms π.steps ≠ [] := by
    intro h; have hlast := π.last_one; rw [h] at hlast; cases hlast
  have hpos_orig : 0 < (pcLines axioms π.steps).length := List.length_pos_of_ne_nil hne_orig
  have hlast_orig : (pcLines axioms π.steps).getD ((pcLines axioms π.steps).length - 1) 0 = 1 := by
    have hlast := π.last_one
    rw [List.getD_eq_getElem?_getD, ← List.getLast?_eq_getElem?, hlast]
    rfl
  obtain ⟨_, hlast_val⟩ := hout_inv ((pcLines axioms π.steps).length - 1)
    (by change _ < (pcLines axioms π.steps).length; omega)
  change (fourierPcLines fAx steps').getD (outMap.getD ((pcLines axioms π.steps).length - 1) 0) 0 =
    boolToFourierHom F m ((pcLines axioms π.steps).getD ((pcLines axioms π.steps).length - 1) 0)
    at hlast_val
  rw [hlast_orig, map_one] at hlast_val
  let jOne := outMap.getD ((pcLines axioms π.steps).length - 1) 0
  let finalSteps := steps' ++ [.lincomb 1 jOne 0 jOne]
  have hfinal_lines : fourierPcLines fAx finalSteps =
      fourierPcLines fAx steps' ++ [1] := by
    dsimp only [fourierPcLines, finalSteps]
    rw [fourierPcLinesAux_append]
    simp only [fourierPcLinesAux, fourierPcEvalStep, zero_smul, add_zero, one_smul]
    change fourierPcLinesAux fAx [] steps' ++ [(fourierPcLines fAx steps').getD jOne 0] = _
    rw [hlast_val]
  have hlast_one : (fourierPcLines fAx finalSteps).getLast? = some 1 := by
    rw [hfinal_lines, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl
  refine ⟨⟨finalSteps, hlast_one⟩, ?_⟩
  dsimp only [FourierPCProof.deg]
  apply foldl_max_all_le _ (Nat.zero_le D)
  intro d hd
  rcases List.mem_map.mp hd with ⟨q, hq, rfl⟩
  rw [hfinal_lines, List.mem_append, List.mem_singleton] at hq
  rcases hq with hq' | rfl
  · exact hout_deg q hq'
  · simp [polyDeg]

/-- **Constructive Degree-Preserving Compiler `FourierPC_F → PC_F` (`fourierPC_to_pc_deg_le`):**
Over any field `F` with `(2 : F) ≠ 0`, every `FourierPCProof F (axioms.map (boolToFourierHom F m))`
compiles to a `PCProof F axioms` of degree at most `π.deg`. -/
theorem fourierPC_to_pc_deg_le {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {m : Nat}
    {axioms : List (MvPolynomial (Fin m) F)}
    (π : FourierPCProof F (axioms.map (boolToFourierHom F m))) :
    ∃ π' : PCProof F axioms, π'.deg ≤ π.deg := by
  let fAx := axioms.map (boolToFourierHom F m)
  let D := π.deg
  have hsim : ∀ (ss : List (FourierPCStep F m))
      (fAcc : List (MvPolynomial (Fin m) F))
      (pAcc : List (MvPolynomial (Fin m) F))
      (idxMap : List Nat),
      idxMap.length = fAcc.length →
      (∀ i < fAcc.length, idxMap.getD i 0 < pAcc.length ∧
        pAcc.getD (idxMap.getD i 0) 0 = fourierToBoolHom F m (fAcc.getD i 0)) →
      (∀ p ∈ fourierPcLinesAux fAx fAcc ss, polyDeg p ≤ D) →
      (∀ q ∈ pAcc, polyDeg q ≤ D) →
      ∃ out : List (PCStep F m) × List Nat,
        let pOut := pcLinesAux axioms pAcc out.1
        out.2.length = (fourierPcLinesAux fAx fAcc ss).length ∧
        (∀ i < (fourierPcLinesAux fAx fAcc ss).length,
          out.2.getD i 0 < pOut.length ∧
          pOut.getD (out.2.getD i 0) 0 =
            fourierToBoolHom F m ((fourierPcLinesAux fAx fAcc ss).getD i 0)) ∧
        (∀ q ∈ pOut, polyDeg q ≤ D) := by
    intro ss
    induction ss with
    | nil =>
        intro fAcc pAcc idxMap hlen hinv _ hpdeg
        exact ⟨([], idxMap), hlen, hinv, hpdeg⟩
    | cons s rest ih =>
        intro fAcc pAcc idxMap hlen hinv hfdeg hpdeg
        let p_new := fourierPcEvalStep fAx fAcc s
        let fAcc' := fAcc ++ [p_new]
        have hp_mem : p_new ∈ fourierPcLinesAux fAx fAcc (s :: rest) :=
          fourierPcLinesAux_prefix_mem fAx fAcc' rest p_new (by simp [fAcc'])
        have hp_deg : polyDeg p_new ≤ D := hfdeg p_new hp_mem
        have hstep_sim : ∃ (chunk : List (PCStep F m)) (newIdx : Nat),
            let pAcc' := pcLinesAux axioms pAcc chunk
            newIdx < pAcc'.length ∧
            pAcc'.getD newIdx 0 = fourierToBoolHom F m p_new ∧
            (∀ q ∈ pAcc', polyDeg q ≤ D) := by
          cases s with
          | axiomStep j =>
              refine ⟨[.axiomStep j], pAcc.length, ?_, ?_, ?_⟩
              · simp [pcLinesAux]
              · simp only [pcLinesAux, list_getD_append_singleton_last, pcEvalStep, p_new,
                  fourierPcEvalStep, fAx]
                by_cases hj : j < axioms.length
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
                    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
                    Option.map_some, Option.getD_some,
                    fourierToBoolHom_comp_boolToFourierHom h2]
                · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj),
                    Option.getD_none, List.getD_eq_getElem?_getD, List.getElem?_map,
                    List.getElem?_eq_none (Nat.le_of_not_lt hj), Option.map_none,
                    Option.getD_none, map_zero]
              · intro q hq
                simp only [pcLinesAux, List.mem_append, List.mem_singleton] at hq
                rcases hq with hq0 | rfl
                · exact hpdeg q hq0
                · have heq : pcEvalStep axioms pAcc (.axiomStep j) =
                      fourierToBoolHom F m p_new := by
                    simp only [pcEvalStep, p_new, fourierPcEvalStep, fAx]
                    by_cases hj : j < axioms.length
                    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
                        List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
                        Option.map_some, Option.getD_some,
                        fourierToBoolHom_comp_boolToFourierHom h2]
                    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj),
                        Option.getD_none, List.getD_eq_getElem?_getD, List.getElem?_map,
                        List.getElem?_eq_none (Nat.le_of_not_lt hj), Option.map_none,
                        Option.getD_none, map_zero]
                  rw [heq, polyDeg_fourierToBoolHom h2]
                  exact hp_deg
          | fourierBoolStep i =>
              let s1 : PCStep F m := .boolStep i
              let s2 : PCStep F m := .lincomb (4 : F) pAcc.length 0 pAcc.length
              have hdeg2 : polyDeg (MvPolynomial.X i ^ 2 - MvPolynomial.X i :
                  MvPolynomial (Fin m) F) ≤ D := by
                have h4 : (4 : F) ≠ 0 := by
                  have h4eq : (4 : F) = 2 * 2 := by norm_num
                  rw [h4eq]; exact mul_ne_zero h2 h2
                have hdeg_f := polyDeg_fourierToBoolHom h2
                  (MvPolynomial.X i ^ 2 - 1 : MvPolynomial (Fin m) F)
                rw [fourierToBoolHom_fourierAx F i] at hdeg_f
                have hsmul : polyDeg ((4 : F) • (MvPolynomial.X i ^ 2 - MvPolynomial.X i :
                    MvPolynomial (Fin m) F)) =
                    polyDeg (MvPolynomial.X i ^ 2 - MvPolynomial.X i : MvPolynomial (Fin m) F) := by
                  have hsupp : ((4 : F) • (MvPolynomial.X i ^ 2 - MvPolynomial.X i :
                      MvPolynomial (Fin m) F)).support =
                      (MvPolynomial.X i ^ 2 - MvPolynomial.X i : MvPolynomial (Fin m) F).support := by
                    ext μ
                    simp [MvPolynomial.mem_support_iff, h4]
                  dsimp only [polyDeg, MvPolynomial.totalDegree]
                  rw [hsupp]
                have hax : polyDeg (MvPolynomial.X i ^ 2 - 1 : MvPolynomial (Fin m) F) ≤ D := hp_deg
                omega
              refine ⟨[s1, s2], pAcc.length + 1, ?_, ?_, ?_⟩
              · simp [pcLinesAux]
              · simp only [pcLinesAux]
                have hlen1 : (pAcc ++ [pcEvalStep axioms pAcc s1]).length = pAcc.length + 1 := by
                  simp
                rw [← hlen1, list_getD_append_singleton_last]
                simp only [s2, s1, pcEvalStep, list_getD_append_singleton_last, zero_smul, add_zero,
                  p_new, fourierPcEvalStep, fourierToBoolHom_fourierAx F i]
              · intro q hq
                simp only [pcLinesAux, List.mem_append, List.mem_singleton] at hq
                rcases hq with (hq0 | rfl) | rfl
                · exact hpdeg q hq0
                · exact hdeg2
                · simp only [s2, s1, pcEvalStep, list_getD_append_singleton_last, zero_smul,
                    add_zero, ← fourierToBoolHom_fourierAx F i, polyDeg_fourierToBoolHom h2]
                  exact hp_deg
          | lincomb a idx₁ b idx₂ =>
              let j₁ := if idx₁ < fAcc.length then idxMap.getD idx₁ 0 else pAcc.length
              let j₂ := if idx₂ < fAcc.length then idxMap.getD idx₂ 0 else pAcc.length
              have hval : ∀ idx, pAcc.getD (if idx < fAcc.length then idxMap.getD idx 0
                  else pAcc.length) 0 = fourierToBoolHom F m (fAcc.getD idx 0) := by
                intro idx
                by_cases hi : idx < fAcc.length
                · simp only [hi, ↓reduceIte]
                  exact (hinv idx hi).2
                · simp only [hi, ↓reduceIte]
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_refl _),
                    Option.getD_none, List.getD_eq_getElem?_getD,
                    List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none, map_zero]
              refine ⟨[.lincomb a j₁ b j₂], pAcc.length, ?_, ?_, ?_⟩
              · simp [pcLinesAux]
              · simp only [pcLinesAux, list_getD_append_singleton_last, pcEvalStep, j₁, j₂, hval,
                  p_new, fourierPcEvalStep, map_add, map_smul]
              · intro q hq
                simp only [pcLinesAux, List.mem_append, List.mem_singleton] at hq
                rcases hq with hq0 | rfl
                · exact hpdeg q hq0
                · have heq : pcEvalStep axioms pAcc (.lincomb a j₁ b j₂) =
                      fourierToBoolHom F m p_new := by
                    simp only [pcEvalStep, j₁, j₂, hval, p_new, fourierPcEvalStep, map_add,
                      map_smul]
                  rw [heq, polyDeg_fourierToBoolHom h2]
                  exact hp_deg
          | mulVar idx v =>
              by_cases hi : idx < fAcc.length
              · let j := idxMap.getD idx 0
                have hj_lt : j < pAcc.length := (hinv idx hi).1
                have hj_val : pAcc.getD j 0 = fourierToBoolHom F m (fAcc.getD idx 0) :=
                  (hinv idx hi).2
                let s1 : PCStep F m := .mulVar j v
                let s2 : PCStep F m := .lincomb (1 : F) j (-(2 : F)) pAcc.length
                have hdeg_s1 : polyDeg (MvPolynomial.X v * pAcc.getD j 0) ≤ D := by
                  rw [hj_val, polyDeg_mul_X_le_of_nonzero]
                  by_cases h0 : fAcc.getD idx 0 = 0
                  · rw [h0, map_zero]; simp
                  · have hne : fourierToBoolHom F m (fAcc.getD idx 0) ≠ 0 := by
                      intro hfz
                      have := congrArg (boolToFourierHom F m) hfz
                      rw [boolToFourierHom_comp_fourierToBoolHom h2, map_zero] at this
                      exact h0 this
                    simp only [hne, ↓reduceIte, polyDeg_fourierToBoolHom h2]
                    have hmul_deg := polyDeg_mul_X_le_of_nonzero v (fAcc.getD idx 0)
                    simp only [h0, ↓reduceIte] at hmul_deg
                    have hp' : polyDeg (MvPolynomial.X v * fAcc.getD idx 0) ≤ D := hp_deg
                    omega
                have hlin_eq : (1 : F) • pAcc.getD j 0 +
                    (-(2 : F)) • (MvPolynomial.X v * pAcc.getD j 0) =
                    fourierToBoolHom F m (MvPolynomial.X v * fAcc.getD idx 0) := by
                  rw [hj_val, map_mul, fourierToBoolHom_X, one_smul, MvPolynomial.smul_eq_C_mul,
                    MvPolynomial.smul_eq_C_mul]
                  simp only [map_neg]
                  ring
                refine ⟨[s1, s2], pAcc.length + 1, ?_, ?_, ?_⟩
                · simp [pcLinesAux]
                · simp only [pcLinesAux]
                  have hlen1 : (pAcc ++ [pcEvalStep axioms pAcc s1]).length = pAcc.length + 1 := by
                    simp
                  rw [← hlen1, list_getD_append_singleton_last]
                  simp only [s2, pcEvalStep, list_getD_append_left 0 pAcc _ hj_lt,
                    list_getD_append_singleton_last, s1, hlin_eq, p_new, fourierPcEvalStep]
                · intro q hq
                  simp only [pcLinesAux, List.mem_append, List.mem_singleton] at hq
                  rcases hq with (hq0 | rfl) | rfl
                  · exact hpdeg q hq0
                  · exact hdeg_s1
                  · simp only [s2, pcEvalStep, list_getD_append_left 0 pAcc _ hj_lt,
                      list_getD_append_singleton_last, s1, hlin_eq, polyDeg_fourierToBoolHom h2]
                    exact hp_deg
              · refine ⟨[.lincomb 0 pAcc.length 0 pAcc.length], pAcc.length, ?_, ?_, ?_⟩
                · simp [pcLinesAux]
                · simp only [pcLinesAux, list_getD_append_singleton_last, pcEvalStep, zero_smul,
                    add_zero, p_new, fourierPcEvalStep]
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
                    Option.getD_none, mul_zero, map_zero]
                · intro q hq
                  simp only [pcLinesAux, List.mem_append, List.mem_singleton] at hq
                  rcases hq with hq0 | rfl
                  · exact hpdeg q hq0
                  · simp [pcEvalStep, polyDeg]
        obtain ⟨chunk, newIdx, hnew_lt, hnew_val, hdeg'⟩ := hstep_sim
        let pAcc' := pcLinesAux axioms pAcc chunk
        let idxMap' := idxMap ++ [newIdx]
        have hlen' : idxMap'.length = fAcc'.length := by simp [idxMap', fAcc', hlen]
        have hinv' : ∀ i < fAcc'.length, idxMap'.getD i 0 < pAcc'.length ∧
            pAcc'.getD (idxMap'.getD i 0) 0 = fourierToBoolHom F m (fAcc'.getD i 0) := by
          intro i hi
          rw [List.length_append, List.length_singleton] at hi
          by_cases hilt : i < fAcc.length
          · have h1 := hinv i hilt
            have hi_m : i < idxMap.length := by omega
            rw [list_getD_append_left 0 idxMap [newIdx] hi_m,
              list_getD_append_left 0 fAcc [p_new] hilt]
            refine ⟨by dsimp only [pAcc']; rw [pcLinesAux_length]; omega, ?_⟩
            dsimp only [pAcc']
            rw [pcLinesAux_getD_lt axioms pAcc chunk _ h1.1, h1.2]
          · have heq : i = fAcc.length := by omega
            subst heq
            rw [← hlen, list_getD_append_singleton_last, hlen, list_getD_append_singleton_last]
            exact ⟨hnew_lt, hnew_val⟩
        obtain ⟨⟨restOut, outMap⟩, hout_len, hout_inv, hout_deg⟩ :=
          ih fAcc' pAcc' idxMap' hlen' hinv' hfdeg hdeg'
        refine ⟨(chunk ++ restOut, outMap), ?_, ?_, ?_⟩
        · simpa [fAcc', fourierPcLinesAux] using hout_len
        · simpa [pAcc', fAcc', pcLinesAux_append, fourierPcLinesAux] using hout_inv
        · simpa [pAcc', pcLinesAux_append] using hout_deg
  obtain ⟨⟨steps', outMap⟩, hout_len, hout_inv, hout_deg⟩ :=
    hsim π.steps [] [] [] rfl (fun _ h => nomatch h) (fun p hp => fourierPC_line_deg_le π hp)
      (fun _ h => nomatch h)
  have hne_f : fourierPcLines fAx π.steps ≠ [] := by
    intro h; have hlast := π.last_one; rw [h] at hlast; cases hlast
  have hpos_f : 0 < (fourierPcLines fAx π.steps).length := List.length_pos_of_ne_nil hne_f
  have hlast_f : (fourierPcLines fAx π.steps).getD ((fourierPcLines fAx π.steps).length - 1) 0 = 1 := by
    have hlast := π.last_one
    rw [List.getD_eq_getElem?_getD, ← List.getLast?_eq_getElem?, hlast]
    rfl
  obtain ⟨_, hlast_val⟩ := hout_inv ((fourierPcLines fAx π.steps).length - 1)
    (by change _ < (fourierPcLines fAx π.steps).length; omega)
  change (pcLines axioms steps').getD (outMap.getD ((fourierPcLines fAx π.steps).length - 1) 0) 0 =
    fourierToBoolHom F m
      ((fourierPcLines fAx π.steps).getD ((fourierPcLines fAx π.steps).length - 1) 0) at hlast_val
  rw [hlast_f, map_one] at hlast_val
  let jOne := outMap.getD ((fourierPcLines fAx π.steps).length - 1) 0
  let finalSteps := steps' ++ [.lincomb 1 jOne 0 jOne]
  have hfinal_lines : pcLines axioms finalSteps = pcLines axioms steps' ++ [1] := by
    dsimp only [pcLines, finalSteps]
    rw [pcLinesAux_append]
    simp only [pcLinesAux, pcEvalStep, zero_smul, add_zero, one_smul]
    change pcLinesAux axioms [] steps' ++ [(pcLines axioms steps').getD jOne 0] = _
    rw [hlast_val]
  have hlast_one : (pcLines axioms finalSteps).getLast? = some 1 := by
    rw [hfinal_lines, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl
  refine ⟨⟨finalSteps, hlast_one⟩, ?_⟩
  dsimp only [PCProof.deg]
  apply foldl_max_all_le _ (Nat.zero_le D)
  intro d hd
  rcases List.mem_map.mp hd with ⟨q, hq, rfl⟩
  rw [hfinal_lines, List.mem_append, List.mem_singleton] at hq
  rcases hq with hq' | rfl
  · exact hout_deg q hq'
  · simp [polyDeg]

/-- **Exact Degree Equivalence Between `{0, 1}` `PC_F` and `{±1}` `FourierPC_F`
(`pc_degree_eq_fourierPC_degree`):**
Over every field `F` with `(2 : F) ≠ 0`, an axiom system `axioms` admits a `PCProof F` of degree
`≤ d` if and only if `axioms.map (boolToFourierHom F m)` admits a `FourierPCProof F` of degree
`≤ d`. -/
theorem pc_degree_eq_fourierPC_degree {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {m : Nat}
    (axioms : List (MvPolynomial (Fin m) F)) (d : Nat) :
    (∃ π : PCProof F axioms, π.deg ≤ d) ↔
    (∃ π' : FourierPCProof F (axioms.map (boolToFourierHom F m)), π'.deg ≤ d) := by
  constructor
  · rintro ⟨π, hπ⟩
    obtain ⟨π', hdeg⟩ := pc_to_fourierPC_deg_le h2 π
    exact ⟨π', le_trans hdeg hπ⟩
  · rintro ⟨π', hπ'⟩
    obtain ⟨π, hdeg⟩ := fourierPC_to_pc_deg_le h2 π'
    exact ⟨π, le_trans hdeg hπ'⟩

/-- CNF specialization of `pc_degree_eq_fourierPC_degree`: `PC_F` on `cnf.map (clausePoly F)` and
`FourierPC_F` on `cnf.map (fourierClausePoly F)` have identical refutation degrees whenever
`(2 : F) ≠ 0`. -/
theorem pc_cnf_degree_eq_fourierPC_degree {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n : Nat}
    (cnf : CNF n) (d : Nat) :
    (∃ π : PCProof F (cnf.map (clausePoly F)), π.deg ≤ d) ↔
    (∃ π' : FourierPCProof F (cnf.map (fourierClausePoly F)), π'.deg ≤ d) := by
  have hmap : (cnf.map (clausePoly F)).map (boolToFourierHom F n) =
      cnf.map (fourierClausePoly F) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro c _
    exact boolToFourierHom_clausePoly h2 c
  rw [← hmap]
  exact pc_degree_eq_fourierPC_degree h2 (cnf.map (clausePoly F)) d

end FourierPC

/-! ## Section 4: XOR-Lifting Degree Pullback & Exact Monomial-Size Expansion -/

section XORPullbackAndMonomialExpansion

/-- Specialization homomorphism `Fin (2 * n) → MvPolynomial (Fin n) R` setting `x_{L, v} ↦ X v` and
`x_{R, v} ↦ 0` (so `x_{L, v} ⊕ x_{R, v} = x_v`). -/
noncomputable def xorSpecZeroHom (R : Type) [CommRing R] (n : Nat) :
    MvPolynomial (Fin (2 * n)) R →ₐ[R] MvPolynomial (Fin n) R :=
  MvPolynomial.aeval fun u => if xorSide u then 0 else MvPolynomial.X (xorPairOf u)

/-- Action of `xorSpecZeroHom` on left variables `xorL v`. -/
@[simp] theorem xorSpecZeroHom_xorL (R : Type) [CommRing R] {n : Nat} (v : Fin n) :
    xorSpecZeroHom R n (MvPolynomial.X (xorL v)) = MvPolynomial.X v := by
  simp [xorSpecZeroHom]

/-- Action of `xorSpecZeroHom` on right variables `xorR v`. -/
@[simp] theorem xorSpecZeroHom_xorR (R : Type) [CommRing R] {n : Nat} (v : Fin n) :
    xorSpecZeroHom R n (MvPolynomial.X (xorR v)) = 0 := by
  simp [xorSpecZeroHom]

/-- `xorSpecZeroHom` never increases total degree. -/
theorem polyDeg_xorSpecZeroHom_le (R : Type) [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin (2 * n)) R) :
    polyDeg (xorSpecZeroHom R n p) ≤ polyDeg p := by
  let r : Fin (2 * n) → MvPolynomial (Fin n) R :=
    fun u => if xorSide u then 0 else MvPolynomial.X (xorPairOf u)
  have heq : xorSpecZeroHom R n = MvPolynomial.bind₁ r := by
    apply MvPolynomial.algHom_ext
    intro u; simp [xorSpecZeroHom, r]
  rw [heq]
  refine le_trans (polyDeg_bind₁_le r p) ?_
  have hsup : (Finset.univ.sup fun u : Fin (2 * n) => polyDeg (r u)) ≤ 1 := by
    apply Finset.sup_le
    intro u _
    dsimp only [r]
    split_ifs
    · simp [polyDeg]
    · exact polyDeg_X_le _
  calc polyDeg p * (Finset.univ.sup fun u => polyDeg (r u)) ≤ polyDeg p * 1 :=
        Nat.mul_le_mul_left _ hsup
    _ = polyDeg p := Nat.mul_one _

/-- Every clause `d ∈ xorSubstClause c` maps under `xorSpecZeroHom` to either `0` or
`clausePoly R c`. -/
theorem xorSpecZeroHom_xorSubstClause (R : Type) [CommRing R] {n : Nat}
    {c : Clause n} {d : Clause (2 * n)} (hd : d ∈ xorSubstClause c) :
    xorSpecZeroHom R n (clausePoly R d) = 0 ∨
      xorSpecZeroHom R n (clausePoly R d) = clausePoly R c := by
  induction c generalizing d with
  | nil =>
      simp only [xorSubstClause, List.mem_singleton] at hd
      subst hd
      right; simp [clausePoly]
  | cons l ls ih =>
      simp only [xorSubstClause, List.mem_append, List.mem_map] at hd
      rcases hd with ⟨d', hd', rfl⟩ | ⟨d', hd', rfl⟩
      · rcases ih hd' with h0 | hEq
        · left
          simp only [clausePoly, List.map_cons, List.prod_cons, map_mul] at h0 ⊢
          rw [h0, mul_zero, mul_zero]
        · cases hs : l.sign
          · left
            simp only [clausePoly, List.map_cons, List.prod_cons, map_mul, litPoly,
              Bool.false_eq_true, ↓reduceIte, xorSpecZeroHom_xorR, mul_zero, zero_mul]
          · right
            simp only [clausePoly, List.map_cons, List.prod_cons, map_mul, litPoly, hs, ↓reduceIte,
              map_sub, map_one, xorSpecZeroHom_xorL, xorSpecZeroHom_xorR, sub_zero,
              one_mul] at hEq ⊢
            rw [hEq]
      · rcases ih hd' with h0 | hEq
        · left
          simp only [clausePoly, List.map_cons, List.prod_cons, map_mul] at h0 ⊢
          rw [h0, mul_zero, mul_zero]
        · cases hs : l.sign
          · right
            simp only [clausePoly, List.map_cons, List.prod_cons, map_mul, litPoly, hs,
              Bool.false_eq_true, Bool.not_false, ↓reduceIte, map_sub, map_one,
              xorSpecZeroHom_xorL, xorSpecZeroHom_xorR, sub_zero, one_mul] at hEq ⊢
            rw [hEq]
          · left
            simp only [clausePoly, List.map_cons, List.prod_cons, map_mul, litPoly,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte, xorSpecZeroHom_xorR, mul_zero,
              zero_mul]

/-- **FLMNV XOR-Lifting `PC` Degree Pullback (`flmnv_xorSubst_pc_degree_pullback`):**
Over any commutative ring `R`, every `PCProof R ((xorSubstCNF cnf).map (clausePoly R))` compiles
to a `PCProof R (cnf.map (clausePoly R))` of degree at most `π.deg`. -/
theorem flmnv_xorSubst_pc_degree_pullback {R : Type} [CommRing R] {n : Nat} {cnf : CNF n}
    (π : PCProof R ((xorSubstCNF cnf).map (clausePoly R))) :
    ∃ π' : PCProof R (cnf.map (clausePoly R)), π'.deg ≤ π.deg := by
  let xs := xorSubstCNF cnf
  let axX := xs.map (clausePoly R)
  let ax0 := cnf.map (clausePoly R)
  let D := π.deg
  have hsim : ∀ (ss : List (PCStep R (2 * n)))
      (origAcc : List (MvPolynomial (Fin (2 * n)) R))
      (outAcc : List (MvPolynomial (Fin n) R))
      (idxMap : List Nat),
      idxMap.length = origAcc.length →
      (∀ i < origAcc.length, idxMap.getD i 0 < outAcc.length ∧
        outAcc.getD (idxMap.getD i 0) 0 = xorSpecZeroHom R n (origAcc.getD i 0)) →
      (∀ p ∈ pcLinesAux axX origAcc ss, polyDeg p ≤ D) →
      (∀ q ∈ outAcc, polyDeg q ≤ D) →
      ∃ out : List (PCStep R n) × List Nat,
        let pOut := pcLinesAux ax0 outAcc out.1
        out.2.length = (pcLinesAux axX origAcc ss).length ∧
        (∀ i < (pcLinesAux axX origAcc ss).length,
          out.2.getD i 0 < pOut.length ∧
          pOut.getD (out.2.getD i 0) 0 =
            xorSpecZeroHom R n ((pcLinesAux axX origAcc ss).getD i 0)) ∧
        (∀ q ∈ pOut, polyDeg q ≤ D) := by
    intro ss
    induction ss with
    | nil =>
        intro origAcc outAcc idxMap hlen hinv _ hodeg
        exact ⟨([], idxMap), hlen, hinv, hodeg⟩
    | cons s rest ih =>
        intro origAcc outAcc idxMap hlen hinv hxdeg hodeg
        let p_new := pcEvalStep axX origAcc s
        let origAcc' := origAcc ++ [p_new]
        have hp_mem : p_new ∈ pcLinesAux axX origAcc (s :: rest) :=
          pcLinesAux_prefix_mem axX origAcc' rest p_new (by simp [origAcc'])
        have hp_deg : polyDeg p_new ≤ D := hxdeg p_new hp_mem
        have hstep_sim : ∃ (step : PCStep R n),
            pcEvalStep ax0 outAcc step = xorSpecZeroHom R n p_new := by
          cases s with
          | axiomStep j =>
              by_cases hj : j < xs.length
              · have hget : axX.getD j 0 = clausePoly R (xs[j]'hj) := by
                  dsimp only [axX]
                  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj,
                    Option.map_some, Option.getD_some]
                have hd_mem : xs[j]'hj ∈ xorSubstCNF cnf := List.getElem_mem hj
                rcases List.mem_flatMap.mp hd_mem with ⟨c, hc_mem, hdc⟩
                rcases xorSpecZeroHom_xorSubstClause R hdc with h0 | hEq
                · refine ⟨.lincomb 0 outAcc.length 0 outAcc.length, ?_⟩
                  simp only [pcEvalStep, zero_smul, add_zero, p_new, hget, h0]
                · obtain ⟨k, hk, hck⟩ := List.mem_iff_getElem.mp hc_mem
                  refine ⟨.axiomStep k, ?_⟩
                  simp only [pcEvalStep, p_new, hget, hEq, ax0]
                  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk,
                    Option.map_some, Option.getD_some, hck]
              · refine ⟨.lincomb 0 outAcc.length 0 outAcc.length, ?_⟩
                simp only [pcEvalStep, zero_smul, add_zero, p_new, axX]
                rw [List.getD_eq_getElem?_getD, List.getElem?_map,
                  List.getElem?_eq_none (Nat.le_of_not_lt hj), Option.map_none, Option.getD_none,
                  map_zero]
          | boolStep u =>
              by_cases hs : xorSide u = true
              · refine ⟨.lincomb 0 outAcc.length 0 outAcc.length, ?_⟩
                simp [pcEvalStep, p_new, xorSpecZeroHom, hs]
              · refine ⟨.boolStep (xorPairOf u), ?_⟩
                simp [pcEvalStep, p_new, xorSpecZeroHom, hs]
          | lincomb a idx₁ b idx₂ =>
              let j₁ := if idx₁ < origAcc.length then idxMap.getD idx₁ 0 else outAcc.length
              let j₂ := if idx₂ < origAcc.length then idxMap.getD idx₂ 0 else outAcc.length
              have hval : ∀ idx, outAcc.getD (if idx < origAcc.length then idxMap.getD idx 0
                  else outAcc.length) 0 = xorSpecZeroHom R n (origAcc.getD idx 0) := by
                intro idx
                by_cases hi : idx < origAcc.length
                · simp only [hi, ↓reduceIte]; exact (hinv idx hi).2
                · simp only [hi, ↓reduceIte]
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_refl _),
                    Option.getD_none, List.getD_eq_getElem?_getD,
                    List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none, map_zero]
              refine ⟨.lincomb a j₁ b j₂, ?_⟩
              simp only [pcEvalStep, j₁, j₂, hval, p_new, map_add, map_smul]
          | mulVar idx u =>
              by_cases hi : idx < origAcc.length
              · by_cases hs : xorSide u = true
                · refine ⟨.lincomb 0 outAcc.length 0 outAcc.length, ?_⟩
                  simp [pcEvalStep, p_new, xorSpecZeroHom, hs]
                · refine ⟨.mulVar (idxMap.getD idx 0) (xorPairOf u), ?_⟩
                  simp only [pcEvalStep, p_new, (hinv idx hi).2, map_mul, xorSpecZeroHom,
                    MvPolynomial.aeval_X, hs, Bool.false_eq_true, ↓reduceIte]
              · refine ⟨.lincomb 0 outAcc.length 0 outAcc.length, ?_⟩
                simp only [pcEvalStep, zero_smul, add_zero, p_new]
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi),
                  Option.getD_none, mul_zero, map_zero]
        obtain ⟨st, hst⟩ := hstep_sim
        let outAcc' := outAcc ++ [pcEvalStep ax0 outAcc st]
        let idxMap' := idxMap ++ [outAcc.length]
        have hlen' : idxMap'.length = origAcc'.length := by simp [idxMap', origAcc', hlen]
        have hdeg' : ∀ q ∈ outAcc', polyDeg q ≤ D := by
          intro q hq
          rcases List.mem_append.mp hq with hq0 | hq1
          · exact hodeg q hq0
          · rw [List.mem_singleton] at hq1; subst hq1
            rw [hst]
            exact le_trans (polyDeg_xorSpecZeroHom_le R p_new) hp_deg
        have hinv' : ∀ i < origAcc'.length, idxMap'.getD i 0 < outAcc'.length ∧
            outAcc'.getD (idxMap'.getD i 0) 0 = xorSpecZeroHom R n (origAcc'.getD i 0) := by
          intro i hi
          rw [List.length_append, List.length_singleton] at hi
          by_cases hilt : i < origAcc.length
          · have h1 := hinv i hilt
            have hi_m : i < idxMap.length := by omega
            rw [list_getD_append_left 0 idxMap [outAcc.length] hi_m,
              list_getD_append_left 0 origAcc [p_new] hilt]
            refine ⟨by
                dsimp only [outAcc']
                rw [List.length_append, List.length_singleton]
                exact Nat.lt_succ_of_lt h1.1, ?_⟩
            dsimp only [outAcc']
            rw [list_getD_append_left 0 outAcc _ h1.1, h1.2]
          · have heq : i = origAcc.length := by omega
            subst heq
            rw [← hlen, list_getD_append_singleton_last, hlen, list_getD_append_singleton_last]
            refine ⟨by dsimp only [outAcc']; simp, ?_⟩
            rw [list_getD_append_singleton_last, hst]
        obtain ⟨⟨restOut, outMap⟩, hout_len, hout_inv, hout_deg⟩ :=
          ih origAcc' outAcc' idxMap' hlen' hinv' hxdeg hdeg'
        refine ⟨(st :: restOut, outMap), ?_, ?_, ?_⟩
        · simpa [origAcc', pcLinesAux] using hout_len
        · simpa [outAcc', origAcc', pcLinesAux] using hout_inv
        · simpa [outAcc', pcLinesAux] using hout_deg
  obtain ⟨⟨steps', outMap⟩, _, hout_inv, hout_deg⟩ :=
    hsim π.steps [] [] [] rfl (fun _ h => nomatch h) (fun p hp => pc_line_deg_le π hp)
      (fun _ h => nomatch h)
  have hne_orig : pcLines axX π.steps ≠ [] := by
    intro h; have hlast := π.last_one; rw [h] at hlast; cases hlast
  have hpos_orig : 0 < (pcLines axX π.steps).length := List.length_pos_of_ne_nil hne_orig
  have hlast_orig : (pcLines axX π.steps).getD ((pcLines axX π.steps).length - 1) 0 = 1 := by
    have hlast := π.last_one
    rw [List.getD_eq_getElem?_getD, ← List.getLast?_eq_getElem?, hlast]
    rfl
  obtain ⟨_, hlast_val⟩ := hout_inv ((pcLines axX π.steps).length - 1)
    (by change _ < (pcLines axX π.steps).length; omega)
  change (pcLines ax0 steps').getD (outMap.getD ((pcLines axX π.steps).length - 1) 0) 0 =
    xorSpecZeroHom R n ((pcLines axX π.steps).getD ((pcLines axX π.steps).length - 1) 0)
    at hlast_val
  rw [hlast_orig, map_one] at hlast_val
  let jOne := outMap.getD ((pcLines axX π.steps).length - 1) 0
  let finalSteps := steps' ++ [.lincomb 1 jOne 0 jOne]
  have hfinal_lines : pcLines ax0 finalSteps = pcLines ax0 steps' ++ [1] := by
    dsimp only [pcLines, finalSteps]
    rw [pcLinesAux_append]
    simp only [pcLinesAux, pcEvalStep, zero_smul, add_zero, one_smul]
    change pcLinesAux ax0 [] steps' ++ [(pcLines ax0 steps').getD jOne 0] = _
    rw [hlast_val]
  have hlast_one : (pcLines ax0 finalSteps).getLast? = some 1 := by
    rw [hfinal_lines, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
    rfl
  refine ⟨⟨finalSteps, hlast_one⟩, ?_⟩
  dsimp only [PCProof.deg]
  apply foldl_max_all_le _ (Nat.zero_le D)
  intro d hd
  rcases List.mem_map.mp hd with ⟨q, hq, rfl⟩
  rw [hfinal_lines, List.mem_append, List.mem_singleton] at hq
  rcases hq with hq' | rfl
  · exact hout_deg q hq'
  · simp [polyDeg]

/-- **FLMNV XOR-Lifting `PCR` Degree Pullback (`flmnv_xorSubst_pcr_degree_pullback`):**
Over any nontrivial commutative ring `R`, every `PCRProof R (xorSubstCNF cnf)` pulls back to a
`PCProof R (cnf.map (clausePoly R))` of degree at most `π.deg`. -/
theorem flmnv_xorSubst_pcr_degree_pullback {R : Type} [CommRing R] [Nontrivial R] {n : Nat}
    {cnf : CNF n} (π : PCRProof R (xorSubstCNF cnf)) :
    ∃ π' : PCProof R (cnf.map (clausePoly R)), π'.deg ≤ π.deg := by
  obtain ⟨π_pc, hdeg1, _⟩ := pcr_to_pc (fun _ : Fin (2 * n) => (0 : Fin 1)) π
  obtain ⟨π', hdeg2⟩ := flmnv_xorSubst_pc_degree_pullback π_pc
  exact ⟨π', le_trans hdeg2 hdeg1⟩

/-- **FLMNV XOR-Lifting `FourierPC` Degree Pullback (`flmnv_xorSubst_fourierPC_degree_pullback`):**
Over any field `F` with `(2 : F) ≠ 0`, every `FourierPCProof F ((xorSubstCNF cnf).map (fourierClausePoly F))`
pulls back to a `FourierPCProof F (cnf.map (fourierClausePoly F))` of degree at most `π.deg`. -/
theorem flmnv_xorSubst_fourierPC_degree_pullback {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n : Nat}
    {cnf : CNF n} (π : FourierPCProof F ((xorSubstCNF cnf).map (fourierClausePoly F))) :
    ∃ π' : FourierPCProof F (cnf.map (fourierClausePoly F)), π'.deg ≤ π.deg := by
  obtain ⟨π_pc, hdeg1⟩ := (pc_cnf_degree_eq_fourierPC_degree h2 (xorSubstCNF cnf) π.deg).mpr
    ⟨π, le_refl _⟩
  obtain ⟨π0, hdeg2⟩ := flmnv_xorSubst_pc_degree_pullback π_pc
  exact (pc_cnf_degree_eq_fourierPC_degree h2 cnf π.deg).mp ⟨π0, le_trans hdeg2 hdeg1⟩

/-- **FLMNV XOR-Lifting `AlgNS` Degree Pullback (`flmnv_xorSubst_algNS_degree_pullback`):**
Over any commutative ring `R`, every static Nullstellensatz refutation
`AlgNSRefutation R ((xorSubstCNF cnf).map (clausePoly R))` pulls back to an
`AlgNSRefutation R (cnf.map (clausePoly R))` of degree at most `π.deg`. -/
theorem flmnv_xorSubst_algNS_degree_pullback {R : Type} [CommRing R] {n : Nat} {cnf : CNF n}
    (π : AlgNSRefutation R ((xorSubstCNF cnf).map (clausePoly R))) :
    ∃ π' : AlgNSRefutation R (cnf.map (clausePoly R)), π'.deg ≤ π.deg := by
  let xs := xorSubstCNF cnf
  let axX := xs.map (clausePoly R)
  let ax0 := cnf.map (clausePoly R)
  have hpick : ∀ j : Fin axX.length,
      (xorSpecZeroHom R n axX[j.val] = 0) ∨
      ∃ k : Fin ax0.length, xorSpecZeroHom R n axX[j.val] = ax0[k.val] := by
    intro j
    have hj : j.val < xs.length := by
      simpa [axX] using j.isLt
    have hax_eq : axX[j.val] = clausePoly R (xs[j.val]'hj) := by
      simp [axX]
    rw [hax_eq]
    have hd_mem : xs[j.val]'hj ∈ xorSubstCNF cnf := List.getElem_mem hj
    rcases List.mem_flatMap.mp hd_mem with ⟨c, hc_mem, hdc⟩
    rcases xorSpecZeroHom_xorSubstClause R hdc with h0 | hEq
    · exact Or.inl h0
    · obtain ⟨k, hk, hck⟩ := List.mem_iff_getElem.mp hc_mem
      refine Or.inr ⟨⟨k, by simpa [ax0] using hk⟩, ?_⟩
      simp [ax0, hEq, hck]
  let targetOf (j : Fin axX.length) : Option (Fin ax0.length) :=
    if h0 : xorSpecZeroHom R n axX[j.val] = 0 then none
    else some ((hpick j).resolve_left h0).choose
  have htarget_spec : ∀ j : Fin axX.length, ∀ k : Fin ax0.length,
      targetOf j = some k → xorSpecZeroHom R n axX[j.val] = ax0[k.val] := by
    intro j k hk
    dsimp only [targetOf] at hk
    by_cases h0 : xorSpecZeroHom R n axX[j.val] = 0
    · simp [h0] at hk
    · simp only [h0, ↓reduceDIte, Option.some.injEq] at hk
      subst hk
      exact ((hpick j).resolve_left h0).choose_spec
  have htarget_none : ∀ j : Fin axX.length, targetOf j = none →
      xorSpecZeroHom R n axX[j.val] = 0 := by
    intro j hj
    dsimp only [targetOf] at hj
    by_cases h0 : xorSpecZeroHom R n axX[j.val] = 0
    · exact h0
    · simp [h0] at hj
  let pX (j : Fin axX.length) : MvPolynomial (Fin (2 * n)) R :=
    π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)
  let newAxPolys : List (MvPolynomial (Fin n) R) :=
    (List.finRange ax0.length).map fun k =>
      ∑ j : Fin axX.length, if targetOf j = some k then xorSpecZeroHom R n (pX j) else 0
  let newBoolPolys : Fin n → MvPolynomial (Fin n) R :=
    fun v => xorSpecZeroHom R n (π.boolPolys (xorL v))
  have hlen : newAxPolys.length = ax0.length := by simp [newAxPolys]
  have hsum_eq_one :
      (∑ k : Fin ax0.length,
        (newAxPolys[k.val]'(by rw [hlen]; exact k.isLt)) * ax0[k.val]) +
      (∑ v : Fin n, newBoolPolys v * (MvPolynomial.X v ^ 2 - MvPolynomial.X v)) = 1 := by
    have hmap := congrArg (xorSpecZeroHom R n) π.sum_eq_one
    rw [map_add, map_sum, map_sum, map_one] at hmap
    have h1 : (∑ k : Fin ax0.length,
        (newAxPolys[k.val]'(by rw [hlen]; exact k.isLt)) * ax0[k.val]) =
        ∑ j : Fin axX.length, xorSpecZeroHom R n (pX j * axX[j.val]) := by
      have hlhs : (∑ k : Fin ax0.length,
          (newAxPolys[k.val]'(by rw [hlen]; exact k.isLt)) * ax0[k.val]) =
          ∑ k : Fin ax0.length, ∑ j : Fin axX.length,
            (if targetOf j = some k then xorSpecZeroHom R n (pX j) else 0) * ax0[k.val] := by
        apply Finset.sum_congr rfl
        intro k _
        simp only [newAxPolys, List.getElem_map, List.getElem_finRange, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro j _
        rfl
      rw [hlhs, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_mul]
      cases ht : targetOf j with
      | none =>
          rw [htarget_none j ht, mul_zero]
          apply Finset.sum_eq_zero
          intro k _; simp
      | some k₀ =>
          rw [htarget_spec j k₀ ht]
          have : (∑ k : Fin ax0.length,
              (if some k₀ = some k then xorSpecZeroHom R n (pX j) else 0) * ax0[k.val]) =
              ∑ k : Fin ax0.length,
                if k = k₀ then xorSpecZeroHom R n (pX j) * ax0[k.val] else 0 := by
            apply Finset.sum_congr rfl
            intro k _
            by_cases hkk : k = k₀
            · subst hkk; simp
            · have hne : k₀ ≠ k := Ne.symm hkk
              simp [hkk, hne]
          rw [this, Finset.sum_ite_eq']
          simp
    have h2 : (∑ v : Fin n, newBoolPolys v * (MvPolynomial.X v ^ 2 - MvPolynomial.X v)) =
        ∑ u : Fin (2 * n), xorSpecZeroHom R n (π.boolPolys u *
          (MvPolynomial.X u ^ 2 - MvPolynomial.X u)) := by
      let equiv : Fin n ⊕ Fin n ≃ Fin (2 * n) :=
        { toFun := Sum.elim xorL xorR
          invFun := fun u => if xorSide u then Sum.inr (xorPairOf u) else Sum.inl (xorPairOf u)
          left_inv := fun x => by cases x <;> simp
          right_inv := fun u => by
            dsimp only
            split_ifs with hs
            · simpa [hs] using xor_reconstruct u
            · simpa [hs] using xor_reconstruct u }
      rw [← Equiv.sum_comp equiv, Fintype.sum_sum_type]
      have hr : (∑ v : Fin n, xorSpecZeroHom R n (π.boolPolys (equiv (Sum.inr v)) *
          (MvPolynomial.X (equiv (Sum.inr v)) ^ 2 - MvPolynomial.X (equiv (Sum.inr v))))) = 0 := by
        apply Finset.sum_eq_zero
        intro v _
        simp [equiv]
      rw [hr, add_zero]
      apply Finset.sum_congr rfl
      intro v _
      simp [equiv, newBoolPolys]
    rw [h1, h2]
    exact hmap
  refine ⟨⟨newAxPolys, hlen, newBoolPolys, hsum_eq_one⟩, ?_⟩
  dsimp only [AlgNSRefutation.deg]
  apply max_le
  · apply Finset.sup_le
    intro k _
    split_ifs with hzero
    · exact Nat.zero_le _
    · push Not at hzero
      have hne_ax : ax0[k.val] ≠ 0 := hzero.2
      have hpk_eq : (newAxPolys[k.val]'(by rw [hlen]; exact k.isLt)) =
          ∑ j : Fin axX.length, if targetOf j = some k then xorSpecZeroHom R n (pX j) else 0 := by
        simp [newAxPolys]
      have hdeg_pk : polyDeg (newAxPolys[k.val]'(by rw [hlen]; exact k.isLt)) +
          polyDeg ax0[k.val] ≤ π.deg := by
        rw [hpk_eq]
        have hsum_ne : (∑ j : Fin axX.length,
            if targetOf j = some k then xorSpecZeroHom R n (pX j) else 0) ≠ 0 := by
          simpa [hpk_eq] using hzero.1
        have hdeg_le := polyDeg_sum_le (Finset.univ : Finset (Fin axX.length))
          (fun j => if targetOf j = some k then xorSpecZeroHom R n (pX j) else 0)
        have hsup_le : ((Finset.univ : Finset (Fin axX.length)).sup fun j =>
            polyDeg (if targetOf j = some k then xorSpecZeroHom R n (pX j) else 0)) +
            polyDeg ax0[k.val] ≤ π.deg := by
          have hex : ∃ j : Fin axX.length, targetOf j = some k ∧
              xorSpecZeroHom R n (pX j) ≠ 0 := by
            by_contra hall
            push Not at hall
            apply hsum_ne
            apply Finset.sum_eq_zero
            intro j _
            split_ifs with ht
            · exact hall j ht
            · rfl
          obtain ⟨j₀, hj₀, hnz₀⟩ := hex
          have hsub : ∀ j ∈ (Finset.univ : Finset (Fin axX.length)),
              polyDeg (if targetOf j = some k then xorSpecZeroHom R n (pX j) else 0) +
                polyDeg ax0[k.val] ≤ π.deg := by
            intro j _
            have h0deg : polyDeg (0 : MvPolynomial (Fin n) R) = 0 := by simp [polyDeg]
            have hle_j₀ : polyDeg (pX j₀) + polyDeg axX[j₀.val] ≤ π.deg := by
              have hp0 : pX j₀ ≠ 0 := fun h => hnz₀ (by rw [h, map_zero])
              have hax0_ne : axX[j₀.val] ≠ 0 := fun h => hne_ax (by
                rw [← htarget_spec j₀ k hj₀, h, map_zero])
              have h1 : (if pX j₀ = 0 ∨ axX[j₀.val] = 0 then 0
                  else polyDeg (pX j₀) + polyDeg axX[j₀.val]) ≤ π.deg :=
                le_trans (Finset.le_sup (f := fun j : Fin axX.length =>
                  if pX j = 0 ∨ axX[j.val] = 0 then 0
                  else polyDeg (pX j) + polyDeg axX[j.val]) (Finset.mem_univ j₀))
                  (le_max_left _ _)
              simpa [hp0, hax0_ne] using h1
            have hax_deg0 : polyDeg ax0[k.val] ≤ polyDeg axX[j₀.val] := by
              rw [← htarget_spec j₀ k hj₀]
              exact polyDeg_xorSpecZeroHom_le R _
            split_ifs with ht
            · by_cases hpx0 : pX j = 0
              · rw [hpx0, map_zero, h0deg]; omega
              · have hax_ne : axX[j.val] ≠ 0 := fun h => hne_ax (by
                  rw [← htarget_spec j k ht, h, map_zero])
                have hle_j : polyDeg (pX j) + polyDeg axX[j.val] ≤ π.deg := by
                  have h1 : (if pX j = 0 ∨ axX[j.val] = 0 then 0
                      else polyDeg (pX j) + polyDeg axX[j.val]) ≤ π.deg :=
                    le_trans (Finset.le_sup (f := fun j : Fin axX.length =>
                      if pX j = 0 ∨ axX[j.val] = 0 then 0
                      else polyDeg (pX j) + polyDeg axX[j.val]) (Finset.mem_univ j))
                      (le_max_left _ _)
                  simpa [hpx0, hax_ne] using h1
                have hp_deg := polyDeg_xorSpecZeroHom_le R (pX j)
                have hax_deg : polyDeg ax0[k.val] ≤ polyDeg axX[j.val] := by
                  rw [← htarget_spec j k ht]
                  exact polyDeg_xorSpecZeroHom_le R _
                omega
            · rw [h0deg]; omega
          have hfin_ne : (Finset.univ : Finset (Fin axX.length)).Nonempty := ⟨j₀, Finset.mem_univ j₀⟩
          obtain ⟨jStar, hjStar, hEqSup⟩ := Finset.exists_mem_eq_sup _ hfin_ne
            (fun j : Fin axX.length =>
              polyDeg (if targetOf j = some k then xorSpecZeroHom R n (pX j) else 0))
          rw [hEqSup]
          exact hsub jStar hjStar
        exact le_trans (Nat.add_le_add_right hdeg_le _) hsup_le
      exact hdeg_pk
  · apply Finset.sup_le
    intro v _
    split_ifs with hzero
    · exact Nat.zero_le _
    · have hne : π.boolPolys (xorL v) ≠ 0 := fun h => hzero (by simp [newBoolPolys, h])
      have hle : polyDeg (π.boolPolys (xorL v)) + 2 ≤ π.deg := by
        have h1 : (if π.boolPolys (xorL v) = 0 then 0
            else polyDeg (π.boolPolys (xorL v)) + 2) ≤ π.deg :=
          le_trans (Finset.le_sup (f := fun u : Fin (2 * n) =>
            if π.boolPolys u = 0 then 0 else polyDeg (π.boolPolys u) + 2)
            (Finset.mem_univ (xorL v))) (le_max_right _ _)
        simpa [hne] using h1
      have hdeg := polyDeg_xorSpecZeroHom_le R (π.boolPolys (xorL v))
      exact le_trans (Nat.add_le_add_right hdeg 2) hle

/-- **FLMNV XOR-Lifting Degree Lower-Bound Transfer (`flmnv_xor_lifting_degree_lb`):**
Over any field `F` with `(2 : F) ≠ 0`, any degree lower bound `D` on `PC_F` refutations of `cnf`
transfers identically to `PC_F`, `PCR_F`, and `{±1}` `FourierPC_F` refutations of
`xorSubstCNF cnf`. -/
theorem flmnv_xor_lifting_degree_lb {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n D : Nat}
    (cnf : CNF n)
    (hLB : ∀ π : PCProof F (cnf.map (clausePoly F)), D ≤ π.deg) :
    (∀ π : PCProof F ((xorSubstCNF cnf).map (clausePoly F)), D ≤ π.deg) ∧
    (∀ π : PCRProof F (xorSubstCNF cnf), D ≤ π.deg) ∧
    (∀ π : FourierPCProof F ((xorSubstCNF cnf).map (fourierClausePoly F)), D ≤ π.deg) := by
  refine ⟨?_, ?_, ?_⟩
  · intro π
    obtain ⟨π', hdeg⟩ := flmnv_xorSubst_pc_degree_pullback π
    exact le_trans (hLB π') hdeg
  · intro π
    obtain ⟨π', hdeg⟩ := flmnv_xorSubst_pcr_degree_pullback π
    exact le_trans (hLB π') hdeg
  · intro π
    obtain ⟨π', hdeg⟩ := flmnv_xorSubst_fourierPC_degree_pullback h2 π
    obtain ⟨π_pc, hdeg_pc⟩ := (pc_cnf_degree_eq_fourierPC_degree h2 cnf π'.deg).mpr ⟨π', le_refl _⟩
    exact le_trans (hLB π_pc) (le_trans hdeg_pc hdeg)

/-- Indicator exponent vector `1_T : Fin m →₀ Nat` for a finite variable subset `T : Finset (Fin m)`. -/
noncomputable def finsetIndicator {m : Nat} (T : Finset (Fin m)) : Fin m →₀ Nat :=
  ∑ i ∈ T, Finsupp.single i 1

/-- Coordinate evaluation of `finsetIndicator T`: `1` if `i ∈ T`, `0` otherwise. -/
theorem finsetIndicator_apply {m : Nat} (T : Finset (Fin m)) (i : Fin m) :
    finsetIndicator T i = if i ∈ T then 1 else 0 := by
  dsimp only [finsetIndicator]
  rw [Finsupp.finsetSum_apply]
  have h : (∑ j ∈ T, Finsupp.single j (1 : Nat) i) = ∑ j ∈ T, if j = i then 1 else 0 := by
    apply Finset.sum_congr rfl
    intro j _
    simp [Finsupp.single_apply]
  rw [h, Finset.sum_ite_eq']

/-- Injectivity of `finsetIndicator`. -/
theorem finsetIndicator_injective {m : Nat} : Function.Injective (@finsetIndicator m) := by
  intro S T h
  ext i
  have hi := congrArg (fun f : Fin m →₀ Nat => f i) h
  rw [finsetIndicator_apply, finsetIndicator_apply] at hi
  by_cases hS : i ∈ S <;> by_cases hT : i ∈ T <;> simp_all

/-- Expansion of `∏ i ∈ S, (1 + a • X i)` as a sum of distinct multilinear monomials indexed by
`T ∈ S.powerset`. -/
theorem prod_one_add_smul_X_eq_sum {R : Type} [CommRing R] {m : Nat}
    (a : R) (S : Finset (Fin m)) :
    (∏ i ∈ S, (1 + a • MvPolynomial.X i : MvPolynomial (Fin m) R)) =
      ∑ T ∈ S.powerset, MvPolynomial.monomial (finsetIndicator T) (a ^ T.card) := by
  induction S using Finset.induction with
  | empty =>
      simp [finsetIndicator]
  | @insert x t hx ih =>
      rw [Finset.prod_insert hx, ih, Finset.powerset_insert, Finset.sum_union, add_mul, one_mul,
        Finset.mul_sum, Finset.sum_image]
      · congr 1
        apply Finset.sum_congr rfl
        intro T hT
        have hxT : x ∉ T := fun h => hx (Finset.mem_powerset.mp hT h)
        dsimp only [finsetIndicator]
        rw [Finset.card_insert_of_notMem hxT, pow_succ', Finset.sum_insert hxT,
          MvPolynomial.smul_eq_C_mul, MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one,
          MvPolynomial.monomial_mul_monomial]
      · intro T₁ hT₁ T₂ hT₂ heq
        have hx1 : x ∉ T₁ := fun h => hx (Finset.mem_powerset.mp hT₁ h)
        have hx2 : x ∉ T₂ := fun h => hx (Finset.mem_powerset.mp hT₂ h)
        ext y
        by_cases hy : y = x
        · subst hy; simp [hx1, hx2]
        · have hmem : y ∈ insert x T₁ ↔ y ∈ insert x T₂ := by rw [heq]
          simpa [hy] using hmem
      · rw [Finset.disjoint_left]
        intro A hA hAim
        rcases Finset.mem_image.mp hAim with ⟨B, _, rfl⟩
        exact hx (Finset.mem_powerset.mp hA (Finset.mem_insert_self x B))

/-- **Exact `2 ^ |S|` Monomial-Size Expansion Lemma (`polySize_prod_one_add_smul_X`):**
Over any commutative ring `R`, if `a ^ k ≠ 0` for every `k : Nat`, then
`∏ i ∈ S, (1 + a • X i)` has **exact** monomial support size `2 ^ S.card`. -/
theorem polySize_prod_one_add_smul_X {R : Type} [CommRing R] {m : Nat}
    {a : R} (ha : ∀ k : Nat, a ^ k ≠ 0) (S : Finset (Fin m)) :
    polySize (∏ i ∈ S, (1 + a • MvPolynomial.X i : MvPolynomial (Fin m) R)) = 2 ^ S.card := by
  rw [prod_one_add_smul_X_eq_sum]
  have hsupp : (∑ T ∈ S.powerset,
      MvPolynomial.monomial (finsetIndicator T) (a ^ T.card)).support =
      S.powerset.image finsetIndicator := by
    ext μ
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum, Finset.mem_image]
    have hcoeff : ∀ T ∈ S.powerset,
        (MvPolynomial.monomial (finsetIndicator T) (a ^ T.card)).coeff μ =
          if finsetIndicator T = μ then a ^ T.card else 0 := fun T _ => by
      rw [MvPolynomial.coeff_monomial]
    rw [Finset.sum_congr rfl hcoeff]
    constructor
    · intro hne
      by_contra hno
      push Not at hno
      apply hne
      apply Finset.sum_eq_zero
      intro T hT
      simp [hno T hT]
    · rintro ⟨T, hT, rfl⟩
      have hsingle : (∑ T' ∈ S.powerset,
          if finsetIndicator T' = finsetIndicator T then a ^ T'.card else 0) = a ^ T.card := by
        rw [Finset.sum_eq_single T]
        · simp
        · intro T' _ hne
          simp [finsetIndicator_injective.ne hne]
        · intro hnot; exact absurd hT hnot
      rw [hsingle]
      exact ha T.card
  dsimp only [polySize]
  rw [hsupp, Finset.card_image_of_injective _ finsetIndicator_injective, Finset.card_powerset]

/-- Multilinear `{±1}` Fourier monomial `∏ i ∈ S, Y_i` of degree `S.card`. -/
noncomputable def fourierMono (F : Type) [CommRing F] {m : Nat} (S : Finset (Fin m)) :
    MvPolynomial (Fin m) F :=
  ∏ i ∈ S, MvPolynomial.X i

/-- A single `{±1}` Fourier monomial `∏ i ∈ S, Y_i` has monomial size `1` in the `{±1}` basis. -/
theorem polySize_fourierMono {R : Type} [CommRing R] [Nontrivial R] {m : Nat}
    (S : Finset (Fin m)) :
    polySize (fourierMono R S) = 1 := by
  have heq : fourierMono R S = MvPolynomial.monomial (finsetIndicator S) (1 : R) := by
    dsimp only [fourierMono, finsetIndicator]
    induction S using Finset.induction with
    | empty => simp
    | @insert x t hx ih =>
        rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, one_mul]
  rw [heq]
  dsimp only [polySize]
  rw [MvPolynomial.support_monomial]
  simp

/-- **FLMNV Fourier-to-Boolean Monomial Expansion (`fourier_mono_bool_size_eq_two_pow`):**
Over any field `F` with `(2 : F) ≠ 0`, translating a single degree-`d` multilinear `{±1}` monomial
`∏ i ∈ S, Y_i` (`polySize = 1`) into `{0, 1}` Boolean coordinates expands it into **exactly**
`2 ^ S.card` nonzero Boolean monomials. -/
theorem fourier_mono_bool_size_eq_two_pow {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {m : Nat}
    (S : Finset (Fin m)) :
    polySize (fourierToBoolHom F m (fourierMono F S)) = 2 ^ S.card := by
  dsimp only [fourierMono]
  rw [map_prod]
  have hprod : (∏ i ∈ S, fourierToBoolHom F m (MvPolynomial.X i)) =
      ∏ i ∈ S, (1 + (-(2 : F)) • MvPolynomial.X i) := by
    apply Finset.prod_congr rfl
    intro i _
    rw [fourierToBoolHom_X, neg_smul, sub_eq_add_neg]
  rw [hprod]
  exact polySize_prod_one_add_smul_X (fun k => pow_ne_zero k (neg_ne_zero.mpr h2)) S

/-- XOR-block Fourier monomial `∏ v ∈ S, (Y_{L, v} · Y_{R, v})` corresponding to `∏ v ∈ S, Y_v`
under `xorFourierSubstHom`. -/
noncomputable def xorFourierMono (F : Type) [CommRing F] {n : Nat} (S : Finset (Fin n)) :
    MvPolynomial (Fin (2 * n)) F :=
  xorFourierSubstHom F n (fourierMono F S)

/-- **FLMNV XOR-Block Fourier-to-Boolean Expansion (`xor_fourier_mono_bool_size_eq_four_pow`):**
Over any field `F` with `(2 : F) ≠ 0`, a degree-`d` XOR-block Fourier monomial
`∏ v ∈ S, Y_{L, v} · Y_{R, v}` has monomial size `1` in `{±1}` yet expands into **exactly**
`2 ^ (2 * S.card)` nonzero Boolean `{0, 1}` monomials. -/
theorem xor_fourier_mono_bool_size_eq_four_pow {F : Type} [Field F] (h2 : (2 : F) ≠ 0) {n : Nat}
    (S : Finset (Fin n)) :
    polySize (xorFourierMono F S) = 1 ∧
    polySize (fourierToBoolHom F (2 * n) (xorFourierMono F S)) = 2 ^ (2 * S.card) := by
  let S2 : Finset (Fin (2 * n)) := S.image xorL ∪ S.image xorR
  have hdisj : Disjoint (S.image xorL) (S.image xorR) := by
    rw [Finset.disjoint_left]
    intro u hL hR
    rcases Finset.mem_image.mp hL with ⟨v₁, _, rfl⟩
    rcases Finset.mem_image.mp hR with ⟨v₂, _, hEq⟩
    exact xorL_ne_xorR v₁ v₂ hEq.symm
  have hcard : S2.card = 2 * S.card := by
    dsimp only [S2]
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ xorL_injective,
      Finset.card_image_of_injective _ xorR_injective]
    omega
  have heq : xorFourierMono F S = fourierMono F S2 := by
    dsimp only [xorFourierMono, fourierMono, S2]
    rw [map_prod, Finset.prod_union hdisj,
      Finset.prod_image (fun _ _ _ _ h => xorL_injective h),
      Finset.prod_image (fun _ _ _ _ h => xorR_injective h), ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro v _
    simp [xorFourierSubstHom]
  rw [heq]
  exact ⟨polySize_fourierMono S2, by rw [fourier_mono_bool_size_eq_two_pow h2 S2, hcard]⟩

/-- All-positive clause `⋁_{v ∈ vs} x_v` over a list of variables `vs : List (Fin n)`. -/
def posClause {n : Nat} (vs : List (Fin n)) : Clause n :=
  vs.map fun v => ⟨v, true⟩

/-- Over any nontrivial commutative ring `R`, the `PCR` encoding of `posClause vs` is a single
monomial (`polySize = 1`). -/
theorem posClause_pcr_size_eq_one {R : Type} [CommRing R] [Nontrivial R] {n : Nat}
    (vs : List (Fin n)) :
    polySize (pcrClausePoly R (posClause vs)) = 1 := by
  have hprod : ∀ (l : List (Fin (2 * n))),
      ∃ μ : Fin (2 * n) →₀ Nat,
        (l.map (MvPolynomial.X : Fin (2 * n) → MvPolynomial (Fin (2 * n)) R)).prod =
          MvPolynomial.monomial μ (1 : R) := by
    intro l
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons u us ih =>
        obtain ⟨μ, hμ⟩ := ih
        refine ⟨Finsupp.single u 1 + μ, ?_⟩
        rw [List.map_cons, List.prod_cons, hμ, MvPolynomial.X,
          MvPolynomial.monomial_mul_monomial, one_mul]
  dsimp only [pcrClausePoly, posClause]
  rw [List.map_map]
  have hfun : ((fun l : Lit n => MvPolynomial.X (pcrVar l.var (!l.sign))) ∘
      (fun v : Fin n => (⟨v, true⟩ : Lit n))) =
      (MvPolynomial.X : Fin (2 * n) → MvPolynomial (Fin (2 * n)) R) ∘
        (fun v => pcrVar v false) := rfl
  rw [hfun, ← List.map_map]
  obtain ⟨μ, hμ⟩ := hprod (vs.map fun v => pcrVar v false)
  rw [hμ]
  dsimp only [polySize]
  rw [MvPolynomial.support_monomial]
  simp

/-- **Exact `PCR` vs. `PC` Positive-Clause Monomial Blowup (`posClause_pc_size_eq_two_pow`):**
Over every nontrivial commutative ring `R`, for any duplicate-free list `vs : List (Fin n)`,
`clausePoly R (posClause vs) = ∏_{v ∈ vs} (1 - X_v)` has **exact** monomial size `2 ^ vs.length`
in `PC` (without twin variables), versus monomial size `1` in `PCR`. -/
theorem posClause_pc_size_eq_two_pow {R : Type} [CommRing R] [Nontrivial R] {n : Nat}
    {vs : List (Fin n)} (hnd : vs.Nodup) :
    polySize (clausePoly R (posClause vs)) = 2 ^ vs.length := by
  have hprod : clausePoly R (posClause vs) =
      ∏ v ∈ vs.toFinset, (1 + (-1 : R) • MvPolynomial.X v) := by
    dsimp only [clausePoly, posClause]
    rw [List.map_map]
    induction vs with
    | nil => simp
    | cons v rest ih =>
        rw [List.nodup_cons] at hnd
        rw [List.toFinset_cons, Finset.prod_insert (by simpa using hnd.1),
          List.map_cons, List.prod_cons, ih hnd.2]
        simp [litPoly, sub_eq_add_neg]
  rw [hprod, polySize_prod_one_add_smul_X _ vs.toFinset, List.toFinset_card_of_nodup hnd]
  intro k
  rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [← two_mul, pow_mul, neg_one_sq, one_pow]
    exact one_ne_zero
  · rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    exact neg_ne_zero.mpr one_ne_zero

end XORPullbackAndMonomialExpansion

end PNP.PCXORSubstitutionCore
