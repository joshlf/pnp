/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.IdealProofSystemCore
import PNP.IteratedMatrixMultCore
import PNP.LSTSetMultilinearImbalancedCore
import PNP.LSTConstantDepthConversionCore
import PNP.StraighteningAndConstantDepthIPSCore
import PNP.LSTSharpnessAndWitnessTheorem
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# `VNC⁰`-Computable Hitting-Set Generators & Constant-Depth Root Extraction (`Andrews '25`)

This module formalizes unconditional `VNC⁰`-computable algebraic hitting-set generators hitting
polynomial-size constant-depth algebraic circuits (`AC⁰_F`), following Robert Andrews,
*Algebraic Pseudorandomness in `VNC⁰`* (*CCC '25*, `doi:10.4230/LIPIcs.CCC.2025.15`), combined
with Nutan Limaye, Srikanth Srinivasan, and Sébastien Tavenas, *Superpolynomial Lower Bounds
Against Low-Depth Algebraic Circuits* (*J. ACM* 72(4), 2025, `doi:10.1145/3734215`):

1. **Arithmetic Formulas, `VNC⁰` Generators, and Small-Field Guard (`Section 1`):**
   - Defines fan-in-2 arithmetic formulas `ArithFormula R s` with syntactic `formulaSize` and
     `formulaDepth`, and constant-size-per-coordinate generators `VNC0Map R s n c` (`VNC⁰`).
   - Proves the multivariate nonvanishing / point-hitting theorem over every `[CharZero F]` (`ℚ`)
     and every finite field with `HasInvertibleUpTo F D` (`ZMod p` with `D < p`), contrasted with
     the explicit `𝔽₂` vanishing counterexample (`X 0 ^ 2 - X 0 ≠ 0` vanishes everywhere on
     `ZMod 2`, verified by `decide`).
2. **Gate-Defect `VNC⁰` Generator `circuitToVNC0Map` (`Section 2`):**
   - For any straight-line binary circuit `H : AlgCircuit F k` of `m` gates computing `h`, defines
     the explicit `VNC⁰` generator `circuitToVNC0Map H : VNC0Map F (k + m) (k + m + 1) 7`
     outputting `(x, δ_0(x, w), ..., δ_{m-1}(x, w), w_out)` where each gate defect
     `δ_j = w_j - op_j` has constant formula size `≤ 7` and depth `≤ 3`.
   - Proves the exact triangular polynomial automorphism `(x, δ) ↦ (x, W(x, δ))` with
     `W_out(x, 0) = H.toMvPoly`, showing `G_H.compose P = 0 ↔ P(x, δ, W_out(x, δ)) = 0`.
3. **Pure-Polynomial Lagrange–Bürmann Constant-Depth Root Extraction (`Section 3`):**
   - Proves the finite pure-polynomial Lagrange–Bürmann root-inversion identity modulo `⟨x⟩^{d+1}`
     over every field with `HasInvertibleUpTo F (2 * d)`:
     `∑_{j=1}^{2d} j⁻¹ [z^{j-1}](Φ(x, z)^j) ≡ hShift(x) (mod ⟨x⟩^{d+1})`.
   - Compiles the closed-form Lagrange–Bürmann extractor into a `ConstDepthAlgCircuit` with
     **constant additive product-depth overhead (`Δ + 15`, completely independent of `d`, `m`, `D`)**
     and polynomial wire size `poly(d, D, S)`.
4. **Unconditional Andrews (*CCC '25*) `VNC⁰` HSG for `AC⁰_F` (`Section 4`):**
   - Instantiates `circuitToVNC0Map` on the explicit polynomial-size binary `AlgCircuit` for
     `immPoly F n d` (`immAlgCircuit_exists`) and applies `lst_constant_depth_imm_superpoly_lb`
     to prove unconditionally that `circuitToVNC0Map H` hits every nonzero polynomial-size,
     polynomial-degree constant-depth algebraic circuit (`andrews25_unconditional_vnc0_hsg_hits_constDepth`,
     `andrews25_vnc0_hsg_hits_any_poly_constDepth`).
   - Also provides the conditional `VNC⁰` HSG transfer template for general classes (formulas, ABPs,
     `VP`) closed under root extraction.

## Prior-Art Credit

Non-overlapping neighbor formalizations:
- `https://github.com/cslib-community/cslib-frontier` (`HittingSet/ConstantDepth.lean`, formalizing
  constant-depth formula hitting sets rather than `VNC⁰` generators or Geometric `IPS`).
- `https://github.com/facebookresearch/atlas-lean` (`constant-depth-multilinear-ips-lower-bound.md`,
  informal roadmap with `0` `.lean` files).
-/

namespace PNP.VNC0HittingSetGeneratorCore

open scoped BigOperators
open PNP.IdealProofSystem
open PNP.IteratedMatrixMultCore
open PNP.LSTSetMultilinearImbalancedCore
open PNP.LSTConstantDepthConversionCore
open PNP.StraighteningAndConstantDepthIPSCore
open PNP.LSTSharpnessAndWitnessTheorem

/-! ## Section 1: Arithmetic Formulas, `VNC⁰` Maps, and Small-Field Guard -/

private theorem mv_totalDegree_X_le {R : Type} [CommRing R] {σ : Type} (i : σ) :
    (MvPolynomial.X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  classical
  by_cases h : Nontrivial R
  · exact (MvPolynomial.totalDegree_X i).le
  · let _ : Subsingleton R := not_nontrivial_iff_subsingleton.mp h
    rw [Subsingleton.elim (MvPolynomial.X i : MvPolynomial σ R) 0, MvPolynomial.totalDegree_zero]
    omega

private theorem mv_eval_aeval {R : Type} [CommRing R] {σ τ : Type}
    (a : τ → R) (f : σ → MvPolynomial τ R) (P : MvPolynomial σ R) :
    MvPolynomial.eval a (MvPolynomial.aeval f P) =
      MvPolynomial.eval (fun i => MvPolynomial.eval a (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

private theorem mv_aeval_aeval {R : Type} [CommRing R] {σ τ ρ : Type}
    (g : τ → MvPolynomial ρ R) (f : σ → MvPolynomial τ R) (P : MvPolynomial σ R) :
    MvPolynomial.aeval g (MvPolynomial.aeval f P) =
      MvPolynomial.aeval (fun i => MvPolynomial.aeval g (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

private theorem mv_coeff_zero {R : Type} [CommSemiring R] {σ : Type} (μ : σ →₀ Nat) :
    (0 : MvPolynomial σ R).coeff μ = 0 := by simp
private theorem mv_coeff_add {R : Type} [CommSemiring R] {σ : Type} (p q : MvPolynomial σ R) (μ : σ →₀ Nat) :
    (p + q).coeff μ = p.coeff μ + q.coeff μ := by simp [AddMonoidAlgebra.coeff_add]
private theorem mv_coeff_sub {R : Type} [CommRing R] {σ : Type} (p q : MvPolynomial σ R) (μ : σ →₀ Nat) :
    (p - q).coeff μ = p.coeff μ - q.coeff μ := by simp [AddMonoidAlgebra.coeff_sub]
private theorem mv_coeff_neg {R : Type} [CommRing R] {σ : Type} (p : MvPolynomial σ R) (μ : σ →₀ Nat) :
    (-p).coeff μ = -p.coeff μ := by simp [AddMonoidAlgebra.coeff_neg]
private theorem mv_totalDegree_sub {R : Type} [CommRing R] {σ : Type} (p q : MvPolynomial σ R) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  refine (MvPolynomial.totalDegree_add p (-q)).trans (max_le_max_left _ ?_)
  rw [show -q = MvPolynomial.C (-1 : R) * q by simp]
  exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add])
private theorem weight_one_eq_degree {σ : Type} (μ : σ →₀ Nat) :
    (Finsupp.weight (R := Nat) 1) μ = μ.degree := by
  simp [Finsupp.weight_apply, Finsupp.degree_apply, Finsupp.sum]

/-- Fan-in-2 arithmetic formula expression tree over coefficient ring `R` and `s` seed variables. -/
inductive ArithFormula (R : Type) (s : Nat) where
  | const (c : R)
  | var (i : Fin s)
  | add (lhs rhs : ArithFormula R s)
  | mul (lhs rhs : ArithFormula R s)
  deriving DecidableEq, Repr

/-- Syntactic node count (`formulaSize`) of an `ArithFormula`. -/
def ArithFormula.formulaSize {R : Type} {s : Nat} : ArithFormula R s → Nat
  | .const _ => 1
  | .var _ => 1
  | .add l r => 1 + l.formulaSize + r.formulaSize
  | .mul l r => 1 + l.formulaSize + r.formulaSize

/-- Syntactic depth (`formulaDepth`) of an `ArithFormula`. -/
def ArithFormula.formulaDepth {R : Type} {s : Nat} : ArithFormula R s → Nat
  | .const _ => 0
  | .var _ => 0
  | .add l r => 1 + max l.formulaDepth r.formulaDepth
  | .mul l r => 1 + max l.formulaDepth r.formulaDepth

/-- Subtraction helper `a - b := a + (-1) * b` in `ArithFormula`. -/
def ArithFormula.sub {R : Type} [CommRing R] {s : Nat} (a b : ArithFormula R s) :
    ArithFormula R s :=
  .add a (.mul (.const (-1)) b)

/-- Formal polynomial evaluation of an `ArithFormula R s` in `MvPolynomial (Fin s) R`. -/
noncomputable def ArithFormula.eval {R : Type} [CommRing R] {s : Nat} :
    ArithFormula R s → MvPolynomial (Fin s) R
  | .const c => MvPolynomial.C c
  | .var i => MvPolynomial.X i
  | .add l r => l.eval + r.eval
  | .mul l r => l.eval * r.eval

/-- Pointwise evaluation of an `ArithFormula R s` at a concrete seed point `a : Fin s → R`. -/
def ArithFormula.evalPoint {R : Type} [CommRing R] {s : Nat} (a : Fin s → R) :
    ArithFormula R s → R
  | .const c => c
  | .var i => a i
  | .add l r => l.evalPoint a + r.evalPoint a
  | .mul l r => l.evalPoint a * r.evalPoint a

/-- Evaluating `φ.eval` at `a` equals `φ.evalPoint a`. -/
@[simp] theorem ArithFormula.eval_at_point {R : Type} [CommRing R] {s : Nat}
    (a : Fin s → R) (φ : ArithFormula R s) :
    MvPolynomial.eval a φ.eval = φ.evalPoint a := by
  induction φ with
  | const c => simp [ArithFormula.eval, ArithFormula.evalPoint]
  | var i => simp [ArithFormula.eval, ArithFormula.evalPoint]
  | add l r ihl ihr => simp [ArithFormula.eval, ArithFormula.evalPoint, ihl, ihr]
  | mul l r ihl ihr => simp [ArithFormula.eval, ArithFormula.evalPoint, ihl, ihr]

/-- Exact evaluation of `ArithFormula.sub`. -/
@[simp] theorem ArithFormula.eval_sub {R : Type} [CommRing R] {s : Nat}
    (a b : ArithFormula R s) :
    (ArithFormula.sub a b).eval = a.eval - b.eval := by
  simp [ArithFormula.sub, ArithFormula.eval]; ring

/-- Formal syntactic degree bound on `φ.eval`: `φ.eval.totalDegree ≤ 2 ^ φ.formulaDepth`. -/
theorem ArithFormula.totalDegree_le_two_pow_depth {R : Type} [CommRing R] {s : Nat}
    (φ : ArithFormula R s) :
    φ.eval.totalDegree ≤ 2 ^ φ.formulaDepth := by
  induction φ with
  | const c => simp only [ArithFormula.eval, ArithFormula.formulaDepth, pow_zero, MvPolynomial.totalDegree_C]; omega
  | var i => simp only [ArithFormula.eval, ArithFormula.formulaDepth, pow_zero]; exact mv_totalDegree_X_le i
  | add l r ihl ihr =>
      simp only [ArithFormula.eval, ArithFormula.formulaDepth]
      exact (MvPolynomial.totalDegree_add l.eval r.eval).trans (max_le
        (ihl.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
        (ihr.trans (Nat.pow_le_pow_right (by norm_num) (by omega))))
  | mul l r ihl ihr =>
      simp only [ArithFormula.eval, ArithFormula.formulaDepth]
      have h1 := MvPolynomial.totalDegree_mul l.eval r.eval
      have hl := ihl.trans (Nat.pow_le_pow_right (by norm_num) (le_max_left l.formulaDepth r.formulaDepth))
      have hr := ihr.trans (Nat.pow_le_pow_right (by norm_num) (le_max_right l.formulaDepth r.formulaDepth))
      have hpow : 2 ^ (1 + max l.formulaDepth r.formulaDepth) =
          2 ^ max l.formulaDepth r.formulaDepth + 2 ^ max l.formulaDepth r.formulaDepth := by
        rw [add_comm, pow_succ]; ring
      omega

/-- **`VNC⁰`-Computable Algebraic Map (`VNC0Map R s n c`):**
A polynomial map `G : R^s → R^n` whose every output coordinate `G.coords i` is computed by an
arithmetic formula of constant size `≤ c` and constant depth `≤ c`. -/
structure VNC0Map (R : Type) (s n c : Nat) where
  coords : Fin n → ArithFormula R s
  size_le : ∀ i : Fin n, (coords i).formulaSize ≤ c
  depth_le : ∀ i : Fin n, (coords i).formulaDepth ≤ c

/-- Formal composition `P(G(u))` of `P : MvPolynomial (Fin n) R` with `G : VNC0Map R s n c`. -/
noncomputable def VNC0Map.compose {R : Type} [CommRing R] {s n c : Nat}
    (G : VNC0Map R s n c) (P : MvPolynomial (Fin n) R) : MvPolynomial (Fin s) R :=
  MvPolynomial.aeval (fun i => (G.coords i).eval) P

/-- Concrete pointwise image `G(a) : Fin n → R` of seed `a : Fin s → R`. -/
def VNC0Map.evalPoint {R : Type} [CommRing R] {s n c : Nat}
    (G : VNC0Map R s n c) (a : Fin s → R) : Fin n → R :=
  fun i => (G.coords i).evalPoint a

/-- Evaluating `G.compose P` at `a` equals evaluating `P` at `G.evalPoint a`. -/
@[simp] theorem VNC0Map.eval_compose {R : Type} [CommRing R] {s n c : Nat}
    (G : VNC0Map R s n c) (P : MvPolynomial (Fin n) R) (a : Fin s → R) :
    MvPolynomial.eval a (G.compose P) = MvPolynomial.eval (G.evalPoint a) P := by
  unfold VNC0Map.compose VNC0Map.evalPoint
  rw [mv_eval_aeval]; congr 2; funext i; exact ArithFormula.eval_at_point a (G.coords i)

/-- Degree upper bound for `G.compose P`: `(G.compose P).totalDegree ≤ 2 ^ c * P.totalDegree`. -/
theorem VNC0Map.compose_totalDegree_le {R : Type} [CommRing R] {s n c : Nat}
    (G : VNC0Map R s n c) (P : MvPolynomial (Fin n) R) :
    (G.compose P).totalDegree ≤ 2 ^ c * P.totalDegree := by
  unfold VNC0Map.compose; rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]; intro μ hμ
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have hterm : ∀ i : Fin n, ((G.coords i).eval ^ μ i).totalDegree ≤ 2 ^ c * μ i := fun i =>
    (MvPolynomial.totalDegree_pow _ _).trans <| by
      calc μ i * (G.coords i).eval.totalDegree
          ≤ μ i * 2 ^ c := Nat.mul_le_mul_left _ ((G.coords i).totalDegree_le_two_pow_depth.trans
            (Nat.pow_le_pow_right (by norm_num) (G.depth_le i)))
        _ = 2 ^ c * μ i := mul_comm _ _
  calc (∑ i : Fin n, ((G.coords i).eval ^ μ i).totalDegree)
      ≤ ∑ i : Fin n, 2 ^ c * μ i := Finset.sum_le_sum fun i _ => hterm i
    _ = 2 ^ c * (∑ i : Fin n, μ i) := (Finset.mul_sum _ _ _).symm
    _ = 2 ^ c * μ.degree := congrArg (2 ^ c * ·) (Finsupp.sum_fintype μ (fun _ e => e) (fun _ => rfl)).symm
    _ ≤ 2 ^ c * P.totalDegree := Nat.mul_le_mul_left _ (MvPolynomial.le_totalDegree hμ)

/-- Predicate witnessing that a `VNC0Map R s n c` has constant formula size/depth (`≤ 7`)
and coordinate degree `≤ 2`. -/
def VNC0Map.IsVNC0 {R : Type} [CommRing R] {s n c : Nat} (G : VNC0Map R s n c) : Prop :=
  (∀ i : Fin n, (G.coords i).formulaSize ≤ 7 ∧ (G.coords i).formulaDepth ≤ 4) ∧
  (∀ i : Fin n, (G.coords i).eval.totalDegree ≤ 2)

/-- Formal hitting-set generator predicate: `G` hits every nonzero polynomial in class `𝒞` formally. -/
def IsFormalHSG {R : Type} [CommRing R] {s n c : Nat}
    (G : VNC0Map R s n c) (𝒞 : Set (MvPolynomial (Fin n) R)) : Prop :=
  ∀ P ∈ 𝒞, P ≠ 0 → G.compose P ≠ 0

/-- Concrete point-evaluating hitting-set generator predicate: for every nonzero `P ∈ 𝒞`, there
exists a concrete seed `a : Fin s → R` with `P(G(a)) ≠ 0`. -/
def IsPointHSG {R : Type} [CommRing R] {s n c : Nat}
    (G : VNC0Map R s n c) (𝒞 : Set (MvPolynomial (Fin n) R)) : Prop :=
  ∀ P ∈ 𝒞, P ≠ 0 → ∃ a : Fin s → R, MvPolynomial.eval (G.evalPoint a) P ≠ 0

/-- **Multivariate Nonvanishing Over Large Fields (`exists_eval_ne_zero_of_hasInvertibleUpTo`):**
Over any field `F` with `HasInvertibleUpTo F D` (covering `[CharZero F]` and `ZMod p` with
`D < p`), every nonzero `P : MvPolynomial (Fin s) F` of total degree `≤ D` evaluates to a nonzero
element at some concrete point `a : Fin s → F`. -/
theorem exists_eval_ne_zero_of_hasInvertibleUpTo {F : Type} [Field F] {D : Nat}
    (hinv : HasInvertibleUpTo F D) :
    ∀ {s : Nat} (P : MvPolynomial (Fin s) F), P ≠ 0 → P.totalDegree ≤ D →
      ∃ a : Fin s → F, MvPolynomial.eval a P ≠ 0 := by
  classical
  intro s
  induction s with
  | zero =>
      intro P hP _
      refine ⟨Fin.elim0, ?_⟩
      intro hev
      apply hP
      have hconst : P = MvPolynomial.C (MvPolynomial.eval Fin.elim0 P) := by
        ext μ; have hμ : μ = 0 := by ext i; exact Fin.elim0 i
        subst hμ; rw [MvPolynomial.coeff_C, MvPolynomial.eval_eq']; simp only [↓reduceIte]
        by_cases h0 : (0 : Fin 0 →₀ Nat) ∈ P.support
        · rw [Finset.sum_eq_single 0]
          · simp
          · intro ν _ hne; exact absurd (by ext i; exact Fin.elim0 i) hne
          · intro hnot; exact absurd h0 hnot
        · rw [MvPolynomial.notMem_support_iff.mp h0]
          refine (Finset.sum_eq_zero fun ν hν => ?_).symm
          have : ν = 0 := by ext i; exact Fin.elim0 i
          subst this; exact absurd hν h0
      rw [hconst, hev, map_zero]
  | succ s ih =>
      intro P hP hdeg
      let Q : Polynomial (MvPolynomial (Fin s) F) := MvPolynomial.finSuccEquiv F s P
      have hQ_ne : Q ≠ 0 := fun h0 => hP ((MvPolynomial.finSuccEquiv F s).injective (by simpa [Q] using h0))
      have hcons_deg : ∀ (k : Nat) (μ : Fin s →₀ Nat), (Finsupp.cons k μ).degree = k + μ.degree := fun k μ => by
        have h1 : (Finsupp.cons k μ).degree = ∑ i : Fin (s + 1), Finsupp.cons k μ i :=
          Finsupp.sum_fintype (Finsupp.cons k μ) (fun _ e => e) (fun _ => rfl)
        have h2 : μ.degree = ∑ i : Fin s, μ i := Finsupp.sum_fintype μ (fun _ e => e) (fun _ => rfl)
        rw [h1, h2, Fin.sum_univ_succ]; simp [Finsupp.cons_zero, Finsupp.cons_succ]
      have hQ_deg : Q.natDegree ≤ D := (by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro k hk; ext μ
        rw [MvPolynomial.finSuccEquiv_coeff_coeff]
        simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
        by_contra hne
        have htd : (Finsupp.cons k μ).degree ≤ P.totalDegree :=
          MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
        have hcd := hcons_deg k μ; omega : Q.natDegree ≤ P.totalDegree).trans hdeg
      let leadP : MvPolynomial (Fin s) F := Q.leadingCoeff
      have hlead_ne : leadP ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
      have hlead_deg : leadP.totalDegree ≤ D := by
        unfold MvPolynomial.totalDegree; refine Finset.sup_le fun μ hμ => ?_
        have hne : (Q.coeff Q.natDegree).coeff μ ≠ 0 := MvPolynomial.mem_support_iff.mp hμ
        rw [MvPolynomial.finSuccEquiv_coeff_coeff] at hne
        have htd : (Finsupp.cons Q.natDegree μ).degree ≤ P.totalDegree :=
          MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
        have hcd := hcons_deg Q.natDegree μ
        have hμ_eq : (μ.sum fun _ e => e) = μ.degree := rfl; omega
      obtain ⟨a', ha'⟩ := ih leadP hlead_ne hlead_deg
      let q : Polynomial F := Q.map (MvPolynomial.eval a')
      have hq_ne : q ≠ 0 := fun h0 => by
        have hc := congrArg (fun p : Polynomial F => p.coeff Q.natDegree) h0
        simp only [q, Polynomial.coeff_map, Polynomial.coeff_zero] at hc; exact ha' hc
      have hq_deg : q.natDegree ≤ D := Polynomial.natDegree_map_le.trans hQ_deg
      let pts : Finset F := Finset.univ.image (fun i : Fin (D + 1) => (i.val : F))
      have hpts_card : pts.card = D + 1 := by
        rw [Finset.card_image_of_injective _ (natCast_injective_of_hasInvertibleUpTo hinv),
          Finset.card_univ, Fintype.card_fin]
      have hroots_card : q.roots.toFinset.card ≤ D :=
        (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' q).trans hq_deg)
      obtain ⟨t, _, ht_not⟩ := Finset.not_subset.mp fun (hsub : pts ⊆ q.roots.toFinset) => by
        have := Finset.card_le_card hsub; omega
      have hqt_ne : q.eval t ≠ 0 := fun h0 =>
        ht_not (by rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot.def]; exact h0)
      refine ⟨Fin.cons t a', ?_⟩
      have hev_eq : MvPolynomial.eval (Fin.cons t a') P = q.eval t := by
        have hsub : ∀ p : MvPolynomial (Fin (s + 1)) F, MvPolynomial.eval (Fin.cons t a') p =
            ((MvPolynomial.finSuccEquiv F s p).map (MvPolynomial.eval a')).eval t := fun p => by
          induction p using MvPolynomial.induction_on with
          | C c =>
              have hC : MvPolynomial.finSuccEquiv F s (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
                rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]; rfl
              simp [hC]
          | add _ _ h1 h2 => simp only [map_add, Polynomial.map_add, Polynomial.eval_add, h1, h2]
          | mul_X _ i h1 =>
              simp only [map_mul, Polynomial.map_mul, Polynomial.eval_mul, h1, MvPolynomial.eval_X]; congr 1
              cases i using Fin.cases with
              | zero => simp [MvPolynomial.finSuccEquiv_X_zero]
              | succ j => simp [MvPolynomial.finSuccEquiv_X_succ]
        exact hsub P
      rwa [hev_eq]

/-- **Point-Hitting Transfer Over Large Fields (`isPointHSG_of_isFormalHSG`):**
If `G : VNC0Map F s n c` is a formal HSG for a degree-`≤ D` class `𝒞`, and `HasInvertibleUpTo F (2 ^ c * D)`
holds (automatic over `[CharZero F]`, or `ZMod p` with `2 ^ c * D < p`), then `G` is a concrete
point-evaluating HSG for `𝒞`. -/
theorem isPointHSG_of_isFormalHSG {F : Type} [Field F] {s n c D : Nat}
    (hinv : HasInvertibleUpTo F (2 ^ c * D))
    (G : VNC0Map F s n c) (𝒞 : Set (MvPolynomial (Fin n) F))
    (hdeg : ∀ P ∈ 𝒞, P.totalDegree ≤ D)
    (hformal : IsFormalHSG G 𝒞) :
    IsPointHSG G 𝒞 := by
  intro P hP hnz
  have hcomp_ne : G.compose P ≠ 0 := hformal P hP hnz
  have hcomp_deg : (G.compose P).totalDegree ≤ 2 ^ c * D :=
    (G.compose_totalDegree_le P).trans (Nat.mul_le_mul_left _ (hdeg P hP))
  obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_hasInvertibleUpTo hinv (G.compose P) hcomp_ne hcomp_deg
  exact ⟨a, by rwa [← G.eval_compose P a]⟩

/-- **Small-Field Guard (`f2_formal_nonzero_everywhere_vanishing`):**
Over `𝔽₂` (`ZMod 2`), `P(x) = x₀² - x₀` is a nonzero formal polynomial in `MvPolynomial (Fin 1) (ZMod 2)`
that evaluates to `0` at every point in `ZMod 2`, so **no** `VNC0Map (ZMod 2) s 1 c` can hit it
pointwise! This guards the necessity of `[CharZero F]` or sufficiently large base fields. -/
theorem f2_formal_nonzero_everywhere_vanishing :
    (MvPolynomial.X (0 : Fin 1) ^ 2 - MvPolynomial.X (0 : Fin 1) :
      MvPolynomial (Fin 1) (ZMod 2)) ≠ 0 ∧
    (∀ a : Fin 1 → ZMod 2,
      MvPolynomial.eval a (MvPolynomial.X (0 : Fin 1) ^ 2 - MvPolynomial.X (0 : Fin 1)) = 0) ∧
    (∀ {s c : Nat} (G : VNC0Map (ZMod 2) s 1 c) (a : Fin s → ZMod 2),
      MvPolynomial.eval (G.evalPoint a)
        (MvPolynomial.X (0 : Fin 1) ^ 2 - MvPolynomial.X (0 : Fin 1)) = 0) := by
  have hne : (MvPolynomial.X (0 : Fin 1) ^ 2 - MvPolynomial.X (0 : Fin 1) :
      MvPolynomial (Fin 1) (ZMod 2)) ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : MvPolynomial (Fin 1) (ZMod 2) => p.coeff (Finsupp.single 0 1)) h0
    change (MvPolynomial.X (0 : Fin 1) ^ 2 - MvPolynomial.X (0 : Fin 1) :
        MvPolynomial (Fin 1) (ZMod 2)).coeff (Finsupp.single 0 1) = 0 at hc
    rw [mv_coeff_sub, MvPolynomial.coeff_X] at hc
    simp only [↓reduceIte] at hc
    have hsq : (MvPolynomial.X (0 : Fin 1) ^ 2 : MvPolynomial (Fin 1) (ZMod 2)).coeff
        (Finsupp.single 0 1) = 0 := by
      rw [sq, MvPolynomial.coeff_X_mul']
      simp only [tsub_self]
      have h0ne : (Finsupp.single (0 : Fin 1) 1 : Fin 1 →₀ Nat) ≠ 0 := by
        intro h; have hv := congrArg (fun f : Fin 1 →₀ Nat => f 0) h; simp at hv
      simp [MvPolynomial.coeff_X, h0ne]
    rw [hsq, zero_sub] at hc
    exact (by decide : (-1 : ZMod 2) ≠ 0) hc
  have hall : ∀ a : Fin 1 → ZMod 2,
      MvPolynomial.eval a (MvPolynomial.X (0 : Fin 1) ^ 2 - MvPolynomial.X (0 : Fin 1)) = 0 := by
    intro a
    simp only [map_sub, map_pow, MvPolynomial.eval_X]
    exact (by decide : ∀ x : ZMod 2, x ^ 2 - x = 0) (a 0)
  exact ⟨hne, hall, fun G a => hall (G.evalPoint a)⟩

/-! ## Section 2: `VNC⁰` Gate-Defect Generator `circuitToVNC0Map` -/

/-- Helper: wire formula referencing earlier gate `u` if `u < j`, else constant `0` (matching
`evalAlgGate`'s out-of-range semantics). -/
def wireRefFormula {R : Type} [CommRing R] {k m : Nat} (j u : Nat) : ArithFormula R (k + m) :=
  if hu : u < j then
    if hum : u < m then .var ⟨k + u, by omega⟩ else .const 0
  else .const 0

/-- Helper: single gate-defect `VNC⁰` formula `w_j - op_j(x, w_{<j})` for gate `j` of `H`. -/
def gateDefectFormula {R : Type} [CommRing R] {k m : Nat} (j : Nat) (hj : j < m)
    (g : AlgGate R k) : ArithFormula R (k + m) :=
  let wj : ArithFormula R (k + m) := .var ⟨k + j, by omega⟩
  match g with
  | .const c => ArithFormula.sub wj (.const c)
  | .var v => ArithFormula.sub wj (.var ⟨v.val, by omega⟩)
  | .add u₁ u₂ => ArithFormula.sub wj (.add (wireRefFormula j u₁) (wireRefFormula j u₂))
  | .mul u₁ u₂ => ArithFormula.sub wj (.mul (wireRefFormula j u₁) (wireRefFormula j u₂))

/-- Every `gateDefectFormula` has constant syntactic size `≤ 7` and depth `≤ 3`. -/
theorem gateDefectFormula_bounds {R : Type} [CommRing R] {k m : Nat} (j : Nat) (hj : j < m)
    (g : AlgGate R k) :
    (gateDefectFormula (m := m) j hj g).formulaSize ≤ 7 ∧
    (gateDefectFormula (m := m) j hj g).formulaDepth ≤ 3 := by
  have hwr : ∀ u : Nat, (wireRefFormula (R := R) (k := k) (m := m) j u).formulaSize = 1 ∧
      (wireRefFormula (R := R) (k := k) (m := m) j u).formulaDepth = 0 := by
    intro u
    unfold wireRefFormula
    split_ifs <;> simp [ArithFormula.formulaSize, ArithFormula.formulaDepth]
  cases g with
  | const c => simp [gateDefectFormula, ArithFormula.sub, ArithFormula.formulaSize, ArithFormula.formulaDepth]
  | var v => simp [gateDefectFormula, ArithFormula.sub, ArithFormula.formulaSize, ArithFormula.formulaDepth]
  | add u₁ u₂ =>
      obtain ⟨hs1, hd1⟩ := hwr u₁
      obtain ⟨hs2, hd2⟩ := hwr u₂
      simp [gateDefectFormula, ArithFormula.sub, ArithFormula.formulaSize, ArithFormula.formulaDepth,
        hs1, hs2, hd1, hd2]
  | mul u₁ u₂ =>
      obtain ⟨hs1, hd1⟩ := hwr u₁
      obtain ⟨hs2, hd2⟩ := hwr u₂
      simp [gateDefectFormula, ArithFormula.sub, ArithFormula.formulaSize, ArithFormula.formulaDepth,
        hs1, hs2, hd1, hd2]

/-- **Andrews (*CCC '25*) Gate-Defect `VNC⁰` Generator (`circuitToVNC0Map H`):**
Given any binary algebraic circuit `H : AlgCircuit R k` with `m := H.gates.length`, outputs the
`VNC⁰` map `G_H : R^{k + m} → R^{k + m + 1}` with constant formula size `≤ 7` and depth `≤ 3`:
- coordinates `0 .. k - 1`: input seeds `x_i`;
- coordinates `k .. k + m - 1`: gate defects `δ_j(x, w) = w_j - op_j(x, w_{<j})`;
- coordinate `k + m`: circuit output wire `w_{H.out}` (or `0` if `H.out ≥ m`). -/
def circuitToVNC0Map {R : Type} [CommRing R] {k : Nat} (H : AlgCircuit R k) :
    VNC0Map R (k + H.gates.length) (k + H.gates.length + 1) 7 where
  coords := fun idx =>
    if h1 : idx.val < k then
      .var ⟨idx.val, by omega⟩
    else if h2 : idx.val < k + H.gates.length then
      gateDefectFormula (idx.val - k) (by omega) (H.gates[idx.val - k]'(by omega))
    else
      if hout : H.out < H.gates.length then .var ⟨k + H.out, by omega⟩ else .const 0
  size_le := fun idx => by
    split_ifs with h1 h2 hout
    · simp [ArithFormula.formulaSize]
    · exact (gateDefectFormula_bounds _ _ _).1
    · simp [ArithFormula.formulaSize]
    · simp [ArithFormula.formulaSize]
  depth_le := fun idx => by
    split_ifs with h1 h2 hout
    · simp [ArithFormula.formulaDepth]
    · exact (gateDefectFormula_bounds _ _ _).2.trans (by omega)
    · simp [ArithFormula.formulaDepth]
    · simp [ArithFormula.formulaDepth]

/-- Recursive triangular inverse wire list `gateDefectInvList R k m base vals gs`:
computes the wire polynomials `W_j(x, δ) = δ_j + op_j(x, W_{<j})` over `MvPolynomial (Fin (k + m)) R`. -/
noncomputable def gateDefectInvList {R : Type} [CommRing R] {k m : Nat} :
    Nat → List (MvPolynomial (Fin (k + m)) R) → List (AlgGate R k) →
      List (MvPolynomial (Fin (k + m)) R)
  | _, vals, [] => vals
  | j, vals, g :: gs =>
      let opVal : MvPolynomial (Fin (k + m)) R :=
        evalAlgGate MvPolynomial.C (fun v : Fin k => MvPolynomial.X ⟨v.val, by omega⟩) vals g
      let δj : MvPolynomial (Fin (k + m)) R :=
        if hj : j < m then MvPolynomial.X ⟨k + j, by omega⟩ else 0
      gateDefectInvList (j + 1) (vals ++ [opVal + δj]) gs

/-- Length of `gateDefectInvList` equals `vals.length + gs.length`. -/
theorem gateDefectInvList_length {R : Type} [CommRing R] {k m : Nat} :
    ∀ (j : Nat) (vals : List (MvPolynomial (Fin (k + m)) R)) (gs : List (AlgGate R k)),
      (gateDefectInvList (R := R) (k := k) (m := m) j vals gs).length = vals.length + gs.length
  | _, vals, [] => by simp [gateDefectInvList]
  | j, vals, g :: gs => by
      simp only [gateDefectInvList]
      rw [gateDefectInvList_length, List.length_append, List.length_singleton, List.length_cons]; omega

/-- Prefix invariance of `gateDefectInvList`: existing entries in `vals` are never modified. -/
theorem gateDefectInvList_prefix {R : Type} [CommRing R] {k m : Nat} :
    ∀ (j : Nat) (vals : List (MvPolynomial (Fin (k + m)) R)) (gs : List (AlgGate R k))
      (i : Nat), i < vals.length →
      (gateDefectInvList (R := R) (k := k) (m := m) j vals gs).getD i 0 = vals.getD i 0
  | _, vals, [], _, _ => rfl
  | j, vals, g :: gs, i, hi => by
      simp only [gateDefectInvList]
      rw [gateDefectInvList_prefix (j + 1) _ gs i (by simp; omega), List.getD_eq_getElem?_getD,
        List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Step characterization of `gateDefectInvList` at index `t`. -/
theorem gateDefectInvList_getD {R : Type} [CommRing R] {k m : Nat} :
    ∀ (j : Nat) (vals : List (MvPolynomial (Fin (k + m)) R)) (gs : List (AlgGate R k))
      (t : Nat) (ht : t < gs.length),
      vals.length = j →
      let res := gateDefectInvList (R := R) (k := k) (m := m) j vals gs
      res.getD (j + t) 0 =
        evalAlgGate MvPolynomial.C (fun v : Fin k => MvPolynomial.X ⟨v.val, by omega⟩)
          (res.take (j + t)) (gs[t]'ht) +
        (if h : j + t < m then MvPolynomial.X ⟨k + (j + t), by omega⟩ else 0)
  | _, _, [], _, ht, _ => by simp at ht
  | j, vals, g :: gs, 0, _, hlen => by
      simp only [Nat.add_zero, List.getElem_cons_zero, gateDefectInvList]
      let vals1 := vals ++ [evalAlgGate MvPolynomial.C (fun v : Fin k => MvPolynomial.X ⟨v.val, by omega⟩) vals g +
        if h : j < m then MvPolynomial.X ⟨k + j, by omega⟩ else 0]
      let res1 := gateDefectInvList (R := R) (k := k) (m := m) (j + 1) vals1 gs
      have htake : res1.take j = vals := by
        refine List.ext_getElem ?_ fun i h1 h2 => ?_
        · rw [List.length_take]
          have : res1.length = vals1.length + gs.length := gateDefectInvList_length _ _ _
          have : vals1.length = vals.length + 1 := by simp [vals1]
          omega
        · rw [List.getElem_take]
          have hget := gateDefectInvList_prefix (R := R) (k := k) (m := m) (j + 1) vals1 gs i (by simp [vals1]; omega)
          have hlt_r : i < res1.length := by
            have : res1.length = vals1.length + gs.length := gateDefectInvList_length _ _ _
            have : vals1.length = vals.length + 1 := by simp [vals1]
            omega
          have h1' : res1.getD i 0 = res1[i]'hlt_r := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_r]
          rw [← h1', hget]; simp [vals1, List.getD_eq_getElem?_getD, List.getElem?_append_left h2,
            List.getElem?_eq_getElem h2]
      change res1.getD j 0 = evalAlgGate MvPolynomial.C (fun v : Fin k => MvPolynomial.X ⟨v.val, by omega⟩)
        (res1.take j) g + (if h : j < m then MvPolynomial.X ⟨k + j, by omega⟩ else 0)
      rw [htake, gateDefectInvList_prefix (j + 1) vals1 gs j (by simp [vals1, hlen])]
      simp [vals1, List.getD_eq_getElem?_getD, hlen]
  | j, vals, g :: gs, t + 1, ht, hlen => by
      simp only [gateDefectInvList, List.getElem_cons_succ]
      let vals1 : List (MvPolynomial (Fin (k + m)) R) :=
        vals ++ [evalAlgGate MvPolynomial.C (fun v : Fin k => MvPolynomial.X ⟨v.val, by omega⟩) vals g +
          if h : j < m then MvPolynomial.X ⟨k + j, by omega⟩ else 0]
      have ih := gateDefectInvList_getD (j + 1) vals1 gs t (Nat.lt_of_succ_lt_succ ht) (by simp [vals1, hlen])
      have hadd : j + (t + 1) = j + 1 + t := by omega
      have hcond : (if h : j + (t + 1) < m then
            (MvPolynomial.X ⟨k + (j + (t + 1)), by omega⟩ : MvPolynomial (Fin (k + m)) R) else 0) =
          (if h : j + 1 + t < m then
            (MvPolynomial.X ⟨k + (j + 1 + t), by omega⟩ : MvPolynomial (Fin (k + m)) R) else 0) := by
        split_ifs <;> first | (congr 1; apply Fin.ext; dsimp only; omega) | omega | rfl
      change (gateDefectInvList (j + 1) vals1 gs).getD (j + (t + 1)) 0 = _
      rw [show (gateDefectInvList (j + 1) vals1 gs).getD (j + (t + 1)) 0 =
            (gateDefectInvList (j + 1) vals1 gs).getD (j + 1 + t) 0 by rw [hadd],
          show (gateDefectInvList (j + 1) vals1 gs).take (j + (t + 1)) =
            (gateDefectInvList (j + 1) vals1 gs).take (j + 1 + t) by rw [hadd], hcond]
      exact ih

/-- Triangular inverse wire polynomial `gateDefectInvWire H j` for `j < H.gates.length`. -/
noncomputable def gateDefectInvWire {R : Type} [CommRing R] {k : Nat} (H : AlgCircuit R k) (j : Nat) :
    MvPolynomial (Fin (k + H.gates.length)) R :=
  (gateDefectInvList (R := R) (k := k) (m := H.gates.length) 0 [] H.gates).getD j 0

/-- Output wire polynomial `W_out(x, δ) := gateDefectInvWire H H.out` (or `0` if `H.out ≥ m`). -/
noncomputable def gateDefectOutPoly {R : Type} [CommRing R] {k : Nat} (H : AlgCircuit R k) :
    MvPolynomial (Fin (k + H.gates.length)) R :=
  if H.out < H.gates.length then gateDefectInvWire H H.out else 0

/-- Evaluating `gateDefectInvList` at `δ = 0` recovers `evalAlgGates` identically! -/
theorem gateDefectInvList_at_delta_zero {R : Type} [CommRing R] {k m : Nat} :
    ∀ (j : Nat) (vals : List (MvPolynomial (Fin (k + m)) R)) (gs : List (AlgGate R k)),
      let zeroδ : Fin (k + m) → MvPolynomial (Fin k) R :=
        fun idx => if h : idx.val < k then MvPolynomial.X ⟨idx.val, h⟩ else 0
      (gateDefectInvList (R := R) (k := k) (m := m) j vals gs).map (MvPolynomial.aeval zeroδ) =
        evalAlgGates (MvPolynomial.C (R := R)) MvPolynomial.X (vals.map (MvPolynomial.aeval zeroδ)) gs
  | _, vals, [] => by simp [gateDefectInvList, evalAlgGates]
  | j, vals, g :: gs => by
      simp only [gateDefectInvList, evalAlgGates]
      rw [gateDefectInvList_at_delta_zero (j + 1) _ gs, List.map_append, List.map_singleton]
      congr 2
      have hδ0 : MvPolynomial.aeval (fun idx : Fin (k + m) =>
          if h : idx.val < k then (MvPolynomial.X ⟨idx.val, h⟩ : MvPolynomial (Fin k) R) else 0)
          (if hj : j < m then (MvPolynomial.X ⟨k + j, by omega⟩ : MvPolynomial (Fin (k + m)) R) else 0) = 0 := by
        split_ifs with hj
        · simp only [MvPolynomial.aeval_X]
          have hnot : ¬ (k + j < k) := by omega
          simp only [hnot, ↓reduceDIte]
        · simp
      rw [map_add, hδ0, add_zero]
      cases g with
      | const c => simp [evalAlgGate]
      | var v => simp [evalAlgGate, v.isLt]
      | add u₁ u₂ =>
          simp only [evalAlgGate, map_add, List.getD_eq_getElem?_getD, List.getElem?_map]
          cases vals[u₁]? <;> cases vals[u₂]? <;> simp
      | mul u₁ u₂ =>
          simp only [evalAlgGate, map_mul, List.getD_eq_getElem?_getD, List.getElem?_map]
          cases vals[u₁]? <;> cases vals[u₂]? <;> simp

/-- **At `δ = 0`, `gateDefectOutPoly H` equals `H.toMvPoly` identically!** -/
theorem gateDefectOutPoly_at_delta_zero {R : Type} [CommRing R] {k : Nat} (H : AlgCircuit R k) :
    MvPolynomial.aeval (fun idx : Fin (k + H.gates.length) =>
      if h : idx.val < k then (MvPolynomial.X ⟨idx.val, h⟩ : MvPolynomial (Fin k) R) else 0)
      (gateDefectOutPoly H) = H.toMvPoly := by
  let zeroδ : Fin (k + H.gates.length) → MvPolynomial (Fin k) R :=
    fun idx => if h : idx.val < k then MvPolynomial.X ⟨idx.val, h⟩ else 0
  have hlist := gateDefectInvList_at_delta_zero (R := R) (k := k) (m := H.gates.length) 0 [] H.gates
  simp only [List.map_nil] at hlist
  unfold gateDefectOutPoly gateDefectInvWire AlgCircuit.toMvPoly AlgCircuit.evalHom
  by_cases hout : H.out < H.gates.length
  · simp only [hout, ↓reduceIte]
    have hlen : (gateDefectInvList (R := R) (k := k) (m := H.gates.length) 0 [] H.gates).length =
        H.gates.length := by rw [gateDefectInvList_length]; simp
    have hget : ((gateDefectInvList (R := R) (k := k) (m := H.gates.length) 0 [] H.gates).map
        (MvPolynomial.aeval zeroδ)).getD H.out 0 =
        MvPolynomial.aeval zeroδ
          ((gateDefectInvList (R := R) (k := k) (m := H.gates.length) 0 [] H.gates).getD H.out 0) := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      rw [List.getElem?_eq_getElem (by omega)]
      simp
    rw [← hget, hlist]
  · simp only [hout, ↓reduceIte, map_zero]
    symm
    have hlen_ev : (evalAlgGates (MvPolynomial.C (R := R)) MvPolynomial.X [] H.gates).length =
        H.gates.length := by
      have h1 := congrArg List.length hlist
      rw [List.length_map, gateDefectInvList_length] at h1
      simpa using h1.symm
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by omega)]
    rfl

/-- **Exact Triangular Section Theorem (`circuitToVNC0Map_section`):**
Composing `circuitToVNC0Map H` with the triangular inverse substitution
`invSubst : (x, w) ↦ (x, W(x, δ))` yields `(x, δ, gateDefectOutPoly H)` identically! -/
theorem circuitToVNC0Map_section {R : Type} [CommRing R] {k : Nat} (H : AlgCircuit R k) :
    let invSubst : Fin (k + H.gates.length) → MvPolynomial (Fin (k + H.gates.length)) R :=
      fun idx => if idx.val < k then MvPolynomial.X idx else gateDefectInvWire H (idx.val - k)
    ∀ i : Fin (k + H.gates.length + 1),
      MvPolynomial.aeval invSubst ((circuitToVNC0Map H).coords i).eval =
        if h : i.val < k + H.gates.length then MvPolynomial.X ⟨i.val, h⟩
        else gateDefectOutPoly H := by
  intro invSubst i
  unfold circuitToVNC0Map
  dsimp only
  by_cases h1 : i.val < k
  · have h1' : i.val < k + H.gates.length := by omega
    simp only [h1, h1', ↓reduceDIte, ↓reduceIte, ArithFormula.eval, MvPolynomial.aeval_X, invSubst]
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : i.val < k + H.gates.length
    · simp only [h2, ↓reduceDIte]
      let j := i.val - k
      have hj : j < H.gates.length := by omega
      have hstep := gateDefectInvList_getD (R := R) (k := k) (m := H.gates.length) 0 [] H.gates j hj rfl
      simp only [Nat.zero_add, hj, ↓reduceDIte] at hstep
      have hwr_ev : ∀ u : Nat,
          MvPolynomial.aeval invSubst (wireRefFormula (R := R) (k := k) (m := H.gates.length) j u).eval =
            ((gateDefectInvList (R := R) (k := k) (m := H.gates.length) 0 [] H.gates).take j).getD u 0 := by
        intro u
        unfold wireRefFormula
        by_cases huj : u < j
        · have hu_m : u < H.gates.length := by omega
          have hnot_u : ¬ (k + u < k) := by omega
          simp only [huj, hu_m, ↓reduceDIte, ↓reduceIte, ArithFormula.eval, MvPolynomial.aeval_X, invSubst, hnot_u]
          have hsub : k + u - k = u := by omega
          rw [hsub]
          unfold gateDefectInvWire
          simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt huj]
        · simp only [huj, ↓reduceDIte, ArithFormula.eval, map_zero]
          symm
          simp only [List.getD_eq_getElem?_getD]
          rw [List.getElem?_eq_none (by
            rw [List.length_take, gateDefectInvList_length]; simp; omega)]
          rfl
      have hkj_eq : k + j = i.val := by omega
      have hnot_kj : ¬ (k + j < k) := by omega
      have hkj_sub : k + j - k = j := by omega
      have hmain : MvPolynomial.aeval invSubst
          (gateDefectFormula (m := H.gates.length) j hj (H.gates[j]'hj)).eval =
          gateDefectInvWire H j -
            evalAlgGate MvPolynomial.C (fun v : Fin k => MvPolynomial.X ⟨v.val, by omega⟩)
              ((gateDefectInvList (R := R) (k := k) (m := H.gates.length) 0 [] H.gates).take j)
              (H.gates[j]'hj) := by
        unfold gateDefectFormula
        cases H.gates[j]'hj with
        | const c =>
            simp only [ArithFormula.eval_sub, map_sub, ArithFormula.eval, MvPolynomial.aeval_X,
              MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, evalAlgGate, invSubst,
              hnot_kj, ↓reduceIte, hkj_sub]
        | var v =>
            simp only [ArithFormula.eval_sub, map_sub, ArithFormula.eval, MvPolynomial.aeval_X,
              evalAlgGate, invSubst, hnot_kj, v.isLt, ↓reduceIte, hkj_sub]
        | add u₁ u₂ =>
            simp only [ArithFormula.eval_sub, map_sub, ArithFormula.eval, map_add, MvPolynomial.aeval_X,
              evalAlgGate, hwr_ev, invSubst, hnot_kj, ↓reduceIte, hkj_sub]
        | mul u₁ u₂ =>
            simp only [ArithFormula.eval_sub, map_sub, ArithFormula.eval, map_mul, MvPolynomial.aeval_X,
              evalAlgGate, hwr_ev, invSubst, hnot_kj, ↓reduceIte, hkj_sub]
      rw [hmain]
      unfold gateDefectInvWire
      rw [hstep]
      have hfin : (⟨k + j, by omega⟩ : Fin (k + H.gates.length)) = ⟨i.val, h2⟩ := Fin.ext hkj_eq
      rw [hfin]
      ring
    · simp only [h2, ↓reduceDIte]
      unfold gateDefectOutPoly
      by_cases hout : H.out < H.gates.length
      · have hnot_out : ¬ (k + H.out < k) := by omega
        have hout_sub : k + H.out - k = H.out := by omega
        simp only [hout, ↓reduceDIte, ↓reduceIte, ArithFormula.eval, MvPolynomial.aeval_X,
          invSubst, hnot_out, hout_sub]
      · simp only [hout, ↓reduceDIte, ↓reduceIte, ArithFormula.eval, map_zero]

/-- **Vanishing Characterization (`compose_circuitToVNC0Map_eq_zero_imp`):**
If `P : MvPolynomial (Fin (k + H.gates.length + 1)) R` vanishes identically on `circuitToVNC0Map H`,
then `P(x, δ, gateDefectOutPoly H) = 0` identically in `MvPolynomial (Fin (k + H.gates.length)) R`. -/
theorem compose_circuitToVNC0Map_eq_zero_imp {R : Type} [CommRing R] {k : Nat} (H : AlgCircuit R k)
    {P : MvPolynomial (Fin (k + H.gates.length + 1)) R}
    (hvan : (circuitToVNC0Map H).compose P = 0) :
    MvPolynomial.aeval (fun i : Fin (k + H.gates.length + 1) =>
      if h : i.val < k + H.gates.length then MvPolynomial.X ⟨i.val, h⟩
      else gateDefectOutPoly H) P = 0 := by
  let invSubst : Fin (k + H.gates.length) → MvPolynomial (Fin (k + H.gates.length)) R :=
    fun idx => if h : idx.val < k then MvPolynomial.X idx else gateDefectInvWire H (idx.val - k)
  have h0 := congrArg (MvPolynomial.aeval invSubst) hvan
  rw [map_zero] at h0
  rw [← h0]
  unfold VNC0Map.compose
  rw [mv_aeval_aeval]
  congr 2
  funext i
  exact (circuitToVNC0Map_section H i).symm

/-! ## Section 3: Pure-Polynomial Lagrange–Bürmann Constant-Depth Root Extraction -/

/-- Helper: bivariate degree-weight invariant for `Φ : Polynomial (MvPolynomial (Fin k) F)`.
Every monomial `x^α z^j` in `Φ` satisfies `2 * |α| + j ≥ 2` iff `(Φ.coeff 0).coeff 0 = 0` and
`(Φ.coeff 1).coeff 0 = 0`. -/
def HasLBWeight {k : Nat} {F : Type} [CommSemiring F] (p : Polynomial (MvPolynomial (Fin k) F))
    (w : Nat) : Prop :=
  ∀ j : Nat, ∀ μ ∈ (p.coeff j).support, w ≤ 2 * μ.degree + j

/-- `HasLBWeight` is additive. -/
theorem hasLBWeight_add {k : Nat} {F : Type} [CommSemiring F]
    {p q : Polynomial (MvPolynomial (Fin k) F)} {w : Nat}
    (hp : HasLBWeight p w) (hq : HasLBWeight q w) :
    HasLBWeight (p + q) w := by
  intro j μ hμ
  rw [Polynomial.coeff_add] at hμ
  rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with h1 | h2
  · exact hp j μ h1
  · exact hq j μ h2

/-- `HasLBWeight` is multiplicative with additive weights: `HasLBWeight p w₁ → HasLBWeight q w₂ →
HasLBWeight (p * q) (w₁ + w₂)`. -/
theorem hasLBWeight_mul {k : Nat} {F : Type} [CommSemiring F]
    {p q : Polynomial (MvPolynomial (Fin k) F)} {w₁ w₂ : Nat}
    (hp : HasLBWeight p w₁) (hq : HasLBWeight q w₂) :
    HasLBWeight (p * q) (w₁ + w₂) := by
  intro j μ hμ
  rw [Polynomial.coeff_mul] at hμ
  obtain ⟨⟨a, b⟩, hab, hmem⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hμ)
  have hne_mul : (p.coeff a * q.coeff b).coeff μ ≠ 0 := MvPolynomial.mem_support_iff.mp hmem
  rw [MvPolynomial.coeff_mul] at hne_mul
  obtain ⟨⟨μ₁, μ₂⟩, h12, hterm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne_mul
  have h1 : μ₁ ∈ (p.coeff a).support := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hterm_ne)
  have h2 : μ₂ ∈ (q.coeff b).support := MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hterm_ne)
  have hμ_eq : μ₁ + μ₂ = μ := Finset.mem_antidiagonal.mp h12
  have hw1 := hp a μ₁ h1
  have hw2 := hq b μ₂ h2
  have hab_eq : a + b = j := Finset.mem_antidiagonal.mp hab
  have hdeg : μ.degree = μ₁.degree + μ₂.degree := by rw [← hμ_eq]; exact map_add _ _ _
  omega

/-- `HasLBWeight` under powers: `HasLBWeight p w → HasLBWeight (p ^ n) (n * w)`. -/
theorem hasLBWeight_pow {k : Nat} {F : Type} [CommSemiring F]
    {p : Polynomial (MvPolynomial (Fin k) F)} {w : Nat}
    (hp : HasLBWeight p w) : ∀ n : Nat, HasLBWeight (p ^ n) (n * w)
  | 0 => by
      intro j μ hμ
      simp only [zero_mul, Nat.zero_le]
  | n + 1 => by
      rw [pow_succ, Nat.succ_mul]
      exact hasLBWeight_mul (hasLBWeight_pow hp n) hp

/-- Helper: any nonzero exponent `μ : Fin k →₀ Nat` has `1 ≤ μ.degree`. -/
theorem one_le_degree_of_ne_zero {k : Nat} {μ : Fin k →₀ Nat} (hμ : μ ≠ 0) : 1 ≤ μ.degree := by
  by_contra hlt
  push Not at hlt
  apply hμ
  ext i
  change μ i = 0
  by_cases hi : i ∈ μ.support
  · have hle : μ i ≤ μ.degree := Finset.single_le_sum (f := fun j => μ j) (fun _ _ => Nat.zero_le _) hi
    omega
  · exact Finsupp.notMem_support_iff.mp hi

/-- Helper: `p.coeff 0 = MvPolynomial.eval (fun _ => 0) p`. -/
theorem mvPoly_coeff_zero_eq_eval_zero {k : Nat} {R : Type} [CommSemiring R]
    (p : MvPolynomial (Fin k) R) :
    p.coeff 0 = MvPolynomial.eval (fun _ => 0) p := by
  rw [MvPolynomial.eval_eq']
  by_cases h0 : (0 : Fin k →₀ Nat) ∈ p.support
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro μ _ hne
      have hex : ∃ i, μ i ≠ 0 := by by_contra hall; push Not at hall; exact hne (Finsupp.ext hall)
      rcases hex with ⟨i, hi⟩
      have hprod : (∏ j : Fin k, (0 : R) ^ μ j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
      rw [hprod, mul_zero]
    · intro hnot; exact absurd h0 hnot
  · rw [MvPolynomial.notMem_support_iff.mp h0]
    refine (Finset.sum_eq_zero fun μ hμ => ?_).symm
    have hne : μ ≠ 0 := fun h => h0 (h ▸ hμ)
    have hex : ∃ i, μ i ≠ 0 := by by_contra hall; push Not at hall; exact hne (Finsupp.ext hall)
    rcases hex with ⟨i, hi⟩
    have hprod : (∏ j : Fin k, (0 : R) ^ μ j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
    rw [hprod, mul_zero]

/-- Helper: `i`-th coefficient of the `t`-th formal derivative of a polynomial over `MvPolynomial (Fin k) F`. -/
theorem poly_iterate_derivative_coeff {k : Nat} {F : Type} [Field F] :
    ∀ (t : Nat) (p : Polynomial (MvPolynomial (Fin k) F)) (i : Nat),
      ((Polynomial.derivative^[t] p).coeff i) =
        ((Nat.descFactorial (i + t) t : Nat) : F) • p.coeff (i + t) := by
  intro t
  induction t with
  | zero => intro p i; simp
  | succ t iht =>
      intro p i
      rw [Function.iterate_succ_apply', Polynomial.coeff_derivative, iht]
      have h1 : i + (t + 1) = (i + 1) + t := by omega
      rw [h1, Algebra.smul_def, Algebra.smul_def, MvPolynomial.algebraMap_eq]
      have hcast_eq : MvPolynomial.C ((Nat.descFactorial ((i + 1) + t) t : Nat) : F) *
          p.coeff ((i + 1) + t) * ((i : MvPolynomial (Fin k) F) + 1) =
          (MvPolynomial.C ((Nat.descFactorial ((i + 1) + t) t : Nat) : F) *
            MvPolynomial.C (((i + 1 : Nat) : F))) * p.coeff ((i + 1) + t) := by
        simp only [Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one]; ring
      rw [hcast_eq, ← map_mul]
      congr 2
      have hdf : Nat.descFactorial ((i + 1) + t) (t + 1) =
          Nat.descFactorial ((i + 1) + t) t * (i + 1) := by
        have := Nat.descFactorial_succ ((i + 1) + t) t
        have hsub : (i + 1) + t - t = i + 1 := by omega
        rw [hsub, mul_comm] at this; exact this
      rw [hdf, Nat.cast_mul]

/-- If `(Φ.coeff 0).coeff 0 = 0` and `(Φ.coeff 1).coeff 0 = 0`, then `HasLBWeight Φ 2`. -/
theorem hasLBWeight_two_of_coeff_zero {k : Nat} {F : Type} [CommSemiring F]
    {Φ : Polynomial (MvPolynomial (Fin k) F)}
    (h0 : (Φ.coeff 0).coeff 0 = 0) (h1 : (Φ.coeff 1).coeff 0 = 0) :
    HasLBWeight Φ 2 := by
  intro j μ hμ
  by_cases hj0 : j = 0
  · subst hj0
    have hpos := one_le_degree_of_ne_zero (fun (h : μ = 0) => MvPolynomial.mem_support_iff.mp hμ (h ▸ h0))
    omega
  · by_cases hj1 : j = 1
    · subst hj1
      have hpos := one_le_degree_of_ne_zero (fun (h : μ = 0) => MvPolynomial.mem_support_iff.mp hμ (h ▸ h1))
      omega
    · omega

/-- Helper: multiplying a polynomial by `u` with `(u.coeff 0).coeff 0 = 1` is injective modulo
`(⟨x⟩^{d+1}, z^N)`. -/
theorem poly_mul_unit_truncEq_zero {k : Nat} {F : Type} [Field F] {d N : Nat}
    {u Q : Polynomial (MvPolynomial (Fin k) F)}
    (hu : (u.coeff 0).coeff 0 = 1)
    (hzero : ∀ j < N, TruncEq d ((u * Q).coeff j) 0) :
    ∀ j < N, TruncEq d (Q.coeff j) 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
      intro hj
      -- Prove `(Q.coeff j).coeff μ = 0` by strong induction on `μ.degree ≤ d`
      have hdeg_ind : ∀ m ≤ d, ∀ μ : Fin k →₀ Nat, μ.degree = m → (Q.coeff j).coeff μ = 0 := by
        intro m
        induction m using Nat.strong_induction_on with
        | h m ihm =>
            intro hm μ hμ
            have htot := hzero j hj μ (by omega)
            rw [Polynomial.coeff_mul, MvPolynomial.coeff_sum] at htot
            simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at htot
            -- Split the antidiagonal sum at `(0, j)`: all `(a, b)` with `a > 0` have `b < j`, so
            -- `Q.coeff b ≡ 0 (mod x^{d+1})`!
            have hrest0 : ∀ x ∈ Finset.antidiagonal j, x ≠ (0, j) →
                (u.coeff x.1 * Q.coeff x.2).coeff μ = 0 := by
              intro ⟨a, b⟩ hab hne
              have hab_eq : a + b = j := Finset.mem_antidiagonal.mp hab
              have hb_lt : b < j := by
                by_contra hge; push Not at hge
                have ha0 : a = 0 := by omega
                have hb_eq : b = j := by omega
                exact hne (Prod.ext ha0 hb_eq)
              have hQb := ih b hb_lt (hb_lt.trans hj)
              rw [MvPolynomial.coeff_mul]
              refine Finset.sum_eq_zero fun ⟨μ₁, μ₂⟩ hμ12 => ?_
              have hsum_deg : μ₁.degree + μ₂.degree = μ.degree := by
                have := Finset.mem_antidiagonal.mp hμ12
                rw [← this]; exact (map_add _ _ _).symm
              have hμ2_le : μ₂.degree ≤ d := by omega
              have hqb0 : (Q.coeff b).coeff μ₂ = 0 := by
                have := hQb μ₂ hμ2_le
                simpa using this
              rw [hqb0, mul_zero]
            rw [Finset.sum_eq_single (0, j) hrest0 (by simp)] at htot
            -- Now expand `(u.coeff 0 * Q.coeff j).coeff μ = 0` using `(u.coeff 0).coeff 0 = 1`
            rw [MvPolynomial.coeff_mul] at htot
            have hinner0 : ∀ x ∈ Finset.antidiagonal μ, x ≠ (0, μ) →
                (u.coeff 0).coeff x.1 * (Q.coeff j).coeff x.2 = 0 := by
              intro ⟨μ₁, μ₂⟩ hμ12 hne
              have hμ12_eq : μ₁ + μ₂ = μ := Finset.mem_antidiagonal.mp hμ12
              have hμ1_ne : μ₁ ≠ 0 := by
                intro h0; subst h0; rw [zero_add] at hμ12_eq
                exact hne (Prod.ext rfl hμ12_eq)
              have hμ1_pos : 1 ≤ μ₁.degree := one_le_degree_of_ne_zero hμ1_ne
              have hdeg_add : μ₁.degree + μ₂.degree = μ.degree := by
                rw [← hμ12_eq]; exact (map_add _ _ _).symm
              have hμ2_lt : μ₂.degree < m := by omega
              rw [ihm μ₂.degree hμ2_lt (by omega) μ₂ rfl, mul_zero]
            rw [Finset.sum_eq_single (0, μ) hinner0 (by simp)] at htot
            rw [hu, one_mul] at htot
            exact htot
      intro μ hμ
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
      exact hdeg_ind μ.degree hμ μ rfl

/-- Helper: `h^r` has all nonzero monomials of degree `≥ r` whenever `h.coeff 0 = 0`. -/
theorem coeff_pow_eq_zero_of_degree_lt {k : Nat} {R : Type} [CommSemiring R]
    {h : MvPolynomial (Fin k) R} (h0 : h.coeff 0 = 0) :
    ∀ r : Nat, ∀ μ : Fin k →₀ Nat, μ.degree < r → (h ^ r).coeff μ = 0
  | 0, _, hlt => by omega
  | r + 1, μ, hlt => by
      rw [pow_succ, MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ⟨μ₁, μ₂⟩ hμ12 => ?_
      have hdeg : μ₁.degree + μ₂.degree = μ.degree := by
        rw [← Finset.mem_antidiagonal.mp hμ12]; exact (map_add _ _ _).symm
      by_cases hμ2 : μ₂ = 0
      · subst hμ2; rw [h0, mul_zero]
      · have hpos : 1 ≤ μ₂.degree := one_le_degree_of_ne_zero hμ2
        rw [coeff_pow_eq_zero_of_degree_lt h0 r μ₁ (by omega), zero_mul]

/-- **Pure-Polynomial Lagrange–Bürmann Inversion Theorem (`lagrange_burmann_poly_root`):**
Over any field `F` with `HasInvertibleUpTo F (2 * d)` (`d ≥ 1`), let `h : MvPolynomial (Fin k) F`
satisfy `h.coeff 0 = 0`, let `u : Polynomial (MvPolynomial (Fin k) F)` satisfy
`(u.coeff 0).coeff 0 = 1`, and set `Φ := Polynomial.X - (Polynomial.X - Polynomial.C h) * u`.
Then the finite closed-form sum `∑_{j=1}^{2d} j⁻¹ * (Φ ^ j).coeff (j - 1)` agrees with `h` up to
total degree `d`:
`TruncEq d (∑ j ∈ Finset.Icc 1 (2 * d), ((j : F)⁻¹ • (Φ ^ j).coeff (j - 1))) h`. -/
theorem lagrange_burmann_poly_root {k : Nat} {F : Type} [Field F] {d : Nat} (hd : 1 ≤ d)
    (hinv : HasInvertibleUpTo F (2 * d))
    {h : MvPolynomial (Fin k) F} (hh0 : h.coeff 0 = 0)
    {u : Polynomial (MvPolynomial (Fin k) F)} (hu0 : (u.coeff 0).coeff 0 = 1) :
    let Φ : Polynomial (MvPolynomial (Fin k) F) :=
      Polynomial.X - (Polynomial.X - Polynomial.C h) * u
    TruncEq d
      (∑ j ∈ Finset.Icc 1 (2 * d), ((j : F)⁻¹ • (Φ ^ j).coeff (j - 1)))
      h := by
  let N := 2 * d
  let g : Polynomial (MvPolynomial (Fin k) F) := (Polynomial.X - Polynomial.C h) * u
  let Φ : Polynomial (MvPolynomial (Fin k) F) := Polynomial.X - g
  -- Step 1: Verify `HasLBWeight Φ 2`, so `HasLBWeight (Φ ^ N) (2 * N)`.
  have hΦ0 : (Φ.coeff 0).coeff 0 = 0 := by
    have hcoeff0 : Φ.coeff 0 = h * u.coeff 0 := by
      simp [Φ, g, Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.mul_coeff_zero]
    rw [hcoeff0, MvPolynomial.coeff_mul, Finset.sum_eq_single (0, 0)]
    · rw [hh0, zero_mul]
    · intro x hx hne
      have := Finset.mem_antidiagonal.mp hx
      exfalso; apply hne
      exact Prod.ext (add_eq_zero.mp this).1 (add_eq_zero.mp this).2
    · simp
  have hΦ1 : (Φ.coeff 1).coeff 0 = 0 := by
    have hcoeff_g1 : g.coeff 1 = u.coeff 0 - h * u.coeff 1 := by
      dsimp only [g]
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]
    have hcoeff1 : Φ.coeff 1 = 1 - (u.coeff 0 - h * u.coeff 1) := by
      simp [Φ, Polynomial.coeff_sub, Polynomial.coeff_X_one, hcoeff_g1]
    rw [hcoeff1, mv_coeff_sub, mv_coeff_sub,
      MvPolynomial.coeff_one, ite_eq_left_iff.mpr (fun h => absurd rfl h), hu0]
    have hmul0 : (h * u.coeff 1).coeff 0 = 0 := by
      rw [MvPolynomial.coeff_mul, Finset.sum_eq_single (0, 0)]
      · rw [hh0, zero_mul]
      · intro x hx hne
        have := Finset.mem_antidiagonal.mp hx
        exfalso; apply hne
        exact Prod.ext (add_eq_zero.mp this).1 (add_eq_zero.mp this).2
      · simp
    rw [hmul0, sub_zero, sub_self]
  have hWΦ : HasLBWeight Φ 2 := hasLBWeight_two_of_coeff_zero hΦ0 hΦ1
  have hWΦN : HasLBWeight (Φ ^ N) (2 * N) := by
    simpa [mul_comm] using hasLBWeight_pow hWΦ N
  -- Step 2: Algebraic derivative trick! For every `j ∈ [1, N]`,
  -- `(j : F)⁻¹ • (Φ ^ j).coeff (j - 1) = (Φ ^ (j - 1) * (Φ - X * Φ')).coeff (j - 1)`!
  let Φ' : Polynomial (MvPolynomial (Fin k) F) := Polynomial.derivative Φ
  have hterm_eq : ∀ j ∈ Finset.Icc 1 N,
      ((j : F)⁻¹ • (Φ ^ j).coeff (j - 1)) =
        (Φ ^ (j - 1) * (Φ - Polynomial.X * Φ')).coeff (j - 1) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjN : j ≤ N := (Finset.mem_Icc.mp hj).2
    have hj_ne : (j : F) ≠ 0 := hinv j hj1 hjN
    have hderiv_pow : Polynomial.derivative (Φ ^ j) =
        Polynomial.C (MvPolynomial.C (j : F)) * (Φ ^ (j - 1) * Φ') := by
      rw [Polynomial.derivative_pow]
      have hcast : (j : Polynomial (MvPolynomial (Fin k) F)) = Polynomial.C (MvPolynomial.C (j : F)) := by
        simp
      rw [← mul_assoc]
      change (Polynomial.C (MvPolynomial.C (j : F)) * Φ ^ (j - 1)) * Φ' = _
      ring
    have hcoeff_deriv : (Polynomial.X * Polynomial.derivative (Φ ^ j)).coeff (j - 1) =
        ((j - 1 : Nat) : F) • (Φ ^ j).coeff (j - 1) := by
      cases j with
      | zero => omega
      | succ j' =>
          simp only [Nat.succ_sub_one]
          cases j' with
          | zero => simp
          | succ j'' =>
              rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]
              simp only [Nat.cast_add, Nat.cast_one]
              rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
              simp only [map_add, map_natCast, map_one]
              ring
    have hsub_id : Φ ^ j - Polynomial.C (MvPolynomial.C (j : F)⁻¹) * (Polynomial.X * Polynomial.derivative (Φ ^ j)) =
        Φ ^ (j - 1) * (Φ - Polynomial.X * Φ') := by
      rw [hderiv_pow]
      have hpow_split : Φ ^ j = Φ ^ (j - 1) * Φ := by
        conv_lhs => rw [← Nat.sub_add_cancel hj1, pow_succ]
      have hcan : Polynomial.C (MvPolynomial.C (j : F)⁻¹) * Polynomial.C (MvPolynomial.C (j : F)) =
          (1 : Polynomial (MvPolynomial (Fin k) F)) := by
        rw [← map_mul, ← map_mul, inv_mul_cancel₀ hj_ne, map_one, map_one]
      calc Φ ^ j - Polynomial.C (MvPolynomial.C (j : F)⁻¹) *
            (Polynomial.X * (Polynomial.C (MvPolynomial.C (j : F)) * (Φ ^ (j - 1) * Φ')))
          = Φ ^ (j - 1) * Φ -
            (Polynomial.C (MvPolynomial.C (j : F)⁻¹) * Polynomial.C (MvPolynomial.C (j : F))) *
              (Φ ^ (j - 1) * (Polynomial.X * Φ')) := by rw [hpow_split]; ring
        _ = Φ ^ (j - 1) * Φ - 1 * (Φ ^ (j - 1) * (Polynomial.X * Φ')) := by rw [hcan]
        _ = Φ ^ (j - 1) * (Φ - Polynomial.X * Φ') := by ring
    rw [← hsub_id, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hcoeff_deriv]
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    have hcoeff_comb : (1 : MvPolynomial (Fin k) F) - MvPolynomial.C (j : F)⁻¹ * MvPolynomial.C ((j - 1 : Nat) : F) =
        MvPolynomial.C (j : F)⁻¹ := by
      rw [← map_mul, ← map_one MvPolynomial.C, ← map_sub]
      congr 1
      have hcast_sub : ((j - 1 : Nat) : F) = (j : F) - 1 := by
        rw [Nat.cast_sub hj1, Nat.cast_one]
      rw [hcast_sub]
      field_simp [hj_ne]; ring
    calc MvPolynomial.C (j : F)⁻¹ * (Φ ^ j).coeff (j - 1)
        = (1 - MvPolynomial.C (j : F)⁻¹ * MvPolynomial.C ((j - 1 : Nat) : F)) * (Φ ^ j).coeff (j - 1) := by
          rw [hcoeff_comb]
      _ = (Φ ^ j).coeff (j - 1) -
            MvPolynomial.C (j : F)⁻¹ * (MvPolynomial.C ((j - 1 : Nat) : F) * (Φ ^ j).coeff (j - 1)) := by
          ring
  -- Step 3: Collapse the sum into `[z^{N-1}] ((Φ - X * Φ') * S)` where `S = ∑_{m=0}^{N-1} X^{N-1-m} * Φ^m`!
  let S : Polynomial (MvPolynomial (Fin k) F) :=
    ∑ m ∈ Finset.range N, Polynomial.X ^ (N - 1 - m) * Φ ^ m
  have hsum_eq : (∑ j ∈ Finset.Icc 1 N, ((j : F)⁻¹ • (Φ ^ j).coeff (j - 1))) =
      ((Φ - Polynomial.X * Φ') * S).coeff (N - 1) := by
    rw [Finset.sum_congr rfl hterm_eq]
    have hshift : (∑ j ∈ Finset.Icc 1 N, (Φ ^ (j - 1) * (Φ - Polynomial.X * Φ')).coeff (j - 1)) =
        ∑ m ∈ Finset.range N, (Φ ^ m * (Φ - Polynomial.X * Φ')).coeff m := by
      refine Finset.sum_nbij (fun j => j - 1)
        (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
        (fun j₁ h1 j₂ h2 heq => by
          dsimp only at heq
          have h1' := Finset.mem_Icc.mp h1; have h2' := Finset.mem_Icc.mp h2; omega)
        (fun m hm => ⟨m + 1, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hm; omega),
          Nat.add_sub_cancel m 1⟩)
        (fun _ _ => rfl)
    rw [hshift]
    dsimp only [S]
    rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmN : m < N := Finset.mem_range.mp hm
    have hmul : (Φ - Polynomial.X * Φ') * (Polynomial.X ^ (N - 1 - m) * Φ ^ m) =
        Polynomial.X ^ (N - 1 - m) * (Φ ^ m * (Φ - Polynomial.X * Φ')) := by ring
    rw [hmul, Polynomial.coeff_X_pow_mul']
    have hge : N - 1 - m ≤ N - 1 := by omega
    simp only [hge, ↓reduceIte]
    have hsub : N - 1 - (N - 1 - m) = m := by omega
    rw [hsub]
  dsimp only
  change TruncEq d (∑ j ∈ Finset.Icc 1 N, ((j : F)⁻¹ • (Φ ^ j).coeff (j - 1))) h
  rw [hsum_eq]
  -- Step 4: Telescoping geometric sum `g * S = X ^ N - Φ ^ N`!
  have hgeom : g * S = Polynomial.X ^ N - Φ ^ N := by
    have hg_eq : g = Polynomial.X - Φ := by dsimp only [Φ]; ring
    rw [hg_eq]
    have h1 := geom_sum₂_mul Polynomial.X Φ N
    -- `geom_sum₂_mul` gives `(∑ m ∈ range N, X^m * Φ^(N-1-m)) * (X - Φ) = X^N - Φ^N`
    have hrev : S = ∑ m ∈ Finset.range N, Polynomial.X ^ m * Φ ^ (N - 1 - m) := by
      dsimp only [S]
      refine Finset.sum_nbij (fun m => N - 1 - m)
        (fun m hm => Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega))
        (fun m₁ h1 m₂ h2 heq => by
          dsimp only at heq
          have := Finset.mem_range.mp h1; have := Finset.mem_range.mp h2; omega)
        (fun m hm => ⟨N - 1 - m, Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega),
          by dsimp only; have := Finset.mem_range.mp hm; omega⟩)
        (fun m hm => by
          have := Finset.mem_range.mp hm
          have : N - 1 - (N - 1 - m) = m := by omega
          rw [this])
    rw [hrev, mul_comm, h1]
  -- Step 5: Rewrite `Φ - X * Φ' = C h * u + X * (X - C h) * u'`
  let u' := Polynomial.derivative u
  have hfactor : Φ - Polynomial.X * Φ' =
      Polynomial.C h * u + Polynomial.X * (Polynomial.X - Polynomial.C h) * u' := by
    have hΦ'_eq : Φ' = 1 - (u + (Polynomial.X - Polynomial.C h) * u') := by
      dsimp only [Φ', Φ, g, u']
      rw [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_mul,
        Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C, sub_zero,
        one_mul]
    rw [hΦ'_eq]
    dsimp only [Φ, g]
    ring
  rw [hfactor, add_mul, Polynomial.coeff_add]
  -- Step 5a: Show `((X * (X - C h) * u') * S).coeff (N - 1) ≡ 0 (mod x^{d+1})`!
  let Q : Polynomial (MvPolynomial (Fin k) F) := (Polynomial.X - Polynomial.C h) * S
  have hQ_zero : ∀ j < N, TruncEq d (Q.coeff j) 0 := by
    apply poly_mul_unit_truncEq_zero hu0
    intro j hj μ hμ
    have huQ : u * Q = Polynomial.X ^ N - Φ ^ N := by
      calc u * Q = g * S := by dsimp only [Q, g]; ring
        _ = Polynomial.X ^ N - Φ ^ N := hgeom
    have hneN : j ≠ N := by omega
    rw [huQ, Polynomial.coeff_sub, Polynomial.coeff_X_pow, ite_eq_right_iff.mpr (fun h => absurd h hneN),
      zero_sub, mv_coeff_neg, mv_coeff_zero, neg_eq_zero]
    by_contra hne
    have hw := hWΦN j μ (MvPolynomial.mem_support_iff.mpr hne)
    omega
  have hpart2 : TruncEq d ((Polynomial.X * (Polynomial.X - Polynomial.C h) * u' * S).coeff (N - 1)) 0 := by
    have hrearr : Polynomial.X * (Polynomial.X - Polynomial.C h) * u' * S =
        Polynomial.X * (u' * Q) := by dsimp only [Q]; ring
    rw [hrearr]
    have hN1 : N - 1 = (N - 2) + 1 := by omega
    rw [hN1, Polynomial.coeff_X_mul, Polynomial.coeff_mul]
    intro μ hμ
    rw [MvPolynomial.coeff_sum]
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    refine Finset.sum_eq_zero fun ⟨a, b⟩ hab => ?_
    have hb_lt : b < N := by have := Finset.mem_antidiagonal.mp hab; omega
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ⟨μ₁, μ₂⟩ hμ12 => ?_
    have hdeg_eq : μ₁.degree + μ₂.degree = μ.degree := by
      rw [← Finset.mem_antidiagonal.mp hμ12]; exact (map_add _ _ _).symm
    have hqb : (Q.coeff b).coeff μ₂ = 0 := by
      have := hQ_zero b hb_lt μ₂ (by omega)
      simpa using this
    rw [hqb, mul_zero]
  -- Step 5b: Show `(u * S).coeff (N - 1) ≡ 1 (mod x^d)`, so `(C h * u * S).coeff (N - 1) ≡ h (mod x^{d+1})`!
  have huS_recur : ∀ m : Nat,
      (u * S).coeff m = h * (u * S).coeff (m + 1) + (Polynomial.X ^ N - Φ ^ N).coeff (m + 1) := by
    intro m
    have hrel : Polynomial.X * (u * S) - Polynomial.C h * (u * S) = Polynomial.X ^ N - Φ ^ N := by
      calc Polynomial.X * (u * S) - Polynomial.C h * (u * S) = g * S := by dsimp only [g]; ring
        _ = Polynomial.X ^ N - Φ ^ N := hgeom
    have hc := congrArg (fun p => p.coeff (m + 1)) hrel
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul] at hc
    exact eq_add_of_sub_eq' (by simpa [add_comm] using hc)
  have huS_iter : ∀ r : Nat, ∀ m : Nat,
      (u * S).coeff m =
        h ^ r * (u * S).coeff (m + r) +
        ∑ t ∈ Finset.range r, h ^ t * (Polynomial.X ^ N - Φ ^ N).coeff (m + 1 + t) := by
    intro r
    induction r with
    | zero => intro m; simp
    | succ r ih =>
        intro m
        rw [ih m, huS_recur (m + r), Finset.sum_range_succ, mul_add]
        have h1 : m + (r + 1) = m + r + 1 := by omega
        have h2 : m + 1 + r = m + r + 1 := by omega
        rw [h1, h2, pow_succ]; ring
  have huS_one : TruncEq (d - 1) ((u * S).coeff (N - 1)) 1 := by
    have hEq := huS_iter d (N - 1)
    rw [hEq]
    intro μ hμ
    rw [mv_coeff_add, MvPolynomial.coeff_sum]
    have htail0 : (h ^ d * (u * S).coeff (N - 1 + d)).coeff μ = 0 := by
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ⟨μ₁, μ₂⟩ hμ12 => ?_
      have hdeg : μ₁.degree + μ₂.degree = μ.degree := by
        rw [← Finset.mem_antidiagonal.mp hμ12]; exact (map_add _ _ _).symm
      rw [coeff_pow_eq_zero_of_degree_lt hh0 d μ₁ (by omega), zero_mul]
    rw [htail0, zero_add]
    have hsplit_t : ∀ t ∈ Finset.range d,
        (h ^ t * (Polynomial.X ^ N - Φ ^ N).coeff (N - 1 + 1 + t)).coeff μ =
          if t = 0 then (1 : MvPolynomial (Fin k) F).coeff μ else 0 := by
      intro t ht
      have ht_lt : t < d := Finset.mem_range.mp ht
      have hidx : N - 1 + 1 + t = N + t := by omega
      rw [hidx, Polynomial.coeff_sub, Polynomial.coeff_X_pow]
      have hΦNt0 : (h ^ t * (Φ ^ N).coeff (N + t)).coeff μ = 0 := by
        rw [MvPolynomial.coeff_mul]
        refine Finset.sum_eq_zero fun ⟨μ₁, μ₂⟩ hμ12 => ?_
        have hdeg : μ₁.degree + μ₂.degree = μ.degree := by
          rw [← Finset.mem_antidiagonal.mp hμ12]; exact (map_add _ _ _).symm
        by_cases h1 : μ₁.degree < t
        · rw [coeff_pow_eq_zero_of_degree_lt hh0 t μ₁ h1, zero_mul]
        · have h2 : ((Φ ^ N).coeff (N + t)).coeff μ₂ = 0 := by
            by_contra hne
            have hw := hWΦN (N + t) μ₂ (MvPolynomial.mem_support_iff.mpr hne)
            omega
          rw [h2, mul_zero]
      rw [mul_sub, mv_coeff_sub, hΦNt0, sub_zero]
      by_cases ht0 : t = 0
      · subst ht0; simp
      · have hne : N + t ≠ N := by omega
        simp only [hne, ht0, ↓reduceIte, mul_zero, mv_coeff_zero]
    rw [Finset.sum_congr rfl hsplit_t, Finset.sum_ite_eq']
    have h0d : (0 : Nat) ∈ Finset.range d := Finset.mem_range.mpr hd
    simp only [h0d, ↓reduceIte]
  have hpart1 : TruncEq d ((Polynomial.C h * u * S).coeff (N - 1)) h := by
    have hrearr : Polynomial.C h * u * S = Polynomial.C h * (u * S) := by ring
    rw [hrearr, Polynomial.coeff_C_mul]
    intro μ hμ
    have hdiff : (h * ((u * S).coeff (N - 1) - 1)).coeff μ = 0 := by
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ⟨μ₁, μ₂⟩ hμ12 => ?_
      have hdeg : μ₁.degree + μ₂.degree = μ.degree := by
        rw [← Finset.mem_antidiagonal.mp hμ12]; exact (map_add _ _ _).symm
      by_cases h1 : μ₁ = 0
      · subst h1; rw [hh0, zero_mul]
      · have hpos : 1 ≤ μ₁.degree := one_le_degree_of_ne_zero h1
        have h2 := huS_one μ₂ (by omega)
        rw [mv_coeff_sub, h2, sub_self, mul_zero]
    rw [mul_sub, mul_one, mv_coeff_sub, sub_eq_zero] at hdiff
    exact hdiff
  have hadd := truncEq_add hpart1 hpart2
  simpa using hadd

/-- 5-wire gadget for a single gate under affine substitution `v ↦ α v * X (φ v) + β v`. -/
private def affineSubstBlock {R : Type} [CommRing R] {m n : Nat}
    (α : Fin m → R) (φ : Fin m → Option (Fin n)) (β : Fin m → R)
    (g : ConstDepthGate R m) (base : Nat) : List (ConstDepthGate R n) :=
  match g with
  | .const c => [.const 0, .const 0, .const 0, .const 0, .const c]
  | .var v =>
      match φ v with
      | none => [.const 0, .const 0, .const 0, .const 0, .const (β v)]
      | some w => [.const (α v), .var w, .prod [base, base + 1], .const (β v),
          .sum [base + 2, base + 3]]
  | .sum ins => [.const 0, .const 0, .const 0, .const 0, .sum (ins.map fun u => 5 * u + 4)]
  | .prod ins => [.const 0, .const 0, .const 0, .const 0, .prod (ins.map fun u => 5 * u + 4)]

/-- Recursive gate-list builder for `affineSubstConstDepthCircuit`. -/
private def affineSubstGates {R : Type} [CommRing R] {m n : Nat}
    (α : Fin m → R) (φ : Fin m → Option (Fin n)) (β : Fin m → R) :
    List (ConstDepthGate R m) → Nat → List (ConstDepthGate R n)
  | [], _ => []
  | g :: gs, base => affineSubstBlock α φ β g base ++ affineSubstGates α φ β gs (base + 5)

private theorem affineSubstBlock_length {R : Type} [CommRing R] {m n : Nat}
    (α : Fin m → R) (φ : Fin m → Option (Fin n)) (β : Fin m → R)
    (g : ConstDepthGate R m) (b : Nat) : (affineSubstBlock α φ β g b).length = 5 := by
  cases g with
  | const _ => rfl
  | var v => cases hφ : φ v <;> simp [affineSubstBlock, hφ]
  | sum _ => rfl
  | prod _ => rfl

/-- Helper: affine substitution into a `ConstDepthAlgCircuit R n`:
replaces each variable `v : Fin n` by `α v * X (φ v) + β v` (or constant `β v` if `φ v = none`)
with additive product-depth overhead `≤ 1` and wire size `≤ 10 * C.wireSize`. -/
theorem affineSubstConstDepthCircuit {R : Type} [CommRing R] {m n : Nat}
    (α : Fin m → R) (φ : Fin m → Option (Fin n)) (β : Fin m → R)
    (C : ConstDepthAlgCircuit R m) (hWF : C.WellFormed) :
    ∃ C' : ConstDepthAlgCircuit R n,
      C'.WellFormed ∧
      C'.prodDepth ≤ C.prodDepth + 1 ∧
      C'.eval = MvPolynomial.aeval (fun v =>
        match φ v with
        | none => MvPolynomial.C (β v)
        | some w => MvPolynomial.C (α v) * MvPolynomial.X w + MvPolynomial.C (β v)) C.eval ∧
      C'.wireSize ≤ 10 * C.wireSize := by
  let ψ : Fin m → MvPolynomial (Fin n) R := fun v =>
    match φ v with
    | none => MvPolynomial.C (β v)
    | some w => MvPolynomial.C (α v) * MvPolynomial.X w + MvPolynomial.C (β v)
  have hbuild_len : ∀ (gs : List (ConstDepthGate R m)) (b : Nat),
      (affineSubstGates α φ β gs b).length = 5 * gs.length := by
    intro gs
    induction gs with
    | nil => intro _; rfl
    | cons g gs ih =>
        intro b
        simp only [affineSubstGates, List.length_append, affineSubstBlock_length, ih, List.length_cons]
        omega
  have hbuild_fan : ∀ (gs : List (ConstDepthGate R m)) (b : Nat),
      ((affineSubstGates α φ β gs b).map ConstDepthGate.fanIn).sum ≤
        (gs.map ConstDepthGate.fanIn).sum + 4 * gs.length := by
    intro gs
    induction gs with
    | nil => intro _; simp [affineSubstGates]
    | cons g gs ih =>
        intro b
        have hbf : ((affineSubstBlock α φ β g b).map ConstDepthGate.fanIn).sum ≤ g.fanIn + 4 := by
          cases g with
          | const _ => simp [affineSubstBlock, ConstDepthGate.fanIn]
          | var v => cases hφ : φ v <;> simp [affineSubstBlock, hφ, ConstDepthGate.fanIn]
          | sum ins => simp [affineSubstBlock, ConstDepthGate.fanIn]
          | prod ins => simp [affineSubstBlock, ConstDepthGate.fanIn]
        simp only [affineSubstGates, List.map_append, List.sum_append, List.map_cons,
          List.sum_cons, List.length_cons]
        have := ih (b + 5); omega
  let gs' := affineSubstGates α φ β C.gates 0
  let C' : ConstDepthAlgCircuit R n := { gates := gs', out := 5 * C.out + 4 }
  have hblock_get : ∀ (gs : List (ConstDepthGate R m)) (b : Nat) (j : Nat) (hj : j < gs.length)
      (off : Nat) (hoff : off < 5),
      let bgs := affineSubstGates α φ β gs b
      let bl := affineSubstBlock α φ β (gs[j]'hj) (b + 5 * j)
      bgs[5 * j + off]'(by dsimp only [bgs]; rw [hbuild_len]; omega) =
        bl[off]'(by dsimp only [bl]; rw [affineSubstBlock_length]; exact hoff) := by
    intro gs
    induction gs with
    | nil => intro _ _ hj; simp at hj
    | cons g gs ih =>
        intro b j hj off hoff
        have hbl : (affineSubstBlock α φ β g b).length = 5 := affineSubstBlock_length α φ β g b
        cases j with
        | zero =>
            simp only [Nat.mul_zero, Nat.zero_add, Nat.add_zero, affineSubstGates, List.getElem_cons_zero]
            rw [List.getElem_append_left (by omega)]
        | succ j =>
            simp only [affineSubstGates, List.getElem_cons_succ]
            rw [List.getElem_append_right (by omega)]
            have hsub : 5 * (j + 1) + off - (affineSubstBlock α φ β g b).length = 5 * j + off := by omega
            have hba : b + 5 * (j + 1) = b + 5 + 5 * j := by omega
            simp only [hsub, hba]
            exact ih (b + 5) j (Nat.lt_of_succ_lt_succ hj) off hoff
  have hWF' : C'.WellFormed := by
    refine ⟨fun i hi => ?_, ?_⟩
    · have hi' : i < 5 * C.gates.length := by simpa [C', gs', hbuild_len] using hi
      let j := i / 5
      let off := i % 5
      have hj : j < C.gates.length := by omega
      have hoff : off < 5 := by omega
      have hi_eq : i = 5 * j + off := by omega
      have hget := hblock_get C.gates 0 j hj off hoff
      simp only [Nat.zero_add] at hget
      have hgw := hWF.1 j hj
      change (gs'[i]'hi).WellFormed i
      let bl := affineSubstBlock α φ β (C.gates[j]'hj) (5 * j)
      have hbl_lt : off < bl.length := by rw [affineSubstBlock_length]; exact hoff
      have hEq : gs'[i]'hi = bl[off]'hbl_lt := by
        have h1 : gs'[i]'hi = gs'[5 * j + off]'(by rw [← hi_eq]; exact hi) := by congr 1
        exact h1.trans hget
      rw [hEq]
      have hoff_cases : off = 0 ∨ off = 1 ∨ off = 2 ∨ off = 3 ∨ off = 4 := by omega
      cases hg : C.gates[j]'hj with
      | const c =>
          rcases hoff_cases with h | h | h | h | h <;>
            simp [h, bl, hg, affineSubstBlock, ConstDepthGate.WellFormed]
      | var v =>
          cases hφv : φ v with
          | none =>
              rcases hoff_cases with h | h | h | h | h <;>
                simp [h, bl, hg, affineSubstBlock, hφv, ConstDepthGate.WellFormed]
          | some w =>
              rcases hoff_cases with h | h | h | h | h <;>
                simp only [h, bl, hg, affineSubstBlock, hφv, List.getElem_cons_zero,
                  List.getElem_cons_succ, ConstDepthGate.WellFormed]
              · intro u hu; simp at hu; rcases hu with rfl | rfl <;> omega
              · intro u hu; simp at hu; rcases hu with rfl | rfl <;> omega
      | sum ins =>
          rw [hg] at hgw
          rcases hoff_cases with h | h | h | h | h <;>
            simp only [h, bl, hg, affineSubstBlock, List.getElem_cons_zero,
              List.getElem_cons_succ, ConstDepthGate.WellFormed]
          intro u hu; simp at hu; rcases hu with ⟨u', hu', rfl⟩; have := hgw u' hu'; omega
      | prod ins =>
          rw [hg] at hgw
          rcases hoff_cases with h | h | h | h | h <;>
            simp only [h, bl, hg, affineSubstBlock, List.getElem_cons_zero,
              List.getElem_cons_succ, ConstDepthGate.WellFormed]
          intro u hu; simp at hu; rcases hu with ⟨u', hu', rfl⟩; have := hgw u' hu'; omega
    · rcases hWF.2 with h0 | hlt
      · exact Or.inl (by simp [C', gs', hbuild_len, h0])
      · exact Or.inr (by simp [C', gs', hbuild_len]; omega)
  have hind : ∀ j < C.gates.length,
      C'.evalWire (5 * j + 4) = MvPolynomial.aeval ψ (C.evalWire j) ∧
      C'.wireProdDepth (5 * j + 4) ≤ C.wireProdDepth j + 1 := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
        intro hj
        have hlt4 : 5 * j + 4 < C'.gates.length := by simp [C', gs', hbuild_len]; omega
        have hgw := hWF.1 j hj
        rw [C'.evalWire_eq_gate hWF' hlt4, C.evalWire_eq_gate hWF hj,
          C'.wireProdDepth_eq_gate hWF' hlt4, C.wireProdDepth_eq_gate hWF hj]
        let bl4 := affineSubstBlock α φ β (C.gates[j]'hj) (5 * j)
        have hbl4 : 4 < bl4.length := by rw [affineSubstBlock_length]; omega
        have hget4 : C'.gates[5 * j + 4]'hlt4 = bl4[4]'hbl4 := by
          simpa [C', gs', bl4] using hblock_get C.gates 0 j hj 4 (by omega)
        rw [hget4]
        cases hg : C.gates[j]'hj with
        | const c => simp [bl4, hg, affineSubstBlock, evalConstDepthGate, gateProdDepth]
        | var v =>
            cases hφv : φ v with
            | none => simp [bl4, hg, affineSubstBlock, evalConstDepthGate, gateProdDepth, ψ, hφv]
            | some w =>
                have hget_off : ∀ off (hoff : off < 5),
                    let blv := affineSubstBlock α φ β (.var v) (5 * j)
                    C'.gates[5 * j + off]'(by simp [C', gs', hbuild_len]; omega) =
                      blv[off]'(by dsimp only [blv]; rw [affineSubstBlock_length]; exact hoff) := fun off hoff => by
                  simpa [C', gs', hg] using hblock_get C.gates 0 j hj off hoff
                have he0 : C'.evalWire (5 * j) = MvPolynomial.C (α v) := by
                  have h0 := hget_off 0 (by omega); simp only [Nat.add_zero] at h0
                  rw [C'.evalWire_eq_gate hWF' (by simp [C', gs', hbuild_len]; omega), h0]
                  simp [affineSubstBlock, hφv, evalConstDepthGate]
                have he1 : C'.evalWire (5 * j + 1) = MvPolynomial.X w := by
                  rw [C'.evalWire_eq_gate hWF' (by simp [C', gs', hbuild_len]; omega),
                    hget_off 1 (by omega)]; simp [affineSubstBlock, hφv, evalConstDepthGate]
                have he2 : C'.evalWire (5 * j + 2) = MvPolynomial.C (α v) * MvPolynomial.X w := by
                  rw [C'.evalWire_eq_gate hWF' (by simp [C', gs', hbuild_len]; omega),
                    hget_off 2 (by omega)]
                  simp only [affineSubstBlock, hφv, List.getElem_cons_succ, List.getElem_cons_zero,
                    evalConstDepthGate, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
                  change C'.evalWire (5 * j) * C'.evalWire (5 * j + 1) = _
                  rw [he0, he1]
                have he3 : C'.evalWire (5 * j + 3) = MvPolynomial.C (β v) := by
                  rw [C'.evalWire_eq_gate hWF' (by simp [C', gs', hbuild_len]; omega),
                    hget_off 3 (by omega)]; simp [affineSubstBlock, hφv, evalConstDepthGate]
                have hp0 : C'.wireProdDepth (5 * j) = 0 := by
                  have h0 := hget_off 0 (by omega); simp only [Nat.add_zero] at h0
                  rw [C'.wireProdDepth_eq_gate hWF' (by simp [C', gs', hbuild_len]; omega), h0]
                  simp [affineSubstBlock, hφv, gateProdDepth]
                have hp1 : C'.wireProdDepth (5 * j + 1) = 0 := by
                  rw [C'.wireProdDepth_eq_gate hWF' (by simp [C', gs', hbuild_len]; omega),
                    hget_off 1 (by omega)]; simp [affineSubstBlock, hφv, gateProdDepth]
                have hp2 : C'.wireProdDepth (5 * j + 2) = 1 := by
                  rw [C'.wireProdDepth_eq_gate hWF' (by simp [C', gs', hbuild_len]; omega),
                    hget_off 2 (by omega)]
                  simp only [affineSubstBlock, hφv, List.getElem_cons_succ, List.getElem_cons_zero,
                    gateProdDepth, List.map_cons, List.map_nil]
                  change listMax [C'.wireProdDepth (5 * j), C'.wireProdDepth (5 * j + 1)] + 1 = 1
                  rw [hp0, hp1]; rfl
                have hp3 : C'.wireProdDepth (5 * j + 3) = 0 := by
                  rw [C'.wireProdDepth_eq_gate hWF' (by simp [C', gs', hbuild_len]; omega),
                    hget_off 3 (by omega)]; simp [affineSubstBlock, hφv, gateProdDepth]
                constructor
                · simp only [bl4, hg, affineSubstBlock, hφv, List.getElem_cons_succ,
                    List.getElem_cons_zero, evalConstDepthGate, List.map_cons, List.map_nil,
                    List.sum_cons, List.sum_nil, add_zero, MvPolynomial.aeval_X, ψ]
                  change C'.evalWire (5 * j + 2) + C'.evalWire (5 * j + 3) = _
                  rw [he2, he3]
                · simp only [bl4, hg, affineSubstBlock, hφv, List.getElem_cons_succ,
                    List.getElem_cons_zero, gateProdDepth, List.map_cons, List.map_nil]
                  change listMax [C'.wireProdDepth (5 * j + 2), C'.wireProdDepth (5 * j + 3)] ≤ 0 + 1
                  rw [hp2, hp3]; decide
        | sum ins =>
            rw [hg] at hgw
            simp only [bl4, hg, affineSubstBlock, List.getElem_cons_succ, List.getElem_cons_zero,
              evalConstDepthGate, gateProdDepth]
            constructor
            · rw [List.map_map, map_list_sum, List.map_map]
              congr 1
              refine List.map_congr_left fun u hu => ?_
              have huj : u < j := hgw u hu
              exact (ih u huj (huj.trans hj)).1
            · rw [List.map_map, listMax_le_iff]
              intro x hx
              rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
              have huj : u < j := hgw u hu
              have hstep := (ih u huj (huj.trans hj)).2
              have hle_m : C.wireProdDepth u ≤ listMax (ins.map (natAt C.wireProdDepths)) :=
                le_listMax (List.mem_map.mpr ⟨u, hu, rfl⟩)
              exact hstep.trans (Nat.add_le_add_right hle_m 1)
        | prod ins =>
            rw [hg] at hgw
            simp only [bl4, hg, affineSubstBlock, List.getElem_cons_succ, List.getElem_cons_zero,
              evalConstDepthGate, gateProdDepth]
            constructor
            · rw [List.map_map, map_list_prod, List.map_map]
              congr 1
              refine List.map_congr_left fun u hu => ?_
              have huj : u < j := hgw u hu
              exact (ih u huj (huj.trans hj)).1
            · rw [List.map_map]
              have hlm : listMax (ins.map (natAt C'.wireProdDepths ∘ fun u => 5 * u + 4)) ≤
                  listMax (ins.map (natAt C.wireProdDepths)) + 1 := by
                rw [listMax_le_iff]
                intro x hx
                rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
                have huj : u < j := hgw u hu
                have hstep := (ih u huj (huj.trans hj)).2
                have hle_m : C.wireProdDepth u ≤ listMax (ins.map (natAt C.wireProdDepths)) :=
                  le_listMax (List.mem_map.mpr ⟨u, hu, rfl⟩)
                exact hstep.trans (Nat.add_le_add_right hle_m 1)
              omega
  have hwire : C'.wireSize ≤ 10 * C.wireSize := by
    unfold ConstDepthAlgCircuit.wireSize
    dsimp only [C', gs']
    rw [hbuild_len]
    have hbf := hbuild_fan C.gates 0
    omega
  rcases hWF.2 with h0 | hlt
  · have h0' : C'.gates.length = 0 := by simp [C', gs', hbuild_len, h0]
    have he1 : C'.eval = 0 := by
      change polyAt C'.wireVals C'.out = 0; unfold polyAt
      have : C'.wireVals[C'.out]? = none := List.getElem?_eq_none (by simp [ConstDepthAlgCircuit.wireVals_length, h0'])
      simp [this]
    have he2 : C.eval = 0 := by
      change polyAt C.wireVals C.out = 0; unfold polyAt
      have : C.wireVals[C.out]? = none := List.getElem?_eq_none (by simp [ConstDepthAlgCircuit.wireVals_length, h0])
      simp [this]
    have hp1 : C'.prodDepth = 0 := by
      change natAt C'.wireProdDepths C'.out = 0; unfold natAt
      have hlen_pd : C'.wireProdDepths.length = 0 := by
        simp [ConstDepthAlgCircuit.wireProdDepths, prodDepthPrefix_length, h0']
      have : C'.wireProdDepths[C'.out]? = none := List.getElem?_eq_none (by omega)
      simp [this]
    exact ⟨C', hWF', by omega, by rw [he1, he2, map_zero], hwire⟩
  · have h := hind C.out hlt
    exact ⟨C', hWF', h.2, h.1, hwire⟩

/-- Helper: raise a `ConstDepthAlgCircuit R n` to the `p`-th power (`p ≥ 1`) via a single fan-in-`p`
product gate, increasing product depth by at most `+1` and wire size by `p + 1`. -/
theorem powConstDepthCircuit {R : Type} [CommRing R] {n : Nat}
    (C : ConstDepthAlgCircuit R n) (hWF : C.WellFormed) (p : Nat) (hp : 1 ≤ p) :
    ∃ C' : ConstDepthAlgCircuit R n,
      C'.WellFormed ∧
      C'.prodDepth ≤ C.prodDepth + 1 ∧
      C'.eval = C.eval ^ p ∧
      C'.wireSize ≤ C.wireSize + p + 2 := by
  rcases hWF.2 with h0 | hlt
  · refine ⟨{ gates := [.const 0], out := 0 }, ⟨fun i hi => by
      have : i = 0 := by simp at hi; omega
      subst this; trivial, Or.inr (by simp)⟩, ?_, ?_, ?_⟩
    · change (ConstDepthAlgCircuit.mk [.const 0] 0).wireProdDepth 0 ≤ _; simp [ConstDepthAlgCircuit.wireProdDepth,
        ConstDepthAlgCircuit.wireProdDepths, prodDepthPrefix, gateProdDepth, natAt]
    · have hC0 : C.eval = 0 := by
        change polyAt C.wireVals C.out = 0; unfold polyAt
        have : C.wireVals[C.out]? = none := List.getElem?_eq_none (by simp [ConstDepthAlgCircuit.wireVals_length, h0])
        simp [this]
      rw [hC0, zero_pow (by omega)]
      simp [ConstDepthAlgCircuit.eval, ConstDepthAlgCircuit.evalWire, ConstDepthAlgCircuit.wireVals,
        evalConstDepthPrefix, evalConstDepthGate, polyAt]
    · unfold ConstDepthAlgCircuit.wireSize
      simp only [List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, ConstDepthGate.fanIn]
      omega
  · let C' : ConstDepthAlgCircuit R n :=
      { gates := C.gates ++ [.prod (List.replicate p C.out)], out := C.gates.length }
    have hWF' : C'.WellFormed := by
      refine ⟨fun i hi => ?_, Or.inr (by simp [C'])⟩
      simp only [C', List.length_append, List.length_singleton] at hi ⊢
      by_cases hil : i < C.gates.length
      · rw [List.getElem_append_left hil]; exact hWF.1 i hil
      · have hi_eq : i = C.gates.length := by omega
        subst hi_eq
        rw [List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_cons_zero]
        intro w hw
        rw [List.mem_replicate] at hw
        rw [hw.2]; exact hlt
    have hpref : ∀ j < C.gates.length, C'.evalWire j = C.evalWire j ∧
        C'.wireProdDepth j = C.wireProdDepth j := by
      intro j
      induction j using Nat.strong_induction_on with
      | h j ih =>
          intro hj
          rw [C'.evalWire_eq_gate hWF' (by simp [C']; omega), C.evalWire_eq_gate hWF hj,
            C'.wireProdDepth_eq_gate hWF' (by simp [C']; omega), C.wireProdDepth_eq_gate hWF hj]
          simp only [C', List.getElem_append_left hj]
          have hgw := hWF.1 j hj
          cases hg : C.gates[j]'hj with
          | const _ => exact ⟨rfl, rfl⟩
          | var _ => exact ⟨rfl, rfl⟩
          | sum ins =>
              rw [hg] at hgw; dsimp only [evalConstDepthGate, gateProdDepth]
              constructor
              · congr 1; refine List.map_congr_left fun u hu => (ih u (hgw u hu) ((hgw u hu).trans hj)).1
              · congr 1; refine List.map_congr_left fun u hu => (ih u (hgw u hu) ((hgw u hu).trans hj)).2
          | prod ins =>
              rw [hg] at hgw; dsimp only [evalConstDepthGate, gateProdDepth]
              constructor
              · congr 1; refine List.map_congr_left fun u hu => (ih u (hgw u hu) ((hgw u hu).trans hj)).1
              · congr 2; refine List.map_congr_left fun u hu => (ih u (hgw u hu) ((hgw u hu).trans hj)).2
    have hev : C'.eval = C.eval ^ p := by
      change C'.evalWire C.gates.length = C.eval ^ p
      rw [C'.evalWire_eq_gate hWF' (by simp [C'])]
      simp only [C', List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
        evalConstDepthGate, List.map_replicate, List.prod_replicate]
      change C'.evalWire C.out ^ p = C.eval ^ p
      rw [(hpref C.out hlt).1]; rfl
    have hpd : C'.prodDepth ≤ C.prodDepth + 1 := by
      change C'.wireProdDepth C.gates.length ≤ C.prodDepth + 1
      rw [C'.wireProdDepth_eq_gate hWF' (by simp [C'])]
      simp only [C', List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero,
        gateProdDepth, List.map_replicate]
      change listMax (List.replicate p (natAt C'.wireProdDepths C.out)) + 1 ≤ C.prodDepth + 1
      have hlm : listMax (List.replicate p (natAt C'.wireProdDepths C.out)) ≤ C.prodDepth := by
        rw [listMax_le_iff]
        intro x hx
        rw [List.mem_replicate] at hx
        rw [hx.2]
        exact le_of_eq (hpref C.out hlt).2
      omega
    have hws : C'.wireSize ≤ C.wireSize + p + 2 := by
      unfold ConstDepthAlgCircuit.wireSize
      simp only [C', List.length_append, List.length_singleton, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton, ConstDepthGate.fanIn, List.length_replicate]
      omega
    exact ⟨C', hWF', hpd, hev, hws⟩

/-- Index permutation moving `Fin.last k` to `0` and shifting `Fin.castSucc i` to `i.succ`. -/
private def finLastToZero (k : Nat) : Fin (k + 1) ≃ Fin (k + 1) where
  toFun i := if h : i.val < k then ⟨i.val + 1, by omega⟩ else 0
  invFun j := if h : j.val = 0 then Fin.last k else ⟨j.val - 1, by omega⟩
  left_inv i := by
    ext; dsimp only; by_cases h : i.val < k
    · simp only [h, ↓reduceDIte]; have hne : i.val + 1 ≠ 0 := by omega
      simp only [hne, ↓reduceDIte]; omega
    · simp only [h, ↓reduceDIte, Fin.val_zero, Fin.val_last]; omega
  right_inv j := by
    ext; dsimp only; by_cases h : j.val = 0
    · simp only [h, ↓reduceDIte, Fin.val_last, lt_self_iff_false, Fin.val_zero]
    · simp only [h, ↓reduceDIte]
      have hlt : j.val - 1 < k := by omega
      simp only [hlt, ↓reduceDIte]; omega

/-- Exponent vector appending `j` in the last coordinate `Fin.last k`. -/
noncomputable def finsuppSnoc {k : Nat} (μ : Fin k →₀ Nat) (j : Nat) : Fin (k + 1) →₀ Nat :=
  (Finsupp.cons j μ).mapDomain (finLastToZero k).symm

/-- Algebra equivalence isolating the last variable `Fin.last k` as the univariate indeterminate. -/
noncomputable def mvLastVarEquiv (R : Type) [CommSemiring R] (k : Nat) :
    MvPolynomial (Fin (k + 1)) R ≃ₐ[R] Polynomial (MvPolynomial (Fin k) R) :=
  (MvPolynomial.renameEquiv R (finLastToZero k)).trans (MvPolynomial.finSuccEquiv R k)

private theorem mvLastVarEquiv_C {R : Type} [CommSemiring R] (k : Nat) (r : R) :
    mvLastVarEquiv R k (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := by
  rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]; rfl

private theorem mvLastVarEquiv_X_last {R : Type} [CommSemiring R] (k : Nat) :
    mvLastVarEquiv R k (MvPolynomial.X (Fin.last k)) = Polynomial.X := by
  rw [mvLastVarEquiv, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
  have h0 : finLastToZero k (Fin.last k) = 0 := by simp [finLastToZero]
  rw [h0, MvPolynomial.finSuccEquiv_X_zero]

private theorem mvLastVarEquiv_rename_castSucc {R : Type} [CommSemiring R] (k : Nat)
    (p : MvPolynomial (Fin k) R) :
    mvLastVarEquiv R k (MvPolynomial.rename Fin.castSucc p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [MvPolynomial.rename_C, mvLastVarEquiv_C]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
      have hX : mvLastVarEquiv R k (MvPolynomial.X (Fin.castSucc i)) = Polynomial.C (MvPolynomial.X i) := by
        rw [mvLastVarEquiv, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X]
        have hval : finLastToZero k (Fin.castSucc i) = i.succ := by ext; simp [finLastToZero, i.isLt]
        rw [hval, MvPolynomial.finSuccEquiv_X_succ]
      rw [map_mul, MvPolynomial.rename_X, map_mul, hp, hX, map_mul]

private theorem mvLastVarEquiv_coeff_coeff {R : Type} [CommSemiring R] (k : Nat)
    (p : MvPolynomial (Fin (k + 1)) R) (j : Nat) (μ : Fin k →₀ Nat) :
    ((mvLastVarEquiv R k p).coeff j).coeff μ = p.coeff (finsuppSnoc μ j) := by
  rw [mvLastVarEquiv, AlgEquiv.trans_apply, MvPolynomial.finSuccEquiv_coeff_coeff]
  change (MvPolynomial.rename (finLastToZero k) p).coeff (Finsupp.cons j μ) = p.coeff (finsuppSnoc μ j)
  have hmap : Finsupp.mapDomain (finLastToZero k) (finsuppSnoc μ j) = Finsupp.cons j μ := by
    unfold finsuppSnoc
    rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
  rw [← hmap, MvPolynomial.coeff_rename_mapDomain _ (finLastToZero k).injective]

private theorem finsupp_snoc_degree {k : Nat} (μ : Fin k →₀ Nat) (j : Nat) :
    (finsuppSnoc μ j).degree = μ.degree + j := by
  have hdeg_univ : ∀ {m : Nat} (f : Fin m →₀ Nat), f.degree = ∑ i : Fin m, f i := fun f => by
    rw [Finsupp.degree_apply]
    exact Finset.sum_subset (Finset.subset_univ _) (fun _ _ hv => Finsupp.notMem_support_iff.mp hv)
  rw [hdeg_univ, hdeg_univ]
  have h1 : (∑ i : Fin (k + 1), finsuppSnoc μ j i) = ∑ i : Fin (k + 1), Finsupp.cons j μ i := by
    unfold finsuppSnoc
    rw [← Equiv.sum_comp (finLastToZero k).symm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finsupp.mapDomain_apply, Finsupp.sum]
    by_cases hi : i ∈ (Finsupp.cons j μ).support
    · rw [Finset.sum_eq_single i]
      · simp
      · intro a _ hne; simp [(finLastToZero k).symm.injective.eq_iff, hne]
      · intro h; exact absurd hi h
    · rw [Finsupp.notMem_support_iff.mp hi]
      refine Finset.sum_eq_zero fun a ha => ?_
      have hne : a ≠ i := fun h => hi (h ▸ ha)
      simp [(finLastToZero k).symm.injective.eq_iff, hne]
  rw [h1, Fin.sum_univ_succ]; simp [Finsupp.cons_zero, Finsupp.cons_succ, add_comm]

private theorem mv_totalDegree_aeval_le_of_deg_le_one {R : Type} [CommRing R] {m n : Nat}
    (f : Fin m → MvPolynomial (Fin n) R) (hf : ∀ i, (f i).totalDegree ≤ 1)
    (P : MvPolynomial (Fin m) R) :
    (MvPolynomial.aeval f P).totalDegree ≤ P.totalDegree := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]; intro μ hμ
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc (∑ i : Fin m, (f i ^ μ i).totalDegree)
      ≤ ∑ i : Fin m, μ i := Finset.sum_le_sum fun i _ =>
        (MvPolynomial.totalDegree_pow _ _).trans (by have := hf i; nlinarith)
    _ = μ.degree := (Finsupp.sum_fintype μ (fun _ e => e) (fun _ => rfl)).symm
    _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hμ

private theorem mv_support_mul_mem {R : Type} [CommSemiring R] {σ : Type}
    {p q : MvPolynomial σ R} {μ : σ →₀ Nat} (hμ : μ ∈ (p * q).support) :
    ∃ μ₁ ∈ p.support, ∃ μ₂ ∈ q.support, μ₁ + μ₂ = μ := by
  classical
  have hne := MvPolynomial.mem_support_iff.mp hμ
  rw [MvPolynomial.coeff_mul] at hne
  obtain ⟨⟨μ₁, μ₂⟩, h12, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨μ₁, MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul ht),
    μ₂, MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul ht),
    Finset.mem_antidiagonal.mp h12⟩

/-- Helper: extract the `r`-th coefficient in the last variable `z : Fin (k + 1)` of a polynomial
computed by a `ConstDepthAlgCircuit F (k + 1)` of total degree `≤ D`, via univariate Lagrange
interpolation (`D + 1` evaluations), with additive product-depth overhead `≤ 2` and wire size
`≤ 12 * (D + 1) * C.wireSize + 10 * (D + 1) + 4`. -/
theorem extractLastVarCoeffCircuit {F : Type} [Field F] {k D : Nat}
    (hinv : HasInvertibleUpTo F D)
    (C : ConstDepthAlgCircuit F (k + 1)) (hWF : C.WellFormed)
    (hdeg : C.eval.totalDegree ≤ D) (r : Nat) :
    ∃ C' : ConstDepthAlgCircuit F k,
      C'.WellFormed ∧
      C'.prodDepth ≤ C.prodDepth + 2 ∧
      C'.eval = (mvLastVarEquiv F k C.eval).coeff r ∧
      C'.wireSize ≤ 12 * (D + 1) * C.wireSize + 10 * (D + 1) + 4 := by
  let t : Fin (D + 1) → F := fun a => (a.val : F)
  have ht : Function.Injective t := natCast_injective_of_hasInvertibleUpTo hinv
  have heval_each : ∀ a : Fin (D + 1),
      ∃ Ca : ConstDepthAlgCircuit F k,
        Ca.WellFormed ∧ Ca.prodDepth ≤ C.prodDepth + 1 ∧
        Ca.eval = MvPolynomial.aeval (fun v : Fin (k + 1) =>
          if h : v.val < k then MvPolynomial.X ⟨v.val, h⟩ else MvPolynomial.C (t a)) C.eval ∧
        Ca.wireSize ≤ 10 * C.wireSize := fun a => by
    let α : Fin (k + 1) → F := fun v => if v.val < k then 1 else 0
    let φ : Fin (k + 1) → Option (Fin k) := fun v => if h : v.val < k then some ⟨v.val, h⟩ else none
    let β : Fin (k + 1) → F := fun v => if v.val < k then 0 else t a
    obtain ⟨Ca, h1, h2, h3, h4⟩ := affineSubstConstDepthCircuit α φ β C hWF
    refine ⟨Ca, h1, h2, ?_, h4⟩
    rw [h3]; congr 2; funext v; dsimp only [α, φ, β]; split_ifs with h <;> simp
  choose Ca hCa using heval_each
  let terms := (List.finRange (D + 1)).map fun a => (lagrangeCoeff t r a, Ca a)
  obtain ⟨C', hWF', hPD', hev', hws'⟩ := linCombConstDepthCircuits terms (C.prodDepth + 1)
    (fun p hp => by rcases List.mem_map.mp hp with ⟨a, _, rfl⟩; exact ⟨(hCa a).1, (hCa a).2.1⟩)
  refine ⟨C', hWF', hPD', ?_, ?_⟩
  · let Q := mvLastVarEquiv F k C.eval
    have hQ_deg : Q.natDegree ≤ D := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      ext μ
      rw [mvLastVarEquiv_coeff_coeff]
      simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
      by_contra hne
      have htd : (finsuppSnoc μ j).degree ≤ C.eval.totalDegree :=
        MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
      have hsnoc := finsupp_snoc_degree μ j
      omega
    have hCa_eq : ∀ a : Fin (D + 1),
        (Ca a).eval = ∑ j ∈ Finset.range (D + 1), ((t a) ^ j) • Q.coeff j := by
      intro a
      rw [(hCa a).2.2.1]
      have hQ_eq : C.eval = (mvLastVarEquiv F k).symm Q := by
        simp [Q]
      have hsub_eval : ∀ p : Polynomial (MvPolynomial (Fin k) F),
          MvPolynomial.aeval (fun v : Fin (k + 1) =>
            if h : v.val < k then MvPolynomial.X ⟨v.val, h⟩ else MvPolynomial.C (t a))
            ((mvLastVarEquiv F k).symm p) =
          p.eval (MvPolynomial.C (t a)) := by
        intro p
        induction p using Polynomial.induction_on' with
        | add p₁ p₂ ih1 ih2 => simp [map_add, ih1, ih2]
        | monomial j c =>
            rw [Polynomial.eval_monomial]
            have hmono : (mvLastVarEquiv F k).symm (Polynomial.monomial j c) =
                MvPolynomial.rename Fin.castSucc c * MvPolynomial.X (Fin.last k) ^ j := by
              apply (mvLastVarEquiv F k).injective
              simp [mvLastVarEquiv_rename_castSucc, mvLastVarEquiv_X_last,
                Polynomial.C_mul_X_pow_eq_monomial]
            rw [hmono, map_mul, map_pow, MvPolynomial.aeval_X]
            simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte]
            congr 1
            rw [MvPolynomial.aeval_rename]
            have : ((fun v : Fin (k + 1) => if h : v.val < k then
                (MvPolynomial.X ⟨v.val, h⟩ : MvPolynomial (Fin k) F) else MvPolynomial.C (t a)) ∘ Fin.castSucc) =
                MvPolynomial.X := by
              funext i; simp [i.isLt]
            rw [this, MvPolynomial.aeval_X_left_apply]
      rw [hQ_eq, hsub_eval, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hQ_deg)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_pow, mul_comm]
    rw [hev']
    dsimp only [terms]
    rw [List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]
    calc (∑ a : Fin (D + 1), lagrangeCoeff t r a • (Ca a).eval)
        = ∑ a : Fin (D + 1), lagrangeCoeff t r a • ∑ j ∈ Finset.range (D + 1), ((t a) ^ j) • Q.coeff j :=
          Finset.sum_congr rfl fun a _ => by rw [hCa_eq a]
      _ = ∑ j ∈ Finset.range (D + 1),
            (∑ a : Fin (D + 1), lagrangeCoeff t r a * (t a) ^ j) • Q.coeff j := by
          simp_rw [Finset.smul_sum, smul_smul, Finset.sum_comm (s := Finset.univ)]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_smul.symm
      _ = ∑ j ∈ Finset.range (D + 1), (if j = r then (1 : F) else 0) • Q.coeff j := by
          refine Finset.sum_congr rfl fun j hj => by
            rw [lagrangeCoeff_vandermonde ht r j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      _ = Q.coeff r := by
          by_cases hrD : r ≤ D
          · rw [Finset.sum_eq_single r]
            · simp
            · intro j _ hne; simp [hne]
            · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hrD)) hnot
          · have hQ0 : Q.coeff r = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
            rw [hQ0]
            refine Finset.sum_eq_zero fun j hj => ?_
            have : j ≠ r := by have := Finset.mem_range.mp hj; omega
            simp [this]
  · have hsum_le : (terms.map fun p => p.2.wireSize + 5).sum ≤ (D + 1) * (10 * C.wireSize + 5) := by
      dsimp only [terms]; rw [List.map_map]
      calc ((List.finRange (D + 1)).map fun a => (Ca a).wireSize + 5).sum
          = ∑ a : Fin (D + 1), ((Ca a).wireSize + 5) := by rw [← List.ofFn_eq_map, List.sum_ofFn]
        _ ≤ ∑ _a : Fin (D + 1), (10 * C.wireSize + 5) :=
            Finset.sum_le_sum fun a _ => by have := (hCa a).2.2.2; omega
        _ = (D + 1) * (10 * C.wireSize + 5) := by simp
    have hlen : terms.length = D + 1 := by simp [terms]
    rw [hlen] at hws'
    nlinarith

/-- Helper: extract the `e`-th homogeneous component with respect to a subset of variables (scaling
the `δ` variables `k ≤ idx < k + m` by `t`, keeping `x` and `z` fixed) in a `ConstDepthAlgCircuit`,
with additive product-depth overhead `≤ 2` and wire size `≤ 12 * (D + 1) * C.wireSize + 10 * (D + 1) + 4`. -/
theorem extractMiddleHomogCircuit {F : Type} [Field F] {k m D : Nat}
    (hinv : HasInvertibleUpTo F D)
    (C : ConstDepthAlgCircuit F (k + m + 1)) (hWF : C.WellFormed)
    (hdeg : C.eval.totalDegree ≤ D) (e : Nat) :
    ∃ C' : ConstDepthAlgCircuit F (k + m + 1),
      C'.WellFormed ∧
      C'.prodDepth ≤ C.prodDepth + 2 ∧
      (∀ μ : Fin (k + m + 1) →₀ Nat,
        C'.eval.coeff μ =
          if (∑ j : Fin m, μ ⟨k + j.val, by omega⟩) = e then C.eval.coeff μ else 0) ∧
      C'.wireSize ≤ 12 * (D + 1) * C.wireSize + 10 * (D + 1) + 4 := by
  let t : Fin (D + 1) → F := fun a => (a.val : F)
  have ht : Function.Injective t := natCast_injective_of_hasInvertibleUpTo hinv
  let scaleδ : F → MvPolynomial (Fin (k + m + 1)) F → MvPolynomial (Fin (k + m + 1)) F :=
    fun s P => MvPolynomial.aeval (fun v : Fin (k + m + 1) =>
      if k ≤ v.val ∧ v.val < k + m then MvPolynomial.C s * MvPolynomial.X v else MvPolynomial.X v) P
  have hcoeff_scale : ∀ (s : F) (P : MvPolynomial (Fin (k + m + 1)) F) (μ : Fin (k + m + 1) →₀ Nat),
      (scaleδ s P).coeff μ = s ^ (∑ j : Fin m, μ ⟨k + j.val, by omega⟩) * P.coeff μ := by
    intro s P μ
    induction P using MvPolynomial.induction_on' with
    | add p₁ p₂ ih1 ih2 => simp only [scaleδ, map_add, mv_coeff_add, ih1, ih2]; ring
    | monomial ν c =>
        dsimp only [scaleδ]
        rw [MvPolynomial.aeval_monomial]
        have hprod : (ν.prod fun v n =>
            (if k ≤ v.val ∧ v.val < k + m then MvPolynomial.C s * MvPolynomial.X v
              else MvPolynomial.X v) ^ n) =
            MvPolynomial.C (s ^ (∑ j : Fin m, ν ⟨k + j.val, by omega⟩)) * MvPolynomial.monomial ν 1 := by
          rw [MvPolynomial.monomial_eq, map_one, one_mul]
          change (∏ v ∈ ν.support, _) = MvPolynomial.C _ * ∏ v ∈ ν.support, MvPolynomial.X v ^ ν v
          have hterm : ∀ v ∈ ν.support,
              (if k ≤ v.val ∧ v.val < k + m then MvPolynomial.C s * MvPolynomial.X v
                else MvPolynomial.X v) ^ ν v =
              MvPolynomial.C (s ^ (if k ≤ v.val ∧ v.val < k + m then ν v else 0)) * MvPolynomial.X v ^ ν v := by
            intro v _
            split_ifs
            · rw [mul_pow, map_pow]
            · simp
          rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, ← map_prod,
            Finset.prod_pow_eq_pow_sum]
          congr 2
          have hsum_eq : (∑ v ∈ ν.support, if k ≤ v.val ∧ v.val < k + m then ν v else 0) =
              ∑ j : Fin m, ν ⟨k + j.val, by omega⟩ := by
            rw [Finset.sum_subset (Finset.subset_univ ν.support) (fun v _ hv => by
              rw [Finsupp.notMem_support_iff.mp hv]; split_ifs <;> rfl)]
            rw [← Finset.sum_filter]
            refine (Finset.sum_nbij (fun j : Fin m => (⟨k + j.val, by omega⟩ : Fin (k + m + 1)))
              (fun j _ => Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; have := j.isLt; omega⟩)
              (fun j₁ _ j₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega))
              (fun v hv => by
                have hcond := (Finset.mem_filter.mp hv).2
                exact ⟨⟨v.val - k, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩)
              (fun _ _ => rfl)).symm
          rw [hsum_eq]
        rw [hprod, MvPolynomial.algebraMap_eq, ← mul_assoc, ← map_mul, MvPolynomial.C_mul_monomial,
          mul_one, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
        by_cases h : ν = μ
        · subst h; simp [mul_comm]
        · simp [h]
  have hca_all : ∀ a : Fin (D + 1),
      ∃ Ca : ConstDepthAlgCircuit F (k + m + 1),
        Ca.WellFormed ∧ Ca.prodDepth ≤ C.prodDepth + 1 ∧
        Ca.eval = scaleδ (t a) C.eval ∧ Ca.wireSize ≤ 10 * C.wireSize := fun a => by
    let α : Fin (k + m + 1) → F := fun v => if k ≤ v.val ∧ v.val < k + m then t a else 1
    let φ : Fin (k + m + 1) → Option (Fin (k + m + 1)) := fun v => some v
    let β : Fin (k + m + 1) → F := fun _ => 0
    obtain ⟨Ca, h1, h2, h3, h4⟩ := affineSubstConstDepthCircuit α φ β C hWF
    refine ⟨Ca, h1, h2, ?_, h4⟩
    rw [h3]; dsimp only [scaleδ]
    congr 2; funext v
    dsimp only [α, φ, β]
    split_ifs <;> simp
  choose Ca hCa using hca_all
  let terms := (List.finRange (D + 1)).map fun a => (lagrangeCoeff t e a, Ca a)
  obtain ⟨C', hWF', hPD', hev', hws'⟩ := linCombConstDepthCircuits terms (C.prodDepth + 1)
    (fun p hp => by rcases List.mem_map.mp hp with ⟨a, _, rfl⟩; exact ⟨(hCa a).1, (hCa a).2.1⟩)
  refine ⟨C', hWF', hPD', ?_, ?_⟩
  · intro μ
    rw [hev']
    dsimp only [terms]
    rw [List.map_map, ← List.ofFn_eq_map, List.sum_ofFn, MvPolynomial.coeff_sum]
    simp only [Function.comp_def]
    have hterm : ∀ a : Fin (D + 1),
        (lagrangeCoeff t e a • (Ca a).eval).coeff μ =
          (lagrangeCoeff t e a * (t a) ^ (∑ j : Fin m, μ ⟨k + j.val, by omega⟩)) * C.eval.coeff μ := by
      intro a
      rw [MvPolynomial.coeff_smul, smul_eq_mul, (hCa a).2.2.1, hcoeff_scale, mul_assoc]
    rw [Finset.sum_congr rfl (fun a _ => hterm a), ← Finset.sum_mul]
    by_cases hmem : μ ∈ C.eval.support
    · have hδ_le : (∑ j : Fin m, μ ⟨k + j.val, by omega⟩) ≤ D := by
        have h1 : (∑ j : Fin m, μ ⟨k + j.val, by omega⟩) ≤ μ.degree := by
          rw [Finsupp.degree_apply,
            Finset.sum_subset (Finset.subset_univ μ.support) (fun v _ hv => Finsupp.notMem_support_iff.mp hv)]
          have hinj : Function.Injective (fun j : Fin m => (⟨k + j.val, by omega⟩ : Fin (k + m + 1))) := by
            intro j₁ j₂ h; exact Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
          rw [← Finset.sum_image (fun a _ b _ h => hinj h)]
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        exact h1.trans ((MvPolynomial.le_totalDegree hmem).trans hdeg)
      rw [lagrangeCoeff_vandermonde ht e _ hδ_le]
      split_ifs <;> simp
    · rw [MvPolynomial.notMem_support_iff.mp hmem, mul_zero]; split_ifs <;> rfl
  · have hsum_le : (terms.map fun p => p.2.wireSize + 5).sum ≤ (D + 1) * (10 * C.wireSize + 5) := by
      dsimp only [terms]; rw [List.map_map]
      calc ((List.finRange (D + 1)).map fun a => (Ca a).wireSize + 5).sum
          = ∑ a : Fin (D + 1), ((Ca a).wireSize + 5) := by rw [← List.ofFn_eq_map, List.sum_ofFn]
        _ ≤ ∑ _a : Fin (D + 1), (10 * C.wireSize + 5) :=
            Finset.sum_le_sum fun a _ => by have := (hCa a).2.2.2; omega
        _ = (D + 1) * (10 * C.wireSize + 5) := by simp
    have hlen : terms.length = D + 1 := by simp [terms]
    rw [hlen] at hws'
    nlinarith

/-- Helper: univariate polynomial division by `(X - C h)^m` over an integral domain — exact
multiplicity extraction for any nonzero `P : Polynomial A` vanishing at `h`. -/
theorem poly_exists_exact_root_mult {A : Type*} [CommRing A] [IsDomain A]
    (h : A) : ∀ {P : Polynomial A}, P ≠ 0 → P.eval h = 0 →
      ∃ (m : Nat) (R : Polynomial A), 1 ≤ m ∧ m ≤ P.natDegree ∧
        P = (Polynomial.X - Polynomial.C h) ^ m * R ∧ R.eval h ≠ 0 := by
  intro P
  induction hn : P.natDegree using Nat.strong_induction_on generalizing P with
  | h n ih =>
      intro hP hroot
      have hdvd : (Polynomial.X - Polynomial.C h) ∣ P := Polynomial.dvd_iff_isRoot.mpr hroot
      obtain ⟨Q, hQ⟩ := hdvd
      have hQ_ne : Q ≠ 0 := fun h0 => hP (by rw [hQ, h0, mul_zero])
      have hdeg_eq : P.natDegree = 1 + Q.natDegree := by
        rw [hQ, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero h) hQ_ne,
          Polynomial.natDegree_X_sub_C]
      by_cases hQr : Q.eval h = 0
      · obtain ⟨m, R, hm1, hmle, hQR, hRne⟩ := ih Q.natDegree (by omega) rfl hQ_ne hQr
        refine ⟨m + 1, R, by omega, by omega, ?_, hRne⟩
        rw [hQ, hQR, pow_succ']; ring
      · exact ⟨1, Q, le_rfl, by omega, by simpa using hQ, hQr⟩

/-- Helper: lowest `δ`-homogeneous component of a product `(X - C W_out)^m * R` where `W_out(x, 0) = h(x)`
is `(X - C h)^m * R_e(x, δ, z)`. -/
theorem lowest_delta_homog_divisible_by_z_sub_h {F : Type} [Field F] {k m : Nat}
    (H : AlgCircuit F k)
    {P : MvPolynomial (Fin (k + m + 1)) F} (hP : P ≠ 0)
    (hm_eq : m = H.gates.length)
    (hvan : MvPolynomial.aeval (fun i : Fin (k + H.gates.length + 1) =>
      if h : i.val < k + H.gates.length then MvPolynomial.X ⟨i.val, h⟩
      else gateDefectOutPoly H) (hm_eq ▸ P) = 0) :
    ∃ (e : Nat), e ≤ P.totalDegree ∧
      let P_e : MvPolynomial (Fin (k + m + 1)) F :=
        ∑ μ ∈ P.support.filter (fun μ => (∑ j : Fin m, μ ⟨k + j.val, by omega⟩) = e),
          MvPolynomial.monomial μ (P.coeff μ)
      P_e ≠ 0 ∧
      MvPolynomial.aeval (fun i : Fin (k + m + 1) =>
        if h1 : i.val < k then MvPolynomial.X ⟨i.val, by omega⟩
        else if h2 : i.val < k + m then MvPolynomial.X ⟨i.val, h2⟩
        else MvPolynomial.rename (fun u : Fin k => (⟨u.val, by omega⟩ : Fin (k + m))) H.toMvPoly) P_e = 0 := by
  subst hm_eq
  let δdeg : (Fin (k + H.gates.length + 1) →₀ Nat) → Nat :=
    fun μ => ∑ j : Fin H.gates.length, μ ⟨k + j.val, by omega⟩
  have hne : P.support.Nonempty := MvPolynomial.support_nonempty.mpr hP
  let S_degs := P.support.image δdeg
  have hS_ne : S_degs.Nonempty := hne.image δdeg
  let e := S_degs.min' hS_ne
  have he_mem : e ∈ S_degs := Finset.min'_mem S_degs hS_ne
  obtain ⟨μ₀, hμ₀_supp, hμ₀_deg⟩ := Finset.mem_image.mp he_mem
  have he_le_deg : e ≤ P.totalDegree := by
    rw [← hμ₀_deg]
    have h1 : δdeg μ₀ ≤ μ₀.degree := by
      dsimp only [δdeg]
      rw [Finsupp.degree_apply,
        Finset.sum_subset (Finset.subset_univ μ₀.support) (fun v _ hv => Finsupp.notMem_support_iff.mp hv)]
      have hinj : Function.Injective (fun j : Fin H.gates.length =>
          (⟨k + j.val, by omega⟩ : Fin (k + H.gates.length + 1))) := fun j₁ j₂ h =>
        Fin.ext (by have := congrArg Fin.val h; dsimp only at this; omega)
      rw [← Finset.sum_image (fun a _ b _ h => hinj h)]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    exact h1.trans (MvPolynomial.le_totalDegree hμ₀_supp)
  have he_min : ∀ μ ∈ P.support, e ≤ δdeg μ := fun μ hμ =>
    Finset.min'_le S_degs (δdeg μ) (Finset.mem_image_of_mem δdeg hμ)
  let P_e : MvPolynomial (Fin (k + H.gates.length + 1)) F :=
    ∑ μ ∈ P.support.filter (fun μ => δdeg μ = e), MvPolynomial.monomial μ (P.coeff μ)
  have hPe_ne : P_e ≠ 0 := by
    intro h0
    have hc := congrArg (fun q => q.coeff μ₀) h0
    rw [MvPolynomial.coeff_sum, Finset.sum_eq_single μ₀] at hc
    · simp only [MvPolynomial.coeff_monomial, ↓reduceIte, AddMonoidAlgebra.coeff_zero,
        Finsupp.coe_zero, Pi.zero_apply] at hc
      exact MvPolynomial.mem_support_iff.mp hμ₀_supp hc
    · intro μ _ hne'; simp only [MvPolynomial.coeff_monomial, hne', ↓reduceIte]
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hμ₀_supp, hμ₀_deg⟩) hnot
  -- Now compare the `δ`-degree-`e` coefficients of `hvan`!
  let δdeg' : (Fin (k + H.gates.length) →₀ Nat) → Nat :=
    fun ν => ∑ j : Fin H.gates.length, ν ⟨k + j.val, by omega⟩
  let hEmb : MvPolynomial (Fin (k + H.gates.length)) F :=
    MvPolynomial.rename (fun u : Fin k => (⟨u.val, by omega⟩ : Fin (k + H.gates.length))) H.toMvPoly
  have hhEmb_deg0 : ∀ ν ∈ hEmb.support, δdeg' ν = 0 := by
    intro ν hν
    dsimp only [hEmb, δdeg'] at hν ⊢
    refine Finset.sum_eq_zero fun j _ => ?_
    by_contra hne_j
    apply MvPolynomial.mem_support_iff.mp hν
    refine MvPolynomial.coeff_rename_eq_zero _ _ _ fun ν' hmap => ?_
    have hval := congrArg (fun f : Fin (k + H.gates.length) →₀ Nat => f ⟨k + j.val, by omega⟩) hmap
    have hnot_img : ∀ u : Fin k, (⟨u.val, by omega⟩ : Fin (k + H.gates.length)) ≠ ⟨k + j.val, by omega⟩ := by
      intro u h; have := congrArg Fin.val h; dsimp only at this; omega
    have h0 : Finsupp.mapDomain (fun u : Fin k => (⟨u.val, by omega⟩ : Fin (k + H.gates.length))) ν'
        ⟨k + j.val, by omega⟩ = 0 :=
      Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨u, hu⟩; exact hnot_img u hu)
    rw [h0] at hval
    exact absurd hval.symm hne_j
  -- Write `gateDefectOutPoly H = hEmb + R_pos` where every monomial of `R_pos` has `δdeg' ≥ 1`!
  have hW_split : ∀ ν : Fin (k + H.gates.length) →₀ Nat, δdeg' ν = 0 →
      (gateDefectOutPoly H).coeff ν = hEmb.coeff ν := by
    intro ν hν0
    let zeroδ : Fin (k + H.gates.length) → MvPolynomial (Fin k) F :=
      fun idx => if h : idx.val < k then MvPolynomial.X ⟨idx.val, h⟩ else 0
    have hz := gateDefectOutPoly_at_delta_zero H
    let νk : Fin k →₀ Nat := Finsupp.equivFunOnFinite.symm (fun u => ν ⟨u.val, by omega⟩)
    have hcoeff_z : ∀ Q : MvPolynomial (Fin (k + H.gates.length)) F,
        (MvPolynomial.aeval zeroδ Q).coeff νk = Q.coeff ν := by
      intro Q
      induction Q using MvPolynomial.induction_on' with
      | add q₁ q₂ ih1 ih2 => simp only [map_add, mv_coeff_add, ih1, ih2]
      | monomial α c =>
          rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
          by_cases hα0 : δdeg' α = 0
          · have hα_zero_tail : ∀ j : Fin H.gates.length, α ⟨k + j.val, by omega⟩ = 0 := by
              intro j
              have hle : α ⟨k + j.val, by omega⟩ ≤ δdeg' α :=
                Finset.single_le_sum (f := fun j : Fin H.gates.length => α ⟨k + j.val, by omega⟩)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
              omega
            have hprod : (α.prod fun v n => zeroδ v ^ n) =
                MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (fun u : Fin k => α ⟨u.val, by omega⟩)) 1 := by
              rw [MvPolynomial.monomial_eq, map_one, one_mul]
              change (∏ v ∈ α.support, zeroδ v ^ α v) = ∏ u ∈ _, MvPolynomial.X u ^ _
              have h1 : (∏ v ∈ α.support, zeroδ v ^ α v) =
                  ∏ u : Fin k, (MvPolynomial.X u : MvPolynomial (Fin k) F) ^ α ⟨u.val, by omega⟩ := by
                rw [Finset.prod_subset (Finset.subset_univ α.support)
                  (fun v _ hv => by rw [Finsupp.notMem_support_iff.mp hv, pow_zero])]
                have hsplit_fin : (Finset.univ : Finset (Fin (k + H.gates.length))) =
                    Finset.univ.image (fun u : Fin k => (⟨u.val, by omega⟩ : Fin (k + H.gates.length))) ∪
                    Finset.univ.image (fun j : Fin H.gates.length =>
                      (⟨k + j.val, by omega⟩ : Fin (k + H.gates.length))) := by
                  ext v
                  simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff]
                  by_cases hv : v.val < k
                  · exact Or.inl ⟨⟨v.val, hv⟩, Fin.ext rfl⟩
                  · exact Or.inr ⟨⟨v.val - k, by omega⟩, Fin.ext (by dsimp only; omega)⟩
                have hdisj_fin : Disjoint
                    (Finset.univ.image (fun u : Fin k => (⟨u.val, by omega⟩ : Fin (k + H.gates.length))))
                    (Finset.univ.image (fun j : Fin H.gates.length =>
                      (⟨k + j.val, by omega⟩ : Fin (k + H.gates.length)))) := by
                  rw [Finset.disjoint_left]
                  rintro _ h1 h2
                  rcases Finset.mem_image.mp h1 with ⟨u, _, rfl⟩
                  rcases Finset.mem_image.mp h2 with ⟨j, _, heq⟩
                  have := congrArg Fin.val heq; dsimp only at this; omega
                rw [hsplit_fin, Finset.prod_union hdisj_fin]
                have htail1 : (∏ v ∈ Finset.univ.image (fun j : Fin H.gates.length =>
                    (⟨k + j.val, by omega⟩ : Fin (k + H.gates.length))), zeroδ v ^ α v) = 1 :=
                  Finset.prod_eq_one fun v hv => by
                    rcases Finset.mem_image.mp hv with ⟨j, _, rfl⟩
                    rw [hα_zero_tail j, pow_zero]
                rw [htail1, mul_one, Finset.prod_image (fun u₁ _ u₂ _ h =>
                  Fin.ext (by have := congrArg Fin.val h; simpa using this))]
                refine Finset.prod_congr rfl fun u _ => by simp [zeroδ, u.isLt]
              rw [h1]; symm
              rw [Finset.prod_subset (Finset.subset_univ _)
                (fun u _ hu => by rw [Finsupp.notMem_support_iff.mp hu, pow_zero])]
              rfl
            rw [hprod, MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.coeff_monomial,
              MvPolynomial.coeff_monomial]
            have hiff : Finsupp.equivFunOnFinite.symm (fun u : Fin k => α ⟨u.val, by omega⟩) = νk ↔ α = ν := by
              constructor
              · intro heq
                ext v
                by_cases hv : v.val < k
                · have h := congrArg (fun f : Fin k →₀ Nat => f ⟨v.val, hv⟩) heq
                  simpa [νk] using h
                · have hν_zero : ν v = 0 := by
                    have hle : ν ⟨k + (v.val - k), by omega⟩ ≤ δdeg' ν :=
                      Finset.single_le_sum (f := fun j : Fin H.gates.length => ν ⟨k + j.val, by omega⟩)
                        (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨v.val - k, by omega⟩)
                    have hv_eq : (⟨k + (v.val - k), by omega⟩ : Fin (k + H.gates.length)) = v :=
                      Fin.ext (by dsimp only; omega)
                    rw [hv_eq] at hle; omega
                  have hα_zero : α v = 0 := by
                    have hv_eq : (⟨k + (v.val - k), by omega⟩ : Fin (k + H.gates.length)) = v :=
                      Fin.ext (by dsimp only; omega)
                    rw [← hv_eq]; exact hα_zero_tail ⟨v.val - k, by omega⟩
                  rw [hα_zero, hν_zero]
              · rintro rfl; rfl
            by_cases h : α = ν
            · have h' := hiff.mpr h
              rw [ite_eq_left_iff.mpr (fun hn => absurd h' hn), ite_eq_left_iff.mpr (fun hn => absurd h hn)]
            · have h' : Finsupp.equivFunOnFinite.symm (fun u : Fin k => α ⟨u.val, by omega⟩) ≠ νk :=
                fun heq => h (hiff.mp heq)
              simp only [h', h, ↓reduceIte]
          · -- `δdeg' α > 0`, so `α ≠ ν` and `aeval zeroδ` kills `monomial α c`!
            have hα_ne : α ≠ ν := fun h => hα0 (h ▸ hν0)
            simp only [MvPolynomial.coeff_monomial, hα_ne, ↓reduceIte]
            have hex : ∃ j : Fin H.gates.length, α ⟨k + j.val, by omega⟩ ≠ 0 := by
              by_contra hall; push Not at hall
              exact hα0 (Finset.sum_eq_zero fun j _ => hall j)
            rcases hex with ⟨j, hj_ne⟩
            have hprod0 : (α.prod fun v n => zeroδ v ^ n) = 0 := by
              change (∏ v ∈ α.support, zeroδ v ^ α v) = 0
              refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hj_ne) ?_
              have hnot_kj : ¬ (k + j.val < k) := by omega
              simp only [zeroδ, hnot_kj, ↓reduceDIte]
              exact zero_pow hj_ne
            rw [hprod0, mul_zero]
            simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    rw [← hcoeff_z (gateDefectOutPoly H), ← hcoeff_z hEmb, hz]
    congr 1
    dsimp only [hEmb]
    rw [MvPolynomial.aeval_rename]
    have : (zeroδ ∘ fun u : Fin k => (⟨u.val, by omega⟩ : Fin (k + H.gates.length))) = MvPolynomial.X := by
      funext u; simp [zeroδ, u.isLt]
    rw [this, MvPolynomial.aeval_X_left_apply]
  refine ⟨e, he_le_deg, hPe_ne, ?_⟩
  let φ_W : Fin (k + H.gates.length + 1) → MvPolynomial (Fin (k + H.gates.length)) F :=
    fun i => if h : i.val < k + H.gates.length then MvPolynomial.X ⟨i.val, h⟩ else gateDefectOutPoly H
  let φ_h : Fin (k + H.gates.length + 1) → MvPolynomial (Fin (k + H.gates.length)) F :=
    fun i => if h1 : i.val < k then MvPolynomial.X ⟨i.val, by omega⟩
      else if h2 : i.val < k + H.gates.length then MvPolynomial.X ⟨i.val, h2⟩ else hEmb
  have hφ_h_simp : ∀ i : Fin (k + H.gates.length + 1),
      φ_h i = if h : i.val < k + H.gates.length then MvPolynomial.X ⟨i.val, h⟩ else hEmb := by
    intro i; dsimp only [φ_h]; split_ifs <;> first | rfl | omega
  have hmono_δ : ∀ (μ : Fin (k + H.gates.length + 1) →₀ Nat) (c : F)
      (ν : Fin (k + H.gates.length) →₀ Nat),
      (δdeg' ν < δdeg μ → (MvPolynomial.aeval φ_W (MvPolynomial.monomial μ c)).coeff ν = 0) ∧
      (δdeg' ν ≠ δdeg μ → (MvPolynomial.aeval φ_h (MvPolynomial.monomial μ c)).coeff ν = 0) ∧
      (δdeg' ν = δdeg μ →
        (MvPolynomial.aeval φ_W (MvPolynomial.monomial μ c)).coeff ν =
          (MvPolynomial.aeval φ_h (MvPolynomial.monomial μ c)).coeff ν) := by
    intro μ c ν
    let μ_base : Fin (k + H.gates.length) →₀ Nat :=
      Finsupp.equivFunOnFinite.symm (fun i => μ ⟨i.val, by omega⟩)
    let r_z : Nat := μ (Fin.last (k + H.gates.length))
    have hδ_eq : δdeg' μ_base = δdeg μ := rfl
    have hsplit_eval : ∀ (Z : MvPolynomial (Fin (k + H.gates.length)) F),
        MvPolynomial.aeval (fun i : Fin (k + H.gates.length + 1) =>
          if h : i.val < k + H.gates.length then MvPolynomial.X ⟨i.val, h⟩ else Z)
          (MvPolynomial.monomial μ c) =
        MvPolynomial.monomial μ_base c * Z ^ r_z := by
      intro Z
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.monomial_eq, mul_assoc]
      congr 1
      change (∏ v ∈ μ.support, _) = (∏ v ∈ μ_base.support, _) * Z ^ r_z
      rw [Finset.prod_subset (Finset.subset_univ μ.support)
        (fun v _ hv => by dsimp only; rw [Finsupp.notMem_support_iff.mp hv, pow_zero])]
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.val_last, lt_self_iff_false]
      congr 1
      rw [Finset.prod_subset (Finset.subset_univ μ_base.support)
        (fun v _ hv => by rw [Finsupp.notMem_support_iff.mp hv, pow_zero])]
      rfl
    have hW_eq := hsplit_eval (gateDefectOutPoly H)
    have hh_eq : MvPolynomial.aeval φ_h (MvPolynomial.monomial μ c) =
        MvPolynomial.monomial μ_base c * hEmb ^ r_z := by
      have : MvPolynomial.aeval φ_h (MvPolynomial.monomial μ c) =
          MvPolynomial.aeval (fun i : Fin (k + H.gates.length + 1) =>
            if h : i.val < k + H.gates.length then MvPolynomial.X ⟨i.val, h⟩ else hEmb)
            (MvPolynomial.monomial μ c) := by
        congr 2; funext i; exact hφ_h_simp i
      rw [this, hsplit_eval hEmb]
    have hδ_add : ∀ α β : Fin (k + H.gates.length) →₀ Nat, δdeg' (α + β) = δdeg' α + δdeg' β := by
      intro α β; simp [δdeg', Finset.sum_add_distrib]
    have hpow_deg0 : ∀ (r : Nat) (α : Fin (k + H.gates.length) →₀ Nat),
        (δdeg' α ≠ 0 → (hEmb ^ r).coeff α = 0) ∧
        (δdeg' α = 0 → ((gateDefectOutPoly H) ^ r).coeff α = (hEmb ^ r).coeff α) := by
      intro r
      induction r with
      | zero =>
          intro α; refine ⟨fun hne => ?_, fun _ => rfl⟩
          rw [pow_zero, MvPolynomial.coeff_one]
          have h0 : (0 : Fin (k + H.gates.length) →₀ Nat) ≠ α := fun h0 => hne (by subst h0; simp [δdeg'])
          simp [h0]
      | succ r ihr =>
          intro α
          constructor
          · intro hne
            rw [pow_succ, MvPolynomial.coeff_mul]
            refine Finset.sum_eq_zero fun ⟨α₁, α₂⟩ h12 => ?_
            have hadd : δdeg' α₁ + δdeg' α₂ = δdeg' α := by
              rw [← hδ_add, Finset.mem_antidiagonal.mp h12]
            by_cases h1 : δdeg' α₁ = 0
            · have h2 : δdeg' α₂ ≠ 0 := by omega
              have : hEmb.coeff α₂ = 0 := by
                by_contra hc; exact h2 (hhEmb_deg0 α₂ (MvPolynomial.mem_support_iff.mpr hc))
              rw [this, mul_zero]
            · rw [(ihr α₁).1 h1, zero_mul]
          · intro h0
            rw [pow_succ, pow_succ, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
            refine Finset.sum_congr rfl fun ⟨α₁, α₂⟩ h12 => ?_
            have hadd : δdeg' α₁ + δdeg' α₂ = 0 := by
              rw [← hδ_add, Finset.mem_antidiagonal.mp h12, h0]
            have h1 : δdeg' α₁ = 0 := by omega
            have h2 : δdeg' α₂ = 0 := by omega
            rw [(ihr α₁).2 h1, hW_split α₂ h2]
    rw [hW_eq, hh_eq]
    refine ⟨?_, ?_, ?_⟩
    · intro hlt
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ⟨α₁, α₂⟩ h12 => ?_
      have hadd : δdeg' α₁ + δdeg' α₂ = δdeg' ν := by
        rw [← hδ_add, Finset.mem_antidiagonal.mp h12]
      rw [MvPolynomial.coeff_monomial]
      split_ifs with heq
      · subst heq; omega
      · rw [zero_mul]
    · intro hne
      rw [MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ⟨α₁, α₂⟩ h12 => ?_
      have hadd : δdeg' α₁ + δdeg' α₂ = δdeg' ν := by
        rw [← hδ_add, Finset.mem_antidiagonal.mp h12]
      rw [MvPolynomial.coeff_monomial]
      split_ifs with heq
      · subst heq
        have h2 : δdeg' α₂ ≠ 0 := by omega
        rw [(hpow_deg0 r_z α₂).1 h2, mul_zero]
      · rw [zero_mul]
    · intro heq_δ
      rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun ⟨α₁, α₂⟩ h12 => ?_
      have hadd : δdeg' α₁ + δdeg' α₂ = δdeg' ν := by
        rw [← hδ_add, Finset.mem_antidiagonal.mp h12]
      rw [MvPolynomial.coeff_monomial]
      split_ifs with heq
      · subst heq
        have h2 : δdeg' α₂ = 0 := by omega
        rw [(hpow_deg0 r_z α₂).2 h2]
      · simp
  ext ν
  rw [mv_coeff_zero]
  change (MvPolynomial.aeval φ_h (∑ μ ∈ P.support.filter (fun μ => δdeg μ = e),
    MvPolynomial.monomial μ (P.coeff μ))).coeff ν = 0
  rw [map_sum, MvPolynomial.coeff_sum]
  by_cases hνe : δdeg' ν = e
  · have hP_sum : P = ∑ μ ∈ P.support, MvPolynomial.monomial μ (P.coeff μ) := P.as_sum
    have h0 := congrArg (fun q => q.coeff ν) hvan
    rw [mv_coeff_zero] at h0
    conv at h0 => lhs; rw [hP_sum, map_sum, MvPolynomial.coeff_sum]
    rw [← h0]
    have hfilt : (∑ μ ∈ P.support, (MvPolynomial.aeval φ_W (MvPolynomial.monomial μ (P.coeff μ))).coeff ν) =
        ∑ μ ∈ P.support.filter (fun μ => δdeg μ = e),
          (MvPolynomial.aeval φ_W (MvPolynomial.monomial μ (P.coeff μ))).coeff ν := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun μ hμ => ?_
      split_ifs with hμe
      · rfl
      · have hgt : e < δdeg μ := lt_of_le_of_ne (he_min μ hμ) (Ne.symm hμe)
        exact (hmono_δ μ (P.coeff μ) ν).1 (by omega)
    rw [hfilt]
    refine Finset.sum_congr rfl fun μ hμ => ?_
    have hμe := (Finset.mem_filter.mp hμ).2
    exact ((hmono_δ μ (P.coeff μ) ν).2.2 (hνe.trans hμe.symm)).symm
  · refine Finset.sum_eq_zero fun μ hμ => ?_
    have hμe := (Finset.mem_filter.mp hμ).2
    exact (hmono_δ μ (P.coeff μ) ν).2.1 (by omega)

private theorem homogComp_shift_sub_const {F : Type} [Field F] {k d : Nat}
    (hd : 1 ≤ d) (a : Fin k → F) (c : F) {p : MvPolynomial (Fin k) F}
    (hhom : p.IsHomogeneous d) :
    homogComp d ((MvPolynomial.aeval (fun i : Fin k => MvPolynomial.X i + MvPolynomial.C (a i))).toRingHom p -
      MvPolynomial.C c) = p := by
  let φ : Fin k → MvPolynomial (Fin k) F := fun i => MvPolynomial.X i + MvPolynomial.C (a i)
  have hmono : ∀ m : Nat, ∀ ν : Fin k →₀ Nat, ν.degree = m →
      (MvPolynomial.aeval φ (MvPolynomial.monomial ν (1 : F))).totalDegree ≤ m ∧
      ∀ μ : Fin k →₀ Nat, m ≤ μ.degree →
        (MvPolynomial.aeval φ (MvPolynomial.monomial ν (1 : F))).coeff μ = if μ = ν then 1 else 0 := by
    intro m; induction m with
    | zero =>
        intro ν hν
        have hν0 : ν = 0 := by
          ext i; by_contra hi
          have hmem : i ∈ ν.support := Finsupp.mem_support_iff.mpr hi
          have hpos : 0 < ν.degree := by
            rw [Finsupp.degree_apply]
            exact lt_of_lt_of_le (Nat.pos_of_ne_zero hi) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem)
          omega
        subst hν0; rw [MvPolynomial.monomial_zero', map_one, map_one]
        refine ⟨by simp, fun μ _ => by rw [MvPolynomial.coeff_one]; by_cases h : μ = 0 <;> simp [h, eq_comm]⟩
    | succ m ih =>
        intro ν hν
        have hne0 : ν ≠ 0 := by intro h0; subst h0; simp at hν
        obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne0
        have hi_pos : 1 ≤ ν i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
        let ν₀ : Fin k →₀ Nat := ν - Finsupp.single i 1
        have hν_eq : ν = ν₀ + Finsupp.single i 1 := by
          ext j; simp only [ν₀, Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          split_ifs with hji <;> [subst hji; skip] <;> omega
        have hν₀_deg : ν₀.degree = m := by
          have hsum := congrArg Finsupp.degree hν_eq
          rw [map_add, Finsupp.degree_single] at hsum; omega
        obtain ⟨hdeg0, hcoeff0⟩ := ih ν₀ hν₀_deg
        have hsplit : MvPolynomial.aeval φ (MvPolynomial.monomial ν (1 : F)) =
            MvPolynomial.aeval φ (MvPolynomial.monomial ν₀ (1 : F)) * (MvPolynomial.X i + MvPolynomial.C (a i)) := by
          have hmul : MvPolynomial.monomial ν (1 : F) = MvPolynomial.monomial ν₀ (1 : F) * MvPolynomial.X i := by
            rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one, ← hν_eq]
          rw [hmul, map_mul, MvPolynomial.aeval_X]
        rw [hsplit]
        refine ⟨(MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add hdeg0
          ((MvPolynomial.totalDegree_add _ _).trans (max_le (mv_totalDegree_X_le i) (by simp)))), ?_⟩
        intro μ hμ
        rw [mul_add, mv_coeff_add]
        have hC0 : (MvPolynomial.aeval φ (MvPolynomial.monomial ν₀ (1 : F)) * MvPolynomial.C (a i)).coeff μ = 0 := by
          rw [mul_comm, MvPolynomial.coeff_C_mul,
            MvPolynomial.coeff_eq_zero_of_totalDegree_lt
              (lt_of_le_of_lt hdeg0 (by rw [← Finsupp.degree_apply]; omega)), mul_zero]
        rw [hC0, add_zero, MvPolynomial.coeff_mul]
        by_cases hμeq : μ = ν
        · subst hμeq; rw [Finset.sum_eq_single (ν₀, Finsupp.single i 1)]
          · rw [hcoeff0 ν₀ (le_of_eq hν₀_deg.symm), MvPolynomial.coeff_X]; simp
          · intro x hx hne; rw [MvPolynomial.coeff_X]; split_ifs with hx2
            · exfalso; apply hne; ext1
              · have := Finset.mem_antidiagonal.mp hx; rw [← hx2, hν_eq] at this; exact add_right_cancel this
              · exact hx2.symm
            · exact mul_zero _
          · intro hmem; exact absurd (Finset.mem_antidiagonal.mpr hν_eq.symm) hmem
        · simp only [hμeq, ↓reduceIte]; refine Finset.sum_eq_zero fun x hx => ?_
          rw [MvPolynomial.coeff_X]; split_ifs with hx2
          · have hadd : x.1 + Finsupp.single i 1 = μ := by rw [hx2]; exact Finset.mem_antidiagonal.mp hx
            have hx1_deg : m ≤ x.1.degree := by
              have := congrArg Finsupp.degree hadd; rw [map_add, Finsupp.degree_single] at this; omega
            have hx1_ne : x.1 ≠ ν₀ := fun h => hμeq (by rw [← hadd, h, ← hν_eq])
            rw [hcoeff0 x.1 hx1_deg]; simp [hx1_ne]
          · exact mul_zero _
  ext μ; rw [coeff_homogComp]; split_ifs with hμd
  · have hμne0 : μ ≠ 0 := fun h0 => by subst h0; simp at hμd; omega
    rw [mv_coeff_sub, MvPolynomial.coeff_C, ite_eq_right_iff.mpr (fun h => absurd h.symm hμne0), sub_zero]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    conv_lhs => rw [p.as_sum, map_sum, MvPolynomial.coeff_sum]
    have hsmul_fn : ∀ ν : Fin k →₀ Nat,
        MvPolynomial.monomial ν (p.coeff ν) = MvPolynomial.C (p.coeff ν) * MvPolynomial.monomial ν 1 := fun ν => by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    by_cases hmem : μ ∈ p.support
    · rw [Finset.sum_eq_single μ]
      · rw [hsmul_fn μ, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul,
          (hmono d μ hμd).2 μ (le_of_eq hμd.symm)]; simp
      · intro ν hν hne
        have hνd : ν.degree = d := (weight_one_eq_degree ν).symm.trans (hhom (MvPolynomial.mem_support_iff.mp hν))
        rw [hsmul_fn ν, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul,
          (hmono d ν hνd).2 μ (le_of_eq hμd.symm)]; simp [hne.symm]
      · intro h; exact absurd hmem h
    · rw [MvPolynomial.notMem_support_iff.mp hmem]; refine Finset.sum_eq_zero fun ν hν => ?_
      have hνd : ν.degree = d := (weight_one_eq_degree ν).symm.trans (hhom (MvPolynomial.mem_support_iff.mp hν))
      have hne : μ ≠ ν := fun h => hmem (h ▸ hν)
      rw [hsmul_fn ν, map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C_mul,
        (hmono d ν hνd).2 μ (le_of_eq hμd.symm)]; simp [hne]
  · symm; by_contra hne; exact hμd ((weight_one_eq_degree μ).symm.trans (hhom hne))

/-- Steps 8–10 of constant-depth Lagrange–Bürmann root extraction: given a shifted circuit `C2s`
whose `(r - 1)`-th `z`-derivative factors as `(z - hShift) * UShift` with `UShift(0, 0) = c₀ ≠ 0`,
compiles `homogComp d hShift = hTarget` in additive product depth `≤ 11` and wire size
`≤ 15000 * (2 * d + 1) ^ 4 * (D + 2) ^ 4 * (C2s.wireSize + 1)`. -/
private theorem constDepth_lb_compile_from_shift {F : Type} [Field F] {k d D r : Nat}
    (hd : 1 ≤ d)
    (hinv_D : HasInvertibleUpTo F D)
    (hinv_2d : HasInvertibleUpTo F (2 * d))
    (hinv_2dD : HasInvertibleUpTo F (2 * d * (D + 1)))
    (C2s : ConstDepthAlgCircuit F (k + 1)) (hC2s_wf : C2s.WellFormed)
    (hC2s_deg : C2s.eval.totalDegree ≤ D)
    (hShift hTarget : MvPolynomial (Fin k) F)
    (hhShift0 : hShift.coeff 0 = 0) (hhomog : homogComp d hShift = hTarget)
    (c₀ : F) (hc₀ : c₀ ≠ 0)
    (UShift : Polynomial (MvPolynomial (Fin k) F))
    (hFShift_eq : Polynomial.derivative^[r - 1] (mvLastVarEquiv F k C2s.eval) =
      (Polynomial.X - Polynomial.C hShift) * UShift)
    (hUShift0 : (UShift.coeff 0).coeff 0 = c₀) :
    ∃ C_h : ConstDepthAlgCircuit F k,
      C_h.WellFormed ∧
      C_h.prodDepth ≤ C2s.prodDepth + 11 ∧
      C_h.eval = hTarget ∧
      C_h.wireSize ≤ 15000 * (2 * d + 1) ^ 4 * (D + 2) ^ 4 * (C2s.wireSize + 1) := by
  let QShift : Polynomial (MvPolynomial (Fin k) F) := mvLastVarEquiv F k C2s.eval
  let FShift : Polynomial (MvPolynomial (Fin k) F) := Polynomial.derivative^[r - 1] QShift
  let u_norm : Polynomial (MvPolynomial (Fin k) F) := Polynomial.C (MvPolynomial.C c₀⁻¹) * UShift
  have hu_norm0 : (u_norm.coeff 0).coeff 0 = 1 := by
    simp only [u_norm, Polynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, hUShift0]
    exact inv_mul_cancel₀ hc₀
  let Φ : Polynomial (MvPolynomial (Fin k) F) :=
    Polynomial.X - (Polynomial.X - Polynomial.C hShift) * u_norm
  have hΦ_eq : Φ = Polynomial.X - Polynomial.C (MvPolynomial.C c₀⁻¹) * FShift := by
    dsimp only [Φ, u_norm, FShift, QShift]; rw [hFShift_eq]; ring
  have hLB := lagrange_burmann_poly_root hd hinv_2d hhShift0 hu_norm0
  have hQShift_coeffs : ∀ j : Fin (D + 1),
      ∃ Cj : ConstDepthAlgCircuit F k,
        Cj.WellFormed ∧ Cj.prodDepth ≤ C2s.prodDepth + 2 ∧
        Cj.eval = QShift.coeff j.val ∧
        Cj.wireSize ≤ 12 * (D + 1) * C2s.wireSize + 10 * (D + 1) + 4 := fun j =>
    extractLastVarCoeffCircuit hinv_D C2s hC2s_wf hC2s_deg j.val
  choose Cqs hCqs using hQShift_coeffs
  let zeroCirc : ConstDepthAlgCircuit F (k + 1) := { gates := [.const 0], out := 0 }
  have hzero_wf : zeroCirc.WellFormed := ⟨fun i hi => by
    have : i = 0 := by simp [zeroCirc] at hi; omega
    subst this; trivial, Or.inr (by simp [zeroCirc])⟩
  have hzero_pd : zeroCirc.prodDepth = 0 := by
    simp [zeroCirc, ConstDepthAlgCircuit.prodDepth, ConstDepthAlgCircuit.wireProdDepth,
      ConstDepthAlgCircuit.wireProdDepths, prodDepthPrefix, gateProdDepth, natAt]
  have hzero_ev : zeroCirc.eval = 0 := by
    simp [zeroCirc, ConstDepthAlgCircuit.eval, ConstDepthAlgCircuit.evalWire,
      ConstDepthAlgCircuit.wireVals, evalConstDepthPrefix, evalConstDepthGate, polyAt]
  have hzero_ws : zeroCirc.wireSize = 2 := by
    unfold ConstDepthAlgCircuit.wireSize; simp [zeroCirc, ConstDepthGate.fanIn]
  have hFShift_terms : ∀ j : Fin (D + 1),
      ∃ Tj : ConstDepthAlgCircuit F (k + 1),
        Tj.WellFormed ∧ Tj.prodDepth ≤ C2s.prodDepth + 4 ∧
        Tj.eval =
          (if r - 1 ≤ j.val then
            MvPolynomial.rename Fin.castSucc (QShift.coeff j.val) *
              MvPolynomial.X (Fin.last k) ^ (j.val - (r - 1))
          else 0) ∧
        Tj.wireSize ≤ 10 * (12 * (D + 1) * C2s.wireSize + 10 * (D + 1) + 4) + D + 6 := by
    intro j
    by_cases hjr : r - 1 ≤ j.val
    · obtain ⟨Cl, hCl_wf, hCl_pd, hCl_ev, hCl_ws⟩ := affineSubstConstDepthCircuit
        (fun _ : Fin k => (1 : F)) (fun i => some (Fin.castSucc i)) (fun _ => 0) (Cqs j) (hCqs j).1
      have hCl_ren : Cl.eval = MvPolynomial.rename Fin.castSucc (QShift.coeff j.val) := by
        rw [hCl_ev, (hCqs j).2.2.1, MvPolynomial.rename_eq_aeval]; congr 2; funext i; simp
      by_cases h0 : j.val - (r - 1) = 0
      · refine ⟨Cl, hCl_wf, hCl_pd.trans (by have := (hCqs j).2.1; omega), ?_, ?_⟩
        · simp only [hjr, ↓reduceIte, h0, pow_zero, mul_one, hCl_ren]
        · have := (hCqs j).2.2.2; omega
      · let p := j.val - (r - 1)
        rcases hCl_wf.2 with hlen0 | hlt_cl
        · refine ⟨zeroCirc, hzero_wf, by rw [hzero_pd]; exact Nat.zero_le _, ?_, by rw [hzero_ws]; omega⟩
          have hCl0 : Cl.eval = 0 := by
            change Cl.evalWire Cl.out = 0; unfold ConstDepthAlgCircuit.evalWire polyAt
            have : Cl.wireVals[Cl.out]? = none :=
              List.getElem?_eq_none (by simp [ConstDepthAlgCircuit.wireVals_length, hlen0])
            rw [this]; rfl
          simp only [hjr, ↓reduceIte, ← hCl_ren, hCl0, zero_mul, hzero_ev]
        · let zWire := Cl.gates.length
          let Tj : ConstDepthAlgCircuit F (k + 1) :=
            { gates := Cl.gates ++ [.var (Fin.last k), .prod (Cl.out :: List.replicate p zWire)],
              out := zWire + 1 }
          have hTj_wf : Tj.WellFormed := by
            refine ⟨fun i hi => ?_, Or.inr (by simp [Tj, zWire])⟩
            simp only [Tj, List.length_append, List.length_cons, List.length_nil] at hi ⊢
            by_cases h1 : i < Cl.gates.length
            · rw [List.getElem_append_left h1]; exact hCl_wf.1 i h1
            · by_cases h2 : i = zWire
              · subst h2; rw [List.getElem_append_right le_rfl]; simp [zWire]; trivial
              · have hi_eq : i = zWire + 1 := by omega
                subst hi_eq; rw [List.getElem_append_right (by omega)]
                simp only [show zWire + 1 - Cl.gates.length = 1 by omega,
                  List.getElem_cons_succ, List.getElem_cons_zero]
                intro w hw; simp only [List.mem_cons, List.mem_replicate] at hw
                rcases hw with rfl | ⟨_, rfl⟩ <;> omega
          have hpref_ev : ∀ i < Cl.gates.length, Tj.evalWire i = Cl.evalWire i ∧
              Tj.wireProdDepth i = Cl.wireProdDepth i := by
            intro i; induction i using Nat.strong_induction_on with
            | h i ih =>
                intro hi
                rw [Tj.evalWire_eq_gate hTj_wf (by simp [Tj]; omega), Cl.evalWire_eq_gate hCl_wf hi,
                  Tj.wireProdDepth_eq_gate hTj_wf (by simp [Tj]; omega), Cl.wireProdDepth_eq_gate hCl_wf hi]
                simp only [Tj, List.getElem_append_left hi]
                have hgw := hCl_wf.1 i hi
                cases hg : Cl.gates[i]'hi with
                | const _ => exact ⟨rfl, rfl⟩
                | var _ => exact ⟨rfl, rfl⟩
                | sum ins =>
                    rw [hg] at hgw; dsimp only [evalConstDepthGate, gateProdDepth]
                    exact ⟨congrArg _ (List.map_congr_left fun u hu => (ih u (hgw u hu) ((hgw u hu).trans hi)).1),
                      congrArg _ (List.map_congr_left fun u hu => (ih u (hgw u hu) ((hgw u hu).trans hi)).2)⟩
                | prod ins =>
                    rw [hg] at hgw; dsimp only [evalConstDepthGate, gateProdDepth]
                    exact ⟨congrArg _ (List.map_congr_left fun u hu => (ih u (hgw u hu) ((hgw u hu).trans hi)).1),
                      congrArg (· + 1) (congrArg _ (List.map_congr_left fun u hu =>
                        (ih u (hgw u hu) ((hgw u hu).trans hi)).2))⟩
          have hz_ev : Tj.evalWire zWire = MvPolynomial.X (Fin.last k) := by
            rw [Tj.evalWire_eq_gate hTj_wf (by simp [Tj, zWire])]; simp [Tj, zWire, evalConstDepthGate]
          have hz_pd : Tj.wireProdDepth zWire = 0 := by
            rw [Tj.wireProdDepth_eq_gate hTj_wf (by simp [Tj, zWire])]; simp [Tj, zWire, gateProdDepth]
          refine ⟨Tj, hTj_wf, ?_, ?_, ?_⟩
          · change Tj.wireProdDepth (zWire + 1) ≤ _
            rw [Tj.wireProdDepth_eq_gate hTj_wf (by simp [Tj, zWire])]
            have hget_prod : Tj.gates[zWire + 1]'(by simp [Tj, zWire]) =
                .prod (Cl.out :: List.replicate p zWire) := by
              simp only [Tj, List.getElem_append_right (by omega : Cl.gates.length ≤ zWire + 1),
                show zWire + 1 - Cl.gates.length = 1 by omega, List.getElem_cons_succ, List.getElem_cons_zero]
            rw [hget_prod]; simp only [gateProdDepth, List.map_cons, List.map_replicate]
            have hlm : listMax (natAt Tj.wireProdDepths Cl.out :: List.replicate p (natAt Tj.wireProdDepths zWire)) ≤
                Cl.prodDepth := by
              rw [listMax_le_iff]; intro x hx; simp only [List.mem_cons, List.mem_replicate] at hx
              rcases hx with rfl | ⟨_, rfl⟩
              · exact le_of_eq (hpref_ev Cl.out hlt_cl).2
              · change Tj.wireProdDepth zWire ≤ Cl.prodDepth; rw [hz_pd]; exact Nat.zero_le _
            have := hlm; have := hCl_pd; have := (hCqs j).2.1; omega
          · rw [ite_eq_left_iff.mpr (fun h => absurd hjr h)]
            change Tj.evalWire (zWire + 1) = _
            rw [Tj.evalWire_eq_gate hTj_wf (by simp [Tj, zWire])]
            simp only [Tj, List.getElem_append_right (by omega : Cl.gates.length ≤ zWire + 1),
              show zWire + 1 - Cl.gates.length = 1 by omega, List.getElem_cons_succ,
              List.getElem_cons_zero, evalConstDepthGate, List.map_cons, List.map_replicate,
              List.prod_cons, List.prod_replicate]
            change Tj.evalWire Cl.out * Tj.evalWire zWire ^ p = _
            rw [(hpref_ev Cl.out hlt_cl).1, hz_ev]; change Cl.eval * _ = _; rw [hCl_ren]
          · change Tj.gates.length + (Tj.gates.map ConstDepthGate.fanIn).sum + 1 ≤ _
            simp only [Tj, List.length_append, List.length_cons, List.length_nil, List.map_append,
              List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
              ConstDepthGate.fanIn, List.length_replicate, add_zero]
            have hws_cl : Cl.gates.length + (Cl.gates.map ConstDepthGate.fanIn).sum + 1 = Cl.wireSize := rfl
            have hj_le : p ≤ D := by have := j.isLt; omega
            have h1 : Cl.wireSize ≤ 10 * (12 * (D + 1) * C2s.wireSize + 10 * (D + 1) + 4) :=
              hCl_ws.trans (Nat.mul_le_mul_left 10 (hCqs j).2.2.2)
            omega
    · refine ⟨zeroCirc, hzero_wf, by rw [hzero_pd]; exact Nat.zero_le _, ?_, by rw [hzero_ws]; omega⟩
      rw [ite_eq_right_iff.mpr (fun h => absurd h hjr), hzero_ev]
  choose Tj hTj using hFShift_terms
  let zCirc : ConstDepthAlgCircuit F (k + 1) := { gates := [.var (Fin.last k)], out := 0 }
  have hzCirc_wf : zCirc.WellFormed := ⟨fun i hi => by
    have : i = 0 := by simp [zCirc] at hi; omega
    subst this; trivial, Or.inr (by simp [zCirc])⟩
  have hzCirc_pd : zCirc.prodDepth = 0 := by
    simp [zCirc, ConstDepthAlgCircuit.prodDepth, ConstDepthAlgCircuit.wireProdDepth,
      ConstDepthAlgCircuit.wireProdDepths, prodDepthPrefix, gateProdDepth, natAt]
  have hzCirc_ev : zCirc.eval = MvPolynomial.X (Fin.last k) := by
    simp [zCirc, ConstDepthAlgCircuit.eval, ConstDepthAlgCircuit.evalWire, ConstDepthAlgCircuit.wireVals,
      evalConstDepthPrefix, evalConstDepthGate, polyAt]
  let phiTerms : List (F × ConstDepthAlgCircuit F (k + 1)) :=
    (1, zCirc) :: (List.finRange (D + 1)).map fun j =>
      (-(c₀⁻¹ * ((Nat.descFactorial j.val (r - 1) : Nat) : F)), Tj j)
  obtain ⟨C_Φ, hCΦ_wf, hCΦ_pd, hCΦ_ev, hCΦ_ws⟩ :=
    linCombConstDepthCircuits phiTerms (C2s.prodDepth + 4) (fun p hp => by
      simp only [phiTerms, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hp
      rcases hp with rfl | ⟨j, rfl⟩
      · exact ⟨hzCirc_wf, by rw [hzCirc_pd]; exact Nat.zero_le _⟩
      · exact ⟨(hTj j).1, (hTj j).2.1⟩)
  have hCΦ_eq : C_Φ.eval = (mvLastVarEquiv F k).symm Φ := by
    rw [hCΦ_ev, hΦ_eq, map_sub]
    have hX_symm : (mvLastVarEquiv F k).symm Polynomial.X = MvPolynomial.X (Fin.last k) := by
      apply (mvLastVarEquiv F k).injective; simp [mvLastVarEquiv_X_last]
    rw [hX_symm]
    dsimp only [phiTerms]
    rw [List.map_cons, List.sum_cons, one_smul, hzCirc_ev, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]
    have hFShift_symm : (mvLastVarEquiv F k).symm (Polynomial.C (MvPolynomial.C c₀⁻¹) * FShift) =
        ∑ j : Fin (D + 1), (c₀⁻¹ * ((Nat.descFactorial j.val (r - 1) : Nat) : F)) • (Tj j).eval := by
      apply (mvLastVarEquiv F k).injective
      rw [AlgEquiv.apply_symm_apply, map_sum]
      apply Polynomial.ext; intro s
      rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
      dsimp only [FShift]; rw [poly_iterate_derivative_coeff]
      have hterm_s : ∀ j : Fin (D + 1),
          ((mvLastVarEquiv F k)
            ((c₀⁻¹ * ((Nat.descFactorial j.val (r - 1) : Nat) : F)) • (Tj j).eval)).coeff s =
          if j.val = s + (r - 1) then
            MvPolynomial.C c₀⁻¹ * (((Nat.descFactorial (s + (r - 1)) (r - 1) : Nat) : F) • QShift.coeff (s + (r - 1)))
          else 0 := by
        intro j; rw [(hTj j).2.2.1]
        by_cases hjr : r - 1 ≤ j.val
        · rw [ite_eq_left_iff.mpr (fun h => absurd hjr h), map_smul, map_mul, map_pow,
            mvLastVarEquiv_rename_castSucc, mvLastVarEquiv_X_last,
            Polynomial.coeff_smul, Polynomial.coeff_C_mul_X_pow]
          by_cases hjs : s = j.val - (r - 1)
          · have hjeq : j.val = s + (r - 1) := by omega
            rw [ite_eq_left_iff.mpr (fun h => absurd hjs h), ite_eq_left_iff.mpr (fun h => absurd hjeq h), ← hjeq]
            rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, Algebra.smul_def, MvPolynomial.algebraMap_eq,
              map_mul, mul_assoc]
          · have hjne : j.val ≠ s + (r - 1) := by omega
            rw [ite_eq_right_iff.mpr (fun h => absurd h hjs), ite_eq_right_iff.mpr (fun h => absurd h hjne), smul_zero]
        · have hjne : j.val ≠ s + (r - 1) := by omega
          rw [ite_eq_right_iff.mpr (fun h => absurd h hjr), ite_eq_right_iff.mpr (fun h => absurd h hjne),
            smul_zero, map_zero, Polynomial.coeff_zero]
      rw [Finset.sum_congr rfl (fun j _ => hterm_s j)]
      by_cases hsD : s + (r - 1) ≤ D
      · rw [Finset.sum_eq_single (⟨s + (r - 1), by omega⟩ : Fin (D + 1))]
        · simp
        · intro j _ hne; simp [show j.val ≠ s + (r - 1) from fun heq => hne (Fin.ext heq)]
        · intro hnot; exact absurd (Finset.mem_univ _) hnot
      · have hQShift0 : QShift.coeff (s + (r - 1)) = 0 := by
          have hQShift_natDeg : QShift.natDegree ≤ D := by
            rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro j hj; ext μ
            rw [mv_coeff_zero, mvLastVarEquiv_coeff_coeff]; by_contra hne
            have htd : (finsuppSnoc μ j).degree ≤ C2s.eval.totalDegree :=
              MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
            have hsn := finsupp_snoc_degree μ j; have := hC2s_deg; omega
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [hQShift0, smul_zero, mul_zero]; symm
        refine Finset.sum_eq_zero fun j _ => ?_
        have hjne : j.val ≠ s + (r - 1) := by have := j.isLt; omega
        simp [hjne]
    rw [hFShift_symm]; simp only [Function.comp_def]
    have hneg : (∑ j : Fin (D + 1), (-(c₀⁻¹ * ((Nat.descFactorial j.val (r - 1) : Nat) : F))) • (Tj j).eval) =
        -(∑ j : Fin (D + 1), (c₀⁻¹ * ((Nat.descFactorial j.val (r - 1) : Nat) : F)) • (Tj j).eval) := by
      simp_rw [neg_smul]; rw [Finset.sum_neg_distrib]
    change MvPolynomial.X (Fin.last k) + _ = _
    rw [hneg, sub_eq_add_neg]
  have hCΦ_deg : C_Φ.eval.totalDegree ≤ D + 1 := by
    rw [hCΦ_ev]; dsimp only [phiTerms]
    rw [List.map_cons, List.sum_cons, one_smul, hzCirc_ev, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ((MvPolynomial.totalDegree_X _).le.trans (by omega)) ?_)
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
    rw [Finset.sup_le_iff]; intro j _; simp only [Function.comp_def]
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add, (hTj j).2.2.1]
    split_ifs with hjr
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hq_td : (MvPolynomial.rename Fin.castSucc (QShift.coeff j.val)).totalDegree ≤ D - j.val := by
        rw [MvPolynomial.totalDegree, Finset.sup_le_iff]; intro ν hν
        have hne : (MvPolynomial.rename Fin.castSucc (QShift.coeff j.val)).coeff ν ≠ 0 :=
          MvPolynomial.mem_support_iff.mp hν
        have hex : ∃ μ, Finsupp.mapDomain Fin.castSucc μ = ν ∧ (QShift.coeff j.val).coeff μ ≠ 0 := by
          by_contra hall; push Not at hall
          exact hne (MvPolynomial.coeff_rename_eq_zero _ _ _ hall)
        obtain ⟨μ, hmap, hμ0⟩ := hex
        have hmem : finsuppSnoc μ j.val ∈ C2s.eval.support := by
          rw [MvPolynomial.mem_support_iff, ← mvLastVarEquiv_coeff_coeff]; exact hμ0
        have htd : (finsuppSnoc μ j.val).degree ≤ C2s.eval.totalDegree := MvPolynomial.le_totalDegree hmem
        have hsn := finsupp_snoc_degree μ j.val
        have hνdeg : (ν.sum fun _ e => e) = μ.degree := by
          rw [← hmap, show (Finsupp.mapDomain Fin.castSucc μ).sum (fun _ e => e) =
            (Finsupp.mapDomain Fin.castSucc μ).degree from by simp [Finsupp.degree_apply, Finsupp.sum],
            Finsupp.degree_mapDomain]
        omega
      have hz_td : (MvPolynomial.X (Fin.last k) ^ (j.val - (r - 1)) : MvPolynomial (Fin (k + 1)) F).totalDegree ≤
          j.val - (r - 1) :=
        (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X]; nlinarith)
      have hj_le : j.val ≤ D := Nat.lt_succ_iff.mp j.isLt; omega
    · rw [MvPolynomial.totalDegree_zero]; omega
  have hLB_terms : ∀ j : Fin (2 * d),
      ∃ Bj : ConstDepthAlgCircuit F k,
        Bj.WellFormed ∧ Bj.prodDepth ≤ C_Φ.prodDepth + 3 ∧
        Bj.eval = (Φ ^ (j.val + 1)).coeff j.val ∧
        Bj.wireSize ≤ 12 * (2 * d * (D + 1) + 1) * (C_Φ.wireSize + 2 * d + 2) +
          10 * (2 * d * (D + 1) + 1) + 4 := by
    intro j
    obtain ⟨Cp, hCp_wf, hCp_pd, hCp_ev, hCp_ws⟩ :=
      powConstDepthCircuit C_Φ hCΦ_wf (j.val + 1) (Nat.succ_pos j.val)
    have hCp_deg : Cp.eval.totalDegree ≤ 2 * d * (D + 1) := by
      rw [hCp_ev]; exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul j.isLt hCΦ_deg)
    obtain ⟨Bj, hBj_wf, hBj_pd, hBj_ev, hBj_ws⟩ :=
      extractLastVarCoeffCircuit hinv_2dD Cp hCp_wf hCp_deg j.val
    refine ⟨Bj, hBj_wf, hBj_pd.trans (Nat.add_le_add_right hCp_pd 2), ?_, ?_⟩
    · rw [hBj_ev, hCp_ev, hCΦ_eq, map_pow, AlgEquiv.apply_symm_apply]
    · have hws1 : Cp.wireSize ≤ C_Φ.wireSize + 2 * d + 2 := by have := j.isLt; omega
      exact hBj_ws.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ hws1) _) _)
  choose Bj hBj using hLB_terms
  let lbTerms : List (F × ConstDepthAlgCircuit F k) :=
    (List.finRange (2 * d)).map fun j => (((j.val + 1 : Nat) : F)⁻¹, Bj j)
  obtain ⟨C_LB, hCLB_wf, hCLB_pd, hCLB_ev, hCLB_ws⟩ :=
    linCombConstDepthCircuits lbTerms (C_Φ.prodDepth + 3) (fun p hp => by
      rcases List.mem_map.mp hp with ⟨j, _, rfl⟩; exact ⟨(hBj j).1, (hBj j).2.1⟩)
  have hCLB_trunc : TruncEq d C_LB.eval hShift := by
    have hsum_eq : C_LB.eval = ∑ j ∈ Finset.Icc 1 (2 * d), ((j : F)⁻¹ • (Φ ^ j).coeff (j - 1)) := by
      rw [hCLB_ev]; dsimp only [lbTerms]
      rw [List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]
      refine Finset.sum_nbij (fun j : Fin (2 * d) => j.val + 1)
        (fun j _ => Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩)
        (fun j₁ _ j₂ _ h => Fin.ext (by dsimp only at h; omega))
        (fun m hm => ⟨⟨m - 1, by have := Finset.mem_Icc.mp hm; omega⟩, Finset.mem_univ _,
          by dsimp only; have := Finset.mem_Icc.mp hm; omega⟩)
        (fun j _ => by simp only [Function.comp_def, (hBj j).2.2.1, Nat.add_sub_cancel])
    rw [hsum_eq]; exact hLB
  have hCLB_deg : C_LB.eval.totalDegree ≤ 2 * d * (D + 1) := by
    rw [hCLB_ev]; dsimp only [lbTerms]
    rw [List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
    rw [Finset.sup_le_iff]; intro j _; simp only [Function.comp_def]
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add, (hBj j).2.2.1]
    have hpow_deg : ((mvLastVarEquiv F k).symm (Φ ^ (j.val + 1))).totalDegree ≤ 2 * d * (D + 1) := by
      rw [map_pow, ← hCΦ_eq]; exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul j.isLt hCΦ_deg)
    rw [MvPolynomial.totalDegree, Finset.sup_le_iff]; intro μ hμ
    have hcoeff : ((Φ ^ (j.val + 1)).coeff j.val).coeff μ =
        ((mvLastVarEquiv F k).symm (Φ ^ (j.val + 1))).coeff (finsuppSnoc μ j.val) := by
      simpa using mvLastVarEquiv_coeff_coeff k ((mvLastVarEquiv F k).symm (Φ ^ (j.val + 1))) j.val μ
    have hmem : finsuppSnoc μ j.val ∈ ((mvLastVarEquiv F k).symm (Φ ^ (j.val + 1))).support := by
      rw [MvPolynomial.mem_support_iff, ← hcoeff]; exact MvPolynomial.mem_support_iff.mp hμ
    have htd : (finsuppSnoc μ j.val).degree ≤ ((mvLastVarEquiv F k).symm (Φ ^ (j.val + 1))).totalDegree :=
      MvPolynomial.le_totalDegree hmem
    have hsn := finsupp_snoc_degree μ j.val
    have hμdeg : (μ.sum fun _ e => e) = μ.degree := by simp [Finsupp.degree_apply, Finsupp.sum]
    omega
  let Mdeg := 2 * d * (D + 1)
  let tM : Fin (Mdeg + 1) → F := fun s => (s.val : F)
  have htM : Function.Injective tM := natCast_injective_of_hasInvertibleUpTo hinv_2dD
  have hsc_all : ∀ s : Fin (Mdeg + 1),
      ∃ Cs : ConstDepthAlgCircuit F k,
        Cs.WellFormed ∧ Cs.prodDepth ≤ C_LB.prodDepth + 1 ∧
        Cs.eval = scalePoly (tM s) C_LB.eval ∧ Cs.wireSize ≤ 4 * C_LB.wireSize := fun s =>
    scaleConstDepthCircuit (tM s) C_LB hCLB_wf
  choose Cs hCs using hsc_all
  let homTerms := (List.finRange (Mdeg + 1)).map fun s => (lagrangeCoeff tM d s, Cs s)
  obtain ⟨C_h, hCh_wf, hCh_pd, hCh_ev, hCh_ws⟩ :=
    linCombConstDepthCircuits homTerms (C_LB.prodDepth + 1) (fun p hp => by
      rcases List.mem_map.mp hp with ⟨s, _, rfl⟩; exact ⟨(hCs s).1, (hCs s).2.1⟩)
  refine ⟨C_h, hCh_wf, by omega, ?_, ?_⟩
  · rw [hCh_ev]; dsimp only [homTerms]
    rw [List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]; simp only [Function.comp_def]
    have h1 : (∑ s : Fin (Mdeg + 1), lagrangeCoeff tM d s • (Cs s).eval) = homogComp d C_LB.eval := by
      rw [Finset.sum_congr rfl fun s _ => by rw [(hCs s).2.2.1]]
      exact lagrange_extract_homogComp htM d hCLB_deg
    rw [h1, show homogComp d C_LB.eval = homogComp d hShift from by
      ext μ; rw [coeff_homogComp, coeff_homogComp]; split_ifs with hμd
      · exact hCLB_trunc μ (le_of_eq hμd)
      · rfl, hhomog]
  · set S2 := C2s.wireSize + 1; set B := D + 2; set A := 2 * d + 1
    set P1 := B * S2; set P2 := B * P1; set P3 := A * P2
    set P4 := (A * B) * P3; set P5 := A * P4; set P6 := (A * B) * P5
    have hS2 : 1 ≤ S2 := by omega
    have hB : 2 ≤ B := by omega
    have hA : 3 ≤ A := by omega
    have hB_P1 : B ≤ P1 := Nat.le_mul_of_pos_right B hS2
    have h1_P1 : 1 ≤ P1 := le_trans (by omega) hB_P1
    have hP1_P2 : P1 ≤ P2 := Nat.le_mul_of_pos_left P1 (by omega)
    have hP2_P3 : P2 ≤ P3 := Nat.le_mul_of_pos_left P2 (by omega)
    have hA_P3 : A ≤ P3 := Nat.le_mul_of_pos_right A (le_trans h1_P1 hP1_P2)
    have hAB_P4 : A * B ≤ P4 := Nat.le_mul_of_pos_right (A * B) (le_trans (le_trans h1_P1 hP1_P2) hP2_P3)
    have hA_P5 : A ≤ P5 := le_trans (Nat.le_mul_of_pos_right A (by omega : 0 < B))
      (le_trans hAB_P4 (Nat.le_mul_of_pos_left P4 (by omega)))
    have hAB_P6 : A * B ≤ P6 := Nat.le_mul_of_pos_right (A * B)
      (le_trans (by omega : 1 ≤ A) hA_P5)
    have hws_Tj : ∀ j : Fin (D + 1), (Tj j).wireSize + 5 ≤ 275 * P1 := fun j => by
      have h1 := (hTj j).2.2.2
      rw [mul_assoc 12 (D + 1) C2s.wireSize] at h1
      have hprod : (D + 1) * C2s.wireSize ≤ P1 := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hws_CΦ : C_Φ.wireSize ≤ 280 * P2 := by
      have hz : zCirc.wireSize + 5 ≤ 275 * P1 := by
        have : zCirc.wireSize = 2 := by unfold ConstDepthAlgCircuit.wireSize; simp [zCirc, ConstDepthGate.fanIn]
        omega
      have hsum_le : (phiTerms.map fun p => p.2.wireSize + 5).sum ≤ 275 * P2 := by
        dsimp only [phiTerms]
        rw [List.map_cons, List.sum_cons, List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]
        have hrest : (∑ j : Fin (D + 1), ((Tj j).wireSize + 5)) ≤ (D + 1) * (275 * P1) :=
          (Finset.sum_le_sum fun j _ => hws_Tj j).trans (by simp)
        calc zCirc.wireSize + 5 + ∑ j : Fin (D + 1), ((Tj j).wireSize + 5)
            ≤ 1 * (275 * P1) + (D + 1) * (275 * P1) := by omega
          _ = B * (275 * P1) := by rw [← add_mul]; congr 1; omega
          _ = 275 * P2 := by dsimp only [P2]; clear * -; ring
      have hlen : phiTerms.length = B := by simp [phiTerms, B]
      omega
    have hMdeg_le : Mdeg + 1 ≤ A * B := by
      calc Mdeg + 1 = 2 * d * (D + 1) + 1 := rfl
        _ ≤ 2 * d * B + B := Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) (by omega)
        _ = A * B := by dsimp only [A]; clear * -; ring
    have hws_Bj : ∀ j : Fin (2 * d), (Bj j).wireSize + 5 ≤ 3410 * P4 := fun j => by
      have h1 := (hBj j).2.2.2
      rw [mul_assoc 12 (2 * d * (D + 1) + 1) (C_Φ.wireSize + 2 * d + 2)] at h1
      have h2 : C_Φ.wireSize + 2 * d + 2 ≤ 282 * P3 := by omega
      have hprod : (2 * d * (D + 1) + 1) * (C_Φ.wireSize + 2 * d + 2) ≤ 282 * P4 := by
        calc (2 * d * (D + 1) + 1) * (C_Φ.wireSize + 2 * d + 2)
            ≤ (A * B) * (282 * P3) := Nat.mul_le_mul hMdeg_le h2
          _ = 282 * P4 := by dsimp only [P4]; clear * -; ring
      omega
    have hws_CLB : C_LB.wireSize ≤ 3415 * P5 := by
      have hsum_le : (lbTerms.map fun p => p.2.wireSize + 5).sum ≤ 3410 * P5 := by
        dsimp only [lbTerms]; rw [List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]
        calc (∑ j : Fin (2 * d), ((Bj j).wireSize + 5))
            ≤ (2 * d) * (3410 * P4) := (Finset.sum_le_sum fun j _ => hws_Bj j).trans (by simp)
          _ ≤ A * (3410 * P4) := Nat.mul_le_mul_right _ (by omega)
          _ = 3410 * P5 := by dsimp only [P5]; clear * -; ring
      have hlen : lbTerms.length ≤ A := by simp [lbTerms, A]
      omega
    have hsum_hom : (homTerms.map fun p => p.2.wireSize + 5).sum ≤ 13665 * P6 := by
      dsimp only [homTerms]; rw [List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]; simp only [Function.comp_def]
      have hterm : 4 * C_LB.wireSize + 5 ≤ 13665 * P5 := by
        have h1_P5 : 1 ≤ P5 := le_trans (by omega : 1 ≤ A) hA_P5; omega
      calc (∑ s : Fin (Mdeg + 1), ((Cs s).wireSize + 5))
          ≤ ∑ _s : Fin (Mdeg + 1), (4 * C_LB.wireSize + 5) :=
            Finset.sum_le_sum fun s _ => by have := (hCs s).2.2.2; omega
        _ = (Mdeg + 1) * (4 * C_LB.wireSize + 5) := by simp
        _ ≤ (A * B) * (13665 * P5) := Nat.mul_le_mul hMdeg_le hterm
        _ = 13665 * P6 := by dsimp only [P6]; clear * -; ring
    have hlen_hom : homTerms.length ≤ A * B := by simp [homTerms]; exact hMdeg_le
    have hP6_eq : P6 = A ^ 4 * B ^ 4 * S2 := by dsimp only [P6, P5, P4, P3, P2, P1]; clear * -; ring
    have h1_P6 : 1 ≤ P6 := le_trans (by omega : 1 ≤ A * B) hAB_P6
    calc C_h.wireSize ≤ 15000 * P6 := by omega
      _ = 15000 * A ^ 4 * B ^ 4 * S2 := by rw [hP6_eq]; clear * -; ring

/-- **Constant-Depth Lagrange–Bürmann Root-Extraction Theorem
(`constDepth_root_extraction_of_vanishing_on_vnc0Map`):**
Let `H : AlgCircuit F k` compute a homogeneous polynomial `h = H.toMvPoly` of degree `d ≥ 1`.
Suppose a well-formed constant-depth circuit `C : ConstDepthAlgCircuit F (k + H.gates.length + 1)`
with `C.prodDepth ≤ Δ`, `C.eval ≠ 0`, and `C.eval.totalDegree ≤ D` vanishes identically on
`circuitToVNC0Map H`. Over any field `F` with `HasInvertibleUpTo F (max (2 * d * (D + 1) + 2) (D + 2))`,
there exists a well-formed constant-depth circuit `C_h : ConstDepthAlgCircuit F k` computing
`H.toMvPoly` **exact** with:
1. **`C_h.prodDepth ≤ Δ + 15`** (constant additive overhead, completely independent of `d`, `m`, `D`!);
2. **`C_h.wireSize ≤ 10 ^ 8 * (2 * d + 1) ^ 4 * (D + 2) ^ 5 * (C.wireSize + 1)`**. -/
theorem constDepth_root_extraction_of_vanishing_on_vnc0Map {F : Type} [Field F] {k d Δ D : Nat}
    (hd : 1 ≤ d)
    (hinv : HasInvertibleUpTo F (max (2 * d * (D + 1) + 2) (D + 2)))
    (H : AlgCircuit F k) (hhom : H.toMvPoly.IsHomogeneous d)
    (C : ConstDepthAlgCircuit F (k + H.gates.length + 1))
    (hWF : C.WellFormed) (hpd : C.prodDepth ≤ Δ)
    (hP_ne : C.eval ≠ 0) (hdeg : C.eval.totalDegree ≤ D)
    (hvan : (circuitToVNC0Map H).compose C.eval = 0) :
    ∃ C_h : ConstDepthAlgCircuit F k,
      C_h.WellFormed ∧
      C_h.prodDepth ≤ Δ + 15 ∧
      C_h.eval = H.toMvPoly ∧
      C_h.wireSize ≤ 10 ^ 8 * (2 * d + 1) ^ 4 * (D + 2) ^ 5 * (C.wireSize + 1) := by
  let m := H.gates.length
  have hinv_D : HasInvertibleUpTo F D := fun j h1 hj => hinv j h1 (by omega)
  have hinv_2d : HasInvertibleUpTo F (2 * d) := fun j h1 hj => hinv j h1 (by
    have : 2 * d ≤ 2 * d * (D + 1) + 2 := by nlinarith
    exact hj.trans (this.trans (le_max_left _ _)))
  have hinv_2dD : HasInvertibleUpTo F (2 * d * (D + 1)) := fun j h1 hj => hinv j h1 (by omega)
  -- Step 1: Extract lowest nonzero `δ`-homogeneous component `P_e` (depth `≤ Δ + 2`).
  have hvan_out := compose_circuitToVNC0Map_eq_zero_imp H hvan
  obtain ⟨e, he_le, hPe_ne, hPe_van⟩ :=
    lowest_delta_homog_divisible_by_z_sub_h H hP_ne rfl hvan_out
  obtain ⟨C1, hC1_wf, hC1_pd, hC1_coeff, hC1_ws⟩ :=
    extractMiddleHomogCircuit hinv_D C hWF hdeg e
  have hC1_eq_Pe : C1.eval =
      ∑ μ ∈ C.eval.support.filter (fun μ => (∑ j : Fin m, μ ⟨k + j.val, by omega⟩) = e),
        MvPolynomial.monomial μ (C.eval.coeff μ) := by
    ext μ
    rw [hC1_coeff, MvPolynomial.coeff_sum]
    by_cases h : (∑ j : Fin H.gates.length, μ ⟨k + j.val, by omega⟩) = e
    · simp only [h, ↓reduceIte]
      by_cases hmem : μ ∈ C.eval.support
      · rw [Finset.sum_eq_single μ]
        · simp [MvPolynomial.coeff_monomial]
        · intro ν _ hne; simp only [MvPolynomial.coeff_monomial, hne, ↓reduceIte]
        · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hmem, h⟩) hnot
      · rw [MvPolynomial.notMem_support_iff.mp hmem]
        refine (Finset.sum_eq_zero fun ν hν => ?_).symm
        have hne : ν ≠ μ := fun heq => hmem (heq ▸ (Finset.mem_filter.mp hν).1)
        simp only [MvPolynomial.coeff_monomial, hne, ↓reduceIte]
    · simp only [h, ↓reduceIte]
      refine (Finset.sum_eq_zero fun ν hν => ?_).symm
      have hne : ν ≠ μ := fun heq => h (heq ▸ (Finset.mem_filter.mp hν).2)
      simp only [MvPolynomial.coeff_monomial, hne, ↓reduceIte]
  have hC1_ne : C1.eval ≠ 0 := hC1_eq_Pe ▸ hPe_ne
  have hC1_deg : C1.eval.totalDegree ≤ D := by
    unfold MvPolynomial.totalDegree
    refine Finset.sup_le fun μ hμ => ?_
    have hne : C1.eval.coeff μ ≠ 0 := MvPolynomial.mem_support_iff.mp hμ
    rw [hC1_coeff] at hne
    have hC_ne : C.eval.coeff μ ≠ 0 := by split_ifs at hne <;> [exact hne; exact absurd rfl hne]
    exact (MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hC_ne)).trans hdeg
  obtain ⟨pt, hpt_ne⟩ := exists_eval_ne_zero_of_hasInvertibleUpTo hinv_D C1.eval hC1_ne hC1_deg
  let α2 : Fin (k + m + 1) → F := fun v => if v.val < k ∨ v.val = k + m then 1 else 0
  let φ2 : Fin (k + m + 1) → Option (Fin (k + 1)) := fun v =>
    if h1 : v.val < k then some ⟨v.val, by omega⟩
    else if v.val = k + m then some (Fin.last k)
    else none
  let β2 : Fin (k + m + 1) → F := fun v => if v.val < k ∨ v.val = k + m then 0 else pt v
  obtain ⟨C2, hC2_wf, hC2_pd, hC2_ev, hC2_ws⟩ := affineSubstConstDepthCircuit α2 φ2 β2 C1 hC1_wf
  have hC2_aeval : C2.eval = MvPolynomial.aeval (fun v : Fin (k + m + 1) =>
      if h1 : v.val < k then MvPolynomial.X ⟨v.val, by omega⟩
      else if v.val < k + m then MvPolynomial.C (pt v)
      else MvPolynomial.X (Fin.last k)) C1.eval := by
    rw [hC2_ev]
    congr 2; funext v; dsimp only [α2, φ2, β2]
    by_cases h1 : v.val < k
    · simp [h1]
    · by_cases h2 : v.val < k + m
      · have hne : v.val ≠ k + m := by omega
        simp [h1, h2, hne]
      · have heq : v.val = k + m := by omega
        simp [heq]
  have hC2_ne : C2.eval ≠ 0 := by
    intro h0
    let ptxz : Fin (k + 1) → F := fun i =>
      if h : i.val < k then pt ⟨i.val, by omega⟩ else pt ⟨k + m, by omega⟩
    have hev := congrArg (MvPolynomial.eval ptxz) h0
    rw [map_zero, hC2_aeval, mv_eval_aeval] at hev
    have hsame : MvPolynomial.eval
        (fun v : Fin (k + m + 1) => MvPolynomial.eval ptxz
          (if h1 : v.val < k then MvPolynomial.X ⟨v.val, by omega⟩
            else if v.val < k + m then MvPolynomial.C (pt v)
            else MvPolynomial.X (Fin.last k))) C1.eval = MvPolynomial.eval pt C1.eval := by
      congr 2; funext v
      by_cases h1 : v.val < k
      · simp [h1, ptxz]
      · by_cases h2 : v.val < k + m
        · simp [h1, h2]
        · have heq : k + m = v.val := by omega
          simp only [h1, h2, ↓reduceDIte, MvPolynomial.eval_X, ptxz, Fin.val_last, lt_self_iff_false, ↓reduceIte]
          congr 1; exact Fin.ext heq
    rw [hsame] at hev
    exact hpt_ne hev
  have hC2_deg : C2.eval.totalDegree ≤ D := by
    rw [hC2_aeval]
    refine (mv_totalDegree_aeval_le_of_deg_le_one _ (fun i => ?_) C1.eval).trans hC1_deg
    split_ifs
    · exact mv_totalDegree_X_le _
    · rw [MvPolynomial.totalDegree_C]; omega
    · exact mv_totalDegree_X_le _
  -- Step 3: View `C2.eval` as `Q(z) ∈ (MvPolynomial (Fin k) F)[z]`; it vanishes at `h := H.toMvPoly`!
  let Q : Polynomial (MvPolynomial (Fin k) F) := mvLastVarEquiv F k C2.eval
  have hQ_ne : Q ≠ 0 := fun h0 => hC2_ne ((mvLastVarEquiv F k).injective (by simpa [Q] using h0))
  have hQ_root : Q.eval H.toMvPoly = 0 := by
    let evalδ : Fin (k + m) → MvPolynomial (Fin k) F :=
      fun idx => if h : idx.val < k then MvPolynomial.X ⟨idx.val, h⟩ else MvPolynomial.C (pt ⟨idx.val, by omega⟩)
    have h0 := congrArg (MvPolynomial.aeval evalδ) hPe_van
    rw [map_zero, ← hC1_eq_Pe, mv_aeval_aeval] at h0
    have hQ_eval : Q.eval H.toMvPoly = MvPolynomial.aeval (fun i : Fin (k + 1) =>
        if h : i.val < k then MvPolynomial.X ⟨i.val, h⟩ else H.toMvPoly) C2.eval := by
      have hsub : ∀ p : Polynomial (MvPolynomial (Fin k) F),
          MvPolynomial.aeval (fun i : Fin (k + 1) =>
            if h : i.val < k then MvPolynomial.X ⟨i.val, h⟩ else H.toMvPoly)
            ((mvLastVarEquiv F k).symm p) = p.eval H.toMvPoly := fun p => by
        induction p using Polynomial.induction_on' with
        | add _ _ ih1 ih2 => simp [map_add, ih1, ih2]
        | monomial j c =>
            rw [Polynomial.eval_monomial]
            have hmono : (mvLastVarEquiv F k).symm (Polynomial.monomial j c) =
                MvPolynomial.rename Fin.castSucc c * MvPolynomial.X (Fin.last k) ^ j := by
              apply (mvLastVarEquiv F k).injective
              simp [mvLastVarEquiv_rename_castSucc, mvLastVarEquiv_X_last, Polynomial.C_mul_X_pow_eq_monomial]
            rw [hmono, map_mul, map_pow, MvPolynomial.aeval_X]
            simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte]; congr 1
            rw [MvPolynomial.aeval_rename]
            have : ((fun i : Fin (k + 1) => if h : i.val < k then
                (MvPolynomial.X ⟨i.val, h⟩ : MvPolynomial (Fin k) F) else H.toMvPoly) ∘ Fin.castSucc) =
                MvPolynomial.X := by funext i; simp [i.isLt]
            rw [this, MvPolynomial.aeval_X_left_apply]
      simpa [Q] using (hsub Q).symm
    rw [hQ_eval, hC2_aeval, mv_aeval_aeval, ← h0]
    congr 2; funext v
    by_cases h1 : v.val < k
    · simp [h1, evalδ]
    · by_cases h2 : v.val < k + H.gates.length
      · have h2m : v.val < k + m := h2
        simp [h1, h2, h2m, evalδ]
      · have h2m : ¬ (v.val < k + m) := h2
        simp only [h1, h2, h2m, ↓reduceDIte, ↓reduceIte, MvPolynomial.aeval_X, Fin.val_last,
          lt_self_iff_false, MvPolynomial.aeval_rename]
        have : (evalδ ∘ fun u : Fin k => (⟨u.val, by omega⟩ : Fin (k + H.gates.length))) =
            MvPolynomial.X := by funext u; simp [evalδ, u.isLt]
        rw [this, MvPolynomial.aeval_X_left_apply]
  -- Extract exact multiplicity `r ≥ 1` of `(z - h)` in `Q`: `Q = (z - h)^r * R` with `R(x, h(x)) ≠ 0`!
  obtain ⟨r, R, hr1, hr_deg, hQR, hRh_ne⟩ := poly_exists_exact_root_mult H.toMvPoly hQ_ne hQ_root
  have hQ_natDeg : Q.natDegree ≤ D := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro j hj; ext μ
    rw [mv_coeff_zero, mvLastVarEquiv_coeff_coeff]
    by_contra hne
    have htd : (finsuppSnoc μ j).degree ≤ C2.eval.totalDegree :=
      MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hne)
    have hsn := finsupp_snoc_degree μ j
    omega
  have hrD : r ≤ D := hr_deg.trans hQ_natDeg
  let Fpoly : Polynomial (MvPolynomial (Fin k) F) := Polynomial.derivative^[r - 1] Q
  have hderiv_mul_pow : ∀ (t : Nat) (p : Polynomial (MvPolynomial (Fin k) F)),
      ∃ U : Polynomial (MvPolynomial (Fin k) F),
        Polynomial.derivative^[t] ((Polynomial.X - Polynomial.C H.toMvPoly) ^ (t + 1) * p) =
          (Polynomial.X - Polynomial.C H.toMvPoly) * U ∧
        U.eval H.toMvPoly = ((Nat.factorial (t + 1) : Nat) : F) • p.eval H.toMvPoly := by
    intro t
    induction t with
    | zero => intro p; refine ⟨p, by simp, by simp [one_smul]⟩
    | succ t iht =>
        intro p
        have hstep : Polynomial.derivative ((Polynomial.X - Polynomial.C H.toMvPoly) ^ (t + 2) * p) =
            (Polynomial.X - Polynomial.C H.toMvPoly) ^ (t + 1) *
              (Polynomial.C (MvPolynomial.C ((t + 2 : Nat) : F)) * p +
                (Polynomial.X - Polynomial.C H.toMvPoly) * Polynomial.derivative p) := by
          rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_sub,
            Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
          have hpow : (Polynomial.X - Polynomial.C H.toMvPoly) ^ (t + 2) =
              (Polynomial.X - Polynomial.C H.toMvPoly) ^ (t + 1) * (Polynomial.X - Polynomial.C H.toMvPoly) := by
            rw [pow_succ]
          have hsub1 : t + 2 - 1 = t + 1 := Nat.add_sub_cancel (t + 1) 1
          have hcast : ((t + 2 : Nat) : MvPolynomial (Fin k) F) = MvPolynomial.C ((t + 2 : Nat) : F) :=
            (map_natCast MvPolynomial.C (t + 2)).symm
          rw [hpow, hsub1, hcast]; ring
        rw [Function.iterate_succ_apply, hstep]
        obtain ⟨U, hUeq, hUev⟩ := iht (Polynomial.C (MvPolynomial.C ((t + 2 : Nat) : F)) * p +
          (Polynomial.X - Polynomial.C H.toMvPoly) * Polynomial.derivative p)
        refine ⟨U, hUeq, ?_⟩
        rw [hUev]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C, sub_self, zero_mul, add_zero]
        simp only [Nat.factorial_succ, Nat.cast_mul, Algebra.smul_def, MvPolynomial.algebraMap_eq,
          map_mul, map_natCast]; ring
  have hr_split : r - 1 + 1 = r := by omega
  obtain ⟨U, hFU, hUh_ev⟩ := hderiv_mul_pow (r - 1) R
  rw [hr_split, ← hQR] at hFU
  rw [hr_split] at hUh_ev
  have hrfac_ne : ((Nat.factorial r : Nat) : F) ≠ 0 :=
    factorial_ne_zero_of_hasInvertibleUpTo (fun j h1 hj => hinv_D j h1 (hj.trans hrD)) r le_rfl
  have hUh_ne : U.eval H.toMvPoly ≠ 0 := by
    rw [hUh_ev]
    intro h0
    have := congrArg (fun x => ((Nat.factorial r : Nat) : F)⁻¹ • x) h0
    rw [smul_smul, inv_mul_cancel₀ hrfac_ne, one_smul, smul_zero] at this
    exact hRh_ne this
  have hUh_deg : (U.eval H.toMvPoly).totalDegree ≤ d * D := by
    have hF_deg : ∀ j, Fpoly.coeff j ≠ 0 → (Fpoly.coeff j).totalDegree + j ≤ D := by
      intro j hfj_ne
      rw [poly_iterate_derivative_coeff] at hfj_ne ⊢
      have hqc_ne : Q.coeff (j + (r - 1)) ≠ 0 := fun h0 => hfj_ne (by rw [h0, smul_zero])
      have htd_le : (Q.coeff (j + (r - 1))).totalDegree + (j + (r - 1)) ≤ D := by
        rw [MvPolynomial.totalDegree]
        have hne_s : (Q.coeff (j + (r - 1))).support.Nonempty := MvPolynomial.support_nonempty.mpr hqc_ne
        obtain ⟨μ, hμ, hmax⟩ := Finset.exists_mem_eq_sup _ hne_s (fun s => s.sum fun _ e => e)
        rw [hmax]
        have hmem : finsuppSnoc μ (j + (r - 1)) ∈ C2.eval.support := by
          rw [MvPolynomial.mem_support_iff, ← mvLastVarEquiv_coeff_coeff]
          exact MvPolynomial.mem_support_iff.mp hμ
        have htd : (finsuppSnoc μ (j + (r - 1))).degree ≤ C2.eval.totalDegree :=
          MvPolynomial.le_totalDegree hmem
        have hsn := finsupp_snoc_degree μ (j + (r - 1))
        have hμdeg : (μ.sum fun _ e => e) = μ.degree := by simp [Finsupp.degree_apply, Finsupp.sum]
        omega
      have hsmul_le : (((Nat.descFactorial (j + (r - 1)) (r - 1) : Nat) : F) • Q.coeff (j + (r - 1))).totalDegree ≤
          (Q.coeff (j + (r - 1))).totalDegree := by
        rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
        exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, zero_add])
      omega
    have hdF : (Polynomial.derivative Fpoly).eval H.toMvPoly = U.eval H.toMvPoly := by
      rw [show Fpoly = (Polynomial.X - Polynomial.C H.toMvPoly) * U from hFU,
        Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
        Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero]
    rw [← hdF, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_derivative_le _))]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
    rw [Finset.sup_le_iff]; intro j _
    rw [Polynomial.coeff_derivative]
    by_cases hfj0 : Fpoly.coeff (j + 1) = 0
    · simp [hfj0]
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      have hH_deg : H.toMvPoly.totalDegree ≤ d := hhom.totalDegree_le
      have hpow_deg : (H.toMvPoly ^ j).totalDegree ≤ j * d :=
        (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left j hH_deg)
      have hcj : (Fpoly.coeff (j + 1) * ((j : MvPolynomial (Fin k) F) + 1)).totalDegree ≤
          (Fpoly.coeff (j + 1)).totalDegree := by
        have : ((j : MvPolynomial (Fin k) F) + 1) = MvPolynomial.C ((j : F) + 1) := by simp
        rw [this]
        exact (MvPolynomial.totalDegree_mul _ _).trans (by rw [MvPolynomial.totalDegree_C, add_zero])
      have hfj := hF_deg (j + 1) hfj0
      have hmul_le : (Fpoly.coeff (j + 1)).totalDegree + j * d ≤ d * D := by
        have h1 : (Fpoly.coeff (j + 1)).totalDegree + j ≤ D := by omega
        nlinarith
      omega
  have hinv_dD : HasInvertibleUpTo F (d * D) := fun j h1 hj => hinv j h1 (by
    have : d * D ≤ 2 * d * (D + 1) + 2 := by nlinarith
    exact hj.trans (this.trans (le_max_left _ _)))
  obtain ⟨a, ha_ne⟩ := exists_eval_ne_zero_of_hasInvertibleUpTo hinv_dD (U.eval H.toMvPoly) hUh_ne hUh_deg
  -- Step 6: Build the shifted constant-depth circuit for `FShift(x, z) := Fpoly(x + a, z + h(a))`
  -- and normalize by `c₀ := (U.eval H.toMvPoly)(a) ≠ 0`, setting `Φ(x, z) := z - c₀⁻¹ * FShift(x, z)`!
  let c₀ : F := MvPolynomial.eval a (U.eval H.toMvPoly)
  let ha_val : F := MvPolynomial.eval a H.toMvPoly
  let α_sh : Fin (k + 1) → F := fun _ => 1
  let φ_sh : Fin (k + 1) → Option (Fin (k + 1)) := fun v => some v
  let β_sh : Fin (k + 1) → F := fun v => if h : v.val < k then a ⟨v.val, h⟩ else ha_val
  obtain ⟨C2s, hC2s_wf, hC2s_pd, hC2s_ev, hC2s_ws⟩ :=
    affineSubstConstDepthCircuit α_sh φ_sh β_sh C2 hC2_wf
  have hC2s_deg : C2s.eval.totalDegree ≤ D := by
    rw [hC2s_ev]
    refine (mv_totalDegree_aeval_le_of_deg_le_one _ (fun i => ?_) C2.eval).trans hC2_deg
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by rw [MvPolynomial.totalDegree_C]; omega))
    exact (MvPolynomial.totalDegree_mul _ _).trans
      (by rw [MvPolynomial.totalDegree_C, zero_add]; exact mv_totalDegree_X_le i)
  -- Define shifted polynomials `hShift(x) := H.toMvPoly(x + a) - h(a)`, `QShift`, `UShift`, `FShift`, `Φ`!
  let shiftX : MvPolynomial (Fin k) F →+* MvPolynomial (Fin k) F :=
    (MvPolynomial.aeval (fun i : Fin k => MvPolynomial.X i + MvPolynomial.C (a i))).toRingHom
  let hShift : MvPolynomial (Fin k) F := shiftX H.toMvPoly - MvPolynomial.C ha_val
  have hhShift0 : hShift.coeff 0 = 0 := by
    rw [mvPoly_coeff_zero_eq_eval_zero, map_sub, MvPolynomial.eval_C]
    dsimp only [shiftX, ha_val]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mv_eval_aeval]
    have : (fun i : Fin k => MvPolynomial.eval (fun _ => (0 : F)) (MvPolynomial.X i + MvPolynomial.C (a i))) = a := by
      funext i; simp
    rw [this]; exact sub_self _
  have hhomog_hShift : homogComp d hShift = H.toMvPoly :=
    homogComp_shift_sub_const hd a ha_val hhom
  -- Relate `C2s.eval` to `QShift(z) := (Q.map shiftX).comp (X + C ha_val)`!
  let QShift : Polynomial (MvPolynomial (Fin k) F) := mvLastVarEquiv F k C2s.eval
  have hQShift_eq : QShift = (Q.map shiftX).comp (Polynomial.X + Polynomial.C (MvPolynomial.C ha_val)) := by
    have hcomp_eval : ∀ p : Polynomial (MvPolynomial (Fin k) F),
        mvLastVarEquiv F k
          (MvPolynomial.aeval (fun v : Fin (k + 1) =>
            MvPolynomial.C (α_sh v) * MvPolynomial.X v + MvPolynomial.C (β_sh v))
            ((mvLastVarEquiv F k).symm p)) =
        (p.map shiftX).comp (Polynomial.X + Polynomial.C (MvPolynomial.C ha_val)) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ ih1 ih2 => simp [map_add, Polynomial.add_comp, ih1, ih2]
      | monomial j c =>
          have hmono : (mvLastVarEquiv F k).symm (Polynomial.monomial j c) =
              MvPolynomial.rename Fin.castSucc c * MvPolynomial.X (Fin.last k) ^ j := by
            apply (mvLastVarEquiv F k).injective
            simp [mvLastVarEquiv_rename_castSucc, mvLastVarEquiv_X_last,
              Polynomial.C_mul_X_pow_eq_monomial]
          rw [hmono, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_rename]
          simp only [α_sh, β_sh, map_one, one_mul, Fin.val_last, lt_self_iff_false, ↓reduceDIte]
          rw [map_mul, map_pow, map_add, mvLastVarEquiv_X_last,
            mvLastVarEquiv_C, Polynomial.map_monomial, Polynomial.monomial_comp]
          have hren : mvLastVarEquiv F k
              (MvPolynomial.aeval (fun i : Fin k => MvPolynomial.X (Fin.castSucc i) + MvPolynomial.C (a i)) c) =
              Polynomial.C (shiftX c) := by
            have h1 : MvPolynomial.aeval (fun i : Fin k =>
                MvPolynomial.X (Fin.castSucc i) + MvPolynomial.C (a i)) c =
                MvPolynomial.rename Fin.castSucc (shiftX c) := by
              dsimp only [shiftX]
              rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_eq_aeval, mv_aeval_aeval]
              congr 2; funext i; simp
            rw [h1, mvLastVarEquiv_rename_castSucc]
          have hsub : ((fun v : Fin (k + 1) =>
              MvPolynomial.X v +
                MvPolynomial.C (if h : v.val < k then a ⟨v.val, h⟩ else ha_val)) ∘ Fin.castSucc) =
              (fun i : Fin k => MvPolynomial.X (Fin.castSucc i) + MvPolynomial.C (a i)) := by
            funext i; simp [i.isLt]
          rw [hsub, hren]
    dsimp only [QShift]
    rw [hC2s_ev]
    have := hcomp_eval Q
    simpa [Q] using this
  -- Derivative commutes with `z ↦ z + const` and `map shiftX`!
  let FShift : Polynomial (MvPolynomial (Fin k) F) := Polynomial.derivative^[r - 1] QShift
  let UShift : Polynomial (MvPolynomial (Fin k) F) :=
    (U.map shiftX).comp (Polynomial.X + Polynomial.C (MvPolynomial.C ha_val))
  have hFShift_eq : FShift = (Polynomial.X - Polynomial.C hShift) * UShift := by
    have hderiv_comp : ∀ (t : Nat) (p : Polynomial (MvPolynomial (Fin k) F)) (c : MvPolynomial (Fin k) F),
        Polynomial.derivative^[t] (p.comp (Polynomial.X + Polynomial.C c)) =
          (Polynomial.derivative^[t] p).comp (Polynomial.X + Polynomial.C c) := by
      intro t
      induction t with
      | zero => intro p c; simp
      | succ t iht =>
          intro p c
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', iht,
            Polynomial.derivative_comp, Polynomial.derivative_add, Polynomial.derivative_X,
            Polynomial.derivative_C, add_zero, one_mul]
    have hderiv_map : ∀ (t : Nat) (p : Polynomial (MvPolynomial (Fin k) F)),
        Polynomial.derivative^[t] (p.map shiftX) = (Polynomial.derivative^[t] p).map shiftX := by
      intro t
      induction t with
      | zero => intro p; simp
      | succ t iht =>
          intro p
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', iht, Polynomial.derivative_map]
    dsimp only [FShift, UShift]
    rw [hQShift_eq, hderiv_comp, hderiv_map, hFU, Polynomial.map_mul, Polynomial.mul_comp,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.sub_comp,
      Polynomial.X_comp, Polynomial.C_comp]
    dsimp only [hShift]; rw [map_sub]; ring
  -- Check `(UShift.coeff 0).coeff 0 = c₀ ≠ 0`!
  have hUShift0 : (UShift.coeff 0).coeff 0 = c₀ := by
    have hUShift_eval0 : UShift.coeff 0 = (U.map shiftX).eval (MvPolynomial.C ha_val) := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      dsimp only [UShift]
      rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add]
    rw [hUShift_eval0, mvPoly_coeff_zero_eq_eval_zero]
    have hev_map : ∀ p : Polynomial (MvPolynomial (Fin k) F),
        MvPolynomial.eval (fun _ => (0 : F)) ((p.map shiftX).eval (MvPolynomial.C ha_val)) =
          MvPolynomial.eval a (p.eval H.toMvPoly) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ ih1 ih2 =>
          rw [Polynomial.map_add, Polynomial.eval_add, map_add, Polynomial.eval_add, map_add, ih1, ih2]
      | monomial j c =>
          simp only [Polynomial.map_monomial, Polynomial.eval_monomial, map_mul, map_pow, MvPolynomial.eval_C]
          dsimp only [shiftX, ha_val]
          simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, mv_eval_aeval]
          have : (fun i : Fin k =>
              MvPolynomial.eval (fun _ => (0 : F)) (MvPolynomial.X i + MvPolynomial.C (a i))) = a := by
            funext i; simp
          rw [this]
    exact hev_map U
  -- Steps 7–10: Delegate Lagrange–Bürmann circuit compilation to `constDepth_lb_compile_from_shift`.
  obtain ⟨C_h, hCh_wf, hCh_pd, hCh_eval, hCh_ws⟩ :=
    constDepth_lb_compile_from_shift hd hinv_D hinv_2d hinv_2dD C2s hC2s_wf hC2s_deg
      hShift H.toMvPoly hhShift0 hhomog_hShift c₀ ha_ne UShift hFShift_eq hUShift0
  refine ⟨C_h, hCh_wf, by omega, hCh_eval, ?_⟩
  set S0 := C.wireSize + 1; set B := D + 2; set A := 2 * d + 1
  have hws_C2s : C2s.wireSize + 1 ≤ 2601 * (B * S0) := by
    have hS0 : 1 ≤ S0 := by omega
    have hprod : (D + 1) * C.wireSize ≤ B * S0 := Nat.mul_le_mul (by omega) (by omega)
    have hBS : B ≤ B * S0 := Nat.le_mul_of_pos_right B hS0
    have h1BS : 1 ≤ B * S0 := le_trans (by omega) hBS
    have h1 : C1.wireSize ≤ 26 * (B * S0) := by
      rw [mul_assoc 12 (D + 1) C.wireSize] at hC1_ws
      omega
    have h2 : C2.wireSize ≤ 260 * (B * S0) := by omega
    have h3 : C2s.wireSize ≤ 2600 * (B * S0) := by omega
    omega
  calc C_h.wireSize ≤ 15000 * A ^ 4 * B ^ 4 * (C2s.wireSize + 1) := hCh_ws
    _ ≤ 15000 * A ^ 4 * B ^ 4 * (2601 * (B * S0)) := Nat.mul_le_mul_left _ hws_C2s
    _ = 39015000 * A ^ 4 * B ^ 5 * S0 := by clear * -; ring
    _ ≤ 10 ^ 8 * A ^ 4 * B ^ 5 * S0 := Nat.mul_le_mul_right _
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num)))

/-! ## Section 4: Unconditional `VNC⁰` HSG for `AC⁰_F` (`Andrews '25`) & Conditional Transfer -/

/-- Every coordinate of `circuitToVNC0Map H` has `totalDegree ≤ 2` and formula size `≤ 7`, depth `≤ 4`. -/
theorem circuitToVNC0Map_isVNC0 {R : Type} [CommRing R] {k : Nat} (H : AlgCircuit R k) :
    (circuitToVNC0Map H).IsVNC0 := by
  refine ⟨fun i => ⟨(circuitToVNC0Map H).size_le i, ?_⟩, fun i => ?_⟩
  · unfold circuitToVNC0Map; dsimp only
    split_ifs
    · simp [ArithFormula.formulaDepth]
    · exact (gateDefectFormula_bounds (R := R) _ _ _).2.trans (by omega)
    · simp [ArithFormula.formulaDepth]
    · simp [ArithFormula.formulaDepth]
  · unfold circuitToVNC0Map; dsimp only
    split_ifs with h1 h2
    · exact (mv_totalDegree_X_le (R := R) _).trans (by omega)
    · unfold gateDefectFormula
      have hwr : ∀ j u, (wireRefFormula (R := R) (k := k) (m := H.gates.length) j u).eval.totalDegree ≤ 1 := by
        intro j u; unfold wireRefFormula; split_ifs
        · exact mv_totalDegree_X_le (R := R) _
        · rw [ArithFormula.eval, map_zero, MvPolynomial.totalDegree_zero]; omega
        · rw [ArithFormula.eval, map_zero, MvPolynomial.totalDegree_zero]; omega
      cases H.gates[i.val - k]'(by omega) with
      | const _ =>
          simp only [ArithFormula.eval_sub, ArithFormula.eval]
          exact (mv_totalDegree_sub _ _).trans
            (max_le ((mv_totalDegree_X_le (R := R) _).trans (by omega)) (by simp))
      | var _ =>
          simp only [ArithFormula.eval_sub, ArithFormula.eval]
          exact (mv_totalDegree_sub _ _).trans (max_le ((mv_totalDegree_X_le (R := R) _).trans (by omega))
            ((mv_totalDegree_X_le (R := R) _).trans (by omega)))
      | add u₁ u₂ =>
          simp only [ArithFormula.eval_sub, ArithFormula.eval]
          exact (mv_totalDegree_sub _ _).trans (max_le ((mv_totalDegree_X_le (R := R) _).trans (by omega))
            ((MvPolynomial.totalDegree_add _ _).trans
              (max_le ((hwr _ u₁).trans (by omega)) ((hwr _ u₂).trans (by omega)))))
      | mul u₁ u₂ =>
          simp only [ArithFormula.eval_sub, ArithFormula.eval]
          exact (mv_totalDegree_sub _ _).trans (max_le ((mv_totalDegree_X_le (R := R) _).trans (by omega))
            ((MvPolynomial.totalDegree_mul _ _).trans
              (by have := hwr (i.val - k) u₁; have := hwr (i.val - k) u₂; omega)))
    · exact (mv_totalDegree_X_le (R := R) _).trans (by omega)
    · simp [ArithFormula.eval]

/-- Tight quadratic degree bound for `circuitToVNC0Map H`:
`((circuitToVNC0Map H).compose P).totalDegree ≤ 2 * P.totalDegree`. -/
theorem circuitToVNC0Map_compose_totalDegree_le {R : Type} [CommRing R] {k : Nat}
    (H : AlgCircuit R k) (P : MvPolynomial (Fin (k + H.gates.length + 1)) R) :
    ((circuitToVNC0Map H).compose P).totalDegree ≤ 2 * P.totalDegree := by
  unfold VNC0Map.compose
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans ?_
  rw [Finset.sup_le_iff]; intro μ hμ
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_eq, MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc (∑ i, (((circuitToVNC0Map H).coords i).eval ^ μ i).totalDegree)
      ≤ ∑ i, 2 * μ i := Finset.sum_le_sum fun i _ =>
        (MvPolynomial.totalDegree_pow _ _).trans (by have := (circuitToVNC0Map_isVNC0 H).2 i; nlinarith)
    _ = 2 * ∑ i, μ i := (Finset.mul_sum _ _ _).symm
    _ = 2 * μ.degree := by congr 1; exact (Finsupp.sum_fintype μ (fun _ e => e) (fun _ => rfl)).symm
    _ ≤ 2 * P.totalDegree := Nat.mul_le_mul_left 2 (MvPolynomial.le_totalDegree hμ)

/-- **Polynomial-Size Binary Circuit for `IMM_{n,d}` (`immAlgCircuit_exists`):**
Combining `immLogDepthCircuit_exists` and `constDepthToAlgCircuit` yields an explicit binary
straight-line circuit `H : AlgCircuit R (d * (n * n))` computing `immPoly R n d` with
`H.gates.length ≤ 8 * d * (n ^ 3 + n ^ 2) + 2`. -/
theorem immAlgCircuit_exists (R : Type) [CommRing R] {n d : Nat} [NeZero n] (hd : 1 ≤ d) :
    ∃ H : AlgCircuit R (d * (n * n)),
      H.toMvPoly = immPoly R n d ∧
      H.gates.length ≤ 8 * d * (n ^ 3 + n ^ 2) + 2 := by
  obtain ⟨C, hWF, _, _, heval, hws⟩ := immLogDepthCircuit_exists R (n := n) (d := d) hd
  obtain ⟨H, hHev, hHsz⟩ := constDepthToAlgCircuit C hWF
  refine ⟨H, hHev.trans heval, ?_⟩
  have : H.gates.length ≤ H.size := by unfold AlgCircuit.size; omega
  omega

/-- **Unconditional `Andrews '25` `VNC⁰` Hitting-Set Generator for `AC⁰_F`
(`andrews25_unconditional_vnc0_hsg_hits_constDepth`):**
Over **every** field `F` with `HasInvertibleUpTo F (max (2 * d * (D + 1) + 2) (D + 2))` (covering
every `[CharZero F]` such as `ℚ`, and every prime field `ZMod p` with `max (2 * d * (D + 1) + 2)
(D + 2) < p`), let `H : AlgCircuit F (d * (n * n))` (`n = 4 ^ Nat.fib (r + 2)`) compute
`immPoly F n d`. Then for every well-formed `C : ConstDepthAlgCircuit F (d * (n * n) + H.gates.length + 1)`
of product depth `≤ Δ`, total degree `≤ D`, `C.eval ≠ 0`, and wire size strictly below the `LST`
threshold `2 ^ (Nat.fib r * (Λ - 4)) / (10 ^ 8 * (2 * d + 1) ^ 4 * (D + 2) ^ 5)`:
1. `circuitToVNC0Map H` is an explicit `VNC⁰` map (`IsVNC0` with constant formula size `≤ 7` and
   depth `≤ 3` per output coordinate);
2. `C.eval` **cannot vanish** on `circuitToVNC0Map H` (`(circuitToVNC0Map H).compose C.eval ≠ 0`);
3. Whenever `HasInvertibleUpTo F (2 * D)`, there exists an explicit seed `a` where `C.eval` is
   nonzero at `(circuitToVNC0Map H).evalPoint a` (`IsPointHSG`). -/
theorem andrews25_unconditional_vnc0_hsg_hits_constDepth {F : Type} [Field F] {r d Δ Λ D : Nat}
    (hinv : HasInvertibleUpTo F (max (2 * d * (D + 1) + 2) (D + 2)))
    (hr : 2 ≤ r) (hd : 1 ≤ d) (hΛ : 4 ≤ Λ)
    (hK : 4 * Λ * lstBeta Λ (2 * (Δ + 15)) ≤ Nat.fib r)
    (hd_ge : Λ * lstBeta Λ (2 * (Δ + 15)) ≤ d)
    (hov : lstConvOverhead d ≤ 2 ^ Nat.fib r)
    (H : AlgCircuit F (d * (4 ^ Nat.fib (r + 2) * 4 ^ Nat.fib (r + 2))))
    (hH : H.toMvPoly = immPoly F (4 ^ Nat.fib (r + 2)) d) :
    let G := circuitToVNC0Map H
    G.IsVNC0 ∧
    (∀ C : ConstDepthAlgCircuit F (d * (4 ^ Nat.fib (r + 2) * 4 ^ Nat.fib (r + 2)) + H.gates.length + 1),
      C.WellFormed → C.prodDepth ≤ Δ → C.eval ≠ 0 → C.eval.totalDegree ≤ D →
      10 ^ 8 * (2 * d + 1) ^ 4 * (D + 2) ^ 5 * (C.wireSize + 1) < 2 ^ (Nat.fib r * (Λ - 4)) →
      G.compose C.eval ≠ 0 ∧
      (HasInvertibleUpTo F (2 * D) →
        ∃ a : Fin (d * (4 ^ Nat.fib (r + 2) * 4 ^ Nat.fib (r + 2)) + H.gates.length) → F,
          MvPolynomial.eval (G.evalPoint a) C.eval ≠ 0)) := by
  refine ⟨circuitToVNC0Map_isVNC0 H, fun C hWF hpd hne hdeg hsize => ?_⟩
  have hcomp_ne : (circuitToVNC0Map H).compose C.eval ≠ 0 := by
    intro hvan
    have hhom : H.toMvPoly.IsHomogeneous d := by
      rw [hH]; exact immPoly_isHomogeneous F (4 ^ Nat.fib (r + 2)) d
    obtain ⟨C_h, hCh_wf, hCh_pd, hCh_ev, hCh_ws⟩ :=
      constDepth_root_extraction_of_vanishing_on_vnc0Map hd hinv H hhom C hWF hpd hne hdeg hvan
    have hinv_d : HasInvertibleUpTo F d := fun j h1 hj => hinv j h1 (by
      have : d ≤ 2 * d * (D + 1) + 2 := by nlinarith
      exact hj.trans (this.trans (le_max_left _ _)))
    have hlb := ((lst_constant_depth_imm_superpoly_lb hinv_d hr hd (by omega : 1 ≤ Δ + 15) hΛ
      hK hd_ge C_h hCh_wf hCh_pd (hCh_ev.trans hH)).2 hov).1
    omega
  refine ⟨hcomp_ne, fun hinv2D => ?_⟩
  have hdeg_comp : ((circuitToVNC0Map H).compose C.eval).totalDegree ≤ 2 * D :=
    (circuitToVNC0Map_compose_totalDegree_le H C.eval).trans (Nat.mul_le_mul_left 2 hdeg)
  obtain ⟨a, ha_ne⟩ := exists_eval_ne_zero_of_hasInvertibleUpTo hinv2D _ hcomp_ne hdeg_comp
  refine ⟨a, ?_⟩
  rwa [← VNC0Map.eval_compose]

/-- **Super-Polynomial `VNC⁰` Hitting-Set Generator Over `ℚ` (`andrews25_vnc0_hsg_hits_any_poly_constDepth`):**
For every fixed product depth `Δ` and every fixed polynomial size/degree bound `c * (N_out + 2) ^ k`,
there exist `r, d` and an explicit binary circuit `H : AlgCircuit ℚ N` (`N = d * n^2`,
`m = H.gates.length ≤ 8 * d * (n^3 + n^2) + 2`) such that the explicit `VNC⁰` map
`G := circuitToVNC0Map H : VNC0Map ℚ (N + m) (N + m + 1) 7` has `G.IsVNC0` and hits (both formally
and pointwise) **every** nonzero `ConstDepthAlgCircuit ℚ (N + m + 1)` of product depth `≤ Δ`,
wire size `≤ c * (N + m + 3) ^ k`, and total degree `≤ c * (N + m + 3) ^ k`. -/
theorem andrews25_vnc0_hsg_hits_any_poly_constDepth (Δ c k : Nat) :
    ∃ r d : Nat, 2 ≤ r ∧ 1 ≤ d ∧
      let n := 4 ^ Nat.fib (r + 2)
      let N := d * (n * n)
      ∃ H : AlgCircuit ℚ N,
        H.toMvPoly = immPoly ℚ n d ∧
        H.gates.length ≤ 8 * d * (n ^ 3 + n ^ 2) + 2 ∧
        let G := circuitToVNC0Map H
        G.IsVNC0 ∧
        ∀ C : ConstDepthAlgCircuit ℚ (N + H.gates.length + 1),
          C.WellFormed → C.prodDepth ≤ Δ → C.eval ≠ 0 →
          C.wireSize ≤ c * (N + H.gates.length + 3) ^ k →
          C.eval.totalDegree ≤ c * (N + H.gates.length + 3) ^ k →
          G.compose C.eval ≠ 0 ∧
          ∃ a : Fin (N + H.gates.length) → ℚ, MvPolynomial.eval (G.evalPoint a) C.eval ≠ 0 := by
  let Δ' : Nat := Δ + 15; let Λ : Nat := 120 * k + 20
  have hΛ : 4 ≤ Λ := by dsimp only [Λ]; omega
  let β := lstBeta Λ (2 * Δ'); have hβ_pos : 1 ≤ β := lstBeta_pos (by omega) (2 * Δ')
  let d : Nat := Λ * β; have hd : 1 ≤ d := by dsimp only [d]; nlinarith
  let ov := lstConvOverhead d
  let Bpoly : Nat := 10 ^ 8 * (2 * d + 1) ^ 4 * ((c + 1) * (20 * d + 10) ^ k + 3) ^ 6 + 10
  let r : Nat := max (4 * Λ * β + ov + Bpoly + 10) 10
  have hr2 : 2 ≤ r := by dsimp only [r]; omega
  have hfib_r : r - 5 ≤ Nat.fib r := by
    have h := le_fib_add_five (r - 5); rwa [show r - 5 + 5 = r by dsimp only [r]; omega] at h
  have hK : 4 * Λ * lstBeta Λ (2 * Δ') ≤ Nat.fib r :=
    (show 4 * Λ * β ≤ r - 5 by dsimp only [r]; omega).trans hfib_r
  have hov : lstConvOverhead d ≤ 2 ^ Nat.fib r :=
    ((show ov ≤ r - 5 by dsimp only [r]; omega).trans hfib_r).trans (Nat.le_of_lt Nat.lt_two_pow_self)
  let n : Nat := 4 ^ Nat.fib (r + 2)
  let _ : NeZero n := ⟨Nat.ne_of_gt (Nat.pow_pos (by norm_num : 0 < 4))⟩
  obtain ⟨H, hHev, hHlen⟩ := immAlgCircuit_exists ℚ (n := n) (d := d) hd
  refine ⟨r, d, hr2, hd, H, hHev, hHlen, circuitToVNC0Map_isVNC0 H, fun C hWF hpd hne hws hdeg => ?_⟩
  let N := d * (n * n); let D := c * (N + H.gates.length + 3) ^ k
  have hn1 : 1 ≤ n := Nat.one_le_pow _ 4 (by norm_num)
  have hNout_le : N + H.gates.length + 3 ≤ (20 * d + 10) * n ^ 3 := by
    have hn2' : n ^ 2 ≤ n ^ 3 := by
      calc n ^ 2 = n ^ 2 * 1 := (mul_one _).symm
        _ ≤ n ^ 2 * n := Nat.mul_le_mul_left _ hn1
        _ = n ^ 3 := by ring
    have hN_le : N ≤ d * n ^ 3 := Nat.mul_le_mul_left d (by rw [show n * n = n ^ 2 by ring]; exact hn2')
    have hH_le : H.gates.length ≤ 16 * d * n ^ 3 + 2 :=
      hHlen.trans (by
        calc 8 * d * (n ^ 3 + n ^ 2) + 2 ≤ 8 * d * (n ^ 3 + n ^ 3) + 2 :=
              Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left hn2' _)) 2
          _ = 16 * d * n ^ 3 + 2 := by ring)
    have h5 : 5 ≤ 10 * n ^ 3 := Nat.le_trans (by norm_num) (Nat.mul_le_mul_left 10 (Nat.one_le_pow 3 n hn1))
    calc N + H.gates.length + 3 ≤ d * n ^ 3 + (16 * d * n ^ 3 + 2) + 3 := by omega
      _ = 17 * d * n ^ 3 + 5 := by ring
      _ ≤ 20 * d * n ^ 3 + 10 * n ^ 3 :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))) h5
      _ = (20 * d + 10) * n ^ 3 := by ring
  have hD_le : D + 2 ≤ ((c + 1) * (20 * d + 10) ^ k + 3) * n ^ (3 * k) := by
    have hpow : (N + H.gates.length + 3) ^ k ≤ (20 * d + 10) ^ k * n ^ (3 * k) := by
      calc (N + H.gates.length + 3) ^ k ≤ ((20 * d + 10) * n ^ 3) ^ k := Nat.pow_le_pow_left hNout_le k
        _ = (20 * d + 10) ^ k * n ^ (3 * k) := by rw [mul_pow, ← pow_mul]
    have h2 : 2 ≤ 3 * n ^ (3 * k) := Nat.le_trans (by norm_num) (Nat.mul_le_mul_left 3 (Nat.one_le_pow _ n hn1))
    calc D + 2 ≤ c * ((20 * d + 10) ^ k * n ^ (3 * k)) + 2 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left c hpow) 2
      _ = c * (20 * d + 10) ^ k * n ^ (3 * k) + 2 := by ring
      _ ≤ (c + 1) * (20 * d + 10) ^ k * n ^ (3 * k) + 3 * n ^ (3 * k) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ c))) h2
      _ = ((c + 1) * (20 * d + 10) ^ k + 3) * n ^ (3 * k) := by ring
  have hC_le : C.wireSize + 1 ≤ ((c + 1) * (20 * d + 10) ^ k + 3) * n ^ (3 * k) := by
    have h1 : C.wireSize ≤ D := hws
    exact (Nat.add_le_add_right h1 1).trans ((Nat.le_succ (D + 1)).trans hD_le)
  have hLHS : 10 ^ 8 * (2 * d + 1) ^ 4 * (D + 2) ^ 5 * (C.wireSize + 1) <
      2 ^ (Nat.fib r * (Λ - 4)) := by
    set fr := Nat.fib r
    have hfib_le : Nat.fib (r + 2) ≤ 3 * fr := by
      have hfib2 : Nat.fib (r + 2) = Nat.fib (r + 1) + fr := by rw [Nat.fib_add_two]; ring
      have hsub : r = (r - 1) + 1 := by omega
      have hfib1 : Nat.fib (r + 1) = fr + Nat.fib (r - 1) := by
        conv_lhs => rw [hsub]; rw [Nat.fib_add_two]
        rw [← hsub]; ring
      have hmono : Nat.fib (r - 1) ≤ fr := Nat.fib_mono (by omega)
      omega
    have hn_le_2 : n ≤ 2 ^ (6 * fr) := by
      dsimp only [n]
      have h4eq : (4 : Nat) = 2 ^ 2 := by norm_num
      rw [h4eq, ← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hBpoly_lt : Bpoly < 2 ^ fr := by
      have h1 : Bpoly ≤ fr := by
        have : Bpoly ≤ r - 5 := by dsimp only [r]; omega
        omega
      exact lt_of_le_of_lt h1 Nat.lt_two_pow_self
    have hpow_prod : (D + 2) ^ 5 * (C.wireSize + 1) ≤
        ((c + 1) * (20 * d + 10) ^ k + 3) ^ 6 * n ^ (18 * k) := by
      have h5 : (D + 2) ^ 5 ≤ (((c + 1) * (20 * d + 10) ^ k + 3) * n ^ (3 * k)) ^ 5 :=
        Nat.pow_le_pow_left hD_le 5
      calc (D + 2) ^ 5 * (C.wireSize + 1)
          ≤ (((c + 1) * (20 * d + 10) ^ k + 3) * n ^ (3 * k)) ^ 5 *
            (((c + 1) * (20 * d + 10) ^ k + 3) * n ^ (3 * k)) := Nat.mul_le_mul h5 hC_le
        _ = ((c + 1) * (20 * d + 10) ^ k + 3) ^ 6 * ((n ^ (3 * k)) ^ 5 * n ^ (3 * k)) := by ring
        _ = ((c + 1) * (20 * d + 10) ^ k + 3) ^ 6 * n ^ (18 * k) := by
            rw [← pow_mul, ← pow_add]; congr 2; ring
    have hbound1 : 10 ^ 8 * (2 * d + 1) ^ 4 * (D + 2) ^ 5 * (C.wireSize + 1) ≤
        Bpoly * n ^ (18 * k) := by
      have h1 : 10 ^ 8 * (2 * d + 1) ^ 4 * (D + 2) ^ 5 * (C.wireSize + 1) =
          10 ^ 8 * (2 * d + 1) ^ 4 * ((D + 2) ^ 5 * (C.wireSize + 1)) := by ring
      rw [h1]
      calc 10 ^ 8 * (2 * d + 1) ^ 4 * ((D + 2) ^ 5 * (C.wireSize + 1))
          ≤ 10 ^ 8 * (2 * d + 1) ^ 4 * (((c + 1) * (20 * d + 10) ^ k + 3) ^ 6 * n ^ (18 * k)) :=
            Nat.mul_le_mul_left _ hpow_prod
        _ = (10 ^ 8 * (2 * d + 1) ^ 4 * ((c + 1) * (20 * d + 10) ^ k + 3) ^ 6) * n ^ (18 * k) := by ring
        _ ≤ Bpoly * n ^ (18 * k) := Nat.mul_le_mul_right _ (by dsimp only [Bpoly]; omega)
    have hn18 : n ^ (18 * k) ≤ 2 ^ (fr * (108 * k)) := by
      calc n ^ (18 * k) ≤ (2 ^ (6 * fr)) ^ (18 * k) := Nat.pow_le_pow_left hn_le_2 _
        _ = 2 ^ (fr * (108 * k)) := by rw [← pow_mul]; exact congrArg (2 ^ ·) (by clear * -; ring)
    have hpos : 0 < 2 ^ (fr * (108 * k)) := Nat.pow_pos (by norm_num)
    calc 10 ^ 8 * (2 * d + 1) ^ 4 * (D + 2) ^ 5 * (C.wireSize + 1)
        ≤ Bpoly * n ^ (18 * k) := hbound1
      _ ≤ Bpoly * 2 ^ (fr * (108 * k)) := Nat.mul_le_mul_left _ hn18
      _ < 2 ^ fr * 2 ^ (fr * (108 * k)) := Nat.mul_lt_mul_of_pos_right hBpoly_lt hpos
      _ = 2 ^ (fr * (108 * k + 1)) := by rw [← pow_add]; exact congrArg (2 ^ ·) (by clear * -; ring)
      _ ≤ 2 ^ (fr * (Λ - 4)) := Nat.pow_le_pow_right (by norm_num)
          (Nat.mul_le_mul_left _ (by dsimp only [Λ]; omega))
  have hmain := (andrews25_unconditional_vnc0_hsg_hits_constDepth
    (hasInvertibleUpTo_rat _) hr2 hd hΛ hK le_rfl hov H hHev).2 C hWF hpd hne hdeg hLHS
  exact ⟨hmain.1, hmain.2 (hasInvertibleUpTo_rat _)⟩

/-- **Conditional `VNC⁰` HSG Transfer for General Classes (`andrews25_conditional_vnc0_hsg_of_root_closure`):**
For **any** algebraic complexity class predicate `InClass` (such as algebraic formulas, ABPs, or
`VP`) that satisfies polynomial-size root extraction on the gate-defect map `circuitToVNC0Map H`,
any explicit hard polynomial `h = H.toMvPoly ∉ InClass` immediately yields an explicit `VNC⁰`
hitting-set generator (`circuitToVNC0Map H`) hitting `InClass` — leaving `VP ≠ VNP` and general
`VP` hitting-set generators strictly conditional and open. -/
theorem andrews25_conditional_vnc0_hsg_of_root_closure {F : Type} [Field F] {k : Nat}
    (H : AlgCircuit F k)
    (InClassOut : MvPolynomial (Fin (k + H.gates.length + 1)) F → Prop)
    (InClassBase : MvPolynomial (Fin k) F → Prop)
    (hRootClosure : ∀ P : MvPolynomial (Fin (k + H.gates.length + 1)) F,
      InClassOut P → P ≠ 0 → (circuitToVNC0Map H).compose P = 0 → InClassBase H.toMvPoly)
    (hHard : ¬ InClassBase H.toMvPoly) :
    (circuitToVNC0Map H).IsVNC0 ∧
    IsFormalHSG (circuitToVNC0Map H) InClassOut :=
  ⟨circuitToVNC0Map_isVNC0 H, fun P hP hne hvan => hHard (hRootClosure P hP hne hvan)⟩

end PNP.VNC0HittingSetGeneratorCore
