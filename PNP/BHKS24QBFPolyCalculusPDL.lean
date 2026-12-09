/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AlgebraicProofCore
import PNP.QBFProofComplexityCore
import PNP.BoundedDepthFregeAndInterpolation
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Quantified Polynomial Calculus (`Q-PC`) and Polynomial Decision Lists (`PDL`)

This module formalizes the core quantified algebraic proof-complexity framework of Olaf
Beyersdorff, Tim Hoffmann, Kaspar Kasche, and Luc Nicolas Spachmann (*Polynomial Calculus for
Quantified Boolean Logic: Lower Bounds Through Circuits and Degree*, *MFCS 2024*, LIPIcs 306,
pp. 27:1–27:15, `doi:10.4230/LIPIcs.MFCS.2024.27`):

1. **Twin-Variable Polynomial Algebra & Block-Structured QBFs (Section 1):**
   - `TwinPoly F n := MvPolynomial (Fin (2 * n)) F` over complementary variables `x_i` (`posVar`)
     and `\bar{x}_i` (`negVar`), with Boolean evaluation `evalTwin`, single-variable substitution
     `substTwinVar`, block substitution `substTwinBlock`, variable support `twinPolyVars`, and
     clause encoding `clauseTwinPoly` (vanishing on an assignment iff the clause is satisfied).
   - `BlockQBF n d`: closed prenex QBFs with `2 * d + 1` alternating quantifier blocks
     `∃X_1 ∀U_1 ⋯ ∃X_d ∀U_d ∃X_{d+1}`, causal universal strategies `BlockUnivStrategy`, and exact
     embedding `BlockQBF.toPCNF` into `PNP.QBFProofComplexityCore.PCNF`.
2. **Quantified Polynomial Calculus `Q-PC(F)` & Disjunction Closure Contrast (Section 2):**
   - `QPCProof F Φ` (Definition 1): line-based refutation system over `TwinPoly F n` with axiom
     introduction, semantic entailment (`semStep`), and quantifier-respecting universal reduction
     (`univRed`), plus admissibility of syntactic `PC` rules (`linComb`, `mulVar`, Boolean and
     complementary-variable axioms), existential degree `existDeg` (Definition 5), and soundness
     (`qpc_sound`).
   - Exact disjunction closure of `PC` lines via polynomial multiplication (`pc_disjunction_closure`),
     contrasted with an unconditional proof (`cp_linear_ineq_not_closed_under_disjunction`) that
     Cutting Planes linear inequalities (`CPLineq 2`) are NOT closed under disjunction
     (`x - y ≥ 1 ∨ -x + y ≥ 1` has no single linear-inequality representation on `{0, 1}^2`).
3. **Polynomial Decision Lists (`PDL`) & Bounded-Alternation Equivalence (Section 3):**
   - `PDL F n m` (Definition 2): decision lists `(p_1, μ_1), ..., (p_s, μ_s)` with `p_i ∈ TwinPoly F n`
     and fallback `1 ≠ 0`, together with `PDL.eval`, `PDL.size`, `PDL.len`, `PDL.deg`, and
     correctness `PDL.CorrectFor Φ L` for a `BlockQBF n d`.
   - **Theorem 3 / Corollary 4:** Constructive bidirectional polynomial equivalence for bounded
     alternation depth `d ≥ 1` (`qpc_equiv_pdl`):
     * `qpc_to_pdl`: extracts a correct `PDL` of size `≤ (((n + 3) * (π.size + 1) ^ 3) ^ 2 + 1) ^ d`
       and degree `≤ d * π.existDeg` via normal-form conversion (`qpc_to_normal_form`) and
       direct-product composition (`normalQPC_to_pdl`);
     * `pdl_to_qpc`: compiles any correct `PDL` into a normal-form `Q-PC(F)` refutation of size
       `≤ (n + 2) * (L.size + 1) ^ d` and existential degree `≤ d * L.deg` via recursive
       prefix-projected entailment guards.
   *(BHKS §6 Theorem 26, `treeQCFrege_equiv_cudl` for unbounded alternation, appears alongside the
   size–degree and field-incomparability theorems in `PNP.QBFPolynomialCalculusDegreeLB`.)*

## References

- Olaf Beyersdorff, Tim Hoffmann, Kaspar Kasche, and Luc Nicolas Spachmann, *Polynomial Calculus
  for Quantified Boolean Logic: Lower Bounds Through Circuits and Degree*, MFCS 2024, LIPIcs 306,
  pp. 27:1–27:15, 2024, `doi:10.4230/LIPIcs.MFCS.2024.27`.
- Olaf Beyersdorff, Joshua Blinkhorn, and Luke Hinde, *Size, Cost, and Capacity: A Semantic
  Technique for Hard Random QBFs*, LMCS 15(1):13, 2019, `doi:10.23638/LMCS-15(1:13)2019`.
- Olaf Beyersdorff, Joshua Blinkhorn, Meena Mahajan, and Tomáš Peitl, *Hardness Characterisations
  and Size-Width Lower Bounds for QBF Resolution*, ACM Trans. Comput. Log. 24(2):10, 2023,
  `doi:10.1145/3565286`.
-/

set_option autoImplicit false

namespace PNP.BHKS24QBFPolyCalculusPDL

open scoped BigOperators
open PNP.FiniteSearch (Assignment)
open PNP.PigeonholeTreeResolution (Lit Clause CNF)
open PNP.AlgebraicProofCore
open PNP.QBFProofComplexityCore
open PNP.BoundedDepthFregeAndInterpolation (CPLineq)

/-! ## Section 1: Twin-Variable Polynomial Algebra & Block-Structured QBFs -/

/-- Twin-variable polynomial over `n` Boolean variables `x_0, ..., x_{n-1}` and their
complementary variables `\bar{x}_0, ..., \bar{x}_{n-1}`. -/
abbrev TwinPoly (F : Type) [CommRing F] (n : Nat) : Type :=
  MvPolynomial (Fin (2 * n)) F

/-- Positive variable index `x_i` in `Fin (2 * n)`. -/
def posVar (n : Nat) (i : Fin n) : Fin (2 * n) :=
  ⟨i.val, by omega⟩

/-- Complementary variable index `\bar{x}_i` in `Fin (2 * n)`. -/
def negVar (n : Nat) (i : Fin n) : Fin (2 * n) :=
  ⟨n + i.val, by omega⟩

/-- Recover the base variable in `Fin n` from a twin variable in `Fin (2 * n)`. -/
def baseVar (n : Nat) (v : Fin (2 * n)) : Fin n :=
  if h : v.val < n then ⟨v.val, h⟩ else ⟨v.val - n, by omega⟩

/-- `baseVar n (posVar n i) = i`. -/
@[simp] theorem baseVar_posVar {n : Nat} (i : Fin n) : baseVar n (posVar n i) = i := by
  simp [baseVar, posVar, i.isLt]

/-- `baseVar n (negVar n i) = i`. -/
@[simp] theorem baseVar_negVar {n : Nat} (i : Fin n) : baseVar n (negVar n i) = i := by
  have h : ¬ (n + i.val < n) := by omega
  simp [baseVar, negVar, h]

/-- Twin-variable Boolean evaluation map: `x_i ↦ 1` if `α i` else `0`, and `\bar{x}_i ↦ 1 - x_i`. -/
def twinAssign (F : Type) [CommRing F] {n : Nat} (α : Fin n → Bool) : Fin (2 * n) → F :=
  fun v =>
    if h : v.val < n then
      if α ⟨v.val, h⟩ then 1 else 0
    else
      if α ⟨v.val - n, by omega⟩ then 0 else 1

/-- Evaluating `twinAssign` on `posVar n i` returns `1` if `α i = true`, else `0`. -/
@[simp] theorem twinAssign_posVar (F : Type) [CommRing F] {n : Nat}
    (α : Fin n → Bool) (i : Fin n) :
    twinAssign F α (posVar n i) = if α i then 1 else 0 := by
  dsimp only [twinAssign, posVar]
  simp only [i.isLt, ↓reduceDIte, Fin.eta]

/-- Evaluating `twinAssign` on `negVar n i` returns `0` if `α i = true`, else `1`. -/
@[simp] theorem twinAssign_negVar (F : Type) [CommRing F] {n : Nat}
    (α : Fin n → Bool) (i : Fin n) :
    twinAssign F α (negVar n i) = if α i then 0 else 1 := by
  have h : ¬ (n + i.val < n) := by omega
  dsimp only [twinAssign, negVar]
  simp only [h, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]

/-- Evaluate a `TwinPoly F n` on a Boolean assignment `α : Fin n → Bool`. -/
noncomputable def evalTwin {F : Type} [CommRing F] {n : Nat}
    (α : Fin n → Bool) (p : TwinPoly F n) : F :=
  MvPolynomial.eval (twinAssign F α) p

/-- `evalTwin` preserves addition. -/
@[simp] theorem evalTwin_add {F : Type} [CommRing F] {n : Nat}
    (α : Fin n → Bool) (p q : TwinPoly F n) :
    evalTwin α (p + q) = evalTwin α p + evalTwin α q :=
  map_add _ p q

/-- `evalTwin` preserves multiplication. -/
@[simp] theorem evalTwin_mul {F : Type} [CommRing F] {n : Nat}
    (α : Fin n → Bool) (p q : TwinPoly F n) :
    evalTwin α (p * q) = evalTwin α p * evalTwin α q :=
  map_mul _ p q

/-- `evalTwin` preserves constants. -/
@[simp] theorem evalTwin_C {F : Type} [CommRing F] {n : Nat}
    (α : Fin n → Bool) (c : F) :
    evalTwin α (MvPolynomial.C c) = c :=
  MvPolynomial.eval_C c

/-- `evalTwin` sends `0` to `0`. -/
@[simp] theorem evalTwin_zero {F : Type} [CommRing F] {n : Nat}
    (α : Fin n → Bool) : evalTwin α (0 : TwinPoly F n) = 0 :=
  map_zero _

/-- `evalTwin` sends `1` to `1`. -/
@[simp] theorem evalTwin_one {F : Type} [CommRing F] {n : Nat}
    (α : Fin n → Bool) : evalTwin α (1 : TwinPoly F n) = 1 :=
  map_one _

/-- `evalTwin` preserves products over lists. -/
theorem evalTwin_listProd {F : Type} [CommRing F] {n : Nat}
    (α : Fin n → Bool) (ps : List (TwinPoly F n)) :
    evalTwin α ps.prod = (ps.map (evalTwin α)).prod := by
  induction ps with
  | nil => simp
  | cons p ps ih => simp [ih]

/-- Boolean axioms `v^2 - v = 0` hold identically under `evalTwin`. -/
theorem evalTwin_boolAxiom {F : Type} [CommRing F] {n : Nat}
    (α : Fin n → Bool) (v : Fin (2 * n)) :
    evalTwin (F := F) α (MvPolynomial.X v * MvPolynomial.X v - MvPolynomial.X v) = 0 := by
  dsimp only [evalTwin]
  rw [map_sub, map_mul, MvPolynomial.eval_X]
  dsimp only [twinAssign]
  split_ifs <;> ring

/-- Complementary-variable axioms `x_i + \bar{x}_i - 1 = 0` hold identically under `evalTwin`. -/
theorem evalTwin_twinAxiom {F : Type} [CommRing F] {n : Nat}
    (α : Fin n → Bool) (i : Fin n) :
    evalTwin (F := F) α (MvPolynomial.X (posVar n i) + MvPolynomial.X (negVar n i) - 1) = 0 := by
  dsimp only [evalTwin]
  rw [map_sub, map_add, MvPolynomial.eval_X, MvPolynomial.eval_X, map_one,
    twinAssign_posVar, twinAssign_negVar]
  cases α i <;> simp

/-- Twin-variable encoding of a literal `l : Lit n`: vanishes iff `l.eval α = true`. -/
noncomputable def litTwinPoly (F : Type) [CommRing F] {n : Nat} (l : Lit n) : TwinPoly F n :=
  if l.sign then MvPolynomial.X (negVar n l.var) else MvPolynomial.X (posVar n l.var)

/-- Evaluating `litTwinPoly F l` gives `0` when `l` is satisfied and `1` when falsified. -/
theorem evalTwin_litTwinPoly {F : Type} [CommRing F] {n : Nat}
    (α : Fin n → Bool) (l : Lit n) :
    evalTwin α (litTwinPoly F l) = if l.eval α then 0 else 1 := by
  rcases l with ⟨v, s⟩
  dsimp only [litTwinPoly, Lit.eval, evalTwin]
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, MvPolynomial.eval_X, twinAssign_posVar]
    by_cases hα : α v = true <;> simp [hα]
  · simp only [↓reduceIte, MvPolynomial.eval_X, twinAssign_negVar]
    by_cases hα : α v = true <;> simp [hα]

/-- Twin-variable monomial encoding of a clause `c : Clause n`: vanishes iff `c.eval α = true`. -/
noncomputable def clauseTwinPoly (F : Type) [CommRing F] {n : Nat} (c : Clause n) :
    TwinPoly F n :=
  (c.map (litTwinPoly F)).prod

/-- Evaluating `clauseTwinPoly F c` gives `0` when `c` is satisfied and `1` when falsified. -/
theorem evalTwin_clauseTwinPoly {F : Type} [CommRing F] {n : Nat}
    (α : Fin n → Bool) (c : Clause n) :
    evalTwin α (clauseTwinPoly F c) = if c.eval α then 0 else 1 := by
  induction c with
  | nil => simp [clauseTwinPoly, Clause.eval]
  | cons l ls ih =>
      simp only [clauseTwinPoly, List.map_cons, List.prod_cons, evalTwin_mul,
        evalTwin_litTwinPoly]
      change (if l.eval α then 0 else 1) * evalTwin α (clauseTwinPoly F ls) = _
      rw [ih, Clause.eval_cons]
      cases l.eval α <;> cases Clause.eval ls α <;> simp

/-- Monomial size of a `TwinPoly` (number of nonzero monomials in `support`). -/
noncomputable def twinSize {F : Type} [CommRing F] {n : Nat} (p : TwinPoly F n) : Nat :=
  polySize p

/-- Line size measure counting at least `1` unit per line (`max 1 (twinSize p)`). -/
noncomputable def twinLineSize {F : Type} [CommRing F] {n : Nat} (p : TwinPoly F n) : Nat :=
  max 1 (twinSize p)

/-- Total degree of a `TwinPoly`. -/
noncomputable def twinDeg {F : Type} [CommRing F] {n : Nat} (p : TwinPoly F n) : Nat :=
  polyDeg p

/-- Set of base variables in `Fin n` occurring in a `TwinPoly F n`. -/
noncomputable def twinPolyVars {F : Type} [CommRing F] {n : Nat}
    (p : TwinPoly F n) : Finset (Fin n) :=
  p.vars.image (baseVar n)

/-- Helper: `(MvPolynomial.X v).vars ⊆ {v}` over any commutative ring `F`. -/
private theorem vars_X_sub {F : Type} [CommRing F] {n : Nat} (v : Fin (2 * n)) :
    (MvPolynomial.X v : TwinPoly F n).vars ⊆ {v} := by
  rcases subsingleton_or_nontrivial F with _ | _
  · intro x hx
    have h0 : (MvPolynomial.X v : TwinPoly F n) = 0 := Subsingleton.elim _ _
    rw [h0, MvPolynomial.vars_0] at hx
    exact False.elim (Finset.notMem_empty x hx)
  · simp [MvPolynomial.vars_X]

/-- Helper: any variable in the support of a monomial `m ∈ p.support` belongs to `p.vars`. -/
private theorem mem_vars_of_mem_support {F : Type} [CommRing F] {n : Nat}
    {p : TwinPoly F n} {m : Fin (2 * n) →₀ Nat} {v : Fin (2 * n)}
    (hm : m ∈ p.support) (hv : v ∈ m.support) : v ∈ p.vars := by
  rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.mem_degrees]
  exact ⟨m, MvPolynomial.mem_support_iff.mp hm, hv⟩

/-- If `α` and `β` agree on `twinPolyVars p`, then `evalTwin α p = evalTwin β p`. -/
theorem evalTwin_congr_vars {F : Type} [CommRing F] {n : Nat}
    {p : TwinPoly F n} {α β : Fin n → Bool}
    (h : ∀ i ∈ twinPolyVars p, α i = β i) :
    evalTwin α p = evalTwin β p := by
  dsimp only [evalTwin]
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq]
  apply Finset.sum_congr rfl
  intro m hm
  congr 1
  apply Finset.prod_congr rfl
  intro v hv
  have hv_mem : v ∈ p.vars := mem_vars_of_mem_support hm hv
  have hmem : baseVar n v ∈ twinPolyVars p := Finset.mem_image_of_mem _ hv_mem
  have hi := h (baseVar n v) hmem
  congr 1
  dsimp only [twinAssign, baseVar] at hi ⊢
  by_cases hlt : v.val < n
  · simp only [hlt, ↓reduceDIte] at hi ⊢
    rw [hi]
  · simp only [hlt, ↓reduceDIte] at hi ⊢
    rw [hi]

/-- Single-variable Boolean substitution `p[u / b]` into a `TwinPoly F n`:
replaces `x_u ↦ b` and `\bar{x}_u ↦ ¬b`. -/
noncomputable def substTwinVar {F : Type} [CommRing F] {n : Nat}
    (u : Fin n) (b : Bool) : TwinPoly F n →+* TwinPoly F n :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun v =>
    if baseVar n v = u then
      if v.val < n then (if b then 1 else 0) else (if b then 0 else 1)
    else MvPolynomial.X v)

/-- Partial Boolean substitution `p[ρ]` for `ρ : Fin n → Option Bool`. -/
noncomputable def substTwinPartial {F : Type} [CommRing F] {n : Nat}
    (ρ : Fin n → Option Bool) : TwinPoly F n →+* TwinPoly F n :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun v =>
    match ρ (baseVar n v) with
    | none => MvPolynomial.X v
    | some b => if v.val < n then (if b then 1 else 0) else (if b then 0 else 1))

/-- Update a Boolean assignment `α` at a single coordinate `u : Fin n`. -/
def updateFinAssign {n : Nat} (α : Fin n → Bool) (u : Fin n) (b : Bool) : Fin n → Bool :=
  fun i => if i = u then b else α i

/-- Override a Boolean assignment `α` by a partial assignment `ρ : Fin n → Option Bool`. -/
def overrideAssign {n : Nat} (α : Fin n → Bool) (ρ : Fin n → Option Bool) : Fin n → Bool :=
  fun i => match ρ i with | none => α i | some b => b

/-- Evaluation of `substTwinPartial ρ p` at `α` equals evaluation of `p` at `overrideAssign α ρ`. -/
theorem evalTwin_substTwinPartial {F : Type} [CommRing F] {n : Nat}
    (ρ : Fin n → Option Bool) (α : Fin n → Bool) (p : TwinPoly F n) :
    evalTwin α (substTwinPartial ρ p) = evalTwin (overrideAssign α ρ) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [evalTwin, substTwinPartial]
  | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  | mul_X p₁ v ih =>
      rw [map_mul, evalTwin_mul, ih, evalTwin_mul]; congr 1
      dsimp only [evalTwin, substTwinPartial]; rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X]
      by_cases hlt : v.val < n
      · have hbv : baseVar n v = ⟨v.val, hlt⟩ := by simp [baseVar, hlt]
        rw [hbv]; cases hρ : ρ ⟨v.val, hlt⟩ with
        | none => simp [twinAssign, hlt, overrideAssign, hρ]
        | some b => simp only [hlt, ↓reduceIte, twinAssign, ↓reduceDIte, overrideAssign, hρ]; cases b <;> simp
      · have hbv : baseVar n v = ⟨v.val - n, by omega⟩ := by simp [baseVar, hlt]
        rw [hbv]; cases hρ : ρ ⟨v.val - n, by omega⟩ with
        | none => simp [twinAssign, hlt, overrideAssign, hρ]
        | some b => simp only [hlt, ↓reduceIte, twinAssign, ↓reduceDIte, overrideAssign, hρ]; cases b <;> simp

/-- `substTwinVar u b` is the single-variable special case of `substTwinPartial`. -/
theorem substTwinVar_eq_substTwinPartial {F : Type} [CommRing F] {n : Nat}
    (u : Fin n) (b : Bool) :
    substTwinVar (F := F) u b =
      substTwinPartial (fun i => if i = u then some b else none) := by
  apply MvPolynomial.ringHom_ext
  · intro c; simp [substTwinVar, substTwinPartial]
  · intro v; simp only [substTwinVar, substTwinPartial, MvPolynomial.eval₂Hom_X']
    by_cases h : baseVar n v = u <;> simp [h]

/-- Evaluation of `substTwinVar u b p` at `α` equals evaluation of `p` at `updateFinAssign α u b`. -/
theorem evalTwin_substTwinVar {F : Type} [CommRing F] {n : Nat}
    (u : Fin n) (b : Bool) (α : Fin n → Bool) (p : TwinPoly F n) :
    evalTwin α (substTwinVar u b p) = evalTwin (updateFinAssign α u b) p := by
  rw [substTwinVar_eq_substTwinPartial, evalTwin_substTwinPartial]
  congr 1; funext i; dsimp only [overrideAssign, updateFinAssign]; by_cases h : i = u <;> simp [h]

/-- Under `substTwinPartial ρ`, every monomial `monomial m c` maps to a single monomial
`monomial m' c'` with `m' v ≤ m v` and `m' v = 0` whenever `ρ (baseVar n v) ≠ none`. -/
private theorem substTwinPartial_monomial_spec {F : Type} [CommRing F] {n : Nat}
    (ρ : Fin n → Option Bool) (m : Fin (2 * n) →₀ Nat) (c : F) :
    ∃ (c' : F) (m' : Fin (2 * n) →₀ Nat),
      (∀ v, m' v ≤ m v) ∧
      (∀ v, m' v ≠ 0 → (ρ (baseVar n v)).isNone = true) ∧
      substTwinPartial ρ (MvPolynomial.monomial m c) = MvPolynomial.monomial m' c' := by
  have hprod : ∀ s : Finset (Fin (2 * n)),
      ∃ (c₀ : F) (m₀ : Fin (2 * n) →₀ Nat),
        (∀ v, m₀ v ≤ if v ∈ s then m v else 0) ∧
        (∀ v, m₀ v ≠ 0 → (ρ (baseVar n v)).isNone = true) ∧
        (∏ v ∈ s, (substTwinPartial (F := F) ρ (MvPolynomial.X v)) ^ m v) =
          MvPolynomial.monomial m₀ c₀ := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, 0, fun _ => by simp, fun _ h => (h rfl).elim, by simp⟩
    | @insert a s' ha ih =>
        rcases ih with ⟨c₀, m₀, hle, hnone, hEq⟩
        rw [Finset.prod_insert ha, hEq]
        simp only [substTwinPartial, MvPolynomial.eval₂Hom_X']
        cases hρ : ρ (baseVar n a) with
        | none =>
            refine ⟨c₀, Finsupp.single a (m a) + m₀, ?_, ?_, ?_⟩
            · intro v
              by_cases hva : v = a
              · subst hva
                have h0 : m₀ v ≤ 0 := by simpa [ha] using hle v
                simp [Finsupp.single_eq_same]; omega
              · have h1 := hle v; simp [hva] at h1 ⊢; exact h1
            · intro v hv
              by_cases hva : v = a
              · subst hva; simp [hρ]
              · rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hva, zero_add] at hv
                exact hnone v hv
            · rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
        | some b =>
            have hbound : ∀ v, m₀ v ≤ if v ∈ insert a s' then m v else 0 := by
              intro v
              have h1 := hle v
              by_cases hva : v = a
              · subst hva; simp [ha] at h1 ⊢; omega
              · simpa [hva] using h1
            by_cases hlt : a.val < n <;> cases b <;>
              simp only [hlt, ↓reduceIte, Bool.false_eq_true]
            · refine ⟨(0 : F) ^ m a * c₀, m₀, hbound, hnone, ?_⟩
              rw [← MvPolynomial.C_0, ← map_pow, MvPolynomial.C_mul_monomial]
            · exact ⟨c₀, m₀, hbound, hnone, by simp⟩
            · exact ⟨c₀, m₀, hbound, hnone, by simp⟩
            · refine ⟨(0 : F) ^ m a * c₀, m₀, hbound, hnone, ?_⟩
              rw [← MvPolynomial.C_0, ← map_pow, MvPolynomial.C_mul_monomial]
  rcases hprod m.support with ⟨c₀, m₀, hle, hnone, hEq⟩
  refine ⟨c * c₀, m₀, ?_, hnone, ?_⟩
  · intro v
    have h1 := hle v
    by_cases hv : v ∈ m.support
    · simpa [hv] using h1
    · simp only [hv, ↓reduceIte] at h1; omega
  · rw [MvPolynomial.monomial_eq, map_mul]
    dsimp only [Finsupp.prod]
    rw [map_prod]
    simp_rw [map_pow]
    have hC : substTwinPartial (F := F) ρ (MvPolynomial.C c) = MvPolynomial.C c := by
      simp [substTwinPartial]
    rw [hC, hEq, MvPolynomial.C_mul_monomial]

/-- `substTwinPartial` never introduces variables assigned `some _` in `ρ`. -/
theorem twinPolyVars_substTwinPartial_subset {F : Type} [CommRing F] {n : Nat}
    (ρ : Fin n → Option Bool) (p : TwinPoly F n) :
    twinPolyVars (substTwinPartial ρ p) ⊆
      (twinPolyVars p).filter (fun i => (ρ i).isNone) := by
  intro i hi
  rcases Finset.mem_image.mp hi with ⟨v, hv, rfl⟩
  rw [MvPolynomial.vars_def, Multiset.mem_toFinset, MvPolynomial.mem_degrees] at hv
  rcases hv with ⟨m', hm', hvm'⟩
  have hp : p = ∑ m ∈ p.support, MvPolynomial.monomial m (p.coeff m) := p.as_sum
  rw [hp, map_sum] at hm'
  have hsupp := MvPolynomial.support_sum (s := p.support)
    (f := fun m => substTwinPartial ρ (MvPolynomial.monomial m (p.coeff m)))
    (MvPolynomial.mem_support_iff.mpr hm')
  rcases Finset.mem_biUnion.mp hsupp with ⟨m, hm, hm'm⟩
  rcases substTwinPartial_monomial_spec ρ m (p.coeff m) with ⟨c', m'', hle, hnone, hEq⟩
  rw [hEq] at hm'm
  have hmeq : m' = m'' := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm'm)
  subst hmeq
  have hv_ne : m' v ≠ 0 := by simpa [Finsupp.count_toMultiset] using hvm'
  have hmv_ne : m v ≠ 0 := by have := hle v; omega
  have hv_pvars : v ∈ p.vars := mem_vars_of_mem_support hm (Finsupp.mem_support_iff.mpr hmv_ne)
  exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hv_pvars, hnone v hv_ne⟩

/-- `substTwinPartial ρ p = p` whenever `ρ` leaves every variable in `twinPolyVars p` unassigned. -/
theorem substTwinPartial_eq_self_of_disjoint {F : Type} [CommRing F] {n : Nat}
    (ρ : Fin n → Option Bool) (p : TwinPoly F n)
    (h : ∀ v ∈ twinPolyVars p, ρ v = none) :
    substTwinPartial ρ p = p := by
  conv_lhs => rw [p.as_sum, map_sum]
  conv_rhs => rw [p.as_sum]
  apply Finset.sum_congr rfl
  intro m hm
  rw [MvPolynomial.monomial_eq, map_mul]
  dsimp only [Finsupp.prod]
  rw [map_prod]
  simp_rw [map_pow]
  have hC : substTwinPartial (F := F) ρ (MvPolynomial.C (p.coeff m)) = MvPolynomial.C (p.coeff m) := by
    simp [substTwinPartial]
  rw [hC]
  congr 1
  apply Finset.prod_congr rfl
  intro w hw
  have hbase : baseVar n w ∈ twinPolyVars p :=
    Finset.mem_image_of_mem (baseVar n) (mem_vars_of_mem_support hm hw)
  simp only [substTwinPartial, MvPolynomial.eval₂Hom_X', h _ hbase]

/-- `substTwinVar u b` eliminates `u` and keeps all remaining variables in `twinPolyVars p`. -/
theorem twinPolyVars_substTwinVar_subset {F : Type} [CommRing F] {n : Nat}
    (u : Fin n) (b : Bool) (p : TwinPoly F n) :
    twinPolyVars (substTwinVar u b p) ⊆ (twinPolyVars p).erase u := by
  rw [substTwinVar_eq_substTwinPartial]
  intro i hi
  have h1 := twinPolyVars_substTwinPartial_subset
    (fun j => if j = u then some b else none) p hi
  rw [Finset.mem_filter] at h1
  rw [Finset.mem_erase]
  refine ⟨?_, h1.1⟩
  intro hiu
  subst hiu
  simp at h1

/-- Substituting a partial Boolean assignment never increases total degree. -/
theorem twinDeg_substTwinPartial_le {F : Type} [CommRing F] {n : Nat}
    (ρ : Fin n → Option Bool) (p : TwinPoly F n) :
    twinDeg (substTwinPartial ρ p) ≤ twinDeg p := by
  dsimp only [twinDeg, substTwinPartial]
  have hbind : MvPolynomial.eval₂Hom (MvPolynomial.C : F →+* TwinPoly F n)
      (fun v : Fin (2 * n) =>
        match ρ (baseVar n v) with
        | none => MvPolynomial.X v
        | some b => if v.val < n then (if b then 1 else 0) else (if b then 0 else 1)) p =
      MvPolynomial.bind₁
        (fun v : Fin (2 * n) =>
          match ρ (baseVar n v) with
          | none => MvPolynomial.X v
          | some b => if v.val < n then (if b then 1 else 0) else (if b then 0 else 1)) p := rfl
  rw [hbind]
  have h1 := polyDeg_bind₁_le (R := F)
    (fun v : Fin (2 * n) =>
      match ρ (baseVar n v) with
      | none => (MvPolynomial.X v : TwinPoly F n)
      | some b => if v.val < n then (if b then 1 else 0) else (if b then 0 else 1)) p
  have hsup : (Finset.univ.sup fun v : Fin (2 * n) =>
      polyDeg (match ρ (baseVar n v) with
        | none => (MvPolynomial.X v : TwinPoly F n)
        | some b => if v.val < n then (if b then 1 else 0) else (if b then 0 else 1))) ≤ 1 := by
    apply Finset.sup_le
    intro v _
    cases hρ : ρ (baseVar n v) with
    | none => exact polyDeg_X_le v
    | some b =>
        by_cases hlt : v.val < n <;> cases b <;>
          simp [polyDeg, hlt]
  exact le_trans h1 (by simpa using Nat.mul_le_mul_left (polyDeg p) hsup)

/-- Substituting a single variable never increases total degree. -/
theorem twinDeg_substTwinVar_le {F : Type} [CommRing F] {n : Nat}
    (u : Fin n) (b : Bool) (p : TwinPoly F n) :
    twinDeg (substTwinVar u b p) ≤ twinDeg p := by
  rw [substTwinVar_eq_substTwinPartial]
  exact twinDeg_substTwinPartial_le _ p

/-- Substituting a partial Boolean assignment never increases monomial support size. -/
theorem twinSize_substTwinPartial_le {F : Type} [CommRing F] {n : Nat}
    (ρ : Fin n → Option Bool) (p : TwinPoly F n) :
    twinSize (substTwinPartial ρ p) ≤ twinSize p := by
  dsimp only [twinSize, polySize]
  have hmap : ∀ m : Fin (2 * n) →₀ Nat,
      (substTwinPartial (F := F) ρ (MvPolynomial.monomial m (p.coeff m))).support.card ≤ 1 := by
    intro m
    rcases substTwinPartial_monomial_spec ρ m (p.coeff m) with ⟨c', m', _, _, hEq⟩
    rw [hEq]
    calc (MvPolynomial.monomial m' c').support.card
        ≤ ({m'} : Finset (Fin (2 * n) →₀ Nat)).card :=
          Finset.card_le_card MvPolynomial.support_monomial_subset
      _ = 1 := Finset.card_singleton m'
  have hp : p = ∑ m ∈ p.support, MvPolynomial.monomial m (p.coeff m) := p.as_sum
  conv_lhs => rw [hp, map_sum]
  calc (∑ m ∈ p.support, substTwinPartial ρ (MvPolynomial.monomial m (p.coeff m))).support.card
      ≤ ∑ m ∈ p.support,
          (substTwinPartial ρ (MvPolynomial.monomial m (p.coeff m))).support.card :=
        polySize_sum_le p.support _
    _ ≤ ∑ _m ∈ p.support, 1 := Finset.sum_le_sum (fun m _ => hmap m)
    _ = p.support.card := by simp

/-- Substituting a single variable never increases monomial support size. -/
theorem twinSize_substTwinVar_le {F : Type} [CommRing F] {n : Nat}
    (u : Fin n) (b : Bool) (p : TwinPoly F n) :
    twinSize (substTwinVar u b p) ≤ twinSize p := by
  rw [substTwinVar_eq_substTwinPartial]
  exact twinSize_substTwinPartial_le _ p

/-- Indicator monomial `δ_μ(S) := ∏_{u ∈ S} (if μ u then x_u else \bar{x}_u)`:
a single monomial evaluating to `1` iff `α` agrees with `μ` on `S`, and `0` otherwise. -/
noncomputable def blockIndicatorPoly (F : Type) [CommRing F] {n : Nat}
    (S : Finset (Fin n)) (μ : Fin n → Bool) : TwinPoly F n :=
  ∏ u ∈ S, if μ u then MvPolynomial.X (posVar n u) else MvPolynomial.X (negVar n u)

/-- Evaluation of `blockIndicatorPoly F S μ` at `α`: `1` iff `∀ u ∈ S, α u = μ u`, else `0`. -/
theorem evalTwin_blockIndicatorPoly {F : Type} [CommRing F] {n : Nat}
    (S : Finset (Fin n)) (μ α : Fin n → Bool) :
    evalTwin α (blockIndicatorPoly F S μ) =
      if ∀ u ∈ S, α u = μ u then 1 else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [blockIndicatorPoly]
  | @insert a s ha ih =>
      simp only [blockIndicatorPoly, Finset.prod_insert ha, evalTwin_mul]
      change evalTwin α (if μ a then MvPolynomial.X (posVar n a) else MvPolynomial.X (negVar n a)) *
        evalTwin α (blockIndicatorPoly F s μ) = _
      rw [ih]
      by_cases hμa : μ a = true <;> by_cases hαa : α a = true <;>
        by_cases hs : ∀ u ∈ s, α u = μ u <;>
        simp [evalTwin, hμa, hαa, hs]

/-- `blockIndicatorPoly` is a single monomial (`twinSize ≤ 1`). -/
theorem twinSize_blockIndicatorPoly_le {F : Type} [CommRing F] {n : Nat}
    (S : Finset (Fin n)) (μ : Fin n → Bool) :
    twinSize (blockIndicatorPoly F S μ) ≤ 1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      dsimp only [blockIndicatorPoly, twinSize]
      simpa using polySize_C_le (R := F) (n := 2 * n) (1 : F)
  | @insert a s ha ih =>
      dsimp only [blockIndicatorPoly]
      rw [Finset.prod_insert ha]
      have h1 : twinSize (if μ a then (MvPolynomial.X (posVar n a) : TwinPoly F n)
          else MvPolynomial.X (negVar n a)) ≤ 1 := by
        cases μ a <;> simpa [twinSize] using polySize_X_le (R := F) _
      calc twinSize _ ≤ twinSize _ * twinSize (blockIndicatorPoly F s μ) :=
            polySize_mul_le _ _
        _ ≤ 1 * 1 := Nat.mul_le_mul h1 ih
        _ = 1 := Nat.one_mul 1

/-- Every variable in `blockIndicatorPoly F S μ` belongs to `S`. -/
theorem twinPolyVars_blockIndicatorPoly_subset {F : Type} [CommRing F] {n : Nat}
    (S : Finset (Fin n)) (μ : Fin n → Bool) :
    twinPolyVars (blockIndicatorPoly F S μ) ⊆ S := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨v, hv, _⟩
      simp [blockIndicatorPoly] at hv
  | @insert a s ha ih =>
      intro i hi
      rcases Finset.mem_image.mp hi with ⟨v, hv, rfl⟩
      dsimp only [blockIndicatorPoly] at hv
      rw [Finset.prod_insert ha] at hv
      have hmul := MvPolynomial.vars_mul _ _ hv
      rw [Finset.mem_union] at hmul
      rcases hmul with h1 | h2
      · cases hμ : μ a <;> simp only [hμ, Bool.false_eq_true, ↓reduceIte] at h1
        · have hv' := vars_X_sub (F := F) (negVar n a) h1
          rw [Finset.mem_singleton] at hv'
          subst hv'
          simp
        · have hv' := vars_X_sub (F := F) (posVar n a) h1
          rw [Finset.mem_singleton] at hv'
          subst hv'
          simp
      · exact Finset.mem_insert_of_mem (ih (Finset.mem_image_of_mem _ h2))

/-! ### Block-Structured Closed Prenex QBFs (`BlockQBF`) -/

/-- A closed prenex QBF on `n` variables with `d` universal blocks (`2 * d + 1` alternating blocks
`∃X_1 ∀U_1 ⋯ ∃X_d ∀U_d ∃X_{d+1}`): even block indices are existential, odd block indices are
universal. -/
structure BlockQBF (n d : Nat) where
  -- Block assignment `blockOf v ∈ {0, ..., 2 * d}` (`even = ∃`, `odd = ∀`).
  blockOf : Fin n → Fin (2 * d + 1)
  -- CNF matrix over `Fin n`.
  matrix : CNF n

/-- Whether variable `v` is universally quantified (odd block index). -/
def BlockQBF.isUniv {n d : Nat} (Φ : BlockQBF n d) (v : Fin n) : Bool :=
  decide ((Φ.blockOf v).val % 2 = 1)

/-- Whether variable `v` is existentially quantified (even block index). -/
def BlockQBF.isExist {n d : Nat} (Φ : BlockQBF n d) (v : Fin n) : Bool :=
  decide ((Φ.blockOf v).val % 2 = 0)

/-- Every variable is either existential or universal (mutually exclusive). -/
theorem BlockQBF.isExist_eq_not_isUniv {n d : Nat} (Φ : BlockQBF n d) (v : Fin n) :
    Φ.isExist v = !Φ.isUniv v := by
  dsimp only [BlockQBF.isExist, BlockQBF.isUniv]
  rcases Nat.mod_two_eq_zero_or_one (Φ.blockOf v).val with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Universal variables belonging to universal block `b : Fin d` (prefix block `2 * b + 1`). -/
def BlockQBF.univBlock {n d : Nat} (Φ : BlockQBF n d) (b : Fin d) : Finset (Fin n) :=
  Finset.univ.filter (fun v => (Φ.blockOf v).val = 2 * b.val + 1)

/-- All existential variables strictly before universal block `b` (blocks `≤ 2 * b`). -/
def BlockQBF.existBeforeBlock {n d : Nat} (Φ : BlockQBF n d) (b : Fin d) : Finset (Fin n) :=
  Finset.univ.filter (fun v => Φ.isExist v = true ∧ (Φ.blockOf v).val ≤ 2 * b.val)

/-- All existential variables strictly before the final block `2 * d` (blocks `< 2 * d`). -/
def BlockQBF.nonFinalExistVars {n d : Nat} (Φ : BlockQBF n d) : Finset (Fin n) :=
  Finset.univ.filter (fun v => Φ.isExist v = true ∧ (Φ.blockOf v).val < 2 * d)

/-- All existential variables of `Φ`. -/
def BlockQBF.existVars {n d : Nat} (Φ : BlockQBF n d) : Finset (Fin n) :=
  Finset.univ.filter (fun v => Φ.isExist v = true)

/-- All universal variables of `Φ`. -/
def BlockQBF.univVars {n d : Nat} (Φ : BlockQBF n d) : Finset (Fin n) :=
  Finset.univ.filter (fun v => Φ.isUniv v = true)

/-- A causal universal winning strategy (countermodel) for `Φ : BlockQBF n d`:
maps any existential assignment `α` to a full assignment `play S α` agreeing with `α` on
existential variables, depending on existential variables strictly left of each `u`, and
falsifying `Φ.matrix`. -/
structure BlockUnivStrategy {n d : Nat} (Φ : BlockQBF n d) where
  -- Response function for universal variables (evaluated on existential assignment `α`).
  resp : (Fin n → Bool) → Fin n → Bool
  -- Causality: `resp α u` depends only on existential variables in blocks `< blockOf u`.
  causal : ∀ (α β : Fin n → Bool) (u : Fin n), Φ.isUniv u = true →
    (∀ x : Fin n, Φ.isExist x = true → (Φ.blockOf x).val < (Φ.blockOf u).val → α x = β x) →
    resp α u = resp β u
  -- Winning condition: the combined assignment falsifies the matrix for every existential play.
  wins : ∀ α : Fin n → Bool,
    Φ.matrix.eval (fun v => if Φ.isExist v then α v else resp α v) = false

/-- Whether `Φ : BlockQBF n d` is semantically false (admits a winning universal strategy). -/
def BlockQBF.IsFalse {n d : Nat} (Φ : BlockQBF n d) : Prop :=
  Nonempty (BlockUnivStrategy Φ)

/-- Combined assignment produced by playing existential `α` against universal response `resp`. -/
def BlockQBF.combineAssign {n d : Nat} (Φ : BlockQBF n d)
    (α : Fin n → Bool) (resp : Fin n → Bool) : Fin n → Bool :=
  fun v => if Φ.isExist v then α v else resp v

/-- Convert `BlockQBF n d` into a `PNP.QBFProofComplexityCore.PCNF` by ordering variables
by `(blockOf v, v)`. -/
def BlockQBF.toPrefix {n d : Nat} (Φ : BlockQBF n d) : Prefix :=
  ((List.finRange (2 * d + 1)).flatMap fun b =>
    ((List.finRange n).filter (fun v => Φ.blockOf v == b)).map fun v =>
      (if b.val % 2 = 0 then Quant.exist else Quant.univ, v.val))

/-- Convert a `Lit n` to a `QBFProofComplexityCore.QLit`. -/
def litToQ {n : Nat} (l : Lit n) : QLit :=
  ⟨l.var.val, l.sign⟩

/-- Helper: every `v : Fin n` occurs in `Φ.toPrefix` with the exact quantifier `isExist`/`isUniv`. -/
theorem BlockQBF.mem_toPrefix {n d : Nat} (Φ : BlockQBF n d) (v : Fin n) :
    (if (Φ.blockOf v).val % 2 = 0 then Quant.exist else Quant.univ, v.val) ∈ Φ.toPrefix := by
  dsimp only [BlockQBF.toPrefix]
  rw [List.mem_flatMap]
  refine ⟨Φ.blockOf v, List.mem_finRange _, ?_⟩
  rw [List.mem_map]
  refine ⟨v, ?_, rfl⟩
  rw [List.mem_filter]
  exact ⟨List.mem_finRange v, by simp⟩

/-- The variable list of `Φ.toPrefix` is duplicate-free. -/
theorem BlockQBF.toPrefix_nodup {n d : Nat} (Φ : BlockQBF n d) :
    (Φ.toPrefix.map Prod.snd).Nodup := by
  dsimp only [BlockQBF.toPrefix]
  rw [List.map_flatMap]
  refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
  · intro b _
    rw [List.map_map]
    exact ((List.nodup_finRange n).filter _).map (fun _ _ h => Fin.ext h)
  · refine (List.nodup_finRange (2 * d + 1)).imp_of_mem (fun {b₁ b₂} _ _ hne => ?_)
    intro x hx₁ hx₂
    rw [List.mem_map] at hx₁ hx₂
    rcases hx₁ with ⟨⟨_, v₁⟩, hv₁, rfl⟩
    rcases hx₂ with ⟨⟨_, v₂⟩, hv₂, hvEq⟩
    rw [List.mem_map] at hv₁ hv₂
    rcases hv₁ with ⟨u₁, hu₁, hEq₁⟩
    rcases hv₂ with ⟨u₂, hu₂, hEq₂⟩
    cases hEq₁; cases hEq₂
    have huEq : u₁ = u₂ := Fin.ext hvEq.symm
    subst huEq
    rw [List.mem_filter] at hu₁ hu₂
    exact hne ((beq_iff_eq.mp hu₁.2).symm.trans (beq_iff_eq.mp hu₂.2))

/-- Convert a `BlockQBF n d` directly into a `QBFProofComplexityCore.PCNF`. -/
def BlockQBF.toPCNF {n d : Nat} (Φ : BlockQBF n d) : PCNF where
  qprefix := Φ.toPrefix
  matrix := Φ.matrix.map (fun c => c.map litToQ)
  wf_prefix := Φ.toPrefix_nodup
  wf_matrix := by
    intro c hc l hl
    rw [List.mem_map] at hc
    rcases hc with ⟨c₀, _, rfl⟩
    rw [List.mem_map] at hl
    rcases hl with ⟨l₀, _, rfl⟩
    exact List.mem_map.mpr ⟨_, Φ.mem_toPrefix l₀.var, rfl⟩

/-! ## Section 2: Quantified Polynomial Calculus (`Q-PC(F)`), Disjunction Closure, & Normal Form -/

/-- Clause axiom polynomials of a `BlockQBF n d` over `F`. -/
noncomputable def BlockQBF.clauseAxioms (F : Type) [CommRing F] {n d : Nat}
    (Φ : BlockQBF n d) : List (TwinPoly F n) :=
  Φ.matrix.map (clauseTwinPoly F)

/-- Every axiom polynomial of `Φ` vanishes at `α` iff `Φ.matrix.eval α = true`
(over any nontrivial ring `F`). -/
theorem evalTwin_clauseAxioms_iff {F : Type} [CommRing F] [Nontrivial F] {n d : Nat}
    (Φ : BlockQBF n d) (α : Fin n → Bool) :
    (∀ p ∈ Φ.clauseAxioms F, evalTwin α p = 0) ↔ Φ.matrix.eval α = true := by
  dsimp only [BlockQBF.clauseAxioms, CNF.eval]
  rw [List.all_eq_true]
  constructor
  · intro h c hc
    have h0 := h (clauseTwinPoly F c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
    rw [evalTwin_clauseTwinPoly] at h0
    cases hce : Clause.eval c α
    · simp only [hce, Bool.false_eq_true, ↓reduceIte] at h0
      exact False.elim (one_ne_zero h0)
    · rfl
  · intro h p hp
    rcases List.mem_map.mp hp with ⟨c, hc, rfl⟩
    rw [evalTwin_clauseTwinPoly, h c hc]
    rfl

/-- Existential degree `deg∃(p)` of a twin polynomial `p` with respect to `Φ` (BHKS Definition 5):
maximum total degree in existential variables (counting both `x_i` and `\bar{x}_i`) over all
monomials in `p.support`. -/
noncomputable def existDegPoly {F : Type} [CommRing F] {n d : Nat}
    (Φ : BlockQBF n d) (p : TwinPoly F n) : Nat :=
  p.support.sup fun m =>
    ∑ v ∈ Φ.existVars, (m (posVar n v) + m (negVar n v))

/-- Split a sum over `Fin (2 * n)` into positive and negative twin indices. -/
private theorem sum_fin_two_mul {n : Nat} (f : Fin (2 * n) → Nat) :
    (∑ i : Fin (2 * n), f i) = ∑ v : Fin n, (f (posVar n v) + f (negVar n v)) := by
  have hpos : (∑ i : Fin (2 * n), f i) =
      (∑ i ∈ Finset.univ.filter (fun j : Fin (2 * n) => j.val < n), f i) +
      (∑ i ∈ Finset.univ.filter (fun j : Fin (2 * n) => ¬ j.val < n), f i) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  rw [hpos, Finset.sum_add_distrib]
  congr 1
  · symm
    apply Finset.sum_bij (fun v _ => posVar n v)
    · intro v _; simp [posVar, v.isLt]
    · intro v₁ _ v₂ _ hEq
      exact Fin.ext (by simpa [posVar] using congrArg Fin.val hEq)
    · intro j hj
      exact ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    · intro _ _; rfl
  · symm
    apply Finset.sum_bij (fun v _ => negVar n v)
    · intro v _; simp only [Finset.mem_filter, Finset.mem_univ, true_and, negVar]; omega
    · intro v₁ _ v₂ _ hEq
      have hv : n + v₁.val = n + v₂.val := by simpa [negVar] using congrArg Fin.val hEq
      exact Fin.ext (by omega)
    · intro j hj
      have hge : ¬ j.val < n := (Finset.mem_filter.mp hj).2
      exact ⟨⟨j.val - n, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp [negVar]; omega)⟩
    · intro _ _; rfl

/-- Existential degree of `p` never exceeds its total degree `twinDeg p`. -/
theorem existDegPoly_le_twinDeg {F : Type} [CommRing F] {n d : Nat}
    (Φ : BlockQBF n d) (p : TwinPoly F n) :
    existDegPoly Φ p ≤ twinDeg p := by
  dsimp only [existDegPoly, twinDeg, polyDeg, MvPolynomial.totalDegree]
  apply Finset.sup_le
  intro m hm
  have hle : (∑ v ∈ Φ.existVars, (m (posVar n v) + m (negVar n v))) ≤
      ∑ i : Fin (2 * n), m i := by
    rw [sum_fin_two_mul]
    exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have hsum_eq : m.sum (fun _ e => e) = ∑ i : Fin (2 * n), m i := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact le_trans (hsum_eq ▸ hle) (Finset.le_sup (f := fun s : Fin (2 * n) →₀ Nat =>
    s.sum fun _ e => e) hm)

/-- Existential degree of a polynomial with only existential variables equals its total degree
(in particular, `twinDeg p ≤ existDegPoly Φ p` when `twinPolyVars p ⊆ Φ.existVars`). -/
theorem twinDeg_le_existDegPoly_of_existVars {F : Type} [CommRing F] {n d : Nat}
    (Φ : BlockQBF n d) {p : TwinPoly F n} (hvars : ∀ v ∈ twinPolyVars p, Φ.isExist v = true) :
    twinDeg p ≤ existDegPoly Φ p := by
  dsimp only [twinDeg, polyDeg, MvPolynomial.totalDegree, existDegPoly]
  apply Finset.sup_le
  intro m hm
  have hsum_eq : m.sum (fun _ e => e) = ∑ i : Fin (2 * n), m i := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rw [hsum_eq, sum_fin_two_mul]
  have hEq : (∑ v ∈ Φ.existVars, (m (posVar n v) + m (negVar n v))) =
      ∑ v : Fin n, (m (posVar n v) + m (negVar n v)) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro v _ hv
    simp only [BlockQBF.existVars, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have hp0 : m (posVar n v) = 0 := by
      by_contra hne
      have hmem : posVar n v ∈ p.vars :=
        mem_vars_of_mem_support hm (Finsupp.mem_support_iff.mpr hne)
      have hv_mem : v ∈ twinPolyVars p := by
        simpa [twinPolyVars, baseVar_posVar] using Finset.mem_image_of_mem (baseVar n) hmem
      exact hv (hvars v hv_mem)
    have hn0 : m (negVar n v) = 0 := by
      by_contra hne
      have hmem : negVar n v ∈ p.vars :=
        mem_vars_of_mem_support hm (Finsupp.mem_support_iff.mpr hne)
      have hv_mem : v ∈ twinPolyVars p := by
        simpa [twinPolyVars, baseVar_negVar] using Finset.mem_image_of_mem (baseVar n) hmem
      exact hv (hvars v hv_mem)
    omega
  rw [← hEq]
  exact Finset.le_sup (f := fun s : Fin (2 * n) →₀ Nat =>
    ∑ v ∈ Φ.existVars, (s (posVar n v) + s (negVar n v))) hm

/-- Existential degree of a product is at most the sum of existential degrees. -/
theorem existDegPoly_mul_le {F : Type} [CommRing F] {n d : Nat}
    (Φ : BlockQBF n d) (p q : TwinPoly F n) :
    existDegPoly Φ (p * q) ≤ existDegPoly Φ p + existDegPoly Φ q := by
  dsimp only [existDegPoly]
  apply Finset.sup_le
  intro m hm
  have hm' := MvPolynomial.support_mul p q hm
  rcases Finset.mem_add.mp hm' with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  have hadd : (∑ v ∈ Φ.existVars, ((m₁ + m₂) (posVar n v) + (m₁ + m₂) (negVar n v))) =
      (∑ v ∈ Φ.existVars, (m₁ (posVar n v) + m₁ (negVar n v))) +
      (∑ v ∈ Φ.existVars, (m₂ (posVar n v) + m₂ (negVar n v))) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    simp only [Finsupp.coe_add, Pi.add_apply]
    omega
  rw [hadd]
  exact Nat.add_le_add
    (Finset.le_sup (f := fun s : Fin (2 * n) →₀ Nat =>
      ∑ v ∈ Φ.existVars, (s (posVar n v) + s (negVar n v))) hm₁)
    (Finset.le_sup (f := fun s : Fin (2 * n) →₀ Nat =>
      ∑ v ∈ Φ.existVars, (s (posVar n v) + s (negVar n v))) hm₂)

/-- A polynomial containing no existential variables has existential degree `0`. -/
theorem existDegPoly_eq_zero_of_univ {F : Type} [CommRing F] {n d : Nat}
    (Φ : BlockQBF n d) {p : TwinPoly F n}
    (h : ∀ v ∈ twinPolyVars p, Φ.isExist v = false) :
    existDegPoly Φ p = 0 := by
  apply Nat.eq_zero_of_le_zero
  dsimp only [existDegPoly]
  apply Finset.sup_le
  intro m hm
  have hzero : ∀ v ∈ Φ.existVars, m (posVar n v) + m (negVar n v) = 0 := by
    intro v hv
    have hex : Φ.isExist v = true := (Finset.mem_filter.mp hv).2
    have hp0 : m (posVar n v) = 0 := by
      by_contra hne
      have hmem : posVar n v ∈ p.vars :=
        mem_vars_of_mem_support hm (Finsupp.mem_support_iff.mpr hne)
      have hv_mem : v ∈ twinPolyVars p := by
        simpa [twinPolyVars, baseVar_posVar] using Finset.mem_image_of_mem (baseVar n) hmem
      have hfalse := h v hv_mem
      rw [hex] at hfalse
      cases hfalse
    have hn0 : m (negVar n v) = 0 := by
      by_contra hne
      have hmem : negVar n v ∈ p.vars :=
        mem_vars_of_mem_support hm (Finsupp.mem_support_iff.mpr hne)
      have hv_mem : v ∈ twinPolyVars p := by
        simpa [twinPolyVars, baseVar_negVar] using Finset.mem_image_of_mem (baseVar n) hmem
      have hfalse := h v hv_mem
      rw [hex] at hfalse
      cases hfalse
    omega
  rw [Finset.sum_eq_zero hzero]

/-- Substituting a partial assignment never increases existential degree. -/
theorem existDegPoly_substTwinPartial_le {F : Type} [CommRing F] {n d : Nat}
    (Φ : BlockQBF n d) (ρ : Fin n → Option Bool) (p : TwinPoly F n) :
    existDegPoly Φ (substTwinPartial ρ p) ≤ existDegPoly Φ p := by
  have hp : p = ∑ m ∈ p.support, MvPolynomial.monomial m (p.coeff m) := p.as_sum
  conv_lhs => rw [hp, map_sum]
  dsimp only [existDegPoly]
  apply Finset.sup_le
  intro m' hm'
  have hsupp := MvPolynomial.support_sum (s := p.support)
    (f := fun m => substTwinPartial ρ (MvPolynomial.monomial m (p.coeff m))) hm'
  rcases Finset.mem_biUnion.mp hsupp with ⟨m, hm, hm'm⟩
  rcases substTwinPartial_monomial_spec ρ m (p.coeff m) with ⟨c', m'', hle, _, hEq⟩
  rw [hEq] at hm'm
  have hmeq : m' = m'' := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm'm)
  subst hmeq
  calc (∑ v ∈ Φ.existVars, (m' (posVar n v) + m' (negVar n v)))
      ≤ ∑ v ∈ Φ.existVars, (m (posVar n v) + m (negVar n v)) :=
        Finset.sum_le_sum (fun v _ => Nat.add_le_add (hle _) (hle _))
    _ ≤ p.support.sup (fun s => ∑ v ∈ Φ.existVars, (s (posVar n v) + s (negVar n v))) :=
        Finset.le_sup (f := fun s : Fin (2 * n) →₀ Nat =>
          ∑ v ∈ Φ.existVars, (s (posVar n v) + s (negVar n v))) hm

/-- Inference step in Quantified Polynomial Calculus `Q-PC(F)` (BHKS Definition 1):
axiom introduction, semantic entailment (`Sem`), or universal reduction (`∀-red`). -/
inductive QPCStep (F : Type) [CommRing F] (n : Nat) where
  -- Introduce a clause polynomial from the QBF matrix.
  | axiomLine (p : TwinPoly F n)
  -- Semantic inference: derive `p` entailed on all `{0, 1}` twin assignments by earlier lines.
  | semStep (p : TwinPoly F n)
  -- Universal reduction: substitute universal variable `u ↦ b` in line `idx`.
  | univRed (idx : Nat) (u : Fin n) (b : Bool)

/-- Compute the polynomial derived by a `QPCStep` from previously derived lines `prev`. -/
noncomputable def QPCStep.line {F : Type} [CommRing F] {n : Nat}
    (prev : List (TwinPoly F n)) : QPCStep F n → TwinPoly F n
  | .axiomLine p => p
  | .semStep p => p
  | .univRed idx u b => substTwinVar u b (prev.getD idx 0)

/-- Execute a list of `QPCStep`s, accumulating all derived lines. -/
noncomputable def qpcRun {F : Type} [CommRing F] {n : Nat}
    (prev : List (TwinPoly F n)) : List (QPCStep F n) → List (TwinPoly F n)
  | [] => prev
  | s :: ss => qpcRun (prev ++ [s.line prev]) ss

/-- Length of `qpcRun prev ss` equals `prev.length + ss.length`. -/
theorem qpcRun_length {F : Type} [CommRing F] {n : Nat}
    (prev : List (TwinPoly F n)) (ss : List (QPCStep F n)) :
    (qpcRun prev ss).length = prev.length + ss.length := by
  induction ss generalizing prev with
  | nil => simp [qpcRun]
  | cons s ss ih =>
      simp only [qpcRun, ih, List.length_append, List.length_cons, List.length_nil]
      omega

/-- `qpcRun` distributes over list append. -/
theorem qpcRun_append {F : Type} [CommRing F] {n : Nat}
    (prev : List (TwinPoly F n)) (s₁ s₂ : List (QPCStep F n)) :
    qpcRun prev (s₁ ++ s₂) = qpcRun (qpcRun prev s₁) s₂ := by
  induction s₁ generalizing prev with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, qpcRun, ih]

/-- Prefix lines in `prev` are preserved unchanged by `qpcRun`. -/
theorem qpcRun_prefix_getD {F : Type} [CommRing F] {n : Nat}
    (prev : List (TwinPoly F n)) (ss : List (QPCStep F n)) {i : Nat} (hi : i < prev.length) :
    (qpcRun prev ss).getD i 0 = prev.getD i 0 := by
  induction ss generalizing prev with
  | nil => rfl
  | cons s ss ih =>
      dsimp only [qpcRun]
      have hi' : i < (prev ++ [s.line prev]).length := by simp; omega
      rw [ih (prev ++ [s.line prev]) hi']
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Validity of a single `QPCStep` against `Φ : BlockQBF n d` (BHKS Definition 1):
`semStep` derives any polynomial entailed on `{0, 1}` twin assignments by `Φ.matrix` together with
all previously derived lines; `univRed` substitutes universal `u ↦ b` provided `u` occurs strictly
right of all existential variables in `prev[idx]` (and in the rightmost block when `normalOnly`). -/
def QPCStep.Valid {F : Type} [CommRing F] {n d : Nat}
    (normalOnly : Bool) (Φ : BlockQBF n d) (prev : List (TwinPoly F n)) : QPCStep F n → Prop
  | .axiomLine p => p ∈ Φ.clauseAxioms F
  | .semStep p =>
      ∀ α : Fin n → Bool, Φ.matrix.eval α = true →
        (∀ q ∈ prev, evalTwin α q = 0) → evalTwin α p = 0
  | .univRed idx u _ =>
      idx < prev.length ∧ Φ.isUniv u = true ∧
      (∀ x ∈ twinPolyVars (prev.getD idx 0),
        Φ.isExist x = true → (Φ.blockOf x).val < (Φ.blockOf u).val) ∧
      (normalOnly = true → ∀ v ∈ twinPolyVars (prev.getD idx 0),
        (Φ.blockOf v).val ≤ (Φ.blockOf u).val)

/-- Sequential validity of a list of `QPCStep`s. -/
def qpcStepsValid {F : Type} [CommRing F] {n d : Nat}
    (normalOnly : Bool) (Φ : BlockQBF n d)
    (prev : List (TwinPoly F n)) : List (QPCStep F n) → Prop
  | [] => True
  | s :: ss => s.Valid normalOnly Φ prev ∧ qpcStepsValid normalOnly Φ (prev ++ [s.line prev]) ss

/-- `qpcStepsValid` distributes over list append. -/
theorem qpcStepsValid_append {F : Type} [CommRing F] {n d : Nat}
    (normalOnly : Bool) (Φ : BlockQBF n d) (prev : List (TwinPoly F n))
    (s₁ s₂ : List (QPCStep F n)) :
    qpcStepsValid normalOnly Φ prev (s₁ ++ s₂) ↔
      qpcStepsValid normalOnly Φ prev s₁ ∧ qpcStepsValid normalOnly Φ (qpcRun prev s₁) s₂ := by
  induction s₁ generalizing prev with
  | nil => simp [qpcStepsValid, qpcRun]
  | cons s ss ih =>
      simp only [List.cons_append, qpcStepsValid, qpcRun, ih, and_assoc]

/-- Quantified Polynomial Calculus refutation `Q-PC(F)` (BHKS Definition 1):
derives the constant contradiction `1` (`1 = 0`). -/
structure QPCProof (F : Type) [CommRing F] {n d : Nat} (Φ : BlockQBF n d) where
  -- Sequence of derivation steps.
  steps : List (QPCStep F n)
  -- Every step is valid under unrestricted `∀-red` (`normalOnly = false`).
  valid : qpcStepsValid false Φ [] steps
  -- The refutation has at least one step.
  nonempty : steps ≠ []
  -- The final line is the contradiction `1` (`1 = 0`).
  last_one : (qpcRun [] steps).getD (steps.length - 1) 0 = 1

/-- Normal-form `Q-PC(F)` refutation: every `∀-red` step reduces a universal variable in the
rightmost block occurring in its premise (`normalOnly = true`). -/
structure NormalQPCProof (F : Type) [CommRing F] {n d : Nat} (Φ : BlockQBF n d) where
  -- Sequence of derivation steps.
  steps : List (QPCStep F n)
  -- Every step satisfies the rightmost-block normal-form side condition.
  valid : qpcStepsValid true Φ [] steps
  -- The refutation has at least one step.
  nonempty : steps ≠ []
  -- The final line is the contradiction `1` (`1 = 0`).
  last_one : (qpcRun [] steps).getD (steps.length - 1) 0 = 1

/-- Derived line list of a `QPCProof`. -/
noncomputable def QPCProof.lines {F : Type} [CommRing F] {n d : Nat} {Φ : BlockQBF n d}
    (π : QPCProof F Φ) : List (TwinPoly F n) :=
  qpcRun [] π.steps

/-- Number of lines in a `QPCProof`. -/
def QPCProof.len {F : Type} [CommRing F] {n d : Nat} {Φ : BlockQBF n d}
    (π : QPCProof F Φ) : Nat :=
  π.steps.length

/-- Monomial size of a `QPCProof` (`∑_{p ∈ lines} max 1 (twinSize p)`). -/
noncomputable def QPCProof.size {F : Type} [CommRing F] {n d : Nat} {Φ : BlockQBF n d}
    (π : QPCProof F Φ) : Nat :=
  (π.lines.map twinLineSize).sum

/-- Existential degree `deg∃(π)` of a `QPCProof` (BHKS Definition 5). -/
noncomputable def QPCProof.existDeg {F : Type} [CommRing F] {n d : Nat} {Φ : BlockQBF n d}
    (π : QPCProof F Φ) : Nat :=
  (π.lines.map (existDegPoly Φ)).foldr max 0

/-- Derived line list of a `NormalQPCProof`. -/
noncomputable def NormalQPCProof.lines {F : Type} [CommRing F] {n d : Nat} {Φ : BlockQBF n d}
    (π : NormalQPCProof F Φ) : List (TwinPoly F n) :=
  qpcRun [] π.steps

/-- Number of lines in a `NormalQPCProof`. -/
def NormalQPCProof.len {F : Type} [CommRing F] {n d : Nat} {Φ : BlockQBF n d}
    (π : NormalQPCProof F Φ) : Nat :=
  π.steps.length

/-- Monomial size of a `NormalQPCProof`. -/
noncomputable def NormalQPCProof.size {F : Type} [CommRing F] {n d : Nat} {Φ : BlockQBF n d}
    (π : NormalQPCProof F Φ) : Nat :=
  (π.lines.map twinLineSize).sum

/-- Existential degree `deg∃(π)` of a `NormalQPCProof`. -/
noncomputable def NormalQPCProof.existDeg {F : Type} [CommRing F] {n d : Nat} {Φ : BlockQBF n d}
    (π : NormalQPCProof F Φ) : Nat :=
  (π.lines.map (existDegPoly Φ)).foldr max 0

/-- Every `NormalQPCProof` is in particular a `QPCProof` with identical lines, size, and degree. -/
def NormalQPCProof.toQPC {F : Type} [CommRing F] {n d : Nat} {Φ : BlockQBF n d}
    (π : NormalQPCProof F Φ) : QPCProof F Φ where
  steps := π.steps
  valid := by
    have hmono : ∀ (prev : List (TwinPoly F n)) (ss : List (QPCStep F n)),
        qpcStepsValid true Φ prev ss → qpcStepsValid false Φ prev ss := by
      intro prev ss
      induction ss generalizing prev with
      | nil => intro _; trivial
      | cons s ss ih =>
          rintro ⟨hs, hss⟩
          refine ⟨?_, ih _ hss⟩
          cases s with
          | axiomLine _ => exact hs
          | semStep _ => exact hs
          | univRed idx u b => exact ⟨hs.1, hs.2.1, hs.2.2.1, fun h => by cases h⟩
    exact hmono [] π.steps π.valid
  nonempty := π.nonempty
  last_one := π.last_one

/-- Admissibility of syntactic `PC` linear combination (`a * p + b * q`) via `semStep`. -/
theorem qpc_semStep_linComb {F : Type} [CommRing F] {n d : Nat}
    (Φ : BlockQBF n d) (prev : List (TwinPoly F n)) {p q : TwinPoly F n}
    (hp : p ∈ prev) (hq : q ∈ prev) (a b : F) :
    (QPCStep.semStep (MvPolynomial.C a * p + MvPolynomial.C b * q)).Valid true Φ prev := by
  intro α _ hprev
  rw [evalTwin_add, evalTwin_mul, evalTwin_mul, hprev p hp, hprev q hq]
  ring

/-- Admissibility of syntactic `PC` variable multiplication (`X v * p`) via `semStep`. -/
theorem qpc_semStep_mulVar {F : Type} [CommRing F] {n d : Nat}
    (Φ : BlockQBF n d) (prev : List (TwinPoly F n)) {p : TwinPoly F n}
    (hp : p ∈ prev) (v : Fin (2 * n)) :
    (QPCStep.semStep (MvPolynomial.X v * p)).Valid true Φ prev := by
  intro α _ hprev
  rw [evalTwin_mul, hprev p hp, mul_zero]

/-- Admissibility of Boolean (`v^2 - v`) and twin (`x_i + \bar{x}_i - 1`) axioms via `semStep`. -/
theorem qpc_semStep_bool_and_twin_axioms {F : Type} [CommRing F] {n d : Nat}
    (Φ : BlockQBF n d) (prev : List (TwinPoly F n)) (v : Fin (2 * n)) (i : Fin n) :
    (QPCStep.semStep (MvPolynomial.X v * MvPolynomial.X v - MvPolynomial.X v)).Valid true Φ prev ∧
    (QPCStep.semStep
      (MvPolynomial.X (posVar n i) + MvPolynomial.X (negVar n i) - 1)).Valid true Φ prev :=
  ⟨fun α _ _ => evalTwin_boolAxiom α v, fun α _ _ => evalTwin_twinAxiom α i⟩

/-- **Disjunction Closure of Polynomial Calculus Lines (BHKS §3):**
Over any field `F`, the disjunction of two polynomial equations `p = 0` and `q = 0` is exact
via multiplication `p * q = 0`, with `twinSize (p * q) ≤ twinSize p * twinSize q` and
`twinDeg (p * q) ≤ twinDeg p + twinDeg q`. -/
theorem pc_disjunction_closure {F : Type} [Field F] {n : Nat}
    (p q : TwinPoly F n) :
    (∀ α : Fin n → Bool, evalTwin α (p * q) = 0 ↔ evalTwin α p = 0 ∨ evalTwin α q = 0) ∧
    twinSize (p * q) ≤ twinSize p * twinSize q ∧
    twinDeg (p * q) ≤ twinDeg p + twinDeg q := by
  refine ⟨fun α => ?_, polySize_mul_le p q, MvPolynomial.totalDegree_mul p q⟩
  rw [evalTwin_mul, mul_eq_zero]

/-- **Linear-Inequality Disjunction Non-Closure (BHKS §6, Obstruction to `CP-UDL`):**
No single Cutting Planes linear inequality `I : CPLineq 2` (`c_0 x + c_1 y ≥ C`) represents the
disjunction `(x - y ≥ 1) ∨ (-x + y ≥ 1)` (i.e., `x ≠ y`) on `{0, 1}^2`. This explains why BHKS
Theorem 3 applies to `Q-PC` and `Q-Res` but does not directly yield a `CP-UDL` characterization
for `Q-CP`. -/
theorem cp_linear_ineq_not_closed_under_disjunction :
    ¬ ∃ I : CPLineq 2, ∀ a : Assignment 2,
      I.eval a = true ↔ ((a 0 && !a 1) || (!a 0 && a 1)) = true := by
  rintro ⟨I, hI⟩
  let a00 : Assignment 2 := fun _ => false
  let a10 : Assignment 2 := fun i => decide (i.val = 0)
  let a01 : Assignment 2 := fun i => decide (i.val = 1)
  let a11 : Assignment 2 := fun _ => true
  have h10 : I.rhs ≤ I.lhs a10 :=
    (CPLineq.eval_eq_true_iff I a10).mp ((hI a10).mpr (by decide))
  have h01 : I.rhs ≤ I.lhs a01 :=
    (CPLineq.eval_eq_true_iff I a01).mp ((hI a01).mpr (by decide))
  have h00 : ¬ (I.rhs ≤ I.lhs a00) := by
    intro hle
    have ht := (hI a00).mp ((CPLineq.eval_eq_true_iff I a00).mpr hle)
    simp [a00] at ht
  have h11 : ¬ (I.rhs ≤ I.lhs a11) := by
    intro hle
    have ht := (hI a11).mp ((CPLineq.eval_eq_true_iff I a11).mpr hle)
    simp [a11] at ht
  have hl00 : I.lhs a00 = 0 := by
    simp [CPLineq.lhs, a00, List.finRange_succ,
      PNP.ThresholdAndNaturalProofsFrontier.intSum]
  have hl10 : I.lhs a10 = I.coeffs 0 := by
    simp [CPLineq.lhs, a10, List.finRange_succ,
      PNP.ThresholdAndNaturalProofsFrontier.intSum]
  have hl01 : I.lhs a01 = I.coeffs 1 := by
    simp [CPLineq.lhs, a01, List.finRange_succ,
      PNP.ThresholdAndNaturalProofsFrontier.intSum]
  have hl11 : I.lhs a11 = I.coeffs 0 + I.coeffs 1 := by
    simp [CPLineq.lhs, a11, List.finRange_succ,
      PNP.ThresholdAndNaturalProofsFrontier.intSum]
  omega

/-! ### Linear-Algebra Hitting Sets & Rightmost-Block Normal Form for `Q-PC(F)` -/

/-- Override assignment `α` by `w` on the variable subset `U : Finset (Fin n)`. -/
def overrideOn {n : Nat} (U : Finset (Fin n)) (α w : Fin n → Bool) : Fin n → Bool :=
  fun i => if i ∈ U then w i else α i

/-- Partial assignment fixing every variable in `U` to `w` and leaving others unassigned. -/
def partialOn {n : Nat} (U : Finset (Fin n)) (w : Fin n → Bool) : Fin n → Option Bool :=
  fun i => if i ∈ U then some (w i) else none

/-- `overrideAssign α (partialOn U w) = overrideOn U α w`. -/
theorem overrideAssign_partialOn {n : Nat} (U : Finset (Fin n)) (α w : Fin n → Bool) :
    overrideAssign α (partialOn U w) = overrideOn U α w := by
  funext i
  dsimp only [overrideAssign, partialOn, overrideOn]
  by_cases hi : i ∈ U <;> simp [hi]

/-- Finite-dimensional spanning-subset extraction: every finite family of vectors in `ι → F`
over a field `F` admits a spanning subset of cardinality at most `Fintype.card ι`. -/
theorem exists_spanning_subset_card_le {F : Type} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Finset (ι → F)) :
    ∃ W : Finset (ι → F), W ⊆ T ∧ W.card ≤ Fintype.card ι ∧
      ∀ v ∈ T, v ∈ Submodule.span F (W : Set (ι → F)) := by
  classical
  have hex : ∃ k : Nat, ∃ W : Finset (ι → F),
      W.card = k ∧ W ⊆ T ∧ ∀ v ∈ T, v ∈ Submodule.span F (W : Set (ι → F)) :=
    ⟨T.card, T, rfl, Finset.Subset.refl T, fun v hv => Submodule.subset_span hv⟩
  let kmin := Nat.find hex
  obtain ⟨W, hWcard, hWsub, hWspan⟩ := Nat.find_spec hex
  refine ⟨W, hWsub, ?_, hWspan⟩
  have hli : LinearIndependent F (fun x : W => (x : ι → F)) := by
    rw [linearIndependent_iff']
    intro s g hsum i hi
    by_contra hgi
    have hmem : (i : ι → F) ∈
        Submodule.span F ((W.erase (i : ι → F) : Finset (ι → F)) : Set (ι → F)) := by
      have hcomb : (i : ι → F) =
          ∑ j ∈ s.erase i, (-(g i)⁻¹ * g j) • (j : ι → F) := by
        have h1 : g i • (i : ι → F) + ∑ j ∈ s.erase i, g j • (j : ι → F) = 0 := by
          rw [Finset.add_sum_erase s (fun j => g j • (j : ι → F)) hi]
          exact hsum
        have h2 : g i • (i : ι → F) = -(∑ j ∈ s.erase i, g j • (j : ι → F)) :=
          eq_neg_of_add_eq_zero_left h1
        have h3 := congrArg (fun u => (g i)⁻¹ • u) h2
        simp only [inv_smul_smul₀ hgi, smul_neg, Finset.smul_sum, smul_smul] at h3
        rw [h3, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [← neg_smul, neg_mul]
      have hsub_mem : (∑ j ∈ s.erase i, (-(g i)⁻¹ * g j) • (j : ι → F)) ∈
          Submodule.span F ((W.erase (i : ι → F) : Finset (ι → F)) : Set (ι → F)) := by
        apply Submodule.sum_mem
        intro j hj
        apply Submodule.smul_mem
        apply Submodule.subset_span
        have hne : (j : ι → F) ≠ (i : ι → F) := fun hEq =>
          (Finset.mem_erase.mp hj).1 (Subtype.ext hEq)
        exact Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, j.2⟩)
      rwa [← hcomb] at hsub_mem
    have hspan' : ∀ v ∈ T,
        v ∈ Submodule.span F ((W.erase (i : ι → F) : Finset (ι → F)) : Set (ι → F)) := by
      intro v hv
      have hsub_span : Submodule.span F (W : Set (ι → F)) ≤
          Submodule.span F ((W.erase (i : ι → F) : Finset (ι → F)) : Set (ι → F)) := by
        rw [Submodule.span_le]
        intro u hu
        have huW : u ∈ W := Finset.mem_coe.mp hu
        by_cases hui : u = (i : ι → F)
        · subst hui; exact hmem
        · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hui, huW⟩))
      exact hsub_span (hWspan v hv)
    have hlt : (W.erase (i : ι → F)).card < kmin := by
      rw [Finset.card_erase_of_mem i.2, hWcard]
      have hpos : 0 < W.card := Finset.card_pos.mpr ⟨i.1, i.2⟩
      omega
    exact Nat.find_min hex hlt
      ⟨W.erase (i : ι → F), rfl, Finset.Subset.trans (Finset.erase_subset _ _) hWsub, hspan'⟩
  have h1 : Fintype.card W =
      Module.finrank F (Submodule.span F (Set.range fun x : W => (x : ι → F))) :=
    (finrank_span_eq_card hli).symm
  have h2 : Module.finrank F (Submodule.span F (Set.range fun x : W => (x : ι → F))) ≤
      Module.finrank F (ι → F) := Submodule.finrank_le _
  simpa [Fintype.card_coe, Module.finrank_pi_fintype] using le_trans h1.le h2

/-- **Polynomial Hitting-Set Lemma (Bounded Capacity Core for `Q-PC(F)`):**
Over any field `F`, for any twin polynomial `p : TwinPoly F n` and any variable subset
`U : Finset (Fin n)`, there exists a hitting set `W : List (Fin n → Bool)` of length
`≤ twinSize p` such that for EVERY assignment `α` to the remaining variables, if `p` vanishes on
`overrideOn U α w` for every `w ∈ W`, then `p` vanishes on `overrideOn U α w` for ALL `w`. -/
theorem exists_hitting_set_twinPoly {F : Type} [Field F] {n : Nat}
    (U : Finset (Fin n)) (p : TwinPoly F n) :
    ∃ W : List (Fin n → Bool), W.length ≤ twinSize p ∧
      ∀ α : Fin n → Bool,
        (∀ w ∈ W, evalTwin (overrideOn U α w) p = 0) →
        ∀ w : Fin n → Bool, evalTwin (overrideOn U α w) p = 0 := by
  classical
  -- Factor each monomial `m ∈ p.support` into its `Uᶜ`-factor `c_m(α)` and `U`-factor `E_w(m)`.
  let uFactor : (Fin n → Bool) → (p.support → F) := fun w m =>
    ∏ v ∈ (m.1.support).filter (fun v => baseVar n v ∈ U), (twinAssign F w v) ^ m.1 v
  let outFactor : (Fin n → Bool) → (p.support → F) := fun α m =>
    p.coeff m.1 *
      ∏ v ∈ (m.1.support).filter (fun v => baseVar n v ∉ U), (twinAssign F α v) ^ m.1 v
  have heval_dot : ∀ (α w : Fin n → Bool),
      evalTwin (overrideOn U α w) p = ∑ m : p.support, outFactor α m * uFactor w m := by
    intro α w
    dsimp only [evalTwin]
    rw [MvPolynomial.eval_eq]
    rw [← Finset.sum_attach p.support]
    apply Finset.sum_congr rfl
    intro m _
    dsimp only [outFactor, uFactor]
    rw [mul_assoc]
    congr 1
    rw [← Finset.prod_filter_mul_prod_filter_not m.1.support (fun v => baseVar n v ∈ U), mul_comm]
    congr 1
    · apply Finset.prod_congr rfl
      intro v hv
      have hnot : baseVar n v ∉ U := (Finset.mem_filter.mp hv).2
      congr 1
      dsimp only [twinAssign, overrideOn, baseVar] at hnot ⊢
      by_cases hlt : v.val < n <;> simp [hlt] at hnot ⊢ <;> simp [hnot]
    · apply Finset.prod_congr rfl
      intro v hv
      have hin : baseVar n v ∈ U := (Finset.mem_filter.mp hv).2
      congr 1
      dsimp only [twinAssign, overrideOn, baseVar] at hin ⊢
      by_cases hlt : v.val < n <;> simp [hlt] at hin ⊢ <;> simp [hin]
  let T : Finset (p.support → F) := Finset.univ.image uFactor
  obtain ⟨Wvec, hWsub, hWcard, hWspan⟩ := exists_spanning_subset_card_le T
  -- Pick one representative assignment `w : Fin n → Bool` for each vector in `Wvec`.
  have hpick : ∀ vec ∈ Wvec, ∃ w : Fin n → Bool, uFactor w = vec := by
    intro vec hvec
    rcases Finset.mem_image.mp (hWsub hvec) with ⟨w, _, hw⟩
    exact ⟨w, hw⟩
  let Wlist : List (Fin n → Bool) :=
    Wvec.toList.attach.map (fun x => Classical.choose (hpick x.1 (Finset.mem_toList.mp x.2)))
  refine ⟨Wlist, ?_, ?_⟩
  · have hlen : Wlist.length = Wvec.card := by simp [Wlist]
    rw [hlen]
    simpa [twinSize, polySize, Fintype.card_coe] using hWcard
  · intro α hW w
    rw [heval_dot α w]
    -- Every `uFactor w` lies in `Submodule.span F Wvec`, and the dot product with `outFactor α`
    -- is an `F`-linear map vanishing on all generators in `Wvec`.
    let dotMap : (p.support → F) →ₗ[F] F :=
      { toFun := fun u => ∑ m : p.support, outFactor α m * u m
        map_add' := fun u₁ u₂ => by
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c u => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro m _; ring }
    change dotMap (uFactor w) = 0
    have hmem : uFactor w ∈ Submodule.span F (Wvec : Set (p.support → F)) :=
      hWspan (uFactor w) (Finset.mem_image_of_mem uFactor (Finset.mem_univ w))
    have hker : Submodule.span F (Wvec : Set (p.support → F)) ≤ LinearMap.ker dotMap := by
      rw [Submodule.span_le]
      intro vec hvec
      have hvec' : vec ∈ Wvec := Finset.mem_coe.mp hvec
      have hw_mem : Classical.choose (hpick vec hvec') ∈ Wlist := by
        dsimp only [Wlist]
        rw [List.mem_map]
        exact ⟨⟨vec, Finset.mem_toList.mpr hvec'⟩, List.mem_attach _ _, rfl⟩
      have hEq : uFactor (Classical.choose (hpick vec hvec')) = vec :=
        Classical.choose_spec (hpick vec hvec')
      rw [SetLike.mem_coe, LinearMap.mem_ker, ← hEq]
      have hz := hW _ hw_mem
      rw [heval_dot] at hz
      exact hz
    exact LinearMap.mem_ker.mp (hker hmem)

/-- Helper: sequentially apply `univRed` for a list of universal variables `us` using assignment `w`. -/
def emitUnivRedList {F : Type} [CommRing F] {n : Nat}
    (startIdx : Nat) (w : Fin n → Bool) : List (Fin n) → List (QPCStep F n)
  | [] => []
  | u :: us => QPCStep.univRed startIdx u (w u) :: emitUnivRedList (startIdx + 1) w us

/-- Length of `emitUnivRedList` equals the length of `us`. -/
theorem emitUnivRedList_length {F : Type} [CommRing F] {n : Nat}
    (startIdx : Nat) (w : Fin n → Bool) (us : List (Fin n)) :
    (emitUnivRedList (F := F) startIdx w us).length = us.length := by
  induction us generalizing startIdx with
  | nil => rfl
  | cons u us ih => simp [emitUnivRedList, ih]

/-- Specification of `emitUnivRedList`: if `us` are sorted in non-increasing block order, all
universal, and cover every variable of `prev[startIdx]` strictly right of `B`, then
`emitUnivRedList` is normal-form valid, has monomial size bounded by `us.length * twinLineSize p`,
does not increase `existDegPoly`, and ends at `substTwinPartial (partialOn us.toFinset w) p`. -/
theorem emitUnivRedList_spec {F : Type} [CommRing F] {n d : Nat}
    (Φ : BlockQBF n d) (w : Fin n → Bool) (B : Nat) :
    ∀ (us : List (Fin n)) (prev : List (TwinPoly F n)) (startIdx : Nat),
      startIdx < prev.length →
      (startIdx = prev.length - 1 ∨ us = []) →
      (∀ u ∈ us, Φ.isUniv u = true) →
      (∀ v ∈ twinPolyVars (prev.getD startIdx 0),
        (Φ.blockOf v).val ≤ B ∨ v ∈ us) →
      (∀ i j : Nat, (hi : i < us.length) → (hj : j < us.length) → i ≤ j →
        (Φ.blockOf us[j]).val ≤ (Φ.blockOf us[i]).val) →
      (∀ u ∈ us, B < (Φ.blockOf u).val) →
      us.Nodup →
      let ss := emitUnivRedList (F := F) startIdx w us
      qpcStepsValid true Φ prev ss ∧
      (qpcRun prev ss).getD (if us = [] then startIdx else prev.length + us.length - 1) 0 =
        substTwinPartial (partialOn us.toFinset w) (prev.getD startIdx 0) ∧
      (∀ q ∈ (qpcRun prev ss).drop prev.length,
        twinLineSize q ≤ twinLineSize (prev.getD startIdx 0) ∧
        existDegPoly Φ q ≤ existDegPoly Φ (prev.getD startIdx 0)) := by
  intro us
  induction us with
  | nil =>
      intro prev startIdx _ _ _ _ _ _ _
      refine ⟨trivial, ?_, by simp [emitUnivRedList, qpcRun]⟩
      simp only [emitUnivRedList, qpcRun, ↓reduceIte, List.toFinset_nil]
      have h0 : partialOn (∅ : Finset (Fin n)) w = fun _ => none := by funext i; simp [partialOn]
      rw [h0]; symm
      have hid : substTwinPartial (F := F) (fun _ : Fin n => (none : Option Bool)) =
          RingHom.id (TwinPoly F n) :=
        MvPolynomial.ringHom_ext (fun _ => by simp [substTwinPartial])
          (fun _ => by simp [substTwinPartial])
      rw [hid]; rfl
  | cons u us ih =>
      intro prev startIdx hidx hlast huniv hright hdesc hgt hnd
      rcases List.nodup_cons.mp hnd with ⟨_, hnd_us⟩
      have hu_univ : Φ.isUniv u = true := huniv u List.mem_cons_self
      have hu_gt : B < (Φ.blockOf u).val := hgt u List.mem_cons_self
      have hu_max : ∀ v ∈ twinPolyVars (prev.getD startIdx 0),
          (Φ.blockOf v).val ≤ (Φ.blockOf u).val := by
        intro v hv; rcases hright v hv with hle | hmem
        · omega
        · rcases List.mem_cons.mp hmem with rfl | hmus
          · exact le_refl _
          · rcases List.mem_iff_getElem.mp hmus with ⟨j, hj, rfl⟩
            exact hdesc 0 (j + 1) (by simp) (by simp; omega) (Nat.zero_le _)
      have hstep_valid : (QPCStep.univRed startIdx u (w u)).Valid true Φ prev := by
        refine ⟨hidx, hu_univ, ?_, fun _ => hu_max⟩
        intro x hx hex
        have hle := hu_max x hx
        have hne : (Φ.blockOf x).val ≠ (Φ.blockOf u).val := by
          dsimp only [BlockQBF.isExist] at hex; dsimp only [BlockQBF.isUniv] at hu_univ
          rw [decide_eq_true_eq] at hex hu_univ; omega
        omega
      let p₀ := prev.getD startIdx 0
      let p₁ := substTwinVar u (w u) p₀
      let prev' := prev ++ [p₁]
      have hidx_eq : startIdx = prev.length - 1 := hlast.resolve_right (List.cons_ne_nil _ _)
      have hstart1 : startIdx + 1 = prev.length := by omega
      have hprev'_get : prev'.getD (startIdx + 1) 0 = p₁ := by
        rw [hstart1]; simp [prev', List.getD_eq_getElem?_getD]
      have hright' : ∀ v ∈ twinPolyVars (prev'.getD (startIdx + 1) 0),
          (Φ.blockOf v).val ≤ B ∨ v ∈ us := by
        intro v hv; rw [hprev'_get] at hv
        have hv' := Finset.mem_erase.mp (twinPolyVars_substTwinVar_subset u (w u) p₀ hv)
        rcases hright v hv'.2 with hle | hmem
        · exact Or.inl hle
        · rcases List.mem_cons.mp hmem with rfl | hmus
          · exact False.elim (hv'.1 rfl)
          · exact Or.inr hmus
      have hih := ih prev' (startIdx + 1) (by simp [prev']; omega)
        (Or.inl (by simp [prev']; omega))
        (fun v hv => huniv v (List.mem_cons_of_mem u hv)) hright'
        (fun i j hi hj hij => by
          have hd := hdesc (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega)
          simpa only [List.getElem_cons_succ] using hd)
        (fun v hv => hgt v (List.mem_cons_of_mem u hv)) hnd_us
      have hrun_eq : qpcRun prev (emitUnivRedList startIdx w (u :: us)) =
          qpcRun prev' (emitUnivRedList (startIdx + 1) w us) := rfl
      refine ⟨⟨hstep_valid, hih.1⟩, ?_, ?_⟩
      · rw [hrun_eq]
        have hcomp : substTwinPartial (F := F) (partialOn us.toFinset w) p₁ =
            substTwinPartial (partialOn (u :: us).toFinset w) p₀ := by
          dsimp only [p₁]; rw [substTwinVar_eq_substTwinPartial]
          change (substTwinPartial (partialOn us.toFinset w)).comp
            (substTwinPartial (fun i => if i = u then some (w u) else none)) p₀ = _
          congr 1
          refine MvPolynomial.ringHom_ext (fun _ => by simp [substTwinPartial]) (fun v => ?_)
          simp only [RingHom.comp_apply, substTwinPartial, MvPolynomial.eval₂Hom_X']
          by_cases hvu : baseVar n v = u
          · simp only [hvu, ↓reduceIte, List.toFinset_cons, partialOn, Finset.mem_insert_self]
            by_cases hlt : v.val < n <;> cases w u <;> simp [hlt]
          · simp only [↓reduceIte, MvPolynomial.eval₂Hom_X', List.toFinset_cons,
              partialOn, Finset.mem_insert, hvu, false_or]
        rw [← hcomp, ← hprev'_get]
        cases hus : us with
        | nil =>
            simp only [hus, List.cons_ne_self, ↓reduceIte, List.length_singleton,
              emitUnivRedList, qpcRun] at hih ⊢
            have hidx2 : prev.length + 1 - 1 = startIdx + 1 := by omega
            rw [hidx2]; exact hih.2.1
        | cons u₂ us₂ =>
            have hne1 : (u :: u₂ :: us₂) ≠ [] := List.cons_ne_nil _ _
            have hne2 : (u₂ :: us₂) ≠ [] := List.cons_ne_nil _ _
            simp only [hus, hne1, hne2, ↓reduceIte] at hih ⊢
            have hidx2 : prev.length + (u :: u₂ :: us₂).length - 1 =
                prev'.length + (u₂ :: us₂).length - 1 := by simp [prev']; omega
            rw [hidx2]; exact hih.2.1
      · intro q hq; rw [hrun_eq] at hq
        let L := qpcRun prev' (emitUnivRedList (startIdx + 1) w us)
        have hdrop : L.drop prev.length = p₁ :: L.drop prev'.length := by
          have hlen_ge : prev'.length ≤ L.length := by dsimp only [L]; rw [qpcRun_length]; omega
          have hget : L.getD prev.length 0 = p₁ := by
            dsimp only [L]; rw [qpcRun_prefix_getD prev' _ (by simp [prev'])]
            simp [prev', List.getD_eq_getElem?_getD]
          have hlen_lt : prev.length < L.length := by simp [prev'] at hlen_ge; omega
          rw [List.drop_eq_getElem_cons hlen_lt, (by simp [prev'] : prev.length + 1 = prev'.length)]
          congr 1; simp [← hget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_lt]
        change q ∈ L.drop prev.length at hq; rw [hdrop, List.mem_cons] at hq
        have hp1_sz : twinLineSize p₁ ≤ twinLineSize p₀ :=
          max_le_max_left 1 (twinSize_substTwinVar_le u (w u) p₀)
        have hp1_deg : existDegPoly Φ p₁ ≤ existDegPoly Φ p₀ := by
          dsimp only [p₁]; rw [substTwinVar_eq_substTwinPartial]
          exact existDegPoly_substTwinPartial_le Φ _ p₀
        rcases hq with rfl | htail
        · exact ⟨hp1_sz, hp1_deg⟩
        · have hsub := hih.2.2 q htail; rw [hprev'_get] at hsub
          exact ⟨le_trans hsub.1 hp1_sz, le_trans hsub.2 hp1_deg⟩

/-- List all universal variables of `Φ` strictly right of block `B`, sorted in descending block
order (so each variable is rightmost when reduced sequentially). -/
def univVarsRightOfDesc {n d : Nat} (Φ : BlockQBF n d) (B : Nat) : List (Fin n) :=
  ((List.finRange (2 * d + 1)).reverse.filter (fun b => decide (B < b.val ∧ b.val % 2 = 1))).flatMap
    fun b => (List.finRange n).filter (fun v => Φ.blockOf v == b)

/-- Properties of `univVarsRightOfDesc Φ B`: duplicate-free, all universal, all strictly right
of `B`, covers every universal variable strictly right of `B`, length `≤ n`, and descending in
block index. -/
theorem univVarsRightOfDesc_spec {n d : Nat} (Φ : BlockQBF n d) (B : Nat) :
    let us := univVarsRightOfDesc Φ B
    us.Nodup ∧
    (∀ u ∈ us, Φ.isUniv u = true ∧ B < (Φ.blockOf u).val) ∧
    (∀ u : Fin n, Φ.isUniv u = true → B < (Φ.blockOf u).val → u ∈ us) ∧
    us.length ≤ n ∧
    (∀ i j : Nat, (hi : i < us.length) → (hj : j < us.length) → i ≤ j →
      (Φ.blockOf us[j]).val ≤ (Φ.blockOf us[i]).val) := by
  dsimp only [univVarsRightOfDesc]
  set bs := (List.finRange (2 * d + 1)).reverse.filter
    (fun b => decide (B < b.val ∧ b.val % 2 = 1))
  have hbs_nd : bs.Nodup :=
    (List.nodup_reverse.mpr (List.nodup_finRange (2 * d + 1))).filter _
  have hnd : (bs.flatMap fun b => (List.finRange n).filter (fun v => Φ.blockOf v == b)).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun b _ => (List.nodup_finRange n).filter _,
      hbs_nd.imp_of_mem fun _ _ hne x hx₁ hx₂ => ?_⟩
    rw [List.mem_filter] at hx₁ hx₂
    exact hne ((beq_iff_eq.mp hx₁.2).symm.trans (beq_iff_eq.mp hx₂.2))
  have hmem_prop : ∀ u ∈ bs.flatMap (fun b => (List.finRange n).filter (fun v => Φ.blockOf v == b)),
      Φ.isUniv u = true ∧ B < (Φ.blockOf u).val := by
    intro u hu; rcases List.mem_flatMap.mp hu with ⟨b, hb, hbu⟩
    have heq : Φ.blockOf u = b := beq_iff_eq.mp (List.mem_filter.mp hbu).2
    have hbf := of_decide_eq_true (List.mem_filter.mp hb).2
    exact ⟨by dsimp only [BlockQBF.isUniv]; rw [heq]; simp [hbf.2], by rw [heq]; exact hbf.1⟩
  have hcov : ∀ u : Fin n, Φ.isUniv u = true → B < (Φ.blockOf u).val →
      u ∈ bs.flatMap (fun b => (List.finRange n).filter (fun v => Φ.blockOf v == b)) := by
    intro u hu hgt
    refine List.mem_flatMap.mpr ⟨Φ.blockOf u, List.mem_filter.mpr
      ⟨List.mem_reverse.mpr (List.mem_finRange _), ?_⟩,
      List.mem_filter.mpr ⟨List.mem_finRange u, by simp⟩⟩
    exact decide_eq_true ⟨hgt, of_decide_eq_true hu⟩
  let L := bs.flatMap fun b => (List.finRange n).filter (fun v => Φ.blockOf v == b)
  have hlen : L.length ≤ n := by
    have hcard : L.toFinset.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
    rwa [List.toFinset_card_of_nodup hnd, Finset.card_univ, Fintype.card_fin] at hcard
  have hdesc : ∀ i j : Nat, (hi : i < L.length) → (hj : j < L.length) → i ≤ j →
      (Φ.blockOf L[j]).val ≤ (Φ.blockOf L[i]).val := by
    have hp_bs : bs.Pairwise (fun b₁ b₂ : Fin (2 * d + 1) => b₂.val ≤ b₁.val) :=
      ((List.pairwise_reverse.mpr (List.pairwise_iff_getElem.mpr fun a b ha hb hab => by
        simp [List.getElem_finRange, hab])).filter _).imp (fun h => le_of_lt h)
    have hflat_pw : ∀ l : List (Fin (2 * d + 1)), l.Pairwise (fun b₁ b₂ => b₂.val ≤ b₁.val) →
        (l.flatMap fun b => (List.finRange n).filter (fun v => Φ.blockOf v == b)).Pairwise
          (fun u₁ u₂ => (Φ.blockOf u₂).val ≤ (Φ.blockOf u₁).val) := by
      intro l; induction l with
      | nil => intro _; simp
      | cons b rest ih =>
          intro hpl; rw [List.pairwise_cons] at hpl; rw [List.flatMap_cons, List.pairwise_append]
          refine ⟨List.pairwise_iff_getElem.mpr fun a c ha hc _ => ?_, ih hpl.2, fun u₁ hu₁ u₂ hu₂ => ?_⟩
          · let flt := (List.finRange n).filter (fun v => Φ.blockOf v == b)
            have hba : Φ.blockOf (flt[a]'ha) = b :=
              beq_iff_eq.mp (List.mem_filter.mp (List.getElem_mem ha)).2
            have hbc : Φ.blockOf (flt[c]'hc) = b :=
              beq_iff_eq.mp (List.mem_filter.mp (List.getElem_mem hc)).2
            change (Φ.blockOf (flt[c]'hc)).val ≤ (Φ.blockOf (flt[a]'ha)).val; rw [hba, hbc]
          · rcases List.mem_flatMap.mp hu₂ with ⟨b₂, hb₂, hu₂'⟩
            rw [beq_iff_eq.mp (List.mem_filter.mp hu₁).2,
              beq_iff_eq.mp (List.mem_filter.mp hu₂').2]; exact hpl.1 b₂ hb₂
    have hpw := hflat_pw bs hp_bs
    intro i j hi hj hij
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact le_refl _
    · exact (List.pairwise_iff_getElem.mp hpw) i j hi hj hlt
  exact ⟨hnd, hmem_prop, hcov, hlen, hdesc⟩

/-- Helper: `qpcRun prev ss` always has `prev` as an exact prefix. -/
private theorem qpcRun_take_eq {F : Type} [CommRing F] {n : Nat}
    (prev : List (TwinPoly F n)) (ss : List (QPCStep F n)) :
    (qpcRun prev ss).take prev.length = prev := by
  let L := qpcRun prev ss
  apply List.ext_getElem
  · rw [List.length_take, qpcRun_length]; omega
  · intro i _ hi₂
    rw [List.getElem_take]
    have hi' : i < L.length := by dsimp only [L]; rw [qpcRun_length]; omega
    have h1 : L.getD i 0 = L[i]'hi' := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    have h2 : prev.getD i 0 = prev[i]'hi₂ := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂]
    change L[i]'hi' = prev[i]'hi₂
    rw [← h1, ← h2]
    exact qpcRun_prefix_getD prev ss hi₂

/-- Helper: newly appended lines of `qpcRun prev (s₁ ++ s₂)` split into the lines from `s₁`
followed by the lines from `s₂`. -/
private theorem qpcRun_drop_append {F : Type} [CommRing F] {n : Nat}
    (prev : List (TwinPoly F n)) (s₁ s₂ : List (QPCStep F n)) :
    (qpcRun prev (s₁ ++ s₂)).drop prev.length =
      (qpcRun prev s₁).drop prev.length ++
        (qpcRun (qpcRun prev s₁) s₂).drop (qpcRun prev s₁).length := by
  rw [qpcRun_append]
  have htot : qpcRun (qpcRun prev s₁) s₂ =
      qpcRun prev s₁ ++ (qpcRun (qpcRun prev s₁) s₂).drop (qpcRun prev s₁).length := by
    conv_lhs =>
      rw [← List.take_append_drop (qpcRun prev s₁).length (qpcRun (qpcRun prev s₁) s₂),
        qpcRun_take_eq]
  conv_lhs => rw [htot]
  have hle : prev.length ≤ (qpcRun prev s₁).length := by rw [qpcRun_length]; omega
  rw [List.drop_append_of_le_length hle]

/-- Helper: every element of `prev` remains a member of `qpcRun prev ss`. -/
private theorem mem_qpcRun_of_mem_prev {F : Type} [CommRing F] {n : Nat}
    {prev : List (TwinPoly F n)} (ss : List (QPCStep F n)) {q : TwinPoly F n}
    (hq : q ∈ prev) : q ∈ qpcRun prev ss := by
  have htake := qpcRun_take_eq prev ss
  have htot : qpcRun prev ss = prev ++ (qpcRun prev ss).drop prev.length := by
    conv_lhs => rw [← List.take_append_drop prev.length (qpcRun prev ss), htake]
  rw [htot]
  exact List.mem_append_left _ hq

/-- Helper: `foldr max 0` bounds every element of the mapped list. -/
private theorem le_foldr_max_of_mem {α : Type} (f : α → Nat) {xs : List α} {x : α}
    (hx : x ∈ xs) : f x ≤ (xs.map f).foldr max 0 := by
  induction xs with
  | nil => cases hx
  | cons a rest ih =>
      simp only [List.map_cons, List.foldr_cons]
      rcases List.mem_cons.mp hx with rfl | htail
      · exact le_max_left _ _
      · exact le_trans (ih htail) (le_max_right _ _)

/-- Helper: if `f x ≤ B` for every `x ∈ xs`, then `(xs.map f).foldr max 0 ≤ B`. -/
private theorem foldr_max_le_of_forall {α : Type} (f : α → Nat) {xs : List α} {B : Nat}
    (h : ∀ x ∈ xs, f x ≤ B) : (xs.map f).foldr max 0 ≤ B := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
      simp only [List.map_cons, List.foldr_cons]
      exact max_le (h a List.mem_cons_self) (ih (fun x hx => h x (List.mem_cons_of_mem a hx)))

/-- **Normal-Form Conversion for `Q-PC(F)` (Rightmost-Block `∀-red` Normalization):**
Over any field `F`, any unrestricted `Q-PC(F)` refutation `π : QPCProof F Φ` converts into a
normal-form `NormalQPCProof F Φ` with size `≤ (n + 3) * (π.size + 1) ^ 3` and identical
existential degree `≤ π.existDeg`. -/
theorem qpc_to_normal_form {F : Type} [Field F] {n d : Nat} {Φ : BlockQBF n d}
    (π : QPCProof F Φ) :
    ∃ π' : NormalQPCProof F Φ,
      π'.size ≤ (n + 3) * (π.size + 1) ^ 3 ∧
      π'.existDeg ≤ π.existDeg := by
  let M : Nat := π.size
  let D : Nat := π.existDeg
  have hM_bound : ∀ q ∈ π.lines, twinLineSize q ≤ M := by
    intro q hq
    dsimp only [M, QPCProof.size]
    exact List.le_sum_of_mem (List.mem_map.mpr ⟨q, hq, rfl⟩)
  have hD_bound : ∀ q ∈ π.lines, existDegPoly Φ q ≤ D :=
    fun q hq => le_foldr_max_of_mem (existDegPoly Φ) hq
  -- Helper: expand a list of unrestricted steps under global line-size bound `M` and degree `D`.
  have hexpand : ∀ (prev : List (TwinPoly F n)) (ss : List (QPCStep F n)),
      qpcStepsValid false Φ prev ss →
      (∀ q ∈ qpcRun prev ss, twinLineSize q ≤ M ∧ existDegPoly Φ q ≤ D) →
      ∀ (prev' : List (TwinPoly F n)),
      (∀ q ∈ prev, q ∈ prev') →
      ∃ ss' : List (QPCStep F n),
        qpcStepsValid true Φ prev' ss' ∧
        (ss ≠ [] → ss' ≠ []) ∧
        (∀ q ∈ qpcRun prev ss, q ∈ qpcRun prev' ss') ∧
        (ss ≠ [] → (qpcRun prev' ss').getD (prev'.length + ss'.length - 1) 0 =
          (qpcRun prev ss).getD (prev.length + ss.length - 1) 0) ∧
        (((qpcRun prev' ss').drop prev'.length).map twinLineSize).sum ≤
          ss.length * ((n + 3) * (M + 1) ^ 2) ∧
        (∀ q ∈ (qpcRun prev' ss').drop prev'.length, existDegPoly Φ q ≤ D) := by
    intro prev ss
    induction ss generalizing prev with
    | nil =>
        intro _ _ prev' hsub
        exact ⟨[], trivial, fun h => False.elim (h rfl), hsub,
          fun h => False.elim (h rfl), by simp [qpcRun], by simp [qpcRun]⟩
    | cons s ss ih =>
        intro ⟨hs_val, hss_val⟩ hall prev' hsub
        have hs_mem_all : s.line prev ∈ qpcRun prev (s :: ss) := by
          dsimp only [qpcRun]
          exact mem_qpcRun_of_mem_prev ss (List.mem_append_right _ List.mem_cons_self)
        have hs_M : twinLineSize (s.line prev) ≤ M := (hall _ hs_mem_all).1
        have hs_D : existDegPoly Φ (s.line prev) ≤ D := (hall _ hs_mem_all).2
        -- Simulate single step `s` with a nonempty normal-form step sequence `s_emit`.
        have hsingle : ∃ s_emit : List (QPCStep F n),
            s_emit ≠ [] ∧
            qpcStepsValid true Φ prev' s_emit ∧
            (qpcRun prev' s_emit).getD (prev'.length + s_emit.length - 1) 0 = s.line prev ∧
            (((qpcRun prev' s_emit).drop prev'.length).map twinLineSize).sum ≤
              (n + 3) * (M + 1) ^ 2 ∧
            (∀ q ∈ (qpcRun prev' s_emit).drop prev'.length, existDegPoly Φ q ≤ D) := by
          have hsingle_direct : ∀ (st : QPCStep F n) (p : TwinPoly F n),
              st.Valid true Φ prev' → st.line prev' = p → s.line prev = p →
              ∃ s_emit : List (QPCStep F n),
                s_emit ≠ [] ∧ qpcStepsValid true Φ prev' s_emit ∧
                (qpcRun prev' s_emit).getD (prev'.length + s_emit.length - 1) 0 = s.line prev ∧
                (((qpcRun prev' s_emit).drop prev'.length).map twinLineSize).sum ≤ (n + 3) * (M + 1) ^ 2 ∧
                (∀ q ∈ (qpcRun prev' s_emit).drop prev'.length, existDegPoly Φ q ≤ D) := by
            intro st p hst hp' hp
            refine ⟨[st], List.cons_ne_nil _ _, ⟨hst, trivial⟩, ?_, ?_, ?_⟩
            · simp [qpcRun, hp', hp, List.getD_eq_getElem?_getD]
            · simp only [qpcRun, hp', List.drop_left, List.map_singleton, List.sum_singleton]
              have hM1 : twinLineSize p ≤ M + 1 := by rw [← hp]; omega
              have hsq : M + 1 ≤ (M + 1) ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
              nlinarith
            · intro q hq
              simp only [qpcRun, hp', List.drop_left, List.mem_singleton] at hq
              subst hq; rwa [← hp]
          cases s with
          | axiomLine p => exact hsingle_direct (.axiomLine p) p hs_val rfl rfl
          | semStep p =>
              exact hsingle_direct (.semStep p) p
                (fun α hmat hprev' => hs_val α hmat (fun q hq => hprev' q (hsub q hq))) rfl rfl
          | univRed idx u b =>
              rcases hs_val with ⟨hidx, hu_univ, hright_ex, _⟩
              let p := prev.getD idx 0
              have hp_mem : p ∈ prev := by
                dsimp only [p]; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
                exact List.getElem_mem hidx
              have hp_mem_all : p ∈ qpcRun prev (QPCStep.univRed idx u b :: ss) :=
                mem_qpcRun_of_mem_prev _ hp_mem
              have hp_M : twinLineSize p ≤ M := (hall p hp_mem_all).1
              have hp_D : existDegPoly Φ p ≤ D := (hall p hp_mem_all).2
              have hp_mem' : p ∈ prev' := hsub p hp_mem
              let B := (Φ.blockOf u).val
              let us := univVarsRightOfDesc Φ B
              have hus_spec := univVarsRightOfDesc_spec Φ B
              let U := us.toFinset
              obtain ⟨W, hWlen, hWhit⟩ := exists_hitting_set_twinPoly (F := F) U p
              have hloop : ∀ (Ws : List (Fin n → Bool)) (acc : List (TwinPoly F n)),
                  p ∈ acc →
                  ∃ emit : List (QPCStep F n),
                    qpcStepsValid true Φ acc emit ∧
                    (∀ w ∈ Ws, substTwinVar u b (substTwinPartial (partialOn U w) p) ∈ qpcRun acc emit) ∧
                    (((qpcRun acc emit).drop acc.length).map twinLineSize).sum ≤
                      Ws.length * (n + 2) * twinLineSize p ∧
                    (∀ q ∈ (qpcRun acc emit).drop acc.length, existDegPoly Φ q ≤ existDegPoly Φ p) := by
                intro Ws
                induction Ws with
                | nil => intro acc _; exact ⟨[], trivial, (fun _ h => by cases h), by simp [qpcRun], by simp [qpcRun]⟩
                | cons w ws ihw =>
                    intro acc hp_acc
                    let acc1 := acc ++ [p]
                    have hcopy : (QPCStep.semStep p).Valid true Φ acc := fun α _ hacc => hacc p hp_acc
                    have hget1 : acc1.getD acc.length 0 = p := by simp [acc1, List.getD_eq_getElem?_getD]
                    have hright_p : ∀ v ∈ twinPolyVars (acc1.getD acc.length 0), (Φ.blockOf v).val ≤ B ∨ v ∈ us := by
                      intro v hv; rw [hget1] at hv
                      by_cases hle : (Φ.blockOf v).val ≤ B
                      · exact Or.inl hle
                      · right
                        have hv_univ : Φ.isUniv v = true := by
                          cases hvex : Φ.isExist v
                          · have := Φ.isExist_eq_not_isUniv v; rw [hvex] at this
                            cases huv : Φ.isUniv v <;> simp [huv] at this ⊢
                          · exact False.elim (by have := hright_ex v hv hvex; omega)
                        exact hus_spec.2.2.1 v hv_univ (by omega)
                    have hspec_us := emitUnivRedList_spec (F := F) Φ w B us acc1 acc.length
                      (by simp [acc1]) (Or.inl (by simp [acc1])) (fun v hv => (hus_spec.2.1 v hv).1)
                      hright_p hus_spec.2.2.2.2 (fun v hv => (hus_spec.2.1 v hv).2) hus_spec.1
                    let ss_us := emitUnivRedList (F := F) acc.length w us
                    let acc2 := qpcRun acc1 ss_us
                    let lastIdx2 := if us = [] then acc.length else acc1.length + us.length - 1
                    have hlastIdx2_lt : lastIdx2 < acc2.length := by
                      dsimp only [lastIdx2, acc2, ss_us]; rw [qpcRun_length, emitUnivRedList_length]
                      split_ifs with h0
                      · simp [acc1]; omega
                      · simp [acc1]
                    have hacc2_get : acc2.getD lastIdx2 0 = substTwinPartial (partialOn U w) p := by
                      have h1 := hspec_us.2.1; rwa [hget1] at h1
                    have hred_valid : (QPCStep.univRed lastIdx2 u b).Valid true Φ acc2 := by
                      refine ⟨hlastIdx2_lt, hu_univ, ?_, ?_⟩
                      · intro x hx hex; rw [hacc2_get] at hx
                        exact hright_ex x (Finset.mem_filter.mp (twinPolyVars_substTwinPartial_subset _ p hx)).1 hex
                      · intro _ v hv; rw [hacc2_get] at hv
                        have hv' := Finset.mem_filter.mp (twinPolyVars_substTwinPartial_subset (partialOn U w) p hv)
                        have hnotU : v ∉ U := fun hmemU => by have hne := hv'.2; simp [partialOn, hmemU] at hne
                        rcases hright_p v (hget1.symm ▸ hv'.1) with hle | hmus
                        · exact hle
                        · exact False.elim (hnotU (List.mem_toFinset.mpr hmus))
                    let stepW : List (QPCStep F n) := [.semStep p] ++ ss_us ++ [.univRed lastIdx2 u b]
                    let acc3 := qpcRun acc stepW
                    have hacc3_eq : acc3 = acc2 ++ [substTwinVar u b (substTwinPartial (partialOn U w) p)] := by
                      dsimp only [acc3, stepW]; rw [qpcRun_append, qpcRun_append]
                      simp only [qpcRun, QPCStep.line, acc1, acc2, hacc2_get]
                    have hp_acc3 : p ∈ acc3 := by
                      rw [hacc3_eq]
                      exact List.mem_append_left _
                        (mem_qpcRun_of_mem_prev ss_us (List.mem_append_left _ hp_acc))
                    obtain ⟨rest, hrest_val, hrest_mem, hrest_sz, hrest_deg⟩ := ihw acc3 hp_acc3
                    have hdrop_split := qpcRun_drop_append acc stepW rest
                    have hstep_all : ∀ q ∈ acc3.drop acc.length,
                        twinLineSize q ≤ twinLineSize p ∧ existDegPoly Φ q ≤ existDegPoly Φ p := by
                      intro q hq
                      have hacc2_split : acc2 = acc ++ ([p] ++ acc2.drop acc1.length) := by
                        have h1 : acc2 = acc1 ++ acc2.drop acc1.length := by
                          conv_lhs => rw [← List.take_append_drop acc1.length acc2,
                            qpcRun_take_eq acc1 ss_us]
                        rw [h1]; simp [acc1]
                      rw [hacc3_eq, hacc2_split, List.append_assoc, List.drop_left,
                        List.mem_append] at hq
                      rcases hq with hq1 | hq2
                      · rw [List.singleton_append, List.mem_cons] at hq1
                        rcases hq1 with rfl | hq_us
                        · exact ⟨le_refl _, le_refl _⟩
                        · have hsp := hspec_us.2.2 q hq_us; rwa [hget1] at hsp
                      · rw [List.mem_singleton] at hq2; subst hq2
                        refine ⟨max_le_max_left 1 (le_trans (twinSize_substTwinVar_le u b _)
                          (twinSize_substTwinPartial_le _ p)), ?_⟩
                        rw [substTwinVar_eq_substTwinPartial]
                        exact le_trans (existDegPoly_substTwinPartial_le Φ _ _)
                          (existDegPoly_substTwinPartial_le Φ _ p)
                    refine ⟨stepW ++ rest, ?_, ?_, ?_, ?_⟩
                    · rw [qpcStepsValid_append]; refine ⟨?_, hrest_val⟩
                      dsimp only [stepW]; rw [qpcStepsValid_append, qpcStepsValid_append]
                      exact ⟨⟨⟨hcopy, trivial⟩, by simpa [qpcRun, QPCStep.line, acc1] using hspec_us.1⟩,
                        by simpa [qpcRun, QPCStep.line, acc1, acc2] using ⟨hred_valid, trivial⟩⟩
                    · intro w' hw'; rw [qpcRun_append]
                      rcases List.mem_cons.mp hw' with rfl | htail
                      · refine mem_qpcRun_of_mem_prev rest ?_
                        change substTwinVar u b (substTwinPartial (partialOn U w') p) ∈ acc3
                        rw [hacc3_eq]; exact List.mem_append_right _ List.mem_cons_self
                      · exact hrest_mem w' htail
                    · rw [hdrop_split, List.map_append, List.sum_append]
                      have hsum_step : ((acc3.drop acc.length).map twinLineSize).sum ≤
                          (n + 2) * twinLineSize p := by
                        have hlen_drop : (acc3.drop acc.length).length ≤ n + 2 := by
                          rw [List.length_drop, qpcRun_length]
                          have h2 : stepW.length = us.length + 2 := by
                            dsimp only [stepW, ss_us]
                            rw [List.length_append, List.length_append, emitUnivRedList_length,
                              List.length_singleton, List.length_singleton]; omega
                          have h3 : us.length ≤ n := hus_spec.2.2.2.1; omega
                        have hbd : ∀ x ∈ (acc3.drop acc.length).map twinLineSize,
                            x ≤ twinLineSize p := fun x hx => by
                          rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩; exact (hstep_all q hq).1
                        calc ((acc3.drop acc.length).map twinLineSize).sum
                            ≤ ((acc3.drop acc.length).map twinLineSize).length * twinLineSize p := by
                              simpa [smul_eq_mul] using List.sum_le_length_nsmul _ _ hbd
                          _ = (acc3.drop acc.length).length * twinLineSize p := by rw [List.length_map]
                          _ ≤ (n + 2) * twinLineSize p := Nat.mul_le_mul_right _ hlen_drop
                      calc ((acc3.drop acc.length).map twinLineSize).sum +
                            (((qpcRun acc3 rest).drop acc3.length).map twinLineSize).sum
                          ≤ (n + 2) * twinLineSize p + ws.length * (n + 2) * twinLineSize p :=
                            Nat.add_le_add hsum_step hrest_sz
                        _ = (ws.length + 1) * (n + 2) * twinLineSize p := by ring
                    · intro q hq; rw [hdrop_split, List.mem_append] at hq
                      rcases hq with hq1 | hq2
                      · exact (hstep_all q hq1).2
                      · exact hrest_deg q hq2
              obtain ⟨emitW, hW_val, hW_mem, hW_sz, hW_deg⟩ := hloop W prev' hp_mem'
              have hfinal_sem : (QPCStep.semStep (substTwinVar u b p)).Valid true Φ (qpcRun prev' emitW) := by
                intro α _ hacc; rw [evalTwin_substTwinVar]
                have hu_notU : u ∉ U := fun hmemU => by
                  have hgt := (hus_spec.2.1 u (List.mem_toFinset.mp hmemU)).2; dsimp only [B] at hgt; omega
                have hzeroW : ∀ w ∈ W, evalTwin (overrideOn U (updateFinAssign α u b) w) p = 0 := fun w hw => by
                  have h0 := hacc _ (hW_mem w hw)
                  rwa [evalTwin_substTwinVar, evalTwin_substTwinPartial, overrideAssign_partialOn] at h0
                have hall_w := hWhit (updateFinAssign α u b) hzeroW α
                have hEq : overrideOn U (updateFinAssign α u b) α = updateFinAssign α u b := by
                  funext i; dsimp only [overrideOn, updateFinAssign]
                  by_cases hi : i ∈ U
                  · have hne : i ≠ u := fun h => hu_notU (h ▸ hi); simp [hi, hne]
                  · simp [hi]
                rwa [hEq] at hall_w
              refine ⟨emitW ++ [.semStep (substTwinVar u b p)], ?_, ?_, ?_, ?_, ?_⟩
              · intro h; cases (List.append_eq_nil_iff.mp h).2
              · rw [qpcStepsValid_append]; exact ⟨hW_val, hfinal_sem, trivial⟩
              · rw [qpcRun_append]; simp only [qpcRun, QPCStep.line]
                have hidx_last : prev'.length + (emitW ++ [QPCStep.semStep (substTwinVar u b p)]).length - 1 =
                    (qpcRun prev' emitW).length := by
                  rw [qpcRun_length, List.length_append, List.length_singleton]; omega
                rw [hidx_last]; simp [List.getD_eq_getElem?_getD, p]
              · rw [qpcRun_append]; simp only [qpcRun, QPCStep.line]
                have hlen_le : prev'.length ≤ (qpcRun prev' emitW).length := by rw [qpcRun_length]; omega
                rw [List.drop_append_of_le_length hlen_le, List.map_append, List.sum_append,
                  List.map_singleton, List.sum_singleton]
                have hWle : W.length ≤ M + 1 := by
                  have hle1 : W.length ≤ twinLineSize p := le_trans hWlen (le_max_right 1 _)
                  omega
                have hp1 : twinLineSize p ≤ M + 1 := by omega
                have hsub_sz : twinLineSize (substTwinVar u b p) ≤ M + 1 := by
                  have hle1 : twinLineSize (substTwinVar u b p) ≤ twinLineSize p :=
                    max_le_max_left 1 (twinSize_substTwinVar_le u b p)
                  omega
                have hmul1 : W.length * (n + 2) * twinLineSize p ≤ (n + 2) * (M + 1) ^ 2 := by
                  rw [Nat.pow_two]
                  calc W.length * (n + 2) * twinLineSize p
                      ≤ (M + 1) * (n + 2) * (M + 1) := Nat.mul_le_mul (Nat.mul_le_mul_right _ hWle) hp1
                    _ = (n + 2) * ((M + 1) * (M + 1)) := by ring
                have hsq1 : M + 1 ≤ (M + 1) ^ 2 := by
                  rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
                nlinarith
              · intro q hq; rw [qpcRun_append] at hq; simp only [qpcRun, QPCStep.line] at hq
                have hlen_le : prev'.length ≤ (qpcRun prev' emitW).length := by rw [qpcRun_length]; omega
                rw [List.drop_append_of_le_length hlen_le, List.mem_append, List.mem_singleton] at hq
                rcases hq with hqw | rfl
                · exact le_trans (hW_deg q hqw) hp_D
                · exact hs_D
        obtain ⟨s_emit, hse_ne, hse_val, hse_last, hse_sz, hse_deg⟩ := hsingle
        let prev1 := prev ++ [s.line prev]
        let prev1' := qpcRun prev' s_emit
        have hsub1 : ∀ q ∈ prev1, q ∈ prev1' := by
          intro q hq
          rw [List.mem_append, List.mem_singleton] at hq
          rcases hq with hq0 | rfl
          · exact mem_qpcRun_of_mem_prev s_emit (hsub q hq0)
          · have hlt : prev'.length + s_emit.length - 1 < prev1'.length := by
              dsimp only [prev1']; rw [qpcRun_length]
              have hpos : 0 < s_emit.length := List.length_pos_of_ne_nil hse_ne
              omega
            rw [← hse_last]
            have hEq : prev1'.getD (prev'.length + s_emit.length - 1) 0 =
                prev1'[prev'.length + s_emit.length - 1]'hlt := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
            rw [hEq]; exact List.getElem_mem hlt
        cases ss with
        | nil =>
            refine ⟨s_emit, hse_val, fun _ => hse_ne, ?_, ?_, ?_, hse_deg⟩
            · simpa [qpcRun, prev1] using hsub1
            · intro _
              have hidx1 : prev.length + 1 - 1 = prev.length := by omega
              rw [hse_last]
              simp [qpcRun, hidx1, List.getD_eq_getElem?_getD]
            · simpa using hse_sz
        | cons s₂ ss₂ =>
            have hne2 : (s₂ :: ss₂) ≠ [] := List.cons_ne_nil _ _
            have hss_val' : qpcStepsValid false Φ prev1 (s₂ :: ss₂) := by
              simpa [prev1] using hss_val
            have hall' : ∀ q ∈ qpcRun prev1 (s₂ :: ss₂),
                twinLineSize q ≤ M ∧ existDegPoly Φ q ≤ D := by
              simpa [qpcRun, prev1] using hall
            obtain ⟨ss', hss'_val, hss'_ne, hss'_mem, hss'_last, hss'_sz, hss'_deg⟩ :=
              ih prev1 hss_val' hall' prev1' hsub1
            have hdrop_split :
                (qpcRun prev' (s_emit ++ ss')).drop prev'.length =
                  prev1'.drop prev'.length ++ (qpcRun prev1' ss').drop prev1'.length :=
              qpcRun_drop_append prev' s_emit ss'
            refine ⟨s_emit ++ ss', ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [qpcStepsValid_append]; exact ⟨hse_val, hss'_val⟩
            · intro _ h; have := List.append_eq_nil_iff.mp h; exact hse_ne this.1
            · rw [qpcRun_append]; simpa [qpcRun, prev1] using hss'_mem
            · intro _
              rw [qpcRun_append]
              have hpos2 : 0 < ss'.length := List.length_pos_of_ne_nil (hss'_ne hne2)
              have hidx1 : prev'.length + (s_emit ++ ss').length - 1 =
                  prev1'.length + ss'.length - 1 := by
                dsimp only [prev1']; rw [qpcRun_length, List.length_append]; omega
              have hidx2 : prev.length + (s :: s₂ :: ss₂).length - 1 =
                  prev1.length + (s₂ :: ss₂).length - 1 := by
                simp [prev1]; omega
              rw [hidx1, hidx2]
              simpa [qpcRun, prev1] using hss'_last hne2
            · rw [hdrop_split, List.map_append, List.sum_append]
              have hlen_cons : (s :: s₂ :: ss₂).length = (s₂ :: ss₂).length + 1 := rfl
              rw [hlen_cons, Nat.add_mul, one_mul, Nat.add_comm ((s₂ :: ss₂).length * _)]
              exact Nat.add_le_add hse_sz hss'_sz
            · intro q hq
              rw [hdrop_split, List.mem_append] at hq
              rcases hq with hq1 | hq2
              · exact hse_deg q hq1
              · exact hss'_deg q hq2
  obtain ⟨ss', hval', hne', _, hlast', hsz', hdeg'⟩ :=
    hexpand [] π.steps π.valid (fun q hq => ⟨hM_bound q hq, hD_bound q hq⟩) [] (fun _ h => h)
  have hlen_le_M : π.steps.length ≤ M := by
    have hlines_len : π.lines.length = π.steps.length := by
      dsimp only [QPCProof.lines]; rw [qpcRun_length, List.length_nil, Nat.zero_add]
    rw [← hlines_len]
    dsimp only [M, QPCProof.size]
    have h1 : ∀ x ∈ π.lines.map twinLineSize, 1 ≤ x := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨q, _, rfl⟩
      exact le_max_left 1 _
    have hsum := List.length_nsmul_le_sum (π.lines.map twinLineSize) 1 h1
    simpa [List.length_map, smul_eq_mul] using hsum
  refine ⟨{ steps := ss'
            valid := hval'
            nonempty := hne' π.nonempty
            last_one := by
              have h := hlast' π.nonempty
              simp only [List.length_nil, Nat.zero_add] at h
              rw [h]
              exact π.last_one }, ?_, ?_⟩
  · dsimp only [NormalQPCProof.size, NormalQPCProof.lines]
    simp only [List.length_nil, List.drop_zero] at hsz'
    calc ((qpcRun [] ss').map twinLineSize).sum
        ≤ π.steps.length * ((n + 3) * (M + 1) ^ 2) := hsz'
      _ ≤ (M + 1) * ((n + 3) * (M + 1) ^ 2) := Nat.mul_le_mul_right _ (by omega)
      _ = (n + 3) * (M + 1) ^ 3 := by ring
  · dsimp only [NormalQPCProof.existDeg, NormalQPCProof.lines]
    simp only [List.length_nil, List.drop_zero] at hdeg'
    exact foldr_max_le_of_forall (existDegPoly Φ) hdeg'

/-! ## Section 3: Polynomial Decision Lists (`PDL`) & `Q-PC(F) ↔ PDL(F)` (Theorem 3 / Corollary 4) -/

/-- A Polynomial Decision List (`PDL`, BHKS Definition 2) over a ring `F` on `n` input variables
computing an `m`-bit output: a sequence of guarded rules `(p_1, μ_1), ..., (p_r, μ_r)` with
fallback rule `(1, defaultOut)`. Rule `(p_j, μ_j)` activates when `evalTwin α p_j ≠ 0`. -/
structure PDL (F : Type) [CommRing F] (n m : Nat) where
  -- Guarded rules `(p_j, μ_j)` checked in order; first non-vanishing polynomial determines output.
  rules : List (TwinPoly F n × (Fin m → Bool))
  -- Fallback assignment output when every rule polynomial evaluates to `0`.
  defaultOut : Fin m → Bool

/-- Evaluate a list of PDL rules on `α`, falling back to `defaultOut` if all guards vanish. -/
noncomputable def pdlEvalRules {F : Type} [CommRing F] {n m : Nat}
    (α : Fin n → Bool) (defaultOut : Fin m → Bool) :
    List (TwinPoly F n × (Fin m → Bool)) → (Fin m → Bool)
  | [] => defaultOut
  | (p, μ) :: rest =>
      letI := Classical.decEq F
      if evalTwin α p ≠ 0 then μ else pdlEvalRules α defaultOut rest

/-- Evaluate a `PDL F n m` on Boolean input `α : Fin n → Bool`. -/
noncomputable def PDL.eval {F : Type} [CommRing F] {n m : Nat}
    (L : PDL F n m) (α : Fin n → Bool) : Fin m → Bool :=
  pdlEvalRules α L.defaultOut L.rules

/-- Length of a `PDL` (`rules.length + 1`, counting the fallback line `(1, defaultOut)`). -/
def PDL.len {F : Type} [CommRing F] {n m : Nat} (L : PDL F n m) : Nat :=
  L.rules.length + 1

/-- Monomial size of a `PDL` (`∑ twinLineSize p_j + 1`, counting at least `1` per line). -/
noncomputable def PDL.size {F : Type} [CommRing F] {n m : Nat} (L : PDL F n m) : Nat :=
  (L.rules.map (fun r => twinLineSize r.1)).sum + 1

/-- Degree of a `PDL`: maximum total degree of all query polynomials in `L.rules`. -/
noncomputable def PDL.deg {F : Type} [CommRing F] {n m : Nat} (L : PDL F n m) : Nat :=
  (L.rules.map (fun r => twinDeg r.1)).foldr max 0

/-- `pdlEvalRules` over concatenated lists: if some rule in `r₁` fires, `r₂` is ignored;
otherwise evaluation falls through to `r₂`. -/
theorem pdlEvalRules_append {F : Type} [CommRing F] {n m : Nat}
    (α : Fin n → Bool) (defaultOut : Fin m → Bool)
    (r₁ r₂ : List (TwinPoly F n × (Fin m → Bool))) :
    pdlEvalRules α defaultOut (r₁ ++ r₂) =
      pdlEvalRules α (pdlEvalRules α defaultOut r₂) r₁ := by
  induction r₁ with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨p, μ⟩
      dsimp only [List.cons_append, pdlEvalRules]
      split_ifs <;> simp [ih]

/-- If every rule in `rs` evaluates to `0` on `α`, `pdlEvalRules` returns `defaultOut`. -/
theorem pdlEvalRules_eq_default_of_all_zero {F : Type} [CommRing F] {n m : Nat}
    {α : Fin n → Bool} {defaultOut : Fin m → Bool}
    {rs : List (TwinPoly F n × (Fin m → Bool))}
    (hz : ∀ r ∈ rs, evalTwin α r.1 = 0) :
    pdlEvalRules α defaultOut rs = defaultOut := by
  induction rs with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨p, μ⟩
      have hp : evalTwin α p = 0 := hz (p, μ) List.mem_cons_self
      dsimp only [pdlEvalRules]
      simp [hp, ih (fun r hr => hz r (List.mem_cons_of_mem _ hr))]

/-- Direct-product guard multiplication of a polynomial `q` onto a `PDL` `M`:
produces rule list `((q * p_1, μ_1), ..., (q * p_r, μ_r), (q, M.defaultOut))`. -/
noncomputable def pdlGuardMul {F : Type} [CommRing F] {n m : Nat}
    (q : TwinPoly F n) (M : PDL F n m) : List (TwinPoly F n × (Fin m → Bool)) :=
  M.rules.map (fun r => (q * r.1, r.2)) ++ [(q, M.defaultOut)]

/-- Over a field `F`, `pdlGuardMul q M` falls through when `evalTwin α q = 0` and evaluates
identically to `M.eval α` when `evalTwin α q ≠ 0`. -/
theorem pdlEvalRules_guardMul {F : Type} [Field F] {n m : Nat}
    (q : TwinPoly F n) (M : PDL F n m) (α : Fin n → Bool) (fallback : Fin m → Bool) :
    pdlEvalRules α fallback (pdlGuardMul q M) =
      letI := Classical.decEq F
      if evalTwin α q ≠ 0 then M.eval α else fallback := by
  classical
  dsimp only [pdlGuardMul, PDL.eval]
  rw [pdlEvalRules_append]
  by_cases hq : evalTwin α q = 0
  · simp only [hq, ne_eq, not_true_eq_false, ↓reduceIte]
    have htail : pdlEvalRules α fallback [(q, M.defaultOut)] = fallback := by
      simp [pdlEvalRules, hq]
    rw [htail]
    exact pdlEvalRules_eq_default_of_all_zero (fun r hr => by
      rcases List.mem_map.mp hr with ⟨r₀, _, rfl⟩
      simp [evalTwin_mul, hq])
  · simp only [hq, ne_eq, not_false_eq_true, ↓reduceIte]
    have htail : pdlEvalRules α fallback [(q, M.defaultOut)] = M.defaultOut := by
      simp [pdlEvalRules, hq]
    rw [htail]
    have hwalk : ∀ rs : List (TwinPoly F n × (Fin m → Bool)),
        pdlEvalRules α M.defaultOut (rs.map (fun r => (q * r.1, r.2))) =
          pdlEvalRules α M.defaultOut rs := by
      intro rs
      induction rs with
      | nil => rfl
      | cons hd tl ih =>
          rcases hd with ⟨p, μ⟩
          rw [List.map_cons]
          dsimp only [pdlEvalRules]
          by_cases hp : evalTwin α p = 0
          · have hqp : evalTwin α (q * p) = 0 := by rw [evalTwin_mul, hp, mul_zero]
            simp only [hp, hqp, ne_eq, not_true_eq_false, ↓reduceIte]
            exact ih
          · have hqp : evalTwin α (q * p) ≠ 0 := by rw [evalTwin_mul]; exact mul_ne_zero hq hp
            simp only [hp, hqp, ne_eq, not_false_eq_true, ↓reduceIte]
    exact hwalk M.rules

/-- Size bound for `pdlGuardMul q M`: sum of `twinLineSize` is `≤ twinLineSize q * M.size`. -/
theorem pdlGuardMul_size_le {F : Type} [CommRing F] {n m : Nat}
    (q : TwinPoly F n) (M : PDL F n m) :
    ((pdlGuardMul q M).map (fun r => twinLineSize r.1)).sum ≤ twinLineSize q * M.size := by
  dsimp only [pdlGuardMul, PDL.size]
  rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
    Nat.mul_add, Nat.mul_one]
  refine Nat.add_le_add ?_ (le_refl _)
  induction M.rules with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, Nat.mul_add]
      have hmul : twinLineSize (q * hd.1) ≤ twinLineSize q * twinLineSize hd.1 := by
        dsimp only [twinLineSize]
        have h1 : 1 ≤ max 1 (twinSize q) * max 1 (twinSize hd.1) :=
          Nat.mul_pos (by omega) (by omega)
        have h2 : twinSize (q * hd.1) ≤ max 1 (twinSize q) * max 1 (twinSize hd.1) :=
          le_trans (polySize_mul_le q hd.1) (Nat.mul_le_mul (le_max_right 1 _) (le_max_right 1 _))
        exact max_le h1 h2
      exact Nat.add_le_add hmul ih

/-- Degree bound for `pdlGuardMul q M`: every rule polynomial has degree `≤ twinDeg q + M.deg`. -/
theorem pdlGuardMul_deg_le {F : Type} [CommRing F] {n m : Nat}
    (q : TwinPoly F n) (M : PDL F n m) :
    ∀ r ∈ pdlGuardMul q M, twinDeg r.1 ≤ twinDeg q + M.deg := by
  intro r hr
  dsimp only [pdlGuardMul] at hr
  rw [List.mem_append, List.mem_singleton] at hr
  rcases hr with hmap | rfl
  · rcases List.mem_map.mp hmap with ⟨r₀, hr₀, rfl⟩
    have hle : twinDeg r₀.1 ≤ M.deg := le_foldr_max_of_mem (fun x => twinDeg x.1) hr₀
    exact le_trans (MvPolynomial.totalDegree_mul q r₀.1) (Nat.add_le_add_left hle _)
  · exact Nat.le_add_right _ _

/-- Correctness of a `PDL F n n` as a countermodel for `Φ : BlockQBF n d` (BHKS §3):
(1) all query polynomials depend only on non-final existential variables of `Φ`;
(2) causality: the output on each universal variable `u` depends only on existential variables
strictly left of `u`; (3) winning: `Φ.combineAssign α (L.eval α)` falsifies `Φ.matrix`. -/
structure PDL.CorrectFor {F : Type} [CommRing F] {n d : Nat}
    (Φ : BlockQBF n d) (L : PDL F n n) : Prop where
  -- Query polynomials mention only existential variables strictly left of the final block.
  exist_only : ∀ r ∈ L.rules, ∀ v ∈ twinPolyVars r.1,
    Φ.isExist v = true ∧ (Φ.blockOf v).val < 2 * d
  -- Causality: output on universal `u` depends only on existential variables in blocks `< blockOf u`.
  causal : ∀ (α β : Fin n → Bool) (u : Fin n), Φ.isUniv u = true →
    (∀ x : Fin n, Φ.isExist x = true → (Φ.blockOf x).val < (Φ.blockOf u).val → α x = β x) →
    L.eval α u = L.eval β u
  -- Winning countermodel: for every existential play `α`, the combined play falsifies `Φ.matrix`.
  wins : ∀ α : Fin n → Bool, Φ.matrix.eval (Φ.combineAssign α (L.eval α)) = false

/-- Every correct `PDL` for `Φ` directly yields a `BlockUnivStrategy Φ`. -/
noncomputable def PDL.CorrectFor.toStrategy {F : Type} [CommRing F] {n d : Nat}
    {Φ : BlockQBF n d} {L : PDL F n n} (hL : L.CorrectFor Φ) : BlockUnivStrategy Φ where
  resp := L.eval
  causal := hL.causal
  wins := hL.wins

/-- Universal variables of `Φ` in blocks strictly before universal block `k` (i.e. `< 2 * k`). -/
def BlockQBF.univBefore {n d : Nat} (Φ : BlockQBF n d) (k : Nat) : Finset (Fin n) :=
  Finset.univ.filter (fun v => Φ.isUniv v = true ∧ (Φ.blockOf v).val < 2 * k)

/-- Universal variables of `Φ` in blocks `≤ 2 * k + 1` (i.e. up to and including block `k`). -/
def BlockQBF.univUpTo {n d : Nat} (Φ : BlockQBF n d) (k : Nat) : Finset (Fin n) :=
  Finset.univ.filter (fun v => Φ.isUniv v = true ∧ (Φ.blockOf v).val ≤ 2 * k + 1)

/-- Helper: every line `p` with `twinPolyVars p ⊆ blocks ≤ B` has its universal variables
contained in `univUpTo` when `B = 2 * k + 1`. -/
private theorem partialOn_univUpTo_existOnly {F : Type} [CommRing F] {n d : Nat}
    (Φ : BlockQBF n d) (k : Nat) (ν : Fin n → Bool) {p : TwinPoly F n}
    (hvars : ∀ v ∈ twinPolyVars p, (Φ.blockOf v).val ≤ 2 * k + 1) :
    ∀ v ∈ twinPolyVars (substTwinPartial (partialOn (Φ.univUpTo k) ν) p),
      Φ.isExist v = true ∧ (Φ.blockOf v).val ≤ 2 * k := by
  intro v hv
  have hv' := twinPolyVars_substTwinPartial_subset (partialOn (Φ.univUpTo k) ν) p hv
  rw [Finset.mem_filter] at hv'
  have hle : (Φ.blockOf v).val ≤ 2 * k + 1 := hvars v hv'.1
  have hnot : v ∉ Φ.univUpTo k := by
    intro hm
    have hnone := hv'.2
    simp [partialOn, hm] at hnone
  have hex : Φ.isExist v = true := by
    cases hx : Φ.isExist v
    · exfalso
      have hu : Φ.isUniv v = true := by
        have := Φ.isExist_eq_not_isUniv v
        rw [hx] at this
        cases huv : Φ.isUniv v <;> simp [huv] at this ⊢
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hu, hle⟩)
    · rfl
  have heven : (Φ.blockOf v).val % 2 = 0 := by
    dsimp only [BlockQBF.isExist] at hex
    exact of_decide_eq_true hex
  exact ⟨hex, by omega⟩

/-- **Forward Theorem 3 / Corollary 4 Core (`normalQPC_to_pdl`):**
Over any field `F`, from any normal-form `Q-PC(F)` refutation `π : NormalQPCProof F Φ` of a
`d`-block QBF `Φ`, extracts a correct `PDL F n n` `L` of size `≤ (π.size ^ 2 + 1) ^ d` and
degree `≤ d * π.existDeg`. -/
theorem normalQPC_to_pdl {F : Type} [Field F] {n d : Nat} {Φ : BlockQBF n d}
    (π : NormalQPCProof F Φ) :
    ∃ L : PDL F n n,
      L.CorrectFor Φ ∧
      L.size ≤ (π.size ^ 2 + 1) ^ d ∧
      L.deg ≤ d * π.existDeg := by
  classical
  let lines := π.lines
  have hlines_len : lines.length = π.steps.length := by
    dsimp only [lines, NormalQPCProof.lines]; rw [qpcRun_length, List.length_nil, Nat.zero_add]
  have hlines_pos : 0 < lines.length := by
    rw [hlines_len]; exact List.length_pos_of_ne_nil π.nonempty
  -- Helper: recover validity of step `s` in `π` from `π.valid`.
  have hstep_valid : ∀ (s : Nat) (hs : s < π.steps.length),
      let prev_s := lines.take s
      (π.steps[s]'hs).Valid true Φ prev_s ∧
      lines.getD s 0 = (π.steps[s]'hs).line prev_s := by
    have hgen : ∀ (pref : List (TwinPoly F n)) (ss : List (QPCStep F n)),
        qpcStepsValid true Φ pref ss →
        ∀ (j : Nat) (hj : j < ss.length),
          (ss[j]'hj).Valid true Φ ((qpcRun pref ss).take (pref.length + j)) ∧
          (qpcRun pref ss).getD (pref.length + j) 0 =
            (ss[j]'hj).line ((qpcRun pref ss).take (pref.length + j)) := by
      intro pref ss
      induction ss generalizing pref with
      | nil => intro _ j hj; cases hj
      | cons st rest ih =>
          rintro ⟨hst, hrest⟩ j hj
          cases j with
          | zero =>
              have htake : (qpcRun pref (st :: rest)).take pref.length = pref :=
                qpcRun_take_eq pref (st :: rest)
              have hget : (qpcRun pref (st :: rest)).getD pref.length 0 = st.line pref := by
                dsimp only [qpcRun]
                rw [qpcRun_prefix_getD (pref ++ [st.line pref]) rest (by simp)]
                simp [List.getD_eq_getElem?_getD]
              simpa [htake] using ⟨hst, hget⟩
          | succ j' =>
              have hj' : j' < rest.length := by simp at hj; omega
              have hih := ih (pref ++ [st.line pref]) hrest j' hj'
              have hidx : (pref ++ [st.line pref]).length + j' = pref.length + (j' + 1) := by
                simp; omega
              rw [hidx] at hih
              simpa [qpcRun] using hih
    intro s hs
    simpa [lines, NormalQPCProof.lines] using hgen [] π.steps π.valid s hs
  -- Recursive block-by-block PDL extraction on remaining universal blocks `rem = d - k`.
  have hrec : ∀ (rem k : Nat), k + rem = d →
      ∀ (stop : Nat), stop < lines.length →
      ∀ (ν : Fin n → Bool),
        ∃ L : PDL F n n,
          L.size ≤ (π.size ^ 2 + 1) ^ rem ∧
          L.deg ≤ rem * π.existDeg ∧
          (∀ r ∈ L.rules, ∀ v ∈ twinPolyVars r.1,
            Φ.isExist v = true ∧ (Φ.blockOf v).val < 2 * d) ∧
          (∀ α : Fin n → Bool, ∀ u ∈ Φ.univBefore k, L.eval α u = ν u) ∧
          (∀ α β : Fin n → Bool, ∀ u : Fin n, Φ.isUniv u = true →
            (∀ x : Fin n, Φ.isExist x = true → (Φ.blockOf x).val < (Φ.blockOf u).val → α x = β x) →
            L.eval α u = L.eval β u) ∧
          (∀ α : Fin n → Bool,
            -- Hypothesis 1: `lines[stop]` is nonzero at `(α, ν)` (only depends on blocks `< 2*k`).
            (∀ v ∈ twinPolyVars (lines.getD stop 0), (Φ.blockOf v).val < 2 * k) →
            evalTwin (overrideOn (Φ.univBefore k) α ν) (lines.getD stop 0) ≠ 0 →
            -- Hypothesis 2: every earlier line `s < stop` in blocks `≤ 2*b+1` (`b < k`) vanishes on `U_b`.
            (∀ (b : Fin d), b.val < k → ∀ (s : Nat), s < stop →
              (∀ v ∈ twinPolyVars (lines.getD s 0), (Φ.blockOf v).val ≤ 2 * b.val + 1) →
              ∀ w : Fin n → Bool,
                evalTwin (overrideOn (Φ.univBlock b) (overrideOn (Φ.univBefore b.val) α ν) w)
                  (lines.getD s 0) = 0) →
            Φ.matrix.eval (Φ.combineAssign α (L.eval α)) = false) := by
    intro rem
    induction rem with
    | zero =>
        intro k hk stop hstop ν
        have hkd : k = d := by omega
        refine ⟨⟨[], ν⟩, by simp [PDL.size], by simp [PDL.deg],
          (fun _ h => by cases h), (fun _ _ _ => rfl), (fun _ _ _ _ _ => rfl), ?_⟩
        intro α hstop_vars hstop_nz hearlier
        -- Prove `Φ.matrix.eval γ = false` by contradiction via induction on `s ≤ stop`.
        let γ := Φ.combineAssign α ν
        change Φ.matrix.eval γ = false
        by_contra htrue
        have hmat : Φ.matrix.eval γ = true := by
          cases hm : Φ.matrix.eval γ <;> simp [hm] at htrue ⊢
        have hall_zero : ∀ s : Nat, s ≤ stop → evalTwin γ (lines.getD s 0) = 0 := by
          intro s
          induction s using Nat.strongRecOn with
          | ind s ihs =>
              intro hs_le
              have hs_lt : s < π.steps.length := by omega
              obtain ⟨hval_s, hline_s⟩ := hstep_valid s hs_lt
              rw [hline_s]
              cases hst : π.steps[s]'hs_lt with
              | axiomLine p =>
                  rw [hst] at hval_s
                  exact (evalTwin_clauseAxioms_iff (F := F) Φ γ).mpr hmat p hval_s
              | semStep p =>
                  rw [hst] at hval_s
                  apply hval_s γ hmat
                  intro q hq
                  let pre_s := lines.take s
                  change q ∈ pre_s at hq
                  rcases List.mem_iff_getElem.mp hq with ⟨j, hj, rfl⟩
                  have hj_lt : j < s := by simp [pre_s, List.length_take] at hj; omega
                  have hget_j : pre_s[j]'hj = lines.getD j 0 := by
                    dsimp only [pre_s]
                    rw [List.getElem_take]
                    simp [List.getD_eq_getElem?_getD,
                      List.getElem?_eq_getElem (show j < lines.length by omega)]
                  rw [hget_j]
                  exact ihs j hj_lt (by omega)
              | univRed idx u bit =>
                  rw [hst] at hval_s
                  rcases hval_s with ⟨hidx_lt, hu_univ, _, hu_max⟩
                  have hidx_s : idx < s := by simp [List.length_take] at hidx_lt; omega
                  have hprev_eq : (lines.take s).getD idx 0 = lines.getD idx 0 := by
                    simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hidx_s]
                  dsimp only [QPCStep.line]
                  rw [hprev_eq, evalTwin_substTwinVar]
                  -- `u` belongs to some universal block `b : Fin d` with `b.val < k = d`.
                  have hu_odd : (Φ.blockOf u).val % 2 = 1 :=
                    of_decide_eq_true hu_univ
                  have hb_lt : (Φ.blockOf u).val / 2 < d := by
                    have := (Φ.blockOf u).isLt; omega
                  let b : Fin d := ⟨(Φ.blockOf u).val / 2, hb_lt⟩
                  have hu_blk : (Φ.blockOf u).val = 2 * b.val + 1 := by dsimp [b]; omega
                  have hvars_idx : ∀ v ∈ twinPolyVars (lines.getD idx 0),
                      (Φ.blockOf v).val ≤ 2 * b.val + 1 := by
                    intro v hv
                    rw [← hu_blk]
                    exact hu_max rfl v (hprev_eq.symm ▸ hv)
                  have hz_idx := hearlier b (by omega) idx (by omega) hvars_idx (updateFinAssign γ u bit)
                  rw [← hz_idx]
                  apply evalTwin_congr_vars
                  intro v hv
                  have hv_le := hvars_idx v hv
                  dsimp only [overrideOn, updateFinAssign, γ, BlockQBF.combineAssign,
                    BlockQBF.univBlock, BlockQBF.univBefore]
                  by_cases hvu : v = u
                  · subst hvu
                    simp [hu_blk]
                  · simp only [hvu, ↓reduceIte]
                    by_cases hvb : (Φ.blockOf v).val = 2 * b.val + 1
                    · have hv_ex : Φ.isExist v = false := by
                        dsimp [BlockQBF.isExist]; rw [decide_eq_false_iff_not]; omega
                      simp [hvb, hv_ex]
                    · by_cases hvex : Φ.isExist v = true
                      · have hvu' : Φ.isUniv v = false := by
                          have := Φ.isExist_eq_not_isUniv v
                          rw [hvex] at this
                          cases huv : Φ.isUniv v <;> simp [huv] at this ⊢
                        simp [hvb, hvex, hvu']
                      · have hv_univ : Φ.isUniv v = true := by
                          have := Φ.isExist_eq_not_isUniv v
                          cases huv : Φ.isUniv v <;> simp_all
                        have hv_odd : (Φ.blockOf v).val % 2 = 1 := of_decide_eq_true hv_univ
                        have hv_lt : (Φ.blockOf v).val < 2 * b.val := by omega
                        simp [hvb, hvex, hv_univ, hv_lt]
        have hzero_stop := hall_zero stop (le_refl stop)
        have hEq_stop : evalTwin γ (lines.getD stop 0) =
            evalTwin (overrideOn (Φ.univBefore k) α ν) (lines.getD stop 0) := by
          apply evalTwin_congr_vars
          intro v hv
          have hv_lt := hstop_vars v hv
          dsimp only [γ, BlockQBF.combineAssign, overrideOn, BlockQBF.univBefore]
          by_cases hvex : Φ.isExist v = true
          · have hvu : Φ.isUniv v = false := by
              have := Φ.isExist_eq_not_isUniv v
              rw [hvex] at this
              cases huv : Φ.isUniv v <;> simp [huv] at this ⊢
            simp [hvex, hvu]
          · have hv_univ : Φ.isUniv v = true := by
              have := Φ.isExist_eq_not_isUniv v
              cases huv : Φ.isUniv v <;> simp_all
            simp [hvex, hv_univ, hv_lt]
        rw [hEq_stop] at hzero_stop
        exact hstop_nz hzero_stop
    | succ rem' ih =>
        intro k hk stop hstop ν
        have hk_lt : k < d := by omega
        let blk : Fin d := ⟨k, hk_lt⟩
        -- Active indices `t ≤ stop` whose variables all lie in blocks `≤ 2 * k + 1`.
        let activeIdxs : List Nat :=
          (List.range (stop + 1)).filter (fun t =>
            decide (∀ v ∈ twinPolyVars (lines.getD t 0), (Φ.blockOf v).val ≤ 2 * k + 1))
        -- For each `t`, choose a hitting set `W_t` on `Φ.univBlock blk` of length `≤ twinSize (lines.getD t 0)`.
        let hitSet (t : Nat) : List (Fin n → Bool) :=
          Classical.choose (exists_hitting_set_twinPoly (F := F) (Φ.univBlock blk) (lines.getD t 0))
        have hhit_spec (t : Nat) :
            (hitSet t).length ≤ twinSize (lines.getD t 0) ∧
            ∀ α : Fin n → Bool,
              (∀ w ∈ hitSet t, evalTwin (overrideOn (Φ.univBlock blk) α w) (lines.getD t 0) = 0) →
              ∀ w : Fin n → Bool, evalTwin (overrideOn (Φ.univBlock blk) α w) (lines.getD t 0) = 0 :=
          Classical.choose_spec
            (exists_hitting_set_twinPoly (F := F) (Φ.univBlock blk) (lines.getD t 0))
        -- For each `(t, μ)` with `t ≤ stop`, obtain the recursive PDL `M_{t, μ}` for blocks `> k`.
        let subPDL (t : Nat) (ht : t < lines.length) (μ : Fin n → Bool) : PDL F n n :=
          Classical.choose (ih (k + 1) (by omega) t ht (overrideOn (Φ.univBlock blk) ν μ))
        have hsub_spec (t : Nat) (ht : t < lines.length) (μ : Fin n → Bool) :=
          Classical.choose_spec (ih (k + 1) (by omega) t ht (overrideOn (Φ.univBlock blk) ν μ))
        -- Guard polynomial `q_{t, μ}`: substitute universal variables `≤ 2*k+1` by `overrideOn (univBlock blk) ν μ`.
        let guardPoly (t : Nat) (μ : Fin n → Bool) : TwinPoly F n :=
          substTwinPartial (partialOn (Φ.univUpTo k) (overrideOn (Φ.univBlock blk) ν μ))
            (lines.getD t 0)
        -- Build concatenated rule list over `t ∈ activeIdxs` and `μ ∈ hitSet t`.
        let rulesForT (t : Nat) : List (TwinPoly F n × (Fin n → Bool)) :=
          if ht : t < lines.length then
            (hitSet t).flatMap (fun μ => pdlGuardMul (guardPoly t μ) (subPDL t ht μ))
          else []
        let allRules : List (TwinPoly F n × (Fin n → Bool)) := activeIdxs.flatMap rulesForT
        let L : PDL F n n := ⟨allRules, ν⟩
        -- `guardPoly t μ` at `α` equals `lines[t]` under `univBefore k ↦ ν` and `univBlock blk ↦ μ`.
        have hguard_eval : ∀ (t : Nat) (μ α : Fin n → Bool),
            (∀ v ∈ twinPolyVars (lines.getD t 0), (Φ.blockOf v).val ≤ 2 * k + 1) →
            evalTwin α (guardPoly t μ) =
              evalTwin (overrideOn (Φ.univBlock blk) (overrideOn (Φ.univBefore k) α ν) μ)
                (lines.getD t 0) := by
          intro t μ α hvars
          dsimp only [guardPoly]
          rw [evalTwin_substTwinPartial, overrideAssign_partialOn]
          apply evalTwin_congr_vars
          intro v hv
          have hv_le := hvars v hv
          dsimp only [overrideOn, BlockQBF.univUpTo, BlockQBF.univBlock, BlockQBF.univBefore]
          by_cases hvb : (Φ.blockOf v).val = 2 * k + 1
          · have hv_univ : Φ.isUniv v = true := by dsimp [BlockQBF.isUniv]; simp [hvb]
            simp [hvb, hv_univ, blk]
          · by_cases hvu : Φ.isUniv v = true
            · have hv_lt : (Φ.blockOf v).val < 2 * k := by
                have hodd : (Φ.blockOf v).val % 2 = 1 := of_decide_eq_true hvu
                omega
              simp [hvb, hvu, blk, hv_le, hv_lt]
            · simp [hvb, hvu, blk]
        -- Helper: `guardPoly t μ` depends ONLY on existential variables in blocks `≤ 2 * k`.
        have hguard_vars : ∀ t ∈ activeIdxs, ∀ μ : Fin n → Bool,
            ∀ v ∈ twinPolyVars (guardPoly t μ),
              Φ.isExist v = true ∧ (Φ.blockOf v).val ≤ 2 * k := by
          intro t ht μ v hv
          have hvars : ∀ w ∈ twinPolyVars (lines.getD t 0), (Φ.blockOf w).val ≤ 2 * k + 1 :=
            of_decide_eq_true (List.mem_filter.mp ht).2
          exact partialOn_univUpTo_existOnly Φ k _ hvars v hv
        -- Helper: `guardPoly t μ` has `twinLineSize ≤ twinLineSize (lines.getD t 0)` and `twinDeg ≤ π.existDeg`.
        have hguard_sz_deg : ∀ t ∈ activeIdxs, ∀ μ : Fin n → Bool,
            twinLineSize (guardPoly t μ) ≤ twinLineSize (lines.getD t 0) ∧
            twinDeg (guardPoly t μ) ≤ π.existDeg := by
          intro t ht μ
          have ht_le : t ≤ stop := by
            have := List.mem_range.mp (List.mem_filter.mp ht).1; omega
          have ht_lt : t < lines.length := by omega
          refine ⟨max_le_max_left 1 (twinSize_substTwinPartial_le _ _), ?_⟩
          have hmem : lines.getD t 0 ∈ lines := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht_lt]
            exact List.getElem_mem ht_lt
          calc twinDeg (guardPoly t μ)
              ≤ existDegPoly Φ (guardPoly t μ) :=
                twinDeg_le_existDegPoly_of_existVars Φ (fun v hv => (hguard_vars t ht μ v hv).1)
            _ ≤ existDegPoly Φ (lines.getD t 0) := existDegPoly_substTwinPartial_le Φ _ _
            _ ≤ π.existDeg := le_foldr_max_of_mem (existDegPoly Φ) hmem
        have hsum_flatMap : ∀ {α : Type} (xs : List α) (f : α → List Nat),
            (xs.flatMap f).sum = (xs.map (fun x => (f x).sum)).sum := by
          intro α xs f; induction xs with
          | nil => simp
          | cons a rest ihx => simp [List.flatMap_cons, List.sum_append, ihx]
        have hrulesT_size : ∀ t ∈ activeIdxs,
            ((rulesForT t).map (fun r => twinLineSize r.1)).sum ≤
              (twinLineSize (lines.getD t 0)) ^ 2 * (π.size ^ 2 + 1) ^ rem' := by
          intro t ht
          have ht_lt : t < lines.length := by have := List.mem_range.mp (List.mem_filter.mp ht).1; omega
          dsimp only [rulesForT]; simp only [ht_lt, ↓reduceDIte]; rw [List.map_flatMap, hsum_flatMap]
          have hterm : ∀ μ ∈ hitSet t,
              ((pdlGuardMul (guardPoly t μ) (subPDL t ht_lt μ)).map (fun r => twinLineSize r.1)).sum ≤
                twinLineSize (lines.getD t 0) * (π.size ^ 2 + 1) ^ rem' := fun μ _ =>
            le_trans (pdlGuardMul_size_le _ _) (Nat.mul_le_mul (hguard_sz_deg t ht μ).1 (hsub_spec t ht_lt μ).1)
          have hsum_le : ((hitSet t).map fun μ =>
              ((pdlGuardMul (guardPoly t μ) (subPDL t ht_lt μ)).map (fun r => twinLineSize r.1)).sum).sum ≤
              (hitSet t).length * (twinLineSize (lines.getD t 0) * (π.size ^ 2 + 1) ^ rem') := by
            have h1 := List.sum_le_length_nsmul
              ((hitSet t).map fun μ =>
                ((pdlGuardMul (guardPoly t μ) (subPDL t ht_lt μ)).map (fun r => twinLineSize r.1)).sum)
              (twinLineSize (lines.getD t 0) * (π.size ^ 2 + 1) ^ rem')
              (fun x hx => by rcases List.mem_map.mp hx with ⟨μ, hμ, rfl⟩; exact hterm μ hμ)
            simpa [List.length_map, smul_eq_mul] using h1
          have hhit_le : (hitSet t).length ≤ twinLineSize (lines.getD t 0) :=
            le_trans (hhit_spec t).1 (le_max_right 1 _)
          calc ((hitSet t).map fun μ =>
                ((pdlGuardMul (guardPoly t μ) (subPDL t ht_lt μ)).map (fun r => twinLineSize r.1)).sum).sum
              ≤ (hitSet t).length * (twinLineSize (lines.getD t 0) * (π.size ^ 2 + 1) ^ rem') := hsum_le
            _ ≤ twinLineSize (lines.getD t 0) * (twinLineSize (lines.getD t 0) * (π.size ^ 2 + 1) ^ rem') :=
                Nat.mul_le_mul_right _ hhit_le
            _ = (twinLineSize (lines.getD t 0)) ^ 2 * (π.size ^ 2 + 1) ^ rem' := by ring
        have hL_size : L.size ≤ (π.size ^ 2 + 1) ^ (rem' + 1) := by
          dsimp only [L, PDL.size, allRules]; rw [List.map_flatMap, hsum_flatMap]
          have hsum_sq : (activeIdxs.map (fun t => (twinLineSize (lines.getD t 0)) ^ 2)).sum ≤ π.size ^ 2 := by
            have hle_lin : ∀ t ∈ activeIdxs,
                (twinLineSize (lines.getD t 0)) ^ 2 ≤ π.size * twinLineSize (lines.getD t 0) := by
              intro t ht
              have ht_lt : t < lines.length := by have := List.mem_range.mp (List.mem_filter.mp ht).1; omega
              have hmem : lines.getD t 0 ∈ lines := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht_lt]; exact List.getElem_mem ht_lt
              rw [Nat.pow_two]; exact Nat.mul_le_mul_right _ (List.le_sum_of_mem (List.mem_map.mpr ⟨_, hmem, rfl⟩))
            have h1 : (activeIdxs.map (fun t => (twinLineSize (lines.getD t 0)) ^ 2)).sum ≤
                (activeIdxs.map (fun t => π.size * twinLineSize (lines.getD t 0))).sum := by
              have hgen : ∀ ts : List Nat, (∀ t ∈ ts, t ∈ activeIdxs) →
                  (ts.map (fun t => (twinLineSize (lines.getD t 0)) ^ 2)).sum ≤
                  (ts.map (fun t => π.size * twinLineSize (lines.getD t 0))).sum := by
                intro ts; induction ts with
                | nil => intro _; simp
                | cons a rest iha =>
                    intro hsub; simp only [List.map_cons, List.sum_cons]
                    exact Nat.add_le_add (hle_lin a (hsub a List.mem_cons_self))
                      (iha (fun t ht => hsub t (List.mem_cons_of_mem a ht)))
              exact hgen activeIdxs (fun _ h => h)
            have h2 : (activeIdxs.map (fun t => π.size * twinLineSize (lines.getD t 0))).sum =
                π.size * (activeIdxs.map (fun t => twinLineSize (lines.getD t 0))).sum := by
              have hgen : ∀ ts : List Nat,
                  (ts.map (fun t => π.size * twinLineSize (lines.getD t 0))).sum =
                  π.size * (ts.map (fun t => twinLineSize (lines.getD t 0))).sum := by
                intro ts; induction ts with
                | nil => simp
                | cons a rest iha => simp only [List.map_cons, List.sum_cons, iha, Nat.mul_add]
              exact hgen activeIdxs
            have h3 : (activeIdxs.map (fun t => twinLineSize (lines.getD t 0))).sum ≤ π.size := by
              have hnd_act : activeIdxs.Nodup := (List.nodup_range).filter _
              have hsub_fin : ∀ t ∈ activeIdxs, t < lines.length := fun t ht => by
                have := List.mem_range.mp (List.mem_filter.mp ht).1; omega
              rw [← List.sum_toFinset _ hnd_act]
              have hpi_sum : π.size = ∑ t ∈ (List.range lines.length).toFinset, twinLineSize (lines.getD t 0) := by
                rw [List.sum_toFinset (fun t => twinLineSize (lines.getD t 0)) List.nodup_range]
                dsimp only [NormalQPCProof.size]
                have hmap_eq : (List.range lines.length).map (fun t => twinLineSize (lines.getD t 0)) =
                    lines.map twinLineSize := by
                  apply List.ext_getElem
                  · simp
                  · intro i hi₁ hi₂; simp only [List.getElem_map, List.getElem_range]
                    have hi' : i < lines.length := by simpa using hi₂
                    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
                rw [hmap_eq]
              rw [hpi_sum]
              exact Finset.sum_le_sum_of_subset fun t ht =>
                List.mem_toFinset.mpr (List.mem_range.mpr (hsub_fin t (List.mem_toFinset.mp ht)))
            calc (activeIdxs.map (fun t => (twinLineSize (lines.getD t 0)) ^ 2)).sum
                ≤ π.size * (activeIdxs.map (fun t => twinLineSize (lines.getD t 0))).sum := h2 ▸ h1
              _ ≤ π.size * π.size := Nat.mul_le_mul_left _ h3
              _ = π.size ^ 2 := (Nat.pow_two _).symm
          have hsum_all : (activeIdxs.map (fun t => ((rulesForT t).map (fun r => twinLineSize r.1)).sum)).sum ≤
              (activeIdxs.map (fun t => (twinLineSize (lines.getD t 0)) ^ 2)).sum * (π.size ^ 2 + 1) ^ rem' := by
            have hstep : ∀ (ts : List Nat), (∀ t ∈ ts, t ∈ activeIdxs) →
                (ts.map (fun t => ((rulesForT t).map (fun r => twinLineSize r.1)).sum)).sum ≤
                (ts.map (fun t => (twinLineSize (lines.getD t 0)) ^ 2)).sum * (π.size ^ 2 + 1) ^ rem' := by
              intro ts; induction ts with
              | nil => intro _; simp
              | cons a rest iht =>
                  intro hsub; simp only [List.map_cons, List.sum_cons, Nat.add_mul]
                  exact Nat.add_le_add (hrulesT_size a (hsub a List.mem_cons_self))
                    (iht (fun t ht => hsub t (List.mem_cons_of_mem a ht)))
            exact hstep activeIdxs (fun _ h => h)
          have hpow_pos : 1 ≤ (π.size ^ 2 + 1) ^ rem' := Nat.one_le_pow _ _ (by omega)
          calc (activeIdxs.map (fun t => ((rulesForT t).map (fun r => twinLineSize r.1)).sum)).sum + 1
              ≤ (activeIdxs.map (fun t => (twinLineSize (lines.getD t 0)) ^ 2)).sum * (π.size ^ 2 + 1) ^ rem' + 1 :=
                Nat.add_le_add_right hsum_all 1
            _ ≤ π.size ^ 2 * (π.size ^ 2 + 1) ^ rem' + (π.size ^ 2 + 1) ^ rem' :=
                Nat.add_le_add (Nat.mul_le_mul_right _ hsum_sq) hpow_pos
            _ = (π.size ^ 2 + 1) ^ (rem' + 1) := by rw [pow_succ]; ring
        have hL_deg : L.deg ≤ (rem' + 1) * π.existDeg := by
          apply foldr_max_le_of_forall; intro r hr
          rcases List.mem_flatMap.mp hr with ⟨t, ht, hrt⟩
          have ht_lt : t < lines.length := by have := List.mem_range.mp (List.mem_filter.mp ht).1; omega
          dsimp only [rulesForT] at hrt; simp only [ht_lt, ↓reduceDIte] at hrt
          rcases List.mem_flatMap.mp hrt with ⟨μ, _, hrm⟩
          calc twinDeg r.1 ≤ twinDeg (guardPoly t μ) + (subPDL t ht_lt μ).deg := pdlGuardMul_deg_le _ _ r hrm
            _ ≤ π.existDeg + rem' * π.existDeg := Nat.add_le_add (hguard_sz_deg t ht μ).2 (hsub_spec t ht_lt μ).2.1
            _ = (rem' + 1) * π.existDeg := by ring
        have hL_exist : ∀ r ∈ L.rules, ∀ v ∈ twinPolyVars r.1, Φ.isExist v = true ∧ (Φ.blockOf v).val < 2 * d := by
          intro r hr v hv
          rcases List.mem_flatMap.mp hr with ⟨t, ht, hrt⟩
          have ht_lt : t < lines.length := by have := List.mem_range.mp (List.mem_filter.mp ht).1; omega
          dsimp only [rulesForT] at hrt; simp only [ht_lt, ↓reduceDIte] at hrt
          rcases List.mem_flatMap.mp hrt with ⟨μ, _, hrm⟩
          dsimp only [pdlGuardMul] at hrm; rw [List.mem_append, List.mem_singleton] at hrm
          rcases hrm with hmap | rfl
          · rcases List.mem_map.mp hmap with ⟨r₀, hr₀, rfl⟩
            rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
            rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hw) with h1 | h2
            · have hv1 := hguard_vars t ht μ (baseVar n w) (Finset.mem_image_of_mem _ h1); exact ⟨hv1.1, by omega⟩
            · exact (hsub_spec t ht_lt μ).2.2.1 r₀ hr₀ (baseVar n w) (Finset.mem_image_of_mem _ h2)
          · have hv1 := hguard_vars t ht μ v hv; exact ⟨hv1.1, by omega⟩
        have hL_eval_cases : ∀ α : Fin n → Bool,
            (∃ t ∈ activeIdxs, ∃ ht : t < lines.length, ∃ μ ∈ hitSet t,
              evalTwin α (guardPoly t μ) ≠ 0 ∧
              (∀ t' ∈ activeIdxs, t' < t → ∀ μ' ∈ hitSet t', evalTwin α (guardPoly t' μ') = 0) ∧
              L.eval α = (subPDL t ht μ).eval α) ∨
            ((∀ t ∈ activeIdxs, ∀ μ ∈ hitSet t, evalTwin α (guardPoly t μ) = 0) ∧ L.eval α = ν) := by
          have hwalk : ∀ (ts : List Nat), (∀ t ∈ ts, t ∈ activeIdxs) → ts.Pairwise (· < ·) →
              ∀ α : Fin n → Bool,
                (∃ t ∈ ts, ∃ ht : t < lines.length, ∃ μ ∈ hitSet t,
                  evalTwin α (guardPoly t μ) ≠ 0 ∧
                  (∀ t' ∈ ts, t' < t → ∀ μ' ∈ hitSet t', evalTwin α (guardPoly t' μ') = 0) ∧
                  pdlEvalRules α ν (ts.flatMap rulesForT) = (subPDL t ht μ).eval α) ∨
                ((∀ t ∈ ts, ∀ μ ∈ hitSet t, evalTwin α (guardPoly t μ) = 0) ∧
                  pdlEvalRules α ν (ts.flatMap rulesForT) = ν) := by
            intro ts; induction ts with
            | nil => intro _ _ α; exact Or.inr ⟨(fun _ h => by cases h), rfl⟩
            | cons t rest iht =>
                intro hsub hpw α; rw [List.pairwise_cons] at hpw
                have ht_act : t ∈ activeIdxs := hsub t List.mem_cons_self
                have ht_lt : t < lines.length := by have := List.mem_range.mp (List.mem_filter.mp ht_act).1; omega
                have hwalkW : ∀ (ws : List (Fin n → Bool)) (fb : Fin n → Bool),
                    (∃ μ ∈ ws, evalTwin α (guardPoly t μ) ≠ 0 ∧
                      pdlEvalRules α fb (ws.flatMap (fun μ => pdlGuardMul (guardPoly t μ) (subPDL t ht_lt μ))) =
                        (subPDL t ht_lt μ).eval α) ∨
                    ((∀ μ ∈ ws, evalTwin α (guardPoly t μ) = 0) ∧
                      pdlEvalRules α fb
                        (ws.flatMap (fun μ => pdlGuardMul (guardPoly t μ) (subPDL t ht_lt μ))) = fb) := by
                  intro ws fb; induction ws with
                  | nil => exact Or.inr ⟨(fun _ h => by cases h), rfl⟩
                  | cons μ ws' ihw =>
                      rw [List.flatMap_cons, pdlEvalRules_append, pdlEvalRules_guardMul]
                      by_cases hnz : evalTwin α (guardPoly t μ) ≠ 0
                      · exact Or.inl ⟨μ, List.mem_cons_self, hnz, by simp [hnz]⟩
                      · have hz : evalTwin α (guardPoly t μ) = 0 := not_not.mp hnz
                        simp only [hnz, ↓reduceIte]
                        rcases ihw with ⟨μ', hμ', hnz', hEq'⟩ | ⟨hz', hEq'⟩
                        · exact Or.inl ⟨μ', List.mem_cons_of_mem μ hμ', hnz', hEq'⟩
                        · refine Or.inr ⟨fun μ'' hμ'' => ?_, hEq'⟩
                          rcases List.mem_cons.mp hμ'' with rfl | htail
                          · exact hz
                          · exact hz' μ'' htail
                rw [List.flatMap_cons, pdlEvalRules_append]
                have hrt_eq : rulesForT t =
                    (hitSet t).flatMap (fun μ => pdlGuardMul (guardPoly t μ) (subPDL t ht_lt μ)) := by
                  dsimp only [rulesForT]; simp [ht_lt]
                rw [hrt_eq]
                rcases hwalkW (hitSet t) (pdlEvalRules α ν (rest.flatMap rulesForT)) with
                    ⟨μ, hμ, hnz, hEq⟩ | ⟨hz_t, hEq_t⟩
                · left; refine ⟨t, List.mem_cons_self, ht_lt, μ, hμ, hnz, ?_, hEq⟩
                  intro t' ht' hlt; rcases List.mem_cons.mp ht' with rfl | hmem_r
                  · omega
                  · have := hpw.1 t' hmem_r; omega
                · rw [hEq_t]
                  rcases iht (fun x hx => hsub x (List.mem_cons_of_mem t hx)) hpw.2 α with
                      ⟨t₁, ht₁, ht₁_lt, μ₁, hμ₁, hnz₁, hprev₁, hEq₁⟩ | ⟨hz_r, hEq_r⟩
                  · left; refine ⟨t₁, List.mem_cons_of_mem t ht₁, ht₁_lt, μ₁, hμ₁, hnz₁, ?_, hEq₁⟩
                    intro t' ht' hlt μ' hμ'; rcases List.mem_cons.mp ht' with rfl | hmem_r
                    · exact hz_t μ' hμ'
                    · exact hprev₁ t' hmem_r hlt μ' hμ'
                  · right; refine ⟨fun t' ht' μ' hμ' => ?_, hEq_r⟩
                    rcases List.mem_cons.mp ht' with rfl | hmem_r
                    · exact hz_t μ' hμ'
                    · exact hz_r t' hmem_r μ' hμ'
          exact hwalk activeIdxs (fun _ h => h) ((List.pairwise_lt_range).filter _)
        have hL_before : ∀ α : Fin n → Bool, ∀ u ∈ Φ.univBefore k, L.eval α u = ν u := by
          intro α u hu
          rcases hL_eval_cases α with ⟨t, _, ht, μ, _, _, _, hEq⟩ | ⟨_, hEq⟩
          · rw [hEq]
            have hu' : u ∈ Φ.univBefore (k + 1) := by
              rw [BlockQBF.univBefore, Finset.mem_filter] at hu ⊢; exact ⟨Finset.mem_univ u, hu.2.1, by omega⟩
            rw [(hsub_spec t ht μ).2.2.2.1 α u hu']
            have hnot_blk : u ∉ Φ.univBlock blk := by
              rw [BlockQBF.univBefore, Finset.mem_filter] at hu; simp [BlockQBF.univBlock, blk]; omega
            simp [overrideOn, hnot_blk]
          · rw [hEq]
        have hL_causal : ∀ (α β : Fin n → Bool) (u : Fin n), Φ.isUniv u = true →
            (∀ x : Fin n, Φ.isExist x = true → (Φ.blockOf x).val < (Φ.blockOf u).val → α x = β x) →
            L.eval α u = L.eval β u := by
          intro α β u hu hagree
          by_cases hlt : (Φ.blockOf u).val < 2 * k
          · have hu_bef : u ∈ Φ.univBefore k := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu, hlt⟩
            rw [hL_before α u hu_bef, hL_before β u hu_bef]
          · have hge : 2 * k + 1 ≤ (Φ.blockOf u).val := by have := of_decide_eq_true hu; omega
            have hguard_eq : ∀ t ∈ activeIdxs, ∀ μ : Fin n → Bool,
                evalTwin α (guardPoly t μ) = evalTwin β (guardPoly t μ) :=
              fun t ht μ => evalTwin_congr_vars fun x hx =>
                hagree x (hguard_vars t ht μ x hx).1 (by have := (hguard_vars t ht μ x hx).2; omega)
            have hwalk_eq : ∀ (ts : List Nat), (∀ t ∈ ts, t ∈ activeIdxs) →
                pdlEvalRules α ν (ts.flatMap rulesForT) u = pdlEvalRules β ν (ts.flatMap rulesForT) u := by
              intro ts; induction ts with
              | nil => intro _; rfl
              | cons t rest iht =>
                  intro hsub
                  have ht_act : t ∈ activeIdxs := hsub t List.mem_cons_self
                  have ht_lt : t < lines.length := by have := List.mem_range.mp (List.mem_filter.mp ht_act).1; omega
                  rw [List.flatMap_cons, pdlEvalRules_append, pdlEvalRules_append]
                  have hrt_eq : rulesForT t =
                      (hitSet t).flatMap (fun μ => pdlGuardMul (guardPoly t μ) (subPDL t ht_lt μ)) := by
                    dsimp only [rulesForT]; simp [ht_lt]
                  rw [hrt_eq]
                  have hwalkW_eq : ∀ (ws : List (Fin n → Bool)) (fb₁ fb₂ : Fin n → Bool), fb₁ u = fb₂ u →
                      pdlEvalRules α fb₁ (ws.flatMap (fun μ => pdlGuardMul (guardPoly t μ) (subPDL t ht_lt μ))) u =
                      pdlEvalRules β fb₂ (ws.flatMap (fun μ => pdlGuardMul (guardPoly t μ) (subPDL t ht_lt μ))) u := by
                    intro ws fb₁ fb₂ hfb; induction ws with
                    | nil => exact hfb
                    | cons μ ws' ihw =>
                        rw [List.flatMap_cons, pdlEvalRules_append, pdlEvalRules_append,
                          pdlEvalRules_guardMul, pdlEvalRules_guardMul, hguard_eq t ht_act μ]
                        by_cases hnz : evalTwin β (guardPoly t μ) = 0
                        · simp only [hnz, ne_eq, not_true_eq_false, ↓reduceIte]; exact ihw
                        · simp only [hnz, ne_eq, not_false_eq_true, ↓reduceIte]
                          exact (hsub_spec t ht_lt μ).2.2.2.2.1 α β u hu hagree
                  exact hwalkW_eq (hitSet t) _ _ (iht (fun x hx => hsub x (List.mem_cons_of_mem t hx)))
            exact hwalk_eq activeIdxs (fun _ h => h)
        -- Winning condition under Hypotheses 1 & 2.
        have hL_wins : ∀ α : Fin n → Bool,
            (∀ v ∈ twinPolyVars (lines.getD stop 0), (Φ.blockOf v).val < 2 * k) →
            evalTwin (overrideOn (Φ.univBefore k) α ν) (lines.getD stop 0) ≠ 0 →
            (∀ (b : Fin d), b.val < k → ∀ (s : Nat), s < stop →
              (∀ v ∈ twinPolyVars (lines.getD s 0), (Φ.blockOf v).val ≤ 2 * b.val + 1) →
              ∀ w : Fin n → Bool,
                evalTwin (overrideOn (Φ.univBlock b) (overrideOn (Φ.univBefore b.val) α ν) w)
                  (lines.getD s 0) = 0) →
            Φ.matrix.eval (Φ.combineAssign α (L.eval α)) = false := by
          intro α hstop_vars hstop_nz hearlier
          -- First show `stop ∈ activeIdxs` and `∃ μ ∈ hitSet stop, evalTwin α (guardPoly stop μ) ≠ 0`.
          have hstop_act : stop ∈ activeIdxs := by
            dsimp only [activeIdxs]
            rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
            exact ⟨by omega, fun v hv => by have := hstop_vars v hv; omega⟩
          have hstop_fires : ∃ μ ∈ hitSet stop, evalTwin α (guardPoly stop μ) ≠ 0 := by
            by_contra hall0
            push Not at hall0
            have hvars_le : ∀ v ∈ twinPolyVars (lines.getD stop 0), (Φ.blockOf v).val ≤ 2 * k + 1 :=
              fun v hv => by have := hstop_vars v hv; omega
            have hzeroW : ∀ w ∈ hitSet stop,
                evalTwin (overrideOn (Φ.univBlock blk) (overrideOn (Φ.univBefore k) α ν) w)
                  (lines.getD stop 0) = 0 := by
              intro w hw
              rw [← hguard_eval stop w α hvars_le]
              exact hall0 w hw
            have hall_w := (hhit_spec stop).2 (overrideOn (Φ.univBefore k) α ν) hzeroW α
            have hEq_stop : evalTwin (overrideOn (Φ.univBlock blk) (overrideOn (Φ.univBefore k) α ν) α)
                (lines.getD stop 0) =
                evalTwin (overrideOn (Φ.univBefore k) α ν) (lines.getD stop 0) := by
              apply evalTwin_congr_vars
              intro v hv
              have hv_lt := hstop_vars v hv
              have hnot : v ∉ Φ.univBlock blk := by simp [BlockQBF.univBlock, blk]; omega
              simp [overrideOn, hnot]
            rw [hEq_stop] at hall_w
            exact hstop_nz hall_w
          rcases hL_eval_cases α with ⟨t, ht_act, ht_lt, μ, hμ_hit, hnz_t, hprev_t, hEq_L⟩ | ⟨hall0, _⟩
          · rw [hEq_L]
            have ht_le_stop : t ≤ stop := by
              have := List.mem_range.mp (List.mem_filter.mp ht_act).1; omega
            have ht_vars : ∀ v ∈ twinPolyVars (lines.getD t 0), (Φ.blockOf v).val ≤ 2 * k + 1 :=
              of_decide_eq_true (List.mem_filter.mp ht_act).2
            apply (hsub_spec t ht_lt μ).2.2.2.2.2 α
            · intro v hv; have := ht_vars v hv; omega
            · -- `lines[t]` is nonzero at `overrideOn (univBefore (k+1)) α (overrideOn (univBlock blk) ν μ)`.
              rw [hguard_eval t μ α ht_vars] at hnz_t
              have hEq_ov :
                  evalTwin (overrideOn (Φ.univBefore (k + 1)) α (overrideOn (Φ.univBlock blk) ν μ))
                    (lines.getD t 0) =
                  evalTwin (overrideOn (Φ.univBlock blk) (overrideOn (Φ.univBefore k) α ν) μ)
                    (lines.getD t 0) := by
                apply evalTwin_congr_vars
                intro v hv
                have hv_le := ht_vars v hv
                dsimp only [overrideOn, BlockQBF.univBefore, BlockQBF.univBlock]
                by_cases hvb : (Φ.blockOf v).val = 2 * k + 1
                · have hv_univ : Φ.isUniv v = true := by dsimp [BlockQBF.isUniv]; simp [hvb]
                  simp [hvb, hv_univ, blk]; omega
                · by_cases hvu : Φ.isUniv v = true
                  · have hodd : (Φ.blockOf v).val % 2 = 1 := of_decide_eq_true hvu
                    have hv_lt : (Φ.blockOf v).val < 2 * k := by omega
                    have hv_lt2 : (Φ.blockOf v).val < 2 * (k + 1) := by omega
                    simp [hvb, hvu, blk, hv_lt, hv_lt2]
                  · simp [hvb, hvu, blk]
              rw [hEq_ov]
              exact hnz_t
            · intro b hb_lt s hs_lt hvars_s w
              by_cases hbk : b.val < k
              · have hEq_b :
                    overrideOn (Φ.univBlock b)
                      (overrideOn (Φ.univBefore b.val) α (overrideOn (Φ.univBlock blk) ν μ)) w =
                    overrideOn (Φ.univBlock b) (overrideOn (Φ.univBefore b.val) α ν) w := by
                  funext v
                  dsimp only [overrideOn, BlockQBF.univBlock, BlockQBF.univBefore]
                  by_cases h1 : (Φ.blockOf v).val = 2 * b.val + 1
                  · simp [h1]
                  · by_cases h2 : Φ.isUniv v = true ∧ (Φ.blockOf v).val < 2 * b.val
                    · have hne : (Φ.blockOf v).val ≠ 2 * blk.val + 1 := by dsimp [blk]; omega
                      simp [h1, h2, hne]
                    · simp [h1, h2]
                rw [hEq_b]
                exact hearlier b hbk s (by omega) hvars_s w
              · have hbeq : b = blk := Fin.ext (by dsimp [blk]; omega)
                subst hbeq
                have hs_act : s ∈ activeIdxs := by
                  dsimp only [activeIdxs]
                  rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
                  exact ⟨by omega, hvars_s⟩
                have hzeroW : ∀ w' ∈ hitSet s,
                    evalTwin (overrideOn (Φ.univBlock blk) (overrideOn (Φ.univBefore k) α ν) w')
                      (lines.getD s 0) = 0 := by
                  intro w' hw'
                  rw [← hguard_eval s w' α hvars_s]
                  exact hprev_t s hs_act hs_lt w' hw'
                have hEq_blk :
                    overrideOn (Φ.univBlock blk)
                      (overrideOn (Φ.univBefore blk.val) α (overrideOn (Φ.univBlock blk) ν μ)) w =
                    overrideOn (Φ.univBlock blk) (overrideOn (Φ.univBefore k) α ν) w := by
                  funext v
                  dsimp only [overrideOn, BlockQBF.univBlock, BlockQBF.univBefore, blk]
                  by_cases h1 : (Φ.blockOf v).val = 2 * k + 1
                  · simp [h1]
                  · simp [h1]
                rw [hEq_blk]
                exact (hhit_spec s).2 (overrideOn (Φ.univBefore k) α ν) hzeroW w
          · exfalso
            rcases hstop_fires with ⟨μ, hμ, hnz⟩
            exact hnz (hall0 stop hstop_act μ hμ)
        exact ⟨L, hL_size, hL_deg, hL_exist, hL_before, hL_causal, hL_wins⟩
  -- Invoke `hrec` at `k = 0`, `rem = d`, `stop = lines.length - 1` (where `lines[stop] = 1`).
  obtain ⟨L, hL_sz, hL_deg, hL_exist, _, hL_causal, hL_wins⟩ :=
    hrec d 0 (Nat.zero_add d) (lines.length - 1) (by omega) (fun _ => false)
  have hlast_eq : lines.getD (lines.length - 1) 0 = 1 := by
    rw [hlines_len]; exact π.last_one
  refine ⟨L, ⟨hL_exist, hL_causal, fun α => ?_⟩, hL_sz, hL_deg⟩
  apply hL_wins α
  · intro v hv
    rw [hlast_eq] at hv
    rcases Finset.mem_image.mp hv with ⟨w, hw, _⟩
    simp at hw
  · rw [hlast_eq, evalTwin_one]
    exact one_ne_zero
  · intro b hb; omega

/-- **Forward Theorem 3 / Corollary 4 (`qpc_to_pdl`):**
Over any field `F`, any unrestricted `Q-PC(F)` refutation `π : QPCProof F Φ` of a `d`-block
QBF `Φ` extracts a correct `PDL F n n` of polynomial size (for constant `d`) and degree
`≤ d * π.existDeg`. -/
theorem qpc_to_pdl {F : Type} [Field F] {n d : Nat} {Φ : BlockQBF n d}
    (π : QPCProof F Φ) :
    ∃ L : PDL F n n,
      L.CorrectFor Φ ∧
      L.size ≤ (((n + 3) * (π.size + 1) ^ 3) ^ 2 + 1) ^ d ∧
      L.deg ≤ d * π.existDeg := by
  obtain ⟨π', hsz', hdeg'⟩ := qpc_to_normal_form π
  obtain ⟨L, hcorr, hLsz, hLdeg⟩ := normalQPC_to_pdl π'
  refine ⟨L, hcorr, ?_, le_trans hLdeg (Nat.mul_le_mul_left d hdeg')⟩
  have hbase : π'.size ^ 2 + 1 ≤ ((n + 3) * (π.size + 1) ^ 3) ^ 2 + 1 :=
    Nat.add_le_add_right (Nat.pow_le_pow_left hsz' 2) 1
  exact le_trans hLsz (Nat.pow_le_pow_left hbase d)

/-- **Soundness of `Q-PC(F)` (`qpc_sound`):**
Over any field `F`, if a `BlockQBF n d` admits a `Q-PC(F)` refutation, then it is semantically
false (admits a causal winning universal strategy). -/
theorem qpc_sound {F : Type} [Field F] {n d : Nat} {Φ : BlockQBF n d}
    (π : QPCProof F Φ) : Φ.IsFalse := by
  obtain ⟨L, hcorr, _, _⟩ := qpc_to_pdl π
  exact ⟨hcorr.toStrategy⟩

/-- Helper: project a polynomial onto existential blocks `≤ 2 * b` by setting all universal
variables and all existential variables in blocks `> 2 * b` to `false`. -/
def zeroAfterExistBlock {n d : Nat} (Φ : BlockQBF n d) (b : Nat) : Fin n → Option Bool :=
  fun v => if Φ.isExist v = true ∧ (Φ.blockOf v).val ≤ 2 * b then none else some false

/-- Prefix-projected polynomial `q^{(b)} := p[X_{>b}, U ↦ 0]`. -/
noncomputable def projExistBlock {F : Type} [CommRing F] {n d : Nat}
    (Φ : BlockQBF n d) (b : Nat) (p : TwinPoly F n) : TwinPoly F n :=
  substTwinPartial (zeroAfterExistBlock Φ b) p

/-- `projExistBlock` mentions only existential variables in blocks `≤ 2 * b`. -/
theorem twinPolyVars_projExistBlock {F : Type} [CommRing F] {n d : Nat}
    (Φ : BlockQBF n d) (b : Nat) (p : TwinPoly F n) :
    ∀ v ∈ twinPolyVars (projExistBlock Φ b p),
      Φ.isExist v = true ∧ (Φ.blockOf v).val ≤ 2 * b := by
  intro v hv
  have hv' := twinPolyVars_substTwinPartial_subset (zeroAfterExistBlock Φ b) p hv
  rw [Finset.mem_filter] at hv'
  have hnone := hv'.2
  dsimp only [zeroAfterExistBlock] at hnone
  by_cases hc : Φ.isExist v = true ∧ (Φ.blockOf v).val ≤ 2 * b
  · exact hc
  · simp [hc] at hnone

/-- `twinLineSize` is submultiplicative. -/
private theorem twinLineSize_mul_le {F : Type} [CommRing F] {n : Nat}
    (p q : TwinPoly F n) : twinLineSize (p * q) ≤ twinLineSize p * twinLineSize q := by
  dsimp only [twinLineSize]
  have hp : 1 ≤ max 1 (twinSize p) := le_max_left 1 _
  have hq : 1 ≤ max 1 (twinSize q) := le_max_left 1 _
  have hmul : twinSize (p * q) ≤ max 1 (twinSize p) * max 1 (twinSize q) :=
    le_trans (polySize_mul_le p q) (Nat.mul_le_mul (le_max_right 1 _) (le_max_right 1 _))
  exact max_le (Nat.mul_le_mul hp hq) hmul

/-- Multiplying by `blockIndicatorPoly` never increases `twinLineSize`. -/
private theorem twinLineSize_mul_indicator_le {F : Type} [CommRing F] {n : Nat}
    (p : TwinPoly F n) (S : Finset (Fin n)) (μ : Fin n → Bool) :
    twinLineSize (p * blockIndicatorPoly F S μ) ≤ twinLineSize p := by
  have h1 : twinLineSize (blockIndicatorPoly F S μ) ≤ 1 :=
    max_le (le_refl 1) (twinSize_blockIndicatorPoly_le S μ)
  calc twinLineSize (p * blockIndicatorPoly F S μ)
      ≤ twinLineSize p * twinLineSize (blockIndicatorPoly F S μ) := twinLineSize_mul_le p _
    _ ≤ twinLineSize p * 1 := Nat.mul_le_mul_left _ h1
    _ = twinLineSize p := Nat.mul_one _

/-- `Φ.univBefore (k + 1)` is the disjoint union of `Φ.univBefore k` and `Φ.univBlock ⟨k, hk⟩`. -/
private theorem univBefore_succ_split {n d : Nat} (Φ : BlockQBF n d) {k : Nat} (hk : k < d) :
    Φ.univBefore (k + 1) = Φ.univBefore k ∪ Φ.univBlock ⟨k, hk⟩ ∧
    Disjoint (Φ.univBefore k) (Φ.univBlock ⟨k, hk⟩) := by
  constructor
  · ext v
    simp only [BlockQBF.univBefore, BlockQBF.univBlock, BlockQBF.isUniv, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨hodd, hlt⟩
      by_cases hlt' : (Φ.blockOf v).val < 2 * k
      · exact Or.inl ⟨hodd, hlt'⟩
      · exact Or.inr (by omega)
    · rintro (⟨hodd, hlt⟩ | heq)
      · exact ⟨hodd, by omega⟩
      · exact ⟨by omega, by omega⟩
  · rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    simp only [BlockQBF.univBefore, BlockQBF.univBlock, Finset.mem_filter, Finset.mem_univ,
      true_and] at hv₁ hv₂
    omega

/-- Substituting `partialOn (Φ.univBlock ⟨k, hk⟩) μ` into
`P_i * blockIndicatorPoly F (Φ.univBefore (k + 1)) (overrideOn (Φ.univBlock ⟨k, hk⟩) ν μ)`
cancels the block-`k` universal indicator and leaves `P_i * blockIndicatorPoly F (Φ.univBefore k) ν`. -/
private theorem substTwinPartial_univBlock_cancel {F : Type} [CommRing F] {n d : Nat}
    (Φ : BlockQBF n d) {k : Nat} (hk : k < d) (P_i : TwinPoly F n) (ν μ : Fin n → Bool)
    (hvars : ∀ v ∈ twinPolyVars P_i, (Φ.blockOf v).val ≤ 2 * k) :
    let blk : Fin d := ⟨k, hk⟩
    substTwinPartial (partialOn (Φ.univBlock blk) μ)
      (P_i * blockIndicatorPoly F (Φ.univBefore (k + 1)) (overrideOn (Φ.univBlock blk) ν μ)) =
      P_i * blockIndicatorPoly F (Φ.univBefore k) ν := by
  intro blk
  obtain ⟨hunion, hdisj⟩ := univBefore_succ_split Φ hk
  let U := Φ.univBlock blk
  have hind_split :
      blockIndicatorPoly F (Φ.univBefore (k + 1)) (overrideOn U ν μ) =
        blockIndicatorPoly F (Φ.univBefore k) ν * blockIndicatorPoly F U μ := by
    dsimp only [blockIndicatorPoly]
    rw [hunion, Finset.prod_union hdisj]
    congr 1
    · apply Finset.prod_congr rfl
      intro u hu
      have hnotU : u ∉ U := Finset.disjoint_left.mp hdisj hu
      simp [overrideOn, hnotU]
    · apply Finset.prod_congr rfl
      intro u hu
      change u ∈ U at hu
      simp [overrideOn, hu]
  rw [hind_split, map_mul, map_mul]
  have hP : substTwinPartial (partialOn U μ) P_i = P_i := by
    apply substTwinPartial_eq_self_of_disjoint
    intro v hv
    have hle := hvars v hv
    have hnotU : v ∉ U := by simp only [U, BlockQBF.univBlock, Finset.mem_filter, blk]; omega
    simp [partialOn, hnotU]
  have hprev_ind : substTwinPartial (partialOn U μ) (blockIndicatorPoly F (Φ.univBefore k) ν) =
      blockIndicatorPoly F (Φ.univBefore k) ν := by
    apply substTwinPartial_eq_self_of_disjoint
    intro v hv
    have hnotU : v ∉ U :=
      Finset.disjoint_left.mp hdisj (twinPolyVars_blockIndicatorPoly_subset _ _ hv)
    simp [partialOn, hnotU]
  have hU_ind : substTwinPartial (partialOn U μ) (blockIndicatorPoly F U μ) = 1 := by
    dsimp only [blockIndicatorPoly]
    rw [map_prod]
    apply Finset.prod_eq_one
    intro u hu
    cases hμ : μ u
    · simp only [Bool.false_eq_true, ↓reduceIte, substTwinPartial, MvPolynomial.eval₂Hom_X',
        baseVar_negVar, partialOn, hu, hμ]
      have hnotlt : ¬ ((negVar n u).val < n) := by dsimp only [negVar]; omega
      simp [hnotlt]
    · simp only [↓reduceIte, substTwinPartial, MvPolynomial.eval₂Hom_X',
        baseVar_posVar, partialOn, hu, hμ]
      have hlt : (posVar n u).val < n := u.isLt
      simp [hlt]
  rw [hP, hprev_ind, hU_ind, mul_one]

/-- **Reverse Theorem 3 / Corollary 4 (`pdl_to_qpc`):**
Over any field `F`, any correct `PDL F n n` `L` for a `d`-block QBF `Φ` compiles into
a normal-form `Q-PC(F)` refutation `π : NormalQPCProof F Φ` of size
`≤ (n + 2) * (L.size + 1) ^ d` and existential degree `≤ d * L.deg`. -/
theorem pdl_to_qpc {F : Type} [Field F] {n d : Nat} {Φ : BlockQBF n d}
    {L : PDL F n n} (hL : L.CorrectFor Φ) :
    ∃ π : NormalQPCProof F Φ,
      π.size ≤ (n + 2) * (L.size + 1) ^ d ∧
      π.existDeg ≤ d * L.deg := by
  classical
  let dftRule : TwinPoly F n × (Fin n → Bool) := (0, fun _ => false)
  let rulesAll : List (TwinPoly F n × (Fin n → Bool)) := L.rules ++ [(1, L.defaultOut)]
  have hrulesAll_pos : 0 < rulesAll.length := by
    dsimp only [rulesAll]; rw [List.length_append, List.length_singleton]; omega
  have hrulesAll_sz : (rulesAll.map (fun r => twinLineSize r.1)).sum = L.size := by
    dsimp only [rulesAll, PDL.size]
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have h1 : twinLineSize (1 : TwinPoly F n) = 1 := by
      dsimp only [twinLineSize, twinSize, polySize]
      have hle : ((1 : TwinPoly F n).support).card ≤ 1 := by
        have := polySize_C_le (R := F) (n := 2 * n) (1 : F)
        dsimp only [polySize] at this
        exact this
      omega
    rw [h1]
  have hLsize_pos : 1 ≤ L.size := by dsimp only [PDL.size]; omega
  have hrulesAll_deg : ∀ r ∈ rulesAll, twinDeg r.1 ≤ L.deg := by
    intro r hr
    dsimp only [rulesAll] at hr
    rw [List.mem_append, List.mem_singleton] at hr
    rcases hr with hr₀ | rfl
    · exact le_foldr_max_of_mem (fun x => twinDeg x.1) hr₀
    · simp [twinDeg, polyDeg]
  have hfirst_fire : ∀ (α : Fin n → Bool) (i : Nat), i < rulesAll.length →
      (∀ j : Nat, j < i → evalTwin α (rulesAll.getD j dftRule).1 = 0) →
      evalTwin α (rulesAll.getD i dftRule).1 ≠ 0 →
      L.eval α = (rulesAll.getD i dftRule).2 := by
    intro α i hi hprev hnz
    have hwalk : ∀ (rs : List (TwinPoly F n × (Fin n → Bool))) (j : Nat),
        j < (rs ++ [(1, L.defaultOut)]).length →
        (∀ t : Nat, t < j → evalTwin α ((rs ++ [(1, L.defaultOut)]).getD t dftRule).1 = 0) →
        evalTwin α ((rs ++ [(1, L.defaultOut)]).getD j dftRule).1 ≠ 0 →
        pdlEvalRules α L.defaultOut rs = ((rs ++ [(1, L.defaultOut)]).getD j dftRule).2 := by
      intro rs
      induction rs with
      | nil =>
          intro j hj _ _
          have hj0 : j = 0 := by simp at hj; omega
          subst hj0; rfl
      | cons hd tl ih =>
          intro j hj hpr hnz'
          cases j with
          | zero =>
              dsimp only [pdlEvalRules]
              simp only [List.cons_append, List.getD_cons_zero] at hnz' ⊢
              simp [hnz']
          | succ j' =>
              have h0 : evalTwin α hd.1 = 0 := by
                simpa using hpr 0 (Nat.zero_lt_succ j')
              dsimp only [pdlEvalRules]
              simp only [h0, ne_eq, not_true_eq_false, ↓reduceIte]
              have hj' : j' < (tl ++ [(1, L.defaultOut)]).length := by
                simp only [List.cons_append, List.length_cons] at hj; omega
              exact ih j' hj'
                (fun t ht => by simpa using hpr (t + 1) (by omega))
                (by simpa using hnz')
    exact hwalk L.rules i hi hprev hnz
  let B_sz : Nat → Nat := fun rem => if rem = 0 then 1 else (n + 1) * (L.size + 1) ^ rem
  have hB_step : ∀ rem : Nat, (B_sz rem + n) * L.size ≤ B_sz (rem + 1) := by
    intro rem
    cases rem with
    | zero =>
        change (1 + n) * L.size ≤ (n + 1) * (L.size + 1) ^ 1
        rw [pow_one]; nlinarith
    | succ r =>
        change ((n + 1) * (L.size + 1) ^ (r + 1) + n) * L.size ≤ (n + 1) * (L.size + 1) ^ (r + 2)
        have hpow_ge : L.size ≤ (L.size + 1) ^ (r + 1) := by
          calc L.size ≤ L.size + 1 := Nat.le_succ _
            _ = (L.size + 1) ^ 1 := (pow_one _).symm
            _ ≤ (L.size + 1) ^ (r + 1) :=
              Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ (Nat.zero_le r))
        have hmul_le : n * L.size ≤ (n + 1) * (L.size + 1) ^ (r + 1) :=
          Nat.mul_le_mul (Nat.le_succ n) hpow_ge
        calc ((n + 1) * (L.size + 1) ^ (r + 1) + n) * L.size
            = (n + 1) * (L.size + 1) ^ (r + 1) * L.size + n * L.size := by ring
          _ ≤ (n + 1) * (L.size + 1) ^ (r + 1) * L.size + (n + 1) * (L.size + 1) ^ (r + 1) :=
              Nat.add_le_add_left hmul_le _
          _ = (n + 1) * ((L.size + 1) ^ (r + 1) * (L.size + 1)) := by ring
          _ = (n + 1) * (L.size + 1) ^ (r + 2) := by rw [← pow_succ]
  -- Main downward recursion over `rem = d - k` remaining universal blocks.
  have hrec : ∀ (rem k : Nat), k + rem = d →
      ∀ (prev : List (TwinPoly F n)) (P : TwinPoly F n) (ν : Fin n → Bool),
        (∀ v ∈ twinPolyVars P, Φ.isExist v = true ∧ (Φ.blockOf v).val < 2 * k) →
        (∀ α : Fin n → Bool, (∀ q ∈ prev, evalTwin α q = 0) →
          evalTwin α (P * blockIndicatorPoly F (Φ.univBefore k) ν) ≠ 0 →
          ∀ u ∈ Φ.univBefore k, L.eval α u = ν u) →
        ∃ emit : List (QPCStep F n),
          emit ≠ [] ∧
          qpcStepsValid true Φ prev emit ∧
          (qpcRun prev emit).getD (prev.length + emit.length - 1) 0 =
            P * blockIndicatorPoly F (Φ.univBefore k) ν ∧
          (((qpcRun prev emit).drop prev.length).map twinLineSize).sum ≤
            B_sz rem * twinLineSize P ∧
          (∀ q ∈ (qpcRun prev emit).drop prev.length,
            existDegPoly Φ q ≤ existDegPoly Φ P + rem * L.deg) := by
    intro rem
    induction rem with
    | zero =>
        intro k hk prev P ν _ hcompat
        have hkd : k = d := by omega
        rw [hkd] at hcompat ⊢
        let Q := P * blockIndicatorPoly F (Φ.univBefore d) ν
        have hsem : (QPCStep.semStep Q).Valid true Φ prev := by
          intro α hmat hprev
          by_contra hnz
          have hL_eq : ∀ u ∈ Φ.univBefore d, L.eval α u = ν u := hcompat α hprev hnz
          have hind_nz : evalTwin α (blockIndicatorPoly F (Φ.univBefore d) ν) ≠ 0 := by
            intro h0
            apply hnz
            dsimp only [Q]
            rw [evalTwin_mul, h0, mul_zero]
          rw [evalTwin_blockIndicatorPoly] at hind_nz
          have hα_eq : ∀ u ∈ Φ.univBefore d, α u = ν u := by
            by_contra hnot
            simp only [hnot, ↓reduceIte] at hind_nz
            exact hind_nz rfl
          have hcomb : Φ.combineAssign α (L.eval α) = α := by
            funext v
            dsimp only [BlockQBF.combineAssign]
            by_cases hv : Φ.isUniv v = true
            · have hv_mem : v ∈ Φ.univBefore d := by
                simp only [BlockQBF.univBefore, Finset.mem_filter, Finset.mem_univ, true_and]
                have hodd : (Φ.blockOf v).val % 2 = 1 := of_decide_eq_true hv
                have hlt : (Φ.blockOf v).val < 2 * d + 1 := (Φ.blockOf v).isLt
                exact ⟨hv, by omega⟩
              have hvex : Φ.isExist v = false := by
                have := Φ.isExist_eq_not_isUniv v; rw [hv] at this; exact this
              simp only [hvex, Bool.false_eq_true, ↓reduceIte]
              rw [hL_eq v hv_mem, hα_eq v hv_mem]
            · have hvex : Φ.isExist v = true := by
                have := Φ.isExist_eq_not_isUniv v
                cases huv : Φ.isUniv v <;> simp_all
              simp [hvex]
          have hwin := hL.wins α
          rw [hcomb, hmat] at hwin
          cases hwin
        refine ⟨[.semStep Q], List.cons_ne_nil _ _, ⟨hsem, trivial⟩, ?_, ?_, ?_⟩
        · simp [qpcRun, QPCStep.line, List.getD_eq_getElem?_getD, Q]
        · simp only [qpcRun, QPCStep.line, List.drop_left, List.map_singleton,
            List.sum_singleton, B_sz, ↓reduceIte, one_mul]
          exact twinLineSize_mul_indicator_le P _ _
        · intro q hq
          simp only [qpcRun, QPCStep.line, List.drop_left, List.mem_singleton] at hq
          subst hq
          rw [Nat.zero_mul, Nat.add_zero]
          have huniv : ∀ v ∈ twinPolyVars (blockIndicatorPoly F (Φ.univBefore d) ν),
              Φ.isExist v = false := by
            intro v hv
            have hv_u := twinPolyVars_blockIndicatorPoly_subset _ _ hv
            have h1 : Φ.isUniv v = true := (Finset.mem_filter.mp hv_u).2.1
            have h2 := Φ.isExist_eq_not_isUniv v
            rw [h1] at h2; exact h2
          exact le_trans (existDegPoly_mul_le Φ P _)
            (by rw [existDegPoly_eq_zero_of_univ Φ huniv, Nat.add_zero])
    | succ rem' ih =>
        intro k hk prev P ν hPvars hcompat
        have hk_lt : k < d := by omega
        let blk : Fin d := ⟨k, hk_lt⟩
        let U : Finset (Fin n) := Φ.univBlock blk
        let us : List (Fin n) := (List.finRange n).filter (fun v => decide (v ∈ U))
        have hus_nd : us.Nodup := (List.nodup_finRange n).filter _
        have hus_fin : us.toFinset = U := by
          ext v
          simp [us]
        have hus_len : us.length ≤ n := by
          have hcard : us.toFinset.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
          rw [List.toFinset_card_of_nodup hus_nd, Finset.card_univ, Fintype.card_fin] at hcard
          exact hcard
        have hus_blk : ∀ u ∈ us, (Φ.blockOf u).val = 2 * k + 1 := by
          intro u hu
          have hu' : u ∈ U := of_decide_eq_true (List.mem_filter.mp hu).2
          exact (Finset.mem_filter.mp hu').2
        have hus_univ : ∀ u ∈ us, Φ.isUniv u = true := by
          intro u hu
          have hb := hus_blk u hu
          dsimp only [BlockQBF.isUniv]; simp [hb]
        have hus_desc : ∀ i j : Nat, (hi : i < us.length) → (hj : j < us.length) → i ≤ j →
            (Φ.blockOf us[j]).val ≤ (Φ.blockOf us[i]).val := by
          intro i j hi hj _
          rw [hus_blk _ (List.getElem_mem hi), hus_blk _ (List.getElem_mem hj)]
        -- Inner induction over rule prefixes `0 .. t` of `rulesAll`.
        have hloop : ∀ t : Nat, t ≤ rulesAll.length →
            ∃ emit : List (QPCStep F n),
              qpcStepsValid true Φ prev emit ∧
              (∀ j : Nat, j < t →
                P * projExistBlock Φ k (rulesAll.getD j dftRule).1 *
                  blockIndicatorPoly F (Φ.univBefore k) ν ∈ qpcRun prev emit) ∧
              (0 < t → emit ≠ [] ∧
                (qpcRun prev emit).getD (prev.length + emit.length - 1) 0 =
                  P * projExistBlock Φ k (rulesAll.getD (t - 1) dftRule).1 *
                    blockIndicatorPoly F (Φ.univBefore k) ν) ∧
              (((qpcRun prev emit).drop prev.length).map twinLineSize).sum ≤
                (B_sz rem' + n) * twinLineSize P *
                  ((rulesAll.take t).map (fun r => twinLineSize r.1)).sum ∧
              (∀ q ∈ (qpcRun prev emit).drop prev.length,
                existDegPoly Φ q ≤ existDegPoly Φ P + (rem' + 1) * L.deg) := by
          intro t
          induction t with
          | zero =>
              intro _
              exact ⟨[], trivial, fun _ hj => (Nat.not_lt_zero _ hj).elim,
                fun h => (Nat.lt_irrefl 0 h).elim, by simp [qpcRun], by simp [qpcRun]⟩
          | succ t' iht =>
              intro ht_le
              obtain ⟨emit0, hval0, hmem0, _, hsz0, hdeg0⟩ := iht (by omega)
              let acc0 := qpcRun prev emit0
              let r_t := rulesAll.getD t' dftRule
              have hrt_mem : r_t ∈ rulesAll := by
                dsimp only [r_t]
                rw [List.getD_eq_getElem?_getD,
                  List.getElem?_eq_getElem (by omega : t' < rulesAll.length)]
                exact List.getElem_mem _
              let q_t := projExistBlock Φ k r_t.1
              let P_t := P * q_t
              let ν_t := overrideOn U ν r_t.2
              have hPt_vars : ∀ v ∈ twinPolyVars P_t,
                  Φ.isExist v = true ∧ (Φ.blockOf v).val < 2 * (k + 1) := by
                intro v hv; rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
                rcases Finset.mem_union.mp (MvPolynomial.vars_mul P q_t hw) with hP_w | hq_w
                · have hvP := hPvars _ (Finset.mem_image_of_mem _ hP_w); exact ⟨hvP.1, by omega⟩
                · have hvq := twinPolyVars_projExistBlock Φ k r_t.1 _
                    (Finset.mem_image_of_mem _ hq_w)
                  exact ⟨hvq.1, by omega⟩
              have hPt_compat : ∀ α : Fin n → Bool, (∀ q ∈ acc0, evalTwin α q = 0) →
                  evalTwin α (P_t * blockIndicatorPoly F (Φ.univBefore (k + 1)) ν_t) ≠ 0 →
                  ∀ u ∈ Φ.univBefore (k + 1), L.eval α u = ν_t u := by
                intro α hacc0 hnz u hu
                obtain ⟨hunion, hdisj⟩ := univBefore_succ_split Φ hk_lt
                change Φ.univBefore (k + 1) = Φ.univBefore k ∪ U at hunion
                change Disjoint (Φ.univBefore k) U at hdisj
                have hind_eval : evalTwin α (blockIndicatorPoly F (Φ.univBefore (k + 1)) ν_t) =
                    evalTwin α (blockIndicatorPoly F (Φ.univBefore k) ν) *
                      evalTwin α (blockIndicatorPoly F U r_t.2) := by
                  rw [evalTwin_blockIndicatorPoly, evalTwin_blockIndicatorPoly,
                    evalTwin_blockIndicatorPoly, hunion]
                  have hiff : (∀ x ∈ Φ.univBefore k ∪ U, α x = ν_t x) ↔
                      ((∀ x ∈ Φ.univBefore k, α x = ν x) ∧ (∀ x ∈ U, α x = r_t.2 x)) := by
                    constructor
                    · intro hall; refine ⟨fun x hx => ?_, fun x hx => ?_⟩
                      · have hnotU : x ∉ U := Finset.disjoint_left.mp hdisj hx
                        simpa [ν_t, overrideOn, hnotU] using hall x (Finset.mem_union_left _ hx)
                      · simpa [ν_t, overrideOn, hx] using hall x (Finset.mem_union_right _ hx)
                    · rintro ⟨h1, h2⟩ x hx; rcases Finset.mem_union.mp hx with hx1 | hx2
                      · have hnotU : x ∉ U := Finset.disjoint_left.mp hdisj hx1
                        simp [ν_t, overrideOn, hnotU, h1 x hx1]
                      · simp [ν_t, overrideOn, hx2, h2 x hx2]
                  by_cases hB : ∀ x ∈ Φ.univBefore k, α x = ν x
                  · by_cases hC : ∀ x ∈ U, α x = r_t.2 x
                    · have hA := hiff.mpr ⟨hB, hC⟩
                      simp only [eq_true hA, eq_true hB, eq_true hC, ↓reduceIte, mul_one]
                    · have hA : ¬ ∀ x ∈ Φ.univBefore k ∪ U, α x = ν_t x := fun h => hC (hiff.mp h).2
                      simp only [eq_false hA, eq_true hB, eq_false hC, ↓reduceIte, mul_zero]
                  · have hA : ¬ ∀ x ∈ Φ.univBefore k ∪ U, α x = ν_t x := fun h => hB (hiff.mp h).1
                    simp only [eq_false hA, eq_false hB, ↓reduceIte, zero_mul]
                have hPδ_nz : evalTwin α (P * blockIndicatorPoly F (Φ.univBefore k) ν) ≠ 0 := by
                  intro h0; apply hnz; dsimp only [P_t]; rw [evalTwin_mul, evalTwin_mul, hind_eval]
                  have h1 : evalTwin α P * evalTwin α (blockIndicatorPoly F (Φ.univBefore k) ν) = 0 := by
                    simpa [evalTwin_mul] using h0
                  have hre : evalTwin α P * evalTwin α q_t *
                      (evalTwin α (blockIndicatorPoly F (Φ.univBefore k) ν) *
                        evalTwin α (blockIndicatorPoly F U r_t.2)) =
                      (evalTwin α P * evalTwin α (blockIndicatorPoly F (Φ.univBefore k) ν)) *
                        (evalTwin α q_t * evalTwin α (blockIndicatorPoly F U r_t.2)) := by ring
                  rw [hre, h1, zero_mul]
                have hqt_nz : evalTwin α q_t ≠ 0 := fun h0 =>
                  hnz (by dsimp only [P_t]; rw [evalTwin_mul, evalTwin_mul, h0, mul_zero, zero_mul])
                rw [hunion, Finset.mem_union] at hu
                rcases hu with hu_prev | hu_U
                · have hnotU : u ∉ U := Finset.disjoint_left.mp hdisj hu_prev
                  simpa [ν_t, overrideOn, hnotU] using
                    hcompat α (fun q hq => hacc0 q (mem_qpcRun_of_mem_prev emit0 hq)) hPδ_nz u hu_prev
                · let α' := overrideAssign α (zeroAfterExistBlock Φ k)
                  have hprev_zero : ∀ j : Nat, j < t' → evalTwin α' (rulesAll.getD j dftRule).1 = 0 := by
                    intro j hj; have h0 := hacc0 _ (hmem0 j hj); rw [evalTwin_mul, evalTwin_mul] at h0
                    have hprod0 : evalTwin α (P * blockIndicatorPoly F (Φ.univBefore k) ν) *
                        evalTwin α (projExistBlock Φ k (rulesAll.getD j dftRule).1) = 0 := by
                      rw [evalTwin_mul]
                      have hre : evalTwin α P * evalTwin α (blockIndicatorPoly F (Φ.univBefore k) ν) *
                          evalTwin α (projExistBlock Φ k (rulesAll.getD j dftRule).1) =
                          evalTwin α P * evalTwin α (projExistBlock Φ k (rulesAll.getD j dftRule).1) *
                            evalTwin α (blockIndicatorPoly F (Φ.univBefore k) ν) := by ring
                      rw [hre]; exact h0
                    simpa [projExistBlock, evalTwin_substTwinPartial, α'] using
                      (mul_eq_zero.mp hprod0).resolve_left hPδ_nz
                  have ht_nz' : evalTwin α' (rulesAll.getD t' dftRule).1 ≠ 0 := by
                    simpa [q_t, r_t, projExistBlock, evalTwin_substTwinPartial, α'] using hqt_nz
                  have hLα' := hfirst_fire α' t' (by omega) hprev_zero ht_nz'
                  have hu_blk : (Φ.blockOf u).val = 2 * k + 1 := (Finset.mem_filter.mp hu_U).2
                  have hu_univ : Φ.isUniv u = true := by dsimp only [BlockQBF.isUniv]; simp [hu_blk]
                  have hcausal := hL.causal α α' u hu_univ (fun x hx hlt => by
                    dsimp only [α', overrideAssign, zeroAfterExistBlock]
                    have heven : (Φ.blockOf x).val % 2 = 0 := of_decide_eq_true hx
                    have hle2k : (Φ.blockOf x).val ≤ 2 * k := by omega
                    simp [hx, hle2k])
                  rw [hcausal, hLα']
                  simp [ν_t, overrideOn, hu_U, r_t, List.getD_eq_getElem?_getD]
              obtain ⟨emit_r, hemr_ne, hemr_val, hemr_last, hemr_sz, hemr_deg⟩ :=
                ih (k + 1) (by omega) acc0 P_t ν_t hPt_vars hPt_compat
              let acc1 := qpcRun acc0 emit_r
              have hacc1_pos : 0 < acc1.length := by
                dsimp only [acc1]; rw [qpcRun_length]; have := List.length_pos_of_ne_nil hemr_ne; omega
              let startIdx := acc1.length - 1
              have hstart_lt : startIdx < acc1.length := by omega
              have hstart_eq : acc1.getD startIdx 0 = P_t * blockIndicatorPoly F (Φ.univBefore (k + 1)) ν_t := by
                have hidx_eq : startIdx = acc0.length + emit_r.length - 1 := by
                  dsimp only [startIdx, acc1]; rw [qpcRun_length]
                rw [hidx_eq]; exact hemr_last
              have hright_Q : ∀ v ∈ twinPolyVars (acc1.getD startIdx 0), (Φ.blockOf v).val ≤ 2 * k ∨ v ∈ us := by
                intro v hv; rw [hstart_eq] at hv; rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
                rcases Finset.mem_union.mp (MvPolynomial.vars_mul P_t _ hw) with hP_w | hind_w
                · left; have h1 := hPt_vars _ (Finset.mem_image_of_mem _ hP_w)
                  have heven : (Φ.blockOf (baseVar n w)).val % 2 = 0 := of_decide_eq_true h1.1; omega
                · have hv_mem := twinPolyVars_blockIndicatorPoly_subset _ _ (Finset.mem_image_of_mem _ hind_w)
                  obtain ⟨hunion, _⟩ := univBefore_succ_split Φ hk_lt; rw [hunion, Finset.mem_union] at hv_mem
                  rcases hv_mem with hprev_v | hU_v
                  · left; have hlt := (Finset.mem_filter.mp hprev_v).2.2; omega
                  · right; change baseVar n w ∈ U at hU_v; rw [← hus_fin, List.mem_toFinset] at hU_v; exact hU_v
              let ss_u := emitUnivRedList (F := F) startIdx r_t.2 us
              have hspec_u := emitUnivRedList_spec (F := F) Φ r_t.2 (2 * k) us acc1 startIdx
                hstart_lt (Or.inl rfl) hus_univ hright_Q hus_desc (fun u hu => by rw [hus_blk u hu]; omega) hus_nd
              have hfinal_line : (qpcRun acc1 ss_u).getD (if us = [] then startIdx else acc1.length + us.length - 1) 0 =
                  P_t * blockIndicatorPoly F (Φ.univBefore k) ν := by
                rw [hspec_u.2.1, hstart_eq, hus_fin]
                exact substTwinPartial_univBlock_cancel Φ hk_lt P_t ν r_t.2 fun v hv => by
                  have h1 := hPt_vars v hv; have heven : (Φ.blockOf v).val % 2 = 0 := of_decide_eq_true h1.1; omega
              let step_t := emit_r ++ ss_u
              let acc2 := qpcRun acc0 step_t
              have hacc2_eq : acc2 = qpcRun acc1 ss_u := qpcRun_append acc0 emit_r ss_u
              have hstep_ne : step_t ≠ [] := fun h => hemr_ne (List.append_eq_nil_iff.mp h).1
              have hlast_idx_eq : (if us = [] then startIdx else acc1.length + us.length - 1) =
                  acc0.length + step_t.length - 1 := by
                dsimp only [startIdx, acc1, step_t, ss_u]
                rw [qpcRun_length, List.length_append, emitUnivRedList_length]
                split_ifs with hus0
                · rw [hus0]; simp
                · omega
              have hacc2_last : acc2.getD (acc0.length + step_t.length - 1) 0 =
                  P_t * blockIndicatorPoly F (Φ.univBefore k) ν := by
                rw [hacc2_eq, ← hlast_idx_eq]; exact hfinal_line
              have hPt_sz : twinLineSize P_t ≤ twinLineSize P * twinLineSize r_t.1 :=
                le_trans (twinLineSize_mul_le P q_t)
                  (Nat.mul_le_mul_left _ (max_le_max_left 1 (twinSize_substTwinPartial_le _ r_t.1)))
              have hPt_deg : existDegPoly Φ P_t ≤ existDegPoly Φ P + L.deg :=
                le_trans (existDegPoly_mul_le Φ P q_t)
                  (Nat.add_le_add_left (le_trans (existDegPoly_le_twinDeg Φ q_t)
                    (le_trans (twinDeg_substTwinPartial_le _ r_t.1) (hrulesAll_deg r_t hrt_mem))) _)
              have hdrop_tot : (qpcRun prev (emit0 ++ step_t)).drop prev.length =
                  acc0.drop prev.length ++ (acc1.drop acc0.length ++ acc2.drop acc1.length) := by
                rw [qpcRun_drop_append prev emit0 step_t]
                change acc0.drop prev.length ++ (qpcRun acc0 (emit_r ++ ss_u)).drop acc0.length = _
                rw [qpcRun_drop_append acc0 emit_r ss_u, ← hacc2_eq]
              refine ⟨emit0 ++ step_t, ?_, ?_, ?_, ?_, ?_⟩
              · rw [qpcStepsValid_append, qpcStepsValid_append]; exact ⟨hval0, hemr_val, hspec_u.1⟩
              · intro j hj; rw [qpcRun_append]
                by_cases hjt : j < t'
                · exact mem_qpcRun_of_mem_prev step_t (hmem0 j hjt)
                · have hjeq : j = t' := by omega
                  subst hjeq
                  have hlt : acc0.length + step_t.length - 1 < acc2.length := by
                    have hlen2 : acc2.length = acc0.length + step_t.length := qpcRun_length acc0 step_t
                    have hpos : 0 < step_t.length := List.length_pos_of_ne_nil hstep_ne; omega
                  change P * projExistBlock Φ k r_t.1 * blockIndicatorPoly F (Φ.univBefore k) ν ∈ acc2
                  rw [← hacc2_last]
                  have hget : acc2.getD (acc0.length + step_t.length - 1) 0 =
                      acc2[acc0.length + step_t.length - 1]'hlt := by
                    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
                  rw [hget]; exact List.getElem_mem hlt
              · intro _; refine ⟨fun h => hstep_ne (List.append_eq_nil_iff.mp h).2, ?_⟩
                rw [qpcRun_append]
                have hidx : prev.length + (emit0 ++ step_t).length - 1 = acc0.length + step_t.length - 1 := by
                  have hlen0 : acc0.length = prev.length + emit0.length := qpcRun_length prev emit0
                  rw [List.length_append]; omega
                rw [hidx, Nat.add_sub_cancel]; exact hacc2_last
              · rw [hdrop_tot, List.map_append, List.map_append, List.sum_append, List.sum_append]
                have hsu_sz : ((acc2.drop acc1.length).map twinLineSize).sum ≤ n * twinLineSize P_t := by
                  have hlen_u : (acc2.drop acc1.length).length ≤ n := by
                    rw [hacc2_eq, List.length_drop, qpcRun_length]
                    dsimp only [ss_u]; rw [emitUnivRedList_length]; omega
                  have hbd : ∀ x ∈ (acc2.drop acc1.length).map twinLineSize, x ≤ twinLineSize P_t := fun x hx => by
                    rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩; rw [hacc2_eq] at hq
                    have h1 := (hspec_u.2.2 q hq).1; rw [hstart_eq] at h1
                    exact le_trans h1 (twinLineSize_mul_indicator_le P_t _ _)
                  calc ((acc2.drop acc1.length).map twinLineSize).sum
                      ≤ ((acc2.drop acc1.length).map twinLineSize).length * twinLineSize P_t := by
                        simpa [smul_eq_mul] using List.sum_le_length_nsmul _ _ hbd
                    _ = (acc2.drop acc1.length).length * twinLineSize P_t := by rw [List.length_map]
                    _ ≤ n * twinLineSize P_t := Nat.mul_le_mul_right _ hlen_u
                have htake_succ : ((rulesAll.take (t' + 1)).map (fun r => twinLineSize r.1)).sum =
                    ((rulesAll.take t').map (fun r => twinLineSize r.1)).sum + twinLineSize r_t.1 := by
                  have ht_lt : t' < rulesAll.length := by omega
                  rw [List.take_succ_eq_append_getElem ht_lt, List.map_append, List.sum_append,
                    List.map_singleton, List.sum_singleton]
                  dsimp only [r_t]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht_lt]
                rw [htake_succ, Nat.mul_add]
                have hstep_sum : ((acc1.drop acc0.length).map twinLineSize).sum +
                    ((acc2.drop acc1.length).map twinLineSize).sum ≤
                      (B_sz rem' + n) * twinLineSize P * twinLineSize r_t.1 := by
                  calc ((acc1.drop acc0.length).map twinLineSize).sum +
                        ((acc2.drop acc1.length).map twinLineSize).sum
                      ≤ B_sz rem' * twinLineSize P_t + n * twinLineSize P_t := Nat.add_le_add hemr_sz hsu_sz
                    _ = (B_sz rem' + n) * twinLineSize P_t := by ring
                    _ ≤ (B_sz rem' + n) * (twinLineSize P * twinLineSize r_t.1) := Nat.mul_le_mul_left _ hPt_sz
                    _ = (B_sz rem' + n) * twinLineSize P * twinLineSize r_t.1 := by ring
                exact Nat.add_le_add hsz0 hstep_sum
              · intro q hq; rw [hdrop_tot, List.mem_append, List.mem_append] at hq
                rcases hq with hq0 | hq1 | hq2
                · exact hdeg0 q hq0
                · calc existDegPoly Φ q ≤ existDegPoly Φ P_t + rem' * L.deg := hemr_deg q hq1
                    _ ≤ (existDegPoly Φ P + L.deg) + rem' * L.deg := Nat.add_le_add_right hPt_deg _
                    _ = existDegPoly Φ P + (rem' + 1) * L.deg := by ring
                · rw [hacc2_eq] at hq2; have h1 := (hspec_u.2.2 q hq2).2; rw [hstart_eq] at h1
                  have huniv : ∀ v ∈ twinPolyVars (blockIndicatorPoly F (Φ.univBefore (k + 1)) ν_t),
                      Φ.isExist v = false := fun v hv => by
                    have hu1 : Φ.isUniv v = true :=
                      (Finset.mem_filter.mp (twinPolyVars_blockIndicatorPoly_subset _ _ hv)).2.1
                    have hu2 := Φ.isExist_eq_not_isUniv v; rwa [hu1] at hu2
                  have h2 : existDegPoly Φ (P_t * blockIndicatorPoly F (Φ.univBefore (k + 1)) ν_t) ≤
                      existDegPoly Φ P_t :=
                    le_trans (existDegPoly_mul_le Φ P_t _)
                      (by rw [existDegPoly_eq_zero_of_univ Φ huniv, Nat.add_zero])
                  calc existDegPoly Φ q ≤ existDegPoly Φ P_t := le_trans h1 h2
                    _ ≤ existDegPoly Φ P + L.deg := hPt_deg
                    _ ≤ existDegPoly Φ P + (rem' + 1) * L.deg := by nlinarith
        obtain ⟨emit, hval, _, hlast_all, hsz_all, hdeg_all⟩ := hloop rulesAll.length (le_refl _)
        obtain ⟨hne, hlast⟩ := hlast_all hrulesAll_pos
        have hlast_rule : (rulesAll.getD (rulesAll.length - 1) dftRule).1 = 1 := by
          dsimp only [rulesAll]
          have hlen : (L.rules ++ [(1, L.defaultOut)]).length - 1 = L.rules.length := by
            rw [List.length_append, List.length_singleton]; omega
          rw [hlen]; simp [List.getD_eq_getElem?_getD]
        have hproj1 : projExistBlock (F := F) Φ k 1 = 1 := map_one _
        rw [hlast_rule, hproj1, mul_one] at hlast
        have hsz_bound : (((qpcRun prev emit).drop prev.length).map twinLineSize).sum ≤
            B_sz (rem' + 1) * twinLineSize P := by
          rw [List.take_length, hrulesAll_sz] at hsz_all
          calc (((qpcRun prev emit).drop prev.length).map twinLineSize).sum
              ≤ (B_sz rem' + n) * twinLineSize P * L.size := hsz_all
            _ = (B_sz rem' + n) * L.size * twinLineSize P := by ring
            _ ≤ B_sz (rem' + 1) * twinLineSize P := Nat.mul_le_mul_right _ (hB_step rem')
        exact ⟨emit, hne, hval, hlast, hsz_bound, hdeg_all⟩
  obtain ⟨emit, hne, hval, hlast, hsz, hdeg⟩ := hrec d 0 (Nat.zero_add d) [] 1 (fun _ => false)
    (fun v hv => by rcases Finset.mem_image.mp hv with ⟨w, hw, _⟩; simp at hw)
    (fun α _ _ u hu => by simp [BlockQBF.univBefore] at hu)
  have hind0 : blockIndicatorPoly F (Φ.univBefore 0) (fun _ => false) = 1 := by
    have huniv0 : Φ.univBefore 0 = ∅ := by ext v; simp [BlockQBF.univBefore]
    rw [huniv0]; simp [blockIndicatorPoly]
  rw [hind0, mul_one, List.length_nil, Nat.zero_add] at hlast
  have h1_sz : twinLineSize (1 : TwinPoly F n) = 1 := by
    dsimp only [twinLineSize, twinSize, polySize]
    have hle : ((1 : TwinPoly F n).support).card ≤ 1 := polySize_C_le (R := F) (n := 2 * n) (1 : F)
    omega
  have h1_deg : existDegPoly Φ (1 : TwinPoly F n) = 0 :=
    existDegPoly_eq_zero_of_univ Φ fun v hv => by rcases Finset.mem_image.mp hv with ⟨w, hw, _⟩; simp at hw
  refine ⟨{ steps := emit, valid := hval, nonempty := hne, last_one := hlast }, ?_, ?_⟩
  · dsimp only [NormalQPCProof.size, NormalQPCProof.lines]
    simp only [List.length_nil, List.drop_zero, h1_sz, mul_one] at hsz
    have hBd : B_sz d ≤ (n + 2) * (L.size + 1) ^ d := by
      dsimp only [B_sz]; split_ifs with hd0
      · subst hd0; simp
      · exact Nat.mul_le_mul_right _ (by omega)
    exact le_trans hsz hBd
  · dsimp only [NormalQPCProof.existDeg, NormalQPCProof.lines]
    simp only [List.length_nil, List.drop_zero, h1_deg, Nat.zero_add] at hdeg
    exact foldr_max_le_of_forall (existDegPoly Φ) hdeg

/-- **BHKS Theorem 3 / Corollary 4 (`qpc_equiv_pdl`):**
Over any field `F` and any `BlockQBF n d`, `Q-PC(F)` refutations and correct `PDL F n n`
countermodels are constructively polynomially equivalent for bounded alternation depth `d`:
1. Every `Q-PC(F)` refutation `π` yields a correct `PDL` of size
   `≤ (((n + 3) * (π.size + 1) ^ 3) ^ 2 + 1) ^ d` and degree `≤ d * π.existDeg`;
2. Every correct `PDL` `L` yields a normal-form `Q-PC(F)` refutation of size
   `≤ (n + 2) * (L.size + 1) ^ d` and existential degree `≤ d * L.deg`. -/
theorem qpc_equiv_pdl {F : Type} [Field F] {n d : Nat} (Φ : BlockQBF n d) :
    (∀ π : QPCProof F Φ, ∃ L : PDL F n n,
      L.CorrectFor Φ ∧
      L.size ≤ (((n + 3) * (π.size + 1) ^ 3) ^ 2 + 1) ^ d ∧
      L.deg ≤ d * π.existDeg) ∧
    (∀ L : PDL F n n, L.CorrectFor Φ → ∃ π : NormalQPCProof F Φ,
      π.size ≤ (n + 2) * (L.size + 1) ^ d ∧
      π.existDeg ≤ d * L.deg) :=
  ⟨fun π => qpc_to_pdl π, fun _ hL => pdl_to_qpc hL⟩

end PNP.BHKS24QBFPolyCalculusPDL



