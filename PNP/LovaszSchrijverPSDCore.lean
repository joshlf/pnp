/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SheraliAdamsCore
import PNP.SumOfSquaresCoreAndDuality
import PNP.SoSAndSheraliAdamsAtlas
import PNP.ChvatalGomoryRankCore

/-!
# Dynamic Semidefinite Lovász–Schrijver (`LS₊`) Lift-and-Project Proof System

This module formalizes the dynamic semidefinite Lovász–Schrijver lift-and-project proof system
`LS₊` (`N_+^r`, Lovász & Schrijver 1991) over exact rational multilinear polynomials `QMLPoly n`
(`ℚ` modulo `x_i^2 = x_i`), together with unconditional soundness, linear `LS` simulation,
degree-`2` Sum-of-Squares correspondence, general `r`-round embedding into `SoS`, and `n`-round
`0/1` polytope completeness:

1. **Affine Forms & Exact Rational Sum-of-Squares Quadratic Cuts (`AffineForm`, `sqCutMod01`):**
   - Represents affine linear forms `a_0 + ∑_{i : Fin n} a_i x_i` over `ℚ` and reduces squared
     forms `(a_0 + ∑_i a_i x_i)^2` modulo `x_i^2 = x_i` into multilinear `QMLPoly n` cuts
     `sqCutMod01 a`, proving non-negativity of arbitrary `ℚ_{≥ 0}` conic combinations on `{0, 1}^n`
     (`eval_sosCut_nonneg`).
   - Provides linear-form evaluation on fractional points `x : Fin n → ℚ` (`evalPointQ`) and
     bridges `CPLineq n` (`ChvatalGomoryRankCore`) and `Clause n` into degree-`≤ 1` `QMLPoly n`.

2. **Dynamic `LS₊` Derivations (`LSPlusStep`, `LSPlusProof`, `LSPlusCNFProof`):**
   - Models sequential dynamic lift-and-project derivations over linear axiom systems `axioms`
     (`p.maxDeg ≤ 1`) and hypercube box constraints `x_v ≥ 0`, `1 - x_v ≥ 0`, `1 ≥ 0`:
     each round multiplies previously derived linear (`degBound ≤ 1`) inequalities by `x_v` or
     `1 - x_v` modulo `x_v^2 = x_v`, adds conic combinations of exact `ℚ` squares `c · q^2`
     (`c ≥ 0`, `q.maxDeg ≤ 1`), and projects back to `degBound = 1` once quadratic cross-terms
     cancel (`semDeg ≤ 1`).
   - Proves unconditional soundness (`lsPlusProof_sound`, `lsPlusCNF_sound`,
     `lsPlusCNF_sound_unSatWord`).

3. **Simulations & Exact Degree-`2` `SoS` Correspondence:**
   - Embeds every `r`-round `LSProof` (`SheraliAdamsCore`) step-for-step into `LSPlusCNFProof`
     preserving exact round count and step count (`ls_simulates_in_lsPlus`).
   - Establishes exact round-`1` equivalence with degree-`2` bilinear Sum-of-Squares
     (`lsPlus_round1_iff_deg2_sos`), embeds degree-`2` `SoSProof` into `1`-round `LS₊`
     (`deg2_sosProof_to_lsPlus_round1`), and embeds any `r`-round `LSPlusCNFProof` into a
     `SoSProof` of degree at most `2 * r + 2` (`lsPlus_embeds_in_sos`).

4. **`n`-Round `0/1` Completeness (`lsPlus_complete_in_n_rounds`):**
   - Proves by inductive variable elimination over `{0, 1}^n` that every finite system of linear
     inequalities (and every unsatisfiable `CNF n` or empty-integer-hull `PolySystem n`) admits an
     `LS₊` refutation in at most `n` rounds.

## Literature & Prior-Art Attribution

- László Lovász and Alexander Schrijver (1991), *Cones of matrices and set-functions and 0–1
  optimization*, SIAM J. Optim. 1(2), 166–190.
- Dima Grigoriev, Edward A. Hirsch, and Dmitrii V. Pasechnik (2002), *Complexity of
  semi-algebraic proofs*, Moscow Math. J. 2(4), 647–679.
- Joshua Buresh-Oppenheim, Nicola Galesi, Shlomo Hoory, Avner Magen, and Toniann Pitassi (2006),
  *Rank bounds and integrality gaps for cutting planes procedures*, Theory of Computing 2(4), 65–90.
- Related Lean 4 formalizations: `cslib-community/cslib-frontier`
  (`CslibFrontier/Foundations/Combinatorics/SimpleGraph/LovaszTheta.lean` for graph-theoretic
  Lovász `ϑ(G)`, and `Logics/Propositional/Algebraic/SumOfSquares/*` for static degree-`2` `SoS`)
  and `open-goat/pequalnp-proofs` (`Defs/SearchSoS.lean`); the present development extends these
  static foundations to dynamic multi-round semidefinite `LS₊` derivations over exact `ℚ` cuts.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.LovaszSchrijverPSDCore

open Classical
open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.OptimalProofSystems
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.SheraliAdamsCore
open PNP.SumOfSquaresCoreAndDuality
open PNP.SoSAndSheraliAdamsAtlas (qmlPoly_equiv_of_forall_eval qmlBool)
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons)
open PNP.ChvatalGomoryRankCore (PolySystem InUnitCube FracSol IntSol cpHoldsQ cpLhsQ
  assignToRat cpHoldsQ_assignToRat_iff cnfToPolySystem cnfToPolySystem_intSol_iff
  cnf_unsat_iff_no_intSol)

/-! ## Section 1: Affine Forms, `sqCutMod01`, Semantic Degree, & Linear Bridges -/

/-- Rational affine form `const + ∑_{i : Fin n} coeff i * x_i` over `n` Boolean variables. -/
structure AffineForm (n : Nat) where
  -- Constant offset `a_0`.
  const : ℚ
  -- Linear variable coefficients `a_i`.
  coeff : Fin n → ℚ

/-- Evaluate an `AffineForm n` on a Boolean assignment `a : Assignment n`. -/
def AffineForm.evalQ {n : Nat} (f : AffineForm n) (a : Assignment n) : ℚ :=
  f.const + ratSum (List.finRange n) (fun i => if a i then f.coeff i else 0)

/-- Evaluate an `AffineForm n` on a fractional point `x : Fin n → ℚ`. -/
def AffineForm.evalPoint {n : Nat} (f : AffineForm n) (x : Fin n → ℚ) : ℚ :=
  f.const + ratSum (List.finRange n) (fun i => f.coeff i * x i)

/-- Convert an `AffineForm n` into a degree-`≤ 1` `QMLPoly n`. -/
def AffineForm.toQMLPoly {n : Nat} (f : AffineForm n) : QMLPoly n :=
  (QMLPoly.const n f.const).add
    ((List.finRange n).foldr (fun i acc => ((QMLPoly.var i).scale (f.coeff i)).add acc)
      (QMLPoly.zero n))

/-- Extract the linear part (`const` and variable coefficients) of a `QMLPoly n`. -/
def AffineForm.ofQMLPoly {n : Nat} (p : QMLPoly n) : AffineForm n where
  const := p.coeff (Monomial.one n)
  coeff i := p.coeff (Monomial.var i)

/-- `QMLPoly.var i` evaluates to `1` if `a i` is true and `0` otherwise. -/
@[simp] theorem qmlPoly_evalQ_var_eq {n : Nat} (i : Fin n) (a : Assignment n) :
    (QMLPoly.var i).evalQ a = if a i then 1 else 0 := by
  simp [QMLPoly.var, QMLPoly.evalQ, ratSum, monoEvalQ, Monomial.eval, Monomial.var]

/-- `QMLPoly.var i` has syntactic degree at most `1`. -/
theorem qmlPoly_maxDeg_var_le {n : Nat} (i : Fin n) : (QMLPoly.var i).maxDeg ≤ 1 := by
  rw [QMLPoly.maxDeg_le_iff]
  intro mc hmem _
  simp only [QMLPoly.var, List.mem_singleton] at hmem
  subst hmem
  exact le_rfl

/-- `QMLPoly.zero n` has syntactic degree `0`. -/
@[simp] theorem qmlPoly_maxDeg_zero {n : Nat} : (QMLPoly.zero n).maxDeg = 0 := by
  simp [QMLPoly.maxDeg, QMLPoly.zero]

/-- Evaluating `f.toQMLPoly` on a Boolean assignment agrees with `f.evalQ a`. -/
theorem AffineForm.toQMLPoly_evalQ {n : Nat} (f : AffineForm n) (a : Assignment n) :
    f.toQMLPoly.evalQ a = f.evalQ a := by
  dsimp only [AffineForm.toQMLPoly, AffineForm.evalQ]
  rw [QMLPoly.evalQ_add, QMLPoly.evalQ_const]
  congr 1
  induction (List.finRange n) with
  | nil => simp
  | cons i rest ih =>
      simp only [List.foldr_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_scale, qmlPoly_evalQ_var_eq,
        ratSum_cons, ih]
      cases a i <;> simp

/-- `f.toQMLPoly` has syntactic degree at most `1`. -/
theorem AffineForm.toQMLPoly_maxDeg_le {n : Nat} (f : AffineForm n) :
    f.toQMLPoly.maxDeg ≤ 1 := by
  dsimp only [AffineForm.toQMLPoly]
  refine le_trans (QMLPoly.maxDeg_add_le _ _) (max_le (by simp) ?_)
  induction (List.finRange n) with
  | nil => simp
  | cons i rest ih =>
      simp only [List.foldr_cons]
      refine le_trans (QMLPoly.maxDeg_add_le _ _) (max_le ?_ ih)
      exact le_trans (QMLPoly.maxDeg_scale_le _ _) (qmlPoly_maxDeg_var_le i)

/-- Quadratic cut obtained by squaring affine form `f` and reducing modulo `x_i^2 = x_i`. -/
def sqCutMod01 {n : Nat} (f : AffineForm n) : QMLPoly n :=
  (f.toQMLPoly.mul f.toQMLPoly).compress

/-- `sqCutMod01 f` is multilinearly equivalent to `f.toQMLPoly * f.toQMLPoly`. -/
theorem sqCutMod01_equiv {n : Nat} (f : AffineForm n) :
    (sqCutMod01 f).Equiv (f.toQMLPoly.mul f.toQMLPoly) :=
  QMLPoly.compress_equiv _

/-- `sqCutMod01 f` has syntactic degree at most `2`. -/
theorem sqCutMod01_maxDeg_le {n : Nat} (f : AffineForm n) : (sqCutMod01 f).maxDeg ≤ 2 := by
  refine le_trans (QMLPoly.maxDeg_compress_le _) ?_
  have h1 := f.toQMLPoly_maxDeg_le
  have h2 := QMLPoly.maxDeg_mul_le f.toQMLPoly f.toQMLPoly
  omega

/-- Evaluating `sqCutMod01 f` on any `{0, 1}^n` assignment equals `(f.evalQ a)^2`. -/
theorem eval_sqCutMod01 {n : Nat} (f : AffineForm n) (a : Assignment n) :
    (sqCutMod01 f).evalQ a = f.evalQ a * f.evalQ a := by
  rw [QMLPoly.evalQ_eq_of_equiv (sqCutMod01_equiv f), QMLPoly.evalQ_mul, f.toQMLPoly_evalQ]

/-- Every non-negative conic combination of `sqCutMod01` cuts is non-negative on `{0, 1}^n`. -/
theorem eval_sosCut_nonneg {n : Nat} (terms : List (ℚ × AffineForm n))
    (hw : ∀ t ∈ terms, 0 ≤ t.1) (a : Assignment n) :
    0 ≤ (terms.foldr (fun t acc => ((sqCutMod01 t.2).scale t.1).add acc) (QMLPoly.zero n)).evalQ a := by
  induction terms with
  | nil => simp
  | cons t rest ih =>
      simp only [List.foldr_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_scale, eval_sqCutMod01]
      exact add_nonneg
        (mul_nonneg (hw t List.mem_cons_self) (mul_self_nonneg _))
        (ih fun x hx => hw x (List.mem_cons_of_mem _ hx))

/-- Computable semantic degree of `p : QMLPoly n` (maximum `m.deg` over nonzero coefficients). -/
def qmlSemDeg {n : Nat} (p : QMLPoly n) : Nat :=
  p.compress.maxDeg

/-- `qmlSemDeg p ≤ d` holds iff every monomial `m` with `p.coeff m ≠ 0` satisfies `m.deg ≤ d`. -/
theorem qmlSemDeg_le_iff {n : Nat} (p : QMLPoly n) (d : Nat) :
    qmlSemDeg p ≤ d ↔ ∀ m : Monomial n, p.coeff m ≠ 0 → m.deg ≤ d := by
  dsimp only [qmlSemDeg]
  rw [QMLPoly.maxDeg_le_iff]
  constructor
  · intro h m hnz
    have hmem : m ∈ p.distinctMonos := (p.mem_distinctMonos_iff m).mpr hnz
    have hmc : (m, p.coeff m) ∈ p.compress.terms := List.mem_map.mpr ⟨m, hmem, rfl⟩
    exact h (m, p.coeff m) hmc hnz
  · intro h mc hmc _
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hmc
    exact h m ((p.mem_distinctMonos_iff m).mp hm)

/-- Semantic degree `qmlSemDeg` is invariant under `QMLPoly.Equiv`. -/
theorem qmlSemDeg_eq_of_equiv {n : Nat} {p q : QMLPoly n} (h : p.Equiv q) :
    qmlSemDeg p = qmlSemDeg q := by
  apply Nat.le_antisymm
  · rw [qmlSemDeg_le_iff]
    intro m hm
    exact (qmlSemDeg_le_iff q (qmlSemDeg q)).mp (Nat.le_refl _) m (by rwa [← h m])
  · rw [qmlSemDeg_le_iff]
    intro m hm
    exact (qmlSemDeg_le_iff p (qmlSemDeg p)).mp (Nat.le_refl _) m (by rwa [h m])

/-- Semantic degree `qmlSemDeg p` never exceeds syntactic `p.maxDeg`. -/
theorem qmlSemDeg_le_maxDeg {n : Nat} (p : QMLPoly n) : qmlSemDeg p ≤ p.maxDeg :=
  (qmlSemDeg_le_iff p p.maxDeg).mpr fun _ h => QMLPoly.deg_le_maxDeg_of_coeff_ne_zero h

private theorem var_coeff_eq {n : Nat} (x : Fin n) (m : Monomial n) :
    (QMLPoly.var x).coeff m = if m = Monomial.var x then 1 else 0 := by
  unfold QMLPoly.coeff QMLPoly.var
  simp [ratSum, eq_comm]

private theorem foldr_var_scale_coeff_var {n : Nat} (c : Fin n → ℚ) :
    ∀ (xs : List (Fin n)) (i : Fin n), xs.Nodup →
      (xs.foldr (fun k acc => ((QMLPoly.var k).scale (c k)).add acc)
        (QMLPoly.zero n)).coeff (Monomial.var i) =
      if i ∈ xs then c i else 0 := by
  intro xs i hnd
  induction xs with
  | nil => simp [QMLPoly.zero, QMLPoly.coeff]
  | cons x rest ih =>
      obtain ⟨hx_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
      rw [List.foldr_cons, QMLPoly.coeff_add, QMLPoly.coeff_scale, ih hrest_nd, var_coeff_eq]
      by_cases hix : i = x
      · subst hix
        have hself : Monomial.var i = Monomial.var i := rfl
        simp [hself, hx_nin]
      · have hne : Monomial.var i ≠ Monomial.var x := fun h => by
          have hm := congrArg (fun m => i ∈ m.vars) h
          exact hix (by simpa [Monomial.var] using hm)
        simp [hne, hix]

private theorem foldr_var_scale_coeff_nonvar {n : Nat} (c : Fin n → ℚ) :
    ∀ (xs : List (Fin n)) (m : Monomial n), (∀ i ∈ xs, m ≠ Monomial.var i) →
      (xs.foldr (fun k acc => ((QMLPoly.var k).scale (c k)).add acc)
        (QMLPoly.zero n)).coeff m = 0 := by
  intro xs m hm
  induction xs with
  | nil => simp [QMLPoly.zero, QMLPoly.coeff]
  | cons x rest ih =>
      rw [List.foldr_cons, QMLPoly.coeff_add, QMLPoly.coeff_scale, var_coeff_eq]
      have hne : m ≠ Monomial.var x := hm x List.mem_cons_self
      simp only [hne, ↓reduceIte, mul_zero, zero_add]
      exact ih fun y hy => hm y (List.mem_cons_of_mem _ hy)

/-- Any `QMLPoly n` with `qmlSemDeg p ≤ 1` is multilinearly equivalent to
`(AffineForm.ofQMLPoly p).toQMLPoly`. -/
theorem qmlPoly_semDeg_le_one_equiv_affineForm {n : Nat} {p : QMLPoly n} (hp : qmlSemDeg p ≤ 1) :
    p.Equiv (AffineForm.ofQMLPoly p).toQMLPoly := by
  intro m
  dsimp only [AffineForm.toQMLPoly, AffineForm.ofQMLPoly]
  rw [QMLPoly.coeff_add, QMLPoly.coeff_const]
  by_cases hm0 : m = Monomial.one n
  · subst hm0
    have hnv : ∀ i ∈ List.finRange n, Monomial.one n ≠ Monomial.var i := by
      intro i _ heq
      have hv := congrArg Monomial.vars heq
      simp [Monomial.one, Monomial.var] at hv
    rw [foldr_var_scale_coeff_nonvar _ _ _ hnv, add_zero]
    simp
  · by_cases hm1 : ∃ i : Fin n, m = Monomial.var i
    · obtain ⟨i, hi⟩ := hm1
      subst hi
      have hne1 : Monomial.var i ≠ Monomial.one n := fun e => hm0 e
      rw [foldr_var_scale_coeff_var _ (List.finRange n) i (List.nodup_finRange n)]
      simp [hne1, List.mem_finRange i]
    · have hdeg : ¬ m.deg ≤ 1 := by
        intro hle
        cases hvs : m.vars with
        | nil =>
            exact hm0 (Monomial.ext_mem fun v => by simp [Monomial.one, hvs])
        | cons v rest =>
            cases rest with
            | nil =>
                exact hm1 ⟨v, Monomial.ext_mem fun w => by simp [Monomial.var, hvs]⟩
            | cons w ws =>
                have hl : m.deg = ws.length + 2 := by simp [Monomial.deg, hvs]
                omega
      have hp0 : p.coeff m = 0 := by
        by_contra hnz
        exact hdeg ((qmlSemDeg_le_iff p 1).mp hp m hnz)
      have hnv : ∀ i ∈ List.finRange n, m ≠ Monomial.var i := fun i _ h => hm1 ⟨i, h⟩
      rw [foldr_var_scale_coeff_nonvar _ _ _ hnv, hp0, add_zero]
      simp [hm0]

/-- Evaluate the linear part of `p : QMLPoly n` at a fractional point `x : Fin n → ℚ`. -/
def evalPointQ {n : Nat} (x : Fin n → ℚ) (p : QMLPoly n) : ℚ :=
  p.coeff (Monomial.one n) +
    ratSum (List.finRange n) (fun i => p.coeff (Monomial.var i) * x i)

/-- `evalPointQ x p` respects `QMLPoly.Equiv`. -/
theorem evalPointQ_eq_of_equiv {n : Nat} (x : Fin n → ℚ) {p q : QMLPoly n} (h : p.Equiv q) :
    evalPointQ x p = evalPointQ x q := by
  dsimp only [evalPointQ]
  rw [h (Monomial.one n)]
  congr 1
  exact ratSum_congr fun i _ => by rw [h (Monomial.var i)]

/-- `evalPointQ x` is additive. -/
@[simp] theorem evalPointQ_add {n : Nat} (x : Fin n → ℚ) (p q : QMLPoly n) :
    evalPointQ x (p.add q) = evalPointQ x p + evalPointQ x q := by
  dsimp only [evalPointQ]
  simp only [QMLPoly.coeff_add, add_mul, ratSum_add]
  ring

/-- `evalPointQ x` is homogeneous under scalar multiplication. -/
@[simp] theorem evalPointQ_scale {n : Nat} (x : Fin n → ℚ) (c : ℚ) (p : QMLPoly n) :
    evalPointQ x (p.scale c) = c * evalPointQ x p := by
  dsimp only [evalPointQ]
  simp only [QMLPoly.coeff_scale]
  rw [mul_add, ← ratSum_mul_left]
  congr 1
  exact ratSum_congr fun i _ => by ring

/-- On any `p` with `qmlSemDeg p ≤ 1`, `evalPointQ (assignToRat a) p` equals `p.evalQ a`. -/
theorem evalPointQ_assignToRat {n : Nat} (a : Assignment n) {p : QMLPoly n} (hp : qmlSemDeg p ≤ 1) :
    evalPointQ (assignToRat a) p = p.evalQ a := by
  have heq := qmlPoly_semDeg_le_one_equiv_affineForm hp
  rw [QMLPoly.evalQ_eq_of_equiv heq a, (AffineForm.ofQMLPoly p).toQMLPoly_evalQ]
  dsimp only [evalPointQ, AffineForm.evalQ, AffineForm.ofQMLPoly, assignToRat]
  congr 1
  refine ratSum_congr fun i _ => ?_
  cases a i <;> simp

/-- Every `InUnitCube x` point satisfies `0 ≤ evalPointQ x (QMLPoly.ofLit l)`. -/
theorem evalPointQ_ofLit_nonneg {n : Nat} {x : Fin n → ℚ} (hx : InUnitCube x) (l : Lit n) :
    0 ≤ evalPointQ x (QMLPoly.ofLit l) := by
  dsimp only [evalPointQ, QMLPoly.ofLit]
  simp only [QMLPoly.coeff_ofMLPoly]
  have hvar_eq : ∀ u i : Fin n, (Monomial.var u = Monomial.var i) ↔ u = i := by
    intro u i
    constructor
    · intro h
      have hm := congrArg (fun m => u ∈ m.vars) h
      simpa [Monomial.var] using hm
    · intro h; subst h; rfl
  have h1ne : ∀ i : Fin n, Monomial.one n ≠ Monomial.var i := by
    intro i h; have hv := congrArg Monomial.vars h; simp [Monomial.one, Monomial.var] at hv
  cases l with
  | mk v s =>
      cases s with
      | false =>
          have h1 : (litPoly ⟨v, false⟩).coeff (Monomial.one n) = 1 := by
            simp [litPoly, MLPoly.coeff, intSum, (h1ne v).symm]
          have hvar : ∀ i : Fin n, (litPoly ⟨v, false⟩).coeff (Monomial.var i) =
              if i = v then -1 else 0 := by
            intro i
            simp only [litPoly, MLPoly.coeff, intSum_cons, intSum_nil, Int.add_zero]
            by_cases hiv : i = v
            · subst hiv; simp [h1ne i]
            · have hmv : Monomial.var v ≠ Monomial.var i := fun h => hiv ((hvar_eq v i).mp h).symm
              simp [h1ne i, hmv, hiv]
          have hsum : ratSum (List.finRange n)
              (fun i => ((litPoly ⟨v, false⟩).coeff (Monomial.var i) : ℚ) * x i) = -x v := by
            rw [ratSum_single_nodup (List.nodup_finRange n) (List.mem_finRange v)
              (fun w _ hne => by simp [hvar w, hne])]
            simp [hvar v]
          rw [h1, hsum]
          push_cast
          have hvle := (hx v).2
          linarith
      | true =>
          have h1 : (litPoly ⟨v, true⟩).coeff (Monomial.one n) = 0 := by
            simp [litPoly, MLPoly.var, MLPoly.coeff, intSum_cons, intSum_nil, (h1ne v).symm]
          have hvar : ∀ i : Fin n, (litPoly ⟨v, true⟩).coeff (Monomial.var i) =
              if i = v then 1 else 0 := by
            intro i
            simp only [litPoly, MLPoly.var, MLPoly.coeff, intSum_cons, intSum_nil, Int.add_zero]
            by_cases hiv : i = v
            · subst hiv; simp
            · have hmv : Monomial.var v ≠ Monomial.var i := fun h => hiv ((hvar_eq v i).mp h).symm
              simp [hmv, hiv]
          have hsum : ratSum (List.finRange n)
              (fun i => ((litPoly ⟨v, true⟩).coeff (Monomial.var i) : ℚ) * x i) = x v := by
            rw [ratSum_single_nodup (List.nodup_finRange n) (List.mem_finRange v)
              (fun w _ hne => by simp [hvar w, hne])]
            simp [hvar v]
          rw [h1, hsum]
          push_cast
          have hvnn := (hx v).1
          linarith

/-- Embed an integer linear inequality `l : CPLineq n` (`∑ c_i x_i ≥ rhs`) into `QMLPoly n`
as `∑ (c_i : ℚ) x_i - (rhs : ℚ) ≥ 0`. -/
def cpLineqToQMLPoly {n : Nat} (l : CPLineq n) : QMLPoly n :=
  (QMLPoly.const n (-(l.rhs : ℚ))).add
    ((List.finRange n).foldr (fun i acc => ((QMLPoly.var i).scale (l.coeffs i : ℚ)).add acc)
      (QMLPoly.zero n))

/-- `cpLineqToQMLPoly l` has syntactic degree at most `1`. -/
theorem cpLineqToQMLPoly_maxDeg_le {n : Nat} (l : CPLineq n) :
    (cpLineqToQMLPoly l).maxDeg ≤ 1 := by
  let f : AffineForm n := ⟨-(l.rhs : ℚ), fun i => (l.coeffs i : ℚ)⟩
  change f.toQMLPoly.maxDeg ≤ 1
  exact f.toQMLPoly_maxDeg_le

/-- `evalPointQ x (cpLineqToQMLPoly l)` equals `cpLhsQ l x - (l.rhs : ℚ)`. -/
theorem evalPointQ_cpLineqToQMLPoly {n : Nat} (x : Fin n → ℚ) (l : CPLineq n) :
    evalPointQ x (cpLineqToQMLPoly l) = cpLhsQ l x - (l.rhs : ℚ) := by
  let f : AffineForm n := ⟨-(l.rhs : ℚ), fun i => (l.coeffs i : ℚ)⟩
  change evalPointQ x f.toQMLPoly = cpLhsQ l x - (l.rhs : ℚ)
  have h1 : evalPointQ x f.toQMLPoly = f.evalPoint x := by
    have hvar_eq : ∀ i : Fin n, f.toQMLPoly.coeff (Monomial.var i) = f.coeff i := by
      intro i
      dsimp only [AffineForm.toQMLPoly]
      rw [QMLPoly.coeff_add, QMLPoly.coeff_const,
        foldr_var_scale_coeff_var f.coeff (List.finRange n) i (List.nodup_finRange n)]
      have hne : Monomial.var i ≠ Monomial.one n := by
        intro h; have hv := congrArg Monomial.vars h; simp [Monomial.var, Monomial.one] at hv
      simp [hne, List.mem_finRange i]
    have h1_eq : f.toQMLPoly.coeff (Monomial.one n) = f.const := by
      dsimp only [AffineForm.toQMLPoly]
      rw [QMLPoly.coeff_add, QMLPoly.coeff_const,
        foldr_var_scale_coeff_nonvar f.coeff (List.finRange n) (Monomial.one n) ?_, add_zero]
      · simp
      · intro i _ heq
        have hv := congrArg Monomial.vars heq
        simp [Monomial.one, Monomial.var] at hv
    dsimp only [evalPointQ, AffineForm.evalPoint]
    rw [h1_eq]
    congr 1
    exact ratSum_congr fun i _ => by rw [hvar_eq i]
  rw [h1]
  dsimp only [AffineForm.evalPoint, f, cpLhsQ]
  have hsum : ratSum (List.finRange n) (fun i => (l.coeffs i : ℚ) * x i) =
      PNP.ChvatalGomoryRankCore.ratSum (List.finRange n) (fun i => (l.coeffs i : ℚ) * x i) := by
    induction (List.finRange n) with
    | nil => rfl
    | cons a rest ih =>
        rw [ratSum_cons, PNP.ChvatalGomoryRankCore.ratSum_cons, ih]
  rw [hsum]
  ring

/-- Fractional satisfaction of `cpLineqToQMLPoly l` coincides with `cpHoldsQ l x`. -/
theorem evalPointQ_cpLineqToQMLPoly_nonneg_iff {n : Nat} (x : Fin n → ℚ) (l : CPLineq n) :
    0 ≤ evalPointQ x (cpLineqToQMLPoly l) ↔ cpHoldsQ l x := by
  rw [evalPointQ_cpLineqToQMLPoly]
  dsimp only [cpHoldsQ]
  constructor <;> intro h <;> linarith

/-- Boolean satisfaction of `cpLineqToQMLPoly l` coincides with `l.eval a = true`. -/
theorem cpLineqToQMLPoly_evalQ_nonneg_iff {n : Nat} (l : CPLineq n) (a : Assignment n) :
    0 ≤ (cpLineqToQMLPoly l).evalQ a ↔ l.eval a = true := by
  rw [← evalPointQ_assignToRat a (Nat.le_trans (qmlSemDeg_le_maxDeg _) (cpLineqToQMLPoly_maxDeg_le l))]
  rw [evalPointQ_cpLineqToQMLPoly_nonneg_iff, cpHoldsQ_assignToRat_iff]

/-- Convert a `PolySystem n` (`List (CPLineq n)`) into linear `QMLPoly n` axioms. -/
def polySystemToQMLAxioms {n : Nat} (P : PolySystem n) : List (QMLPoly n) :=
  P.map cpLineqToQMLPoly

/-- Every axiom in `polySystemToQMLAxioms P` has syntactic degree at most `1`. -/
theorem polySystemToQMLAxioms_maxDeg_le {n : Nat} (P : PolySystem n) :
    (polySystemToQMLAxioms P).all (fun p => decide (p.maxDeg ≤ 1)) = true := by
  rw [List.all_eq_true]
  intro p hp
  obtain ⟨l, _, rfl⟩ := List.mem_map.mp hp
  exact decide_eq_true (cpLineqToQMLPoly_maxDeg_le l)

/-- Convert a `CNF n` into linear `QMLPoly n` clause axioms. -/
def cnfToQMLAxioms {n : Nat} (cnf : CNF n) : List (QMLPoly n) :=
  cnf.map QMLPoly.ofClause

/-- Every axiom in `cnfToQMLAxioms cnf` has syntactic degree at most `1`. -/
theorem cnfToQMLAxioms_maxDeg_le {n : Nat} (cnf : CNF n) :
    (cnfToQMLAxioms cnf).all (fun p => decide (p.maxDeg ≤ 1)) = true := by
  rw [List.all_eq_true]
  intro p hp
  obtain ⟨c, _, rfl⟩ := List.mem_map.mp hp
  exact decide_eq_true (Nat.le_trans (QMLPoly.maxDeg_ofClause_le c) (by
    dsimp only [clauseAxDeg]; split_ifs <;> omega))

/-! ## Section 2: Dynamic `LS₊` Derivations (`LSPlusStep`, `LSPlusProof`, Soundness) -/

/-- Derived line in a dynamic semidefinite Lovász–Schrijver (`LS₊`) derivation: multilinear
rational polynomial `poly`, degree bound (`1` for linear lines, `2` for lifted/quadratic lines),
and cumulative lift-and-project round count. -/
structure LSPlusLine (n : Nat) where
  -- Multilinear rational polynomial representing `poly(x) ≥ 0`.
  poly : QMLPoly n
  -- Degree bound (`1` for linear lines, `2` for lifted or squared lines).
  degBound : Nat
  -- Cumulative semidefinite lift-and-project round depth.
  round : Nat
  deriving DecidableEq, Repr

/-- Default zero line `0 ≥ 0` (degree `1`, round `0`). -/
def LSPlusLine.zero (n : Nat) : LSPlusLine n := ⟨QMLPoly.zero n, 1, 0⟩

/-- Sequential derivation step in the dynamic semidefinite Lovász–Schrijver (`LS₊`) calculus. -/
inductive LSPlusStep (n : Nat) where
  -- Introduce a linear axiom polynomial `p ∈ axioms` (`p.maxDeg ≤ 1`) at round `0`.
  | axiomPoly (p : QMLPoly n)
  -- Introduce a hypercube literal axiom `x_v ≥ 0` or `1 - x_v ≥ 0` at round `0`.
  | axiomLit (l : Lit n)
  -- Introduce the constant positivity axiom `1 ≥ 0` at round `0`.
  | axiomOne
  -- Add two previously derived lines `i` and `j`.
  | add (i j : Nat)
  -- Multiply previously derived line `i` by a non-negative rational scalar `c ≥ 0`.
  | scale (c : ℚ) (i : Nat)
  -- Multiply a previously derived linear (`degBound ≤ 1`) line `i` by `x_v` or `1 - x_v`,
  -- incrementing round depth by `1` and setting `degBound = 2`.
  | liftLit (l : Lit n) (i : Nat)
  -- Introduce a scaled rational sum-of-squares cut `c · q^2` (`c ≥ 0`, `q.maxDeg ≤ 1`)
  -- reduced modulo `x_i^2 = x_i` at `degBound = 2`, round `1`.
  | sqCut (c : ℚ) (q : QMLPoly n)
  -- Project a line whose quadratic terms have cancelled (`semDeg ≤ 1`) back to `degBound = 1`.
  | projectLinear (i : Nat)
  deriving DecidableEq, Repr

/-- Convenience constructor introducing `c · sqCutMod01 f` for an `AffineForm n`. -/
def LSPlusStep.ofAffineSq {n : Nat} (c : ℚ) (f : AffineForm n) : LSPlusStep n :=
  .sqCut c f.toQMLPoly

/-- Compute the `LSPlusLine` produced by a single `LSPlusStep` given prior lines `prev`. -/
def LSPlusStep.evalLine {n : Nat} (prev : List (LSPlusLine n)) : LSPlusStep n → LSPlusLine n
  | .axiomPoly p => ⟨p, 1, 0⟩
  | .axiomLit l => ⟨QMLPoly.ofLit l, 1, 0⟩
  | .axiomOne => ⟨QMLPoly.one n, 1, 0⟩
  | .add i j =>
      let li := prev.getD i (.zero n)
      let lj := prev.getD j (.zero n)
      ⟨(li.poly.add lj.poly).compress, max li.degBound lj.degBound, max li.round lj.round⟩
  | .scale c i =>
      let li := prev.getD i (.zero n)
      ⟨(li.poly.scale c).compress, li.degBound, li.round⟩
  | .liftLit l i =>
      let li := prev.getD i (.zero n)
      ⟨((QMLPoly.ofLit l).mul li.poly).compress, 2, li.round + 1⟩
  | .sqCut c q =>
      ⟨((q.mul q).scale c).compress, 2, 1⟩
  | .projectLinear i =>
      let li := prev.getD i (.zero n)
      ⟨li.poly.compress, 1, li.round⟩

/-- Check validity of a single `LSPlusStep` against linear `axioms` and prior lines `prev`. -/
def LSPlusStep.isValid {n : Nat} (axioms : List (QMLPoly n)) (prev : List (LSPlusLine n)) :
    LSPlusStep n → Bool
  | .axiomPoly p => decide (p ∈ axioms) && decide (p.maxDeg ≤ 1)
  | .axiomLit _ => true
  | .axiomOne => true
  | .add i j => decide (i < prev.length) && decide (j < prev.length)
  | .scale c i => decide (i < prev.length) && decide (0 ≤ c)
  | .liftLit _ i => decide (i < prev.length) && decide ((prev.getD i (.zero n)).degBound ≤ 1)
  | .sqCut c q => decide (0 ≤ c) && decide (q.maxDeg ≤ 1)
  | .projectLinear i => decide (i < prev.length) && decide (qmlSemDeg (prev.getD i (.zero n)).poly ≤ 1)

/-- Execute a list of `LSPlusStep`s sequentially, accumulating all derived `LSPlusLine`s. -/
def lsPlusRun {n : Nat} (prev : List (LSPlusLine n)) : List (LSPlusStep n) → List (LSPlusLine n)
  | [] => prev
  | s :: ss => lsPlusRun (prev ++ [s.evalLine prev]) ss

/-- Sequential validity predicate for a list of `LSPlusStep`s. -/
def lsPlusStepsValid {n : Nat} (axioms : List (QMLPoly n)) (prev : List (LSPlusLine n)) :
    List (LSPlusStep n) → Bool
  | [] => true
  | s :: ss => s.isValid axioms prev && lsPlusStepsValid axioms (prev ++ [s.evalLine prev]) ss

/-- Length of `lsPlusRun prev ss` equals `prev.length + ss.length`. -/
theorem lsPlusRun_length {n : Nat} (prev : List (LSPlusLine n)) (ss : List (LSPlusStep n)) :
    (lsPlusRun prev ss).length = prev.length + ss.length := by
  induction ss generalizing prev with
  | nil => exact (Nat.add_zero _).symm
  | cons s ss ih =>
      rw [lsPlusRun, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- Prefix preservation of `lsPlusRun` across `getD`. -/
theorem lsPlusRun_prefix_getD {n : Nat} (prev : List (LSPlusLine n)) (ss : List (LSPlusStep n))
    {i : Nat} (hi : i < prev.length) :
    (lsPlusRun prev ss).getD i (.zero n) = prev.getD i (.zero n) := by
  induction ss generalizing prev with
  | nil => rfl
  | cons s ss ih =>
      have hi' : i < (prev ++ [s.evalLine prev]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [lsPlusRun, ih _ hi']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Execution of concatenated `LSPlusStep` lists decomposes across `lsPlusRun`. -/
theorem lsPlusRun_append {n : Nat} (prev : List (LSPlusLine n)) (s₁ s₂ : List (LSPlusStep n)) :
    lsPlusRun prev (s₁ ++ s₂) = lsPlusRun (lsPlusRun prev s₁) s₂ := by
  induction s₁ generalizing prev with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, lsPlusRun, ih]

/-- Validity of concatenated `LSPlusStep` lists decomposes across `lsPlusRun`. -/
theorem lsPlusStepsValid_append {n : Nat} (axioms : List (QMLPoly n)) (prev : List (LSPlusLine n))
    (s₁ s₂ : List (LSPlusStep n)) :
    lsPlusStepsValid axioms prev (s₁ ++ s₂) =
      (lsPlusStepsValid axioms prev s₁ && lsPlusStepsValid axioms (lsPlusRun prev s₁) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp [lsPlusStepsValid, lsPlusRun]
  | cons s ss ih =>
      simp only [List.cons_append, lsPlusStepsValid, lsPlusRun, ih, Bool.and_assoc]

/-- Shift all line-reference indices inside an `LSPlusStep` upward by `off`. -/
def lsPlusStepShift {n : Nat} (off : Nat) : LSPlusStep n → LSPlusStep n
  | .axiomPoly p => .axiomPoly p
  | .axiomLit l => .axiomLit l
  | .axiomOne => .axiomOne
  | .add i j => .add (i + off) (j + off)
  | .scale c i => .scale c (i + off)
  | .liftLit l i => .liftLit l (i + off)
  | .sqCut c q => .sqCut c q
  | .projectLinear i => .projectLinear (i + off)

/-- Dynamic semidefinite Lovász–Schrijver (`LS₊`) derivation of a linear inequality
`target` (`target.maxDeg ≤ 1`) from `axioms` in at most `r` lift-and-project rounds. -/
structure LSPlusRoundDeriv {n : Nat} (axioms : List (QMLPoly n)) (r : Nat) (target : QMLPoly n) where
  -- Sequence of `LS₊` derivation steps.
  steps : List (LSPlusStep n)
  -- Sequential validity of `steps`.
  valid : lsPlusStepsValid axioms [] steps = true
  -- Non-emptiness of `steps`.
  nonempty : steps ≠ []
  -- The final derived line is linear (`degBound ≤ 1`).
  last_linear : ((lsPlusRun [] steps).getD (steps.length - 1) (.zero n)).degBound ≤ 1
  -- Round bound `round ≤ r` on the final line.
  last_round_le : ((lsPlusRun [] steps).getD (steps.length - 1) (.zero n)).round ≤ r
  -- Final derived polynomial is equivalent to `target`.
  derives_target : ((lsPlusRun [] steps).getD (steps.length - 1) (.zero n)).poly.Equiv target

/-- Predicate stating that linear inequality `target` is derivable from `axioms` in at most
`r` rounds of `LS₊`. -/
def HasLSPlusRoundDeriv {n : Nat} (axioms : List (QMLPoly n)) (r : Nat) (target : QMLPoly n) :
    Prop :=
  Nonempty (LSPlusRoundDeriv axioms r target)

/-- `r`-th semidefinite Lovász–Schrijver polytope `N_+^r(P) ⊆ [0, 1]^n` over `PolySystem n`:
all points in `[0, 1]^n` satisfying every `r`-round `LS₊`-derivable linear inequality. -/
def LSPlusPolytope {n : Nat} (r : Nat) (P : PolySystem n) (x : Fin n → ℚ) : Prop :=
  InUnitCube x ∧
    ∀ p : QMLPoly n, HasLSPlusRoundDeriv (polySystemToQMLAxioms P) r p → 0 ≤ evalPointQ x p

/-- Refutability of `PolySystem n` in `r` rounds of `LS₊`. -/
def HasLSPlusPolyRefutation {n : Nat} (r : Nat) (P : PolySystem n) : Prop :=
  HasLSPlusRoundDeriv (polySystemToQMLAxioms P) r (QMLPoly.const n (-1))

/-- Dynamic semidefinite Lovász–Schrijver (`LS₊`) refutation of linear axiom system `axioms`
deriving `-denom` (`0 < denom`). -/
structure LSPlusProof {n : Nat} (axioms : List (QMLPoly n)) where
  -- Strictly positive rational refutation constant (`-denom < 0`).
  denom : ℚ
  -- Proof that `denom` is strictly positive.
  denom_pos : 0 < denom
  -- List of dynamic `LS₊` derivation steps.
  steps : List (LSPlusStep n)
  -- Sequential validity of `steps`.
  valid : lsPlusStepsValid axioms [] steps = true
  -- Non-emptiness of `steps`.
  nonempty : steps ≠ []
  -- Final line equals `QMLPoly.const n (-denom)` up to multilinear equivalence.
  last_refutes :
    ((lsPlusRun [] steps).getD (steps.length - 1) (.zero n)).poly.equivBool
      (QMLPoly.const n (-denom)) = true
  deriving DecidableEq, Repr

/-- Proof size (`steps.length`) of an `LSPlusProof`. -/
def LSPlusProof.size {n : Nat} {axioms : List (QMLPoly n)} (π : LSPlusProof axioms) : Nat :=
  π.steps.length

/-- Lift-and-project round complexity (`rank`) of an `LSPlusProof`. -/
def LSPlusProof.rounds {n : Nat} {axioms : List (QMLPoly n)} (π : LSPlusProof axioms) : Nat :=
  ((lsPlusRun [] π.steps).getD (π.steps.length - 1) (.zero n)).round

/-- CNF specialization of `LSPlusProof` over `cnfToQMLAxioms cnf`. -/
abbrev LSPlusCNFProof {n : Nat} (cnf : CNF n) : Type :=
  LSPlusProof (cnfToQMLAxioms cnf)

private theorem lsPlusStep_sound {n : Nat} {axioms : List (QMLPoly n)} {prev : List (LSPlusLine n)}
    {s : LSPlusStep n} (hs : s.isValid axioms prev = true) {a : Assignment n}
    (ha : ∀ ax ∈ axioms, 0 ≤ ax.evalQ a)
    (hprev : ∀ i < prev.length, 0 ≤ (prev.getD i (.zero n)).poly.evalQ a) :
    0 ≤ (s.evalLine prev).poly.evalQ a := by
  cases s with
  | axiomPoly p =>
      simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      exact ha p hs.1
  | axiomLit l =>
      dsimp only [LSPlusStep.evalLine, QMLPoly.ofLit]
      rw [QMLPoly.evalQ_ofMLPoly, litPoly_eval]
      cases l.eval a <;> simp
  | axiomOne =>
      dsimp only [LSPlusStep.evalLine]
      rw [QMLPoly.evalQ_one]
      exact zero_le_one
  | add i j =>
      simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      dsimp only [LSPlusStep.evalLine]
      rw [QMLPoly.evalQ_eq_of_equiv (QMLPoly.compress_equiv _), QMLPoly.evalQ_add]
      exact add_nonneg (hprev i hs.1) (hprev j hs.2)
  | scale c i =>
      simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      dsimp only [LSPlusStep.evalLine]
      rw [QMLPoly.evalQ_eq_of_equiv (QMLPoly.compress_equiv _), QMLPoly.evalQ_scale]
      exact mul_nonneg hs.2 (hprev i hs.1)
  | liftLit l i =>
      simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      dsimp only [LSPlusStep.evalLine]
      rw [QMLPoly.evalQ_eq_of_equiv (QMLPoly.compress_equiv _), QMLPoly.evalQ_mul, QMLPoly.ofLit,
        QMLPoly.evalQ_ofMLPoly, litPoly_eval]
      have hl : (0 : ℚ) ≤ ((if l.eval a then (1 : Int) else 0 : Int) : ℚ) := by
        cases l.eval a <;> simp
      exact mul_nonneg hl (hprev i hs.1)
  | sqCut c q =>
      simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      dsimp only [LSPlusStep.evalLine]
      rw [QMLPoly.evalQ_eq_of_equiv (QMLPoly.compress_equiv _), QMLPoly.evalQ_scale, QMLPoly.evalQ_mul]
      exact mul_nonneg hs.1 (mul_self_nonneg _)
  | projectLinear i =>
      simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      dsimp only [LSPlusStep.evalLine]
      rw [QMLPoly.evalQ_eq_of_equiv (QMLPoly.compress_equiv _)]
      exact hprev i hs.1

private theorem lsPlusSteps_sound_inv {n : Nat} (axioms : List (QMLPoly n))
    (steps : List (LSPlusStep n)) :
    ∀ (prev : List (LSPlusLine n)) (a : Assignment n),
      (∀ ax ∈ axioms, 0 ≤ ax.evalQ a) →
      lsPlusStepsValid axioms prev steps = true →
      (∀ i < prev.length, 0 ≤ (prev.getD i (.zero n)).poly.evalQ a) →
      ∀ i < (lsPlusRun prev steps).length,
        0 ≤ ((lsPlusRun prev steps).getD i (.zero n)).poly.evalQ a := by
  induction steps with
  | nil => intro prev _ _ _ hprev i hi; exact hprev i hi
  | cons s ss ih =>
      intro prev a ha hv hprev i hi
      simp only [lsPlusStepsValid, Bool.and_eq_true] at hv
      refine ih (prev ++ [s.evalLine prev]) a ha hv.2 (fun k hk => ?_) i hi
      rw [List.length_append, List.length_singleton] at hk
      by_cases hlt : k < prev.length
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
        exact hprev k hlt
      · have heq : k = prev.length := by omega
        subst heq
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        exact lsPlusStep_sound hv.1 ha hprev

/-- Every line with `degBound ≤ 1` in a valid `LSPlusStep` sequence satisfies `poly.semDeg ≤ 1`
(and `poly.maxDeg ≤ 1`). -/
theorem lsPlusSteps_linear_invariant {n : Nat} (axioms : List (QMLPoly n))
    (steps : List (LSPlusStep n)) :
    ∀ (prev : List (LSPlusLine n)),
      lsPlusStepsValid axioms prev steps = true →
      (∀ i < prev.length, (prev.getD i (.zero n)).degBound ≤ 1 →
        (prev.getD i (.zero n)).poly.maxDeg ≤ 1) →
      ∀ i < (lsPlusRun prev steps).length,
        ((lsPlusRun prev steps).getD i (.zero n)).degBound ≤ 1 →
        ((lsPlusRun prev steps).getD i (.zero n)).poly.maxDeg ≤ 1 := by
  induction steps with
  | nil => intro prev _ hprev i hi hdeg; exact hprev i hi hdeg
  | cons s ss ih =>
      intro prev hv hprev i hi hdeg
      simp only [lsPlusStepsValid, Bool.and_eq_true] at hv
      refine ih (prev ++ [s.evalLine prev]) hv.2 (fun k hk hkd => ?_) i hi hdeg
      rw [List.length_append, List.length_singleton] at hk
      by_cases hlt : k < prev.length
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt] at hkd ⊢
        exact hprev k hlt hkd
      · have heq : k = prev.length := by omega
        subst heq
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hkd ⊢
        have hsv := hv.1
        cases s with
        | axiomPoly p =>
            simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
            exact hsv.2
        | axiomLit l =>
            exact QMLPoly.maxDeg_ofLit_le l
        | axiomOne =>
            simp [LSPlusStep.evalLine]
        | add a b =>
            simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
            dsimp only [LSPlusStep.evalLine] at hkd ⊢
            have hda : (prev.getD a (.zero n)).degBound ≤ 1 := by omega
            have hdb : (prev.getD b (.zero n)).degBound ≤ 1 := by omega
            exact le_trans (QMLPoly.maxDeg_compress_le _)
              (le_trans (QMLPoly.maxDeg_add_le _ _)
                (max_le (hprev a hsv.1 hda) (hprev b hsv.2 hdb)))
        | scale c a =>
            simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
            dsimp only [LSPlusStep.evalLine] at hkd ⊢
            exact le_trans (QMLPoly.maxDeg_compress_le _)
              (le_trans (QMLPoly.maxDeg_scale_le _ _) (hprev a hsv.1 hkd))
        | liftLit l a =>
            dsimp only [LSPlusStep.evalLine] at hkd
            omega
        | sqCut c q =>
            dsimp only [LSPlusStep.evalLine] at hkd
            omega
        | projectLinear a =>
            simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
            dsimp only [LSPlusStep.evalLine]
            exact hsv.2

/-- Every `LSPlusRoundDeriv` polynomial has `qmlSemDeg target ≤ 1`. -/
theorem LSPlusRoundDeriv.target_semDeg_le_one {n r : Nat} {axioms : List (QMLPoly n)}
    {target : QMLPoly n} (D : LSPlusRoundDeriv axioms r target) : qmlSemDeg target ≤ 1 := by
  have hpos : 0 < D.steps.length := List.length_pos_of_ne_nil D.nonempty
  have hlt : D.steps.length - 1 < (lsPlusRun [] D.steps).length := by
    rw [lsPlusRun_length, List.length_nil, Nat.zero_add]
    exact Nat.sub_lt hpos Nat.one_pos
  have hmax := lsPlusSteps_linear_invariant axioms D.steps [] D.valid
    (fun _ h => False.elim (Nat.not_lt_zero _ h)) (D.steps.length - 1) hlt D.last_linear
  rw [← qmlSemDeg_eq_of_equiv D.derives_target]
  exact le_trans (qmlSemDeg_le_maxDeg _) hmax

/-- **Unconditional Soundness of `LSPlusProof`:**
No Boolean assignment `a : Assignment n` can satisfy all axioms in `axioms` when `LSPlusProof axioms`
exists. -/
theorem lsPlusProof_sound {n : Nat} {axioms : List (QMLPoly n)} (π : LSPlusProof axioms)
    (a : Assignment n) : ∃ ax ∈ axioms, ax.evalQ a < 0 := by
  by_contra hno
  have hall : ∀ ax ∈ axioms, 0 ≤ ax.evalQ a := fun ax hax => by
    by_contra hlt
    exact hno ⟨ax, hax, lt_of_not_ge hlt⟩
  have hinv := lsPlusSteps_sound_inv axioms π.steps [] a hall π.valid
    (fun _ h => False.elim (Nat.not_lt_zero _ h))
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlt : π.steps.length - 1 < (lsPlusRun [] π.steps).length := by
    rw [lsPlusRun_length, List.length_nil, Nat.zero_add]
    exact Nat.sub_lt hpos Nat.one_pos
  have hnn := hinv (π.steps.length - 1) hlt
  have heq := QMLPoly.evalQ_eq_of_equiv ((QMLPoly.equivBool_eq_true_iff _ _).mp π.last_refutes) a
  rw [QMLPoly.evalQ_const] at heq
  have hden := π.denom_pos
  linarith

/-- **Unconditional CNF Soundness of `LSPlusCNFProof`:**
Any CNF admitting an `LSPlusCNFProof` is unsatisfiable (`cnf.Unsatisfiable`). -/
theorem lsPlusCNF_sound {n : Nat} {cnf : CNF n} (π : LSPlusCNFProof cnf) :
    cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨ax, hax, hneg⟩ := lsPlusProof_sound π a
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hax
      have hsat : c.eval a = true := (CNF.eval_eq_true_iff cnf a).mp ha c hc
      have hnn := (QMLPoly.evalQ_ofClause_nonneg c a).mpr hsat
      linarith

/-- Word-level `unSatWord` soundness of `LSPlusCNFProof`. -/
theorem lsPlusCNF_sound_unSatWord {n : Nat} {cnf : CNF n} (π : LSPlusCNFProof cnf) :
    unSatWord (encodeFormula cnf.toFormula) = true :=
  (CNF.unsat_iff_unSatWord cnf).mp (lsPlusCNF_sound π)

/-- Soundness of `LSPlusPolytope` refutation: `HasLSPlusPolyRefutation r P` implies `IntSol P = ∅`. -/
theorem hasLSPlusPolyRefutation_implies_no_intSol {n r : Nat} {P : PolySystem n}
    (href : HasLSPlusPolyRefutation r P) : ∀ a : Assignment n, ¬ IntSol P a := by
  obtain ⟨D⟩ := href
  intro a hint
  have hall : ∀ ax ∈ polySystemToQMLAxioms P, 0 ≤ ax.evalQ a := by
    intro ax hax
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hax
    exact (cpLineqToQMLPoly_evalQ_nonneg_iff l a).mpr (hint l hl)
  have hinv := lsPlusSteps_sound_inv (polySystemToQMLAxioms P) D.steps [] a hall D.valid
    (fun _ h => False.elim (Nat.not_lt_zero _ h))
  have hpos : 0 < D.steps.length := List.length_pos_of_ne_nil D.nonempty
  have hlt : D.steps.length - 1 < (lsPlusRun [] D.steps).length := by
    rw [lsPlusRun_length, List.length_nil, Nat.zero_add]
    exact Nat.sub_lt hpos Nat.one_pos
  have hnn := hinv (D.steps.length - 1) hlt
  have heq := QMLPoly.evalQ_eq_of_equiv D.derives_target a
  rw [QMLPoly.evalQ_const] at heq
  linarith

/-- Soundness obstruction: if `LSPlusPolytope r P` is nonempty, no `r`-round `LS₊` refutation
exists. -/
theorem lsPlusPolytope_nonempty_not_refutable {n r : Nat} {P : PolySystem n}
    (hne : ∃ x : Fin n → ℚ, LSPlusPolytope r P x) : ¬ HasLSPlusPolyRefutation r P := by
  obtain ⟨x, hx⟩ := hne
  intro href
  have h0 : 0 ≤ evalPointQ x (QMLPoly.const n (-1)) := hx.2 _ href
  have hconst : evalPointQ x (QMLPoly.const n (-1)) = -1 := by
    dsimp only [evalPointQ]
    have hc : (QMLPoly.const n (-1)).coeff (Monomial.one n) = -1 := by simp
    have hvar : ∀ i : Fin n, (QMLPoly.const n (-1)).coeff (Monomial.var i) = 0 := by
      intro i
      rw [QMLPoly.coeff_const]
      have hne1 : Monomial.var i ≠ Monomial.one n := by
        intro h; have hv := congrArg Monomial.vars h; simp [Monomial.var, Monomial.one] at hv
      simp [hne1]
    rw [hc, ratSum_zero_of_all (fun i _ => by simp [hvar i]), add_zero]
  linarith

/-! ## Section 3: Linear `LS` Simulation, Round-`1` Bilinear `SoS` Equivalence, & `SoS` Embeddings -/

/-- Translate a single linear Lovász–Schrijver step (`LSStep n`) into an `LSPlusStep n`. -/
def lsStepToLSPlus {n : Nat} : LSStep n → LSPlusStep n
  | .axiomClause c => .axiomPoly (QMLPoly.ofClause c)
  | .axiomLit l => .axiomLit l
  | .axiomOne => .axiomOne
  | .add i j => .add i j
  | .scale k i => .scale (k : ℚ) i
  | .liftLit l i => .liftLit l i
  | .projectLinear i => .projectLinear i

private theorem qmlSemDeg_ofMLPoly_le {n : Nat} (p : MLPoly n) :
    qmlSemDeg (QMLPoly.ofMLPoly p) ≤ p.semDeg := by
  rw [qmlSemDeg_le_iff]
  intro m hm
  rw [QMLPoly.coeff_ofMLPoly] at hm
  have hp : p.coeff m ≠ 0 := fun h => hm (by simp [h])
  exact (MLPoly.semDeg_le_iff p p.semDeg).mp (Nat.le_refl _) m hp

private theorem lsStepToLSPlus_sim {n : Nat} {cnf : CNF n} (ss : List (LSStep n)) :
    ∀ (prev : List (LSLine n)) (prev' : List (LSPlusLine n)),
      prev.length = prev'.length →
      (∀ i < prev.length,
        (prev'.getD i (.zero n)).poly.Equiv (QMLPoly.ofMLPoly (prev.getD i (LSLine.zero n)).poly) ∧
        (prev'.getD i (.zero n)).degBound = (prev.getD i (LSLine.zero n)).degBound ∧
        (prev'.getD i (.zero n)).round = (prev.getD i (LSLine.zero n)).round) →
      lsStepsValid cnf prev ss = true →
      lsPlusStepsValid (cnfToQMLAxioms cnf) prev' (ss.map lsStepToLSPlus) = true ∧
      ∀ i < (lsRun prev ss).length,
        ((lsPlusRun prev' (ss.map lsStepToLSPlus)).getD i (.zero n)).poly.Equiv
          (QMLPoly.ofMLPoly ((lsRun prev ss).getD i (LSLine.zero n)).poly) ∧
        ((lsPlusRun prev' (ss.map lsStepToLSPlus)).getD i (.zero n)).degBound =
          ((lsRun prev ss).getD i (LSLine.zero n)).degBound ∧
        ((lsPlusRun prev' (ss.map lsStepToLSPlus)).getD i (.zero n)).round =
          ((lsRun prev ss).getD i (LSLine.zero n)).round := by
  induction ss with
  | nil =>
      intro prev prev' _ hprev _
      exact ⟨rfl, hprev⟩
  | cons s ss ih =>
      intro prev prev' hlen hprev hval
      simp only [lsStepsValid, Bool.and_eq_true] at hval
      simp only [List.map_cons, lsPlusStepsValid, Bool.and_eq_true, lsPlusRun, lsRun]
      have hstep_v : (lsStepToLSPlus s).isValid (cnfToQMLAxioms cnf) prev' = true := by
        have hsv := hval.1
        cases s with
        | axiomClause c =>
            have hc : c ∈ cnf := of_decide_eq_true hsv
            simp only [lsStepToLSPlus, LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq]
            refine ⟨List.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
            have hdeg := QMLPoly.maxDeg_ofClause_le c
            have hax : clauseAxDeg c ≤ 1 := by dsimp only [clauseAxDeg]; split_ifs <;> omega
            omega
        | axiomLit l => rfl
        | axiomOne => rfl
        | add i j =>
            simp only [LSStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
            simp only [lsStepToLSPlus, LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq, ← hlen]
            exact hsv
        | scale k i =>
            have hi : i < prev.length := of_decide_eq_true hsv
            simp only [lsStepToLSPlus, LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq, ← hlen]
            exact ⟨hi, Nat.cast_nonneg k⟩
        | liftLit l i =>
            simp only [LSStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
            simp only [lsStepToLSPlus, LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq, ← hlen]
            exact ⟨hsv.1, (hprev i hsv.1).2.1 ▸ hsv.2⟩
        | projectLinear i =>
            simp only [LSStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
            simp only [lsStepToLSPlus, LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq, ← hlen]
            refine ⟨hsv.1, ?_⟩
            rw [qmlSemDeg_eq_of_equiv (hprev i hsv.1).1]
            exact le_trans (qmlSemDeg_ofMLPoly_le _) hsv.2
      have hstep_sim :
          ((lsStepToLSPlus s).evalLine prev').poly.Equiv
            (QMLPoly.ofMLPoly (s.evalLine prev).poly) ∧
          ((lsStepToLSPlus s).evalLine prev').degBound = (s.evalLine prev).degBound ∧
          ((lsStepToLSPlus s).evalLine prev').round = (s.evalLine prev).round := by
        have hsv := hval.1
        cases s with
        | axiomClause c =>
            exact ⟨QMLPoly.Equiv.refl _, rfl, rfl⟩
        | axiomLit l =>
            exact ⟨QMLPoly.Equiv.refl _, rfl, rfl⟩
        | axiomOne =>
            exact ⟨QMLPoly.ofMLPoly_one_equiv.symm, rfl, rfl⟩
        | add i j =>
            simp only [LSStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
            dsimp only [lsStepToLSPlus, LSPlusStep.evalLine, LSStep.evalLine]
            have hi := hprev i hsv.1
            have hj := hprev j hsv.2
            refine ⟨?_, by rw [hi.2.1, hj.2.1], by rw [hi.2.2, hj.2.2]⟩
            refine (QMLPoly.compress_equiv _).trans ?_
            refine (QMLPoly.equiv_add hi.1 hj.1).trans ?_
            refine (QMLPoly.ofMLPoly_add_equiv _ _).symm.trans ?_
            exact QMLPoly.ofMLPoly_equiv_of_equiv (MLPoly.compress_equiv _).symm
        | scale k i =>
            have hi_lt : i < prev.length := of_decide_eq_true hsv
            dsimp only [lsStepToLSPlus, LSPlusStep.evalLine, LSStep.evalLine]
            have hi := hprev i hi_lt
            refine ⟨?_, hi.2.1, hi.2.2⟩
            refine (QMLPoly.compress_equiv _).trans ?_
            refine (QMLPoly.equiv_scale (k : ℚ) hi.1).trans ?_
            have hsc := QMLPoly.ofMLPoly_scale_equiv (k : Int) (prev.getD i (LSLine.zero n)).poly
            have hcast : ((k : Int) : ℚ) = (k : ℚ) := by simp
            rw [hcast] at hsc
            exact hsc.symm.trans (QMLPoly.ofMLPoly_equiv_of_equiv (MLPoly.compress_equiv _).symm)
        | liftLit l i =>
            simp only [LSStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
            dsimp only [lsStepToLSPlus, LSPlusStep.evalLine, LSStep.evalLine]
            have hi := hprev i hsv.1
            refine ⟨?_, rfl, by rw [hi.2.2]⟩
            refine (QMLPoly.compress_equiv _).trans ?_
            refine (QMLPoly.equiv_mul (QMLPoly.Equiv.refl _) hi.1).trans ?_
            exact (QMLPoly.ofMLPoly_mul_equiv (litPoly l) _).symm.trans
              (QMLPoly.ofMLPoly_equiv_of_equiv (MLPoly.compress_equiv _).symm)
        | projectLinear i =>
            simp only [LSStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
            dsimp only [lsStepToLSPlus, LSPlusStep.evalLine, LSStep.evalLine]
            have hi := hprev i hsv.1
            refine ⟨?_, rfl, hi.2.2⟩
            exact (QMLPoly.compress_equiv _).trans
              (hi.1.trans (QMLPoly.ofMLPoly_equiv_of_equiv (MLPoly.compress_equiv _).symm))
      have hlen' : (prev ++ [s.evalLine prev]).length =
          (prev' ++ [(lsStepToLSPlus s).evalLine prev']).length := by
        simp [hlen]
      have hprev' : ∀ i < (prev ++ [s.evalLine prev]).length,
          ((prev' ++ [(lsStepToLSPlus s).evalLine prev']).getD i (.zero n)).poly.Equiv
            (QMLPoly.ofMLPoly ((prev ++ [s.evalLine prev]).getD i (LSLine.zero n)).poly) ∧
          ((prev' ++ [(lsStepToLSPlus s).evalLine prev']).getD i (.zero n)).degBound =
            ((prev ++ [s.evalLine prev]).getD i (LSLine.zero n)).degBound ∧
          ((prev' ++ [(lsStepToLSPlus s).evalLine prev']).getD i (.zero n)).round =
            ((prev ++ [s.evalLine prev]).getD i (LSLine.zero n)).round := by
        intro i hi
        rw [List.length_append, List.length_singleton] at hi
        by_cases hlt : i < prev.length
        · have hlt' : i < prev'.length := hlen ▸ hlt
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
            List.getElem?_append_left hlt']
          exact hprev i hlt
        · have heq : i = prev.length := by omega
          subst heq
          have heq' : prev.length = prev'.length := hlen
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          rw [heq', List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]
          exact hstep_sim
      have hrec := ih (prev ++ [s.evalLine prev]) (prev' ++ [(lsStepToLSPlus s).evalLine prev'])
        hlen' hprev' hval.2
      exact ⟨⟨hstep_v, hrec.1⟩, hrec.2⟩

/-- Compile any dynamic linear Lovász–Schrijver refutation `π : LSProof cnf` step-for-step
into an `LSPlusCNFProof cnf` with identical round count and step length. -/
def lsToLSPlus {n : Nat} {cnf : CNF n} (π : LSProof cnf) : LSPlusCNFProof cnf where
  denom := (π.denom : ℚ)
  denom_pos := Nat.cast_pos.mpr π.denom_pos
  steps := π.steps.map lsStepToLSPlus
  valid := (lsStepToLSPlus_sim π.steps [] [] rfl
    (fun _ h => False.elim (Nat.not_lt_zero _ h)) π.valid).1
  nonempty := by simp [π.nonempty]
  last_refutes := by
    have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
    have hlt : π.steps.length - 1 < (lsRun [] π.steps).length := by
      rw [lsRun_length, List.length_nil, Nat.zero_add]
      exact Nat.sub_lt hpos Nat.one_pos
    have hsim := (lsStepToLSPlus_sim π.steps [] [] rfl
      (fun _ h => False.elim (Nat.not_lt_zero _ h)) π.valid).2 (π.steps.length - 1) hlt
    have href := (MLPoly.equivBool_eq_true_iff _ _).mp π.last_refutes
    rw [QMLPoly.equivBool_eq_true_iff]
    simp only [List.length_map]
    refine hsim.1.trans ((QMLPoly.ofMLPoly_equiv_of_equiv href).trans ?_)
    have hc := QMLPoly.ofMLPoly_const_equiv (n := n) (-(π.denom : Int))
    simpa using hc

/-- **Linear `LS` Simulates in Semidefinite `LS₊` (`ls_simulates_in_lsPlus`):**
every `LSProof cnf` compiles via `lsToLSPlus π` into an `LSPlusCNFProof cnf` with identical
round depth (`rounds`) and identical step count (`size`). -/
theorem ls_simulates_in_lsPlus {n : Nat} {cnf : CNF n} (π : LSProof cnf) :
    (lsToLSPlus π).rounds = π.rounds ∧ (lsToLSPlus π).size = π.size := by
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlt : π.steps.length - 1 < (lsRun [] π.steps).length := by
    rw [lsRun_length, List.length_nil, Nat.zero_add]
    exact Nat.sub_lt hpos Nat.one_pos
  have hsim := (lsStepToLSPlus_sim π.steps [] [] rfl
    (fun _ h => False.elim (Nat.not_lt_zero _ h)) π.valid).2 (π.steps.length - 1) hlt
  refine ⟨?_, ?_⟩
  · simpa [LSPlusProof.rounds, lsToLSPlus, LSProof.rounds] using hsim.2.2
  · simp [LSPlusProof.size, lsToLSPlus, LSProof.size]

/-- Linear axioms available at round `0` of `LS₊`: an explicit system axiom `p ∈ axioms`,
a hypercube literal axiom `QMLPoly.ofLit l`, or constant `QMLPoly.one n`. -/
def BoxOrAxiom {n : Nat} (axioms : List (QMLPoly n)) (p : QMLPoly n) : Prop :=
  p ∈ axioms ∨ (∃ l : Lit n, p = QMLPoly.ofLit l) ∨ p = QMLPoly.one n

/-- Conic combination of degree-`1` squares, round-`0` linear constraints, and literal-lifted
round-`0` constraints defining static degree-`2` bilinear Sum-of-Squares. -/
def deg2BilinearCombPoly {n : Nat} (sqTerms : List (ℚ × QMLPoly n))
    (linTerms : List (ℚ × QMLPoly n)) (liftTerms : List (ℚ × Lit n × QMLPoly n)) :
    QMLPoly n :=
  ((sqTerms.foldr (fun t acc => ((t.2.mul t.2).scale t.1).add acc) (QMLPoly.zero n)).add
    (linTerms.foldr (fun t acc => (t.2.scale t.1).add acc) (QMLPoly.zero n))).add
    (liftTerms.foldr (fun t acc => (((QMLPoly.ofLit t.2.1).mul t.2.2).scale t.1).add acc)
      (QMLPoly.zero n))

/-- Static degree-`2` bilinear Sum-of-Squares refutation certificate over linear `axioms`
and `{0, 1}^n` box constraints. -/
structure Deg2BilinearSoSRefutation {n : Nat} (axioms : List (QMLPoly n)) where
  -- Non-negative rational multiples of squares `c · q^2` (`q.maxDeg ≤ 1`).
  sqTerms : List (ℚ × QMLPoly n)
  -- Non-negative rational multiples of round-`0` linear axioms `c · p`.
  linTerms : List (ℚ × QMLPoly n)
  -- Non-negative rational multiples of literal-lifted round-`0` axioms `c · l · p`.
  liftTerms : List (ℚ × Lit n × QMLPoly n)
  -- Side conditions on `sqTerms`.
  sq_valid : ∀ t ∈ sqTerms, 0 ≤ t.1 ∧ t.2.maxDeg ≤ 1
  -- Side conditions on `linTerms`.
  lin_valid : ∀ t ∈ linTerms, 0 ≤ t.1 ∧ BoxOrAxiom axioms t.2 ∧ t.2.maxDeg ≤ 1
  -- Side conditions on `liftTerms`.
  lift_valid : ∀ t ∈ liftTerms, 0 ≤ t.1 ∧ BoxOrAxiom axioms t.2.2 ∧ t.2.2.maxDeg ≤ 1
  -- Multilinear identity equating the combination to `-1`.
  refutes : (deg2BilinearCombPoly sqTerms linTerms liftTerms).Equiv (QMLPoly.const n (-1))

private structure Deg2BilinearRep {n : Nat} (axioms : List (QMLPoly n)) where
  sqTerms : List (ℚ × QMLPoly n)
  linTerms : List (ℚ × QMLPoly n)
  liftTerms : List (ℚ × Lit n × QMLPoly n)
  sq_valid : ∀ t ∈ sqTerms, 0 ≤ t.1 ∧ t.2.maxDeg ≤ 1
  lin_valid : ∀ t ∈ linTerms, 0 ≤ t.1 ∧ BoxOrAxiom axioms t.2 ∧ t.2.maxDeg ≤ 1
  lift_valid : ∀ t ∈ liftTerms, 0 ≤ t.1 ∧ BoxOrAxiom axioms t.2.2 ∧ t.2.2.maxDeg ≤ 1

private theorem deg2BilinearCombPoly_append {n : Nat}
    (s₁ s₂ : List (ℚ × QMLPoly n)) (l₁ l₂ : List (ℚ × QMLPoly n))
    (f₁ f₂ : List (ℚ × Lit n × QMLPoly n)) :
    (deg2BilinearCombPoly (s₁ ++ s₂) (l₁ ++ l₂) (f₁ ++ f₂)).Equiv
      ((deg2BilinearCombPoly s₁ l₁ f₁).add (deg2BilinearCombPoly s₂ l₂ f₂)) := by
  intro m
  have h1 : ∀ (xs ys : List (ℚ × QMLPoly n)),
      ((xs ++ ys).foldr (fun t acc => ((t.2.mul t.2).scale t.1).add acc) (QMLPoly.zero n)).coeff m =
      (xs.foldr (fun t acc => ((t.2.mul t.2).scale t.1).add acc) (QMLPoly.zero n)).coeff m +
      (ys.foldr (fun t acc => ((t.2.mul t.2).scale t.1).add acc) (QMLPoly.zero n)).coeff m := by
    intro xs ys; induction xs with
    | nil => simp
    | cons x rest ih => simp only [List.cons_append, List.foldr_cons, QMLPoly.coeff_add, ih]; ring
  have h2 : ∀ (xs ys : List (ℚ × QMLPoly n)),
      ((xs ++ ys).foldr (fun t acc => (t.2.scale t.1).add acc) (QMLPoly.zero n)).coeff m =
      (xs.foldr (fun t acc => (t.2.scale t.1).add acc) (QMLPoly.zero n)).coeff m +
      (ys.foldr (fun t acc => (t.2.scale t.1).add acc) (QMLPoly.zero n)).coeff m := by
    intro xs ys; induction xs with
    | nil => simp
    | cons x rest ih => simp only [List.cons_append, List.foldr_cons, QMLPoly.coeff_add, ih]; ring
  have h3 : ∀ (xs ys : List (ℚ × Lit n × QMLPoly n)),
      ((xs ++ ys).foldr (fun t acc => (((QMLPoly.ofLit t.2.1).mul t.2.2).scale t.1).add acc)
        (QMLPoly.zero n)).coeff m =
      (xs.foldr (fun t acc => (((QMLPoly.ofLit t.2.1).mul t.2.2).scale t.1).add acc)
        (QMLPoly.zero n)).coeff m +
      (ys.foldr (fun t acc => (((QMLPoly.ofLit t.2.1).mul t.2.2).scale t.1).add acc)
        (QMLPoly.zero n)).coeff m := by
    intro xs ys; induction xs with
    | nil => simp
    | cons x rest ih => simp only [List.cons_append, List.foldr_cons, QMLPoly.coeff_add, ih]; ring
  dsimp only [deg2BilinearCombPoly]
  simp only [QMLPoly.coeff_add, h1, h2, h3]
  ring

private theorem deg2BilinearCombPoly_scale {n : Nat} (c : ℚ)
    (s : List (ℚ × QMLPoly n)) (l : List (ℚ × QMLPoly n)) (f : List (ℚ × Lit n × QMLPoly n)) :
    (deg2BilinearCombPoly (s.map (fun t => (c * t.1, t.2)))
      (l.map (fun t => (c * t.1, t.2))) (f.map (fun t => (c * t.1, t.2)))).Equiv
      ((deg2BilinearCombPoly s l f).scale c) := by
  intro m
  have h1 : ∀ (xs : List (ℚ × QMLPoly n)),
      ((xs.map (fun t => (c * t.1, t.2))).foldr (fun t acc => ((t.2.mul t.2).scale t.1).add acc)
        (QMLPoly.zero n)).coeff m =
      c * (xs.foldr (fun t acc => ((t.2.mul t.2).scale t.1).add acc) (QMLPoly.zero n)).coeff m := by
    intro xs; induction xs with
    | nil => simp
    | cons x rest ih => simp only [List.map_cons, List.foldr_cons, QMLPoly.coeff_add,
        QMLPoly.coeff_scale, ih]; ring
  have h2 : ∀ (xs : List (ℚ × QMLPoly n)),
      ((xs.map (fun t => (c * t.1, t.2))).foldr (fun t acc => (t.2.scale t.1).add acc)
        (QMLPoly.zero n)).coeff m =
      c * (xs.foldr (fun t acc => (t.2.scale t.1).add acc) (QMLPoly.zero n)).coeff m := by
    intro xs; induction xs with
    | nil => simp
    | cons x rest ih => simp only [List.map_cons, List.foldr_cons, QMLPoly.coeff_add,
        QMLPoly.coeff_scale, ih]; ring
  have h3 : ∀ (xs : List (ℚ × Lit n × QMLPoly n)),
      ((xs.map (fun t => (c * t.1, t.2))).foldr
        (fun t acc => (((QMLPoly.ofLit t.2.1).mul t.2.2).scale t.1).add acc)
        (QMLPoly.zero n)).coeff m =
      c * (xs.foldr (fun t acc => (((QMLPoly.ofLit t.2.1).mul t.2.2).scale t.1).add acc)
        (QMLPoly.zero n)).coeff m := by
    intro xs; induction xs with
    | nil => simp
    | cons x rest ih => simp only [List.map_cons, List.foldr_cons, QMLPoly.coeff_add,
        QMLPoly.coeff_scale, ih]; ring
  dsimp only [deg2BilinearCombPoly]
  simp only [QMLPoly.coeff_scale, QMLPoly.coeff_add, h1, h2, h3]
  ring

private theorem lsPlus_round1_to_deg2_aux {n : Nat} (axioms : List (QMLPoly n))
    (steps : List (LSPlusStep n)) :
    ∀ (prev : List (LSPlusLine n)),
      lsPlusStepsValid axioms prev steps = true →
      (∀ i < prev.length, (prev.getD i (.zero n)).round ≤ 1 →
        ∃ rep : Deg2BilinearRep axioms,
          ((prev.getD i (.zero n)).round = 0 → rep.sqTerms = [] ∧ rep.liftTerms = []) ∧
          (deg2BilinearCombPoly rep.sqTerms rep.linTerms rep.liftTerms).Equiv
            (prev.getD i (.zero n)).poly) →
      ∀ i < (lsPlusRun prev steps).length,
        ((lsPlusRun prev steps).getD i (.zero n)).round ≤ 1 →
        ∃ rep : Deg2BilinearRep axioms,
          (((lsPlusRun prev steps).getD i (.zero n)).round = 0 →
            rep.sqTerms = [] ∧ rep.liftTerms = []) ∧
          (deg2BilinearCombPoly rep.sqTerms rep.linTerms rep.liftTerms).Equiv
            ((lsPlusRun prev steps).getD i (.zero n)).poly := by
  induction steps with
  | nil => intro prev _ hprev i hi hr; exact hprev i hi hr
  | cons s ss ih =>
      intro prev hv hprev i hi hr
      simp only [lsPlusStepsValid, Bool.and_eq_true] at hv
      refine ih (prev ++ [s.evalLine prev]) hv.2 (fun k hk hkr => ?_) i hi hr
      rw [List.length_append, List.length_singleton] at hk
      by_cases hlt : k < prev.length
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt] at hkr ⊢
        exact hprev k hlt hkr
      · have heq : k = prev.length := by omega
        subst heq
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hkr ⊢
        have hsv := hv.1
        cases s with
        | axiomPoly p =>
            simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
            refine ⟨⟨[], [(1, p)], [], (fun _ h => nomatch h), ?_, (fun _ h => nomatch h)⟩,
              fun _ => ⟨rfl, rfl⟩, ?_⟩
            · intro t ht; rcases List.mem_singleton.mp ht with rfl
              exact ⟨zero_le_one, Or.inl hsv.1, hsv.2⟩
            · intro m; simp [deg2BilinearCombPoly, LSPlusStep.evalLine]
        | axiomLit l =>
            refine ⟨⟨[], [(1, QMLPoly.ofLit l)], [], (fun _ h => nomatch h), ?_,
              (fun _ h => nomatch h)⟩, fun _ => ⟨rfl, rfl⟩, ?_⟩
            · intro t ht; rcases List.mem_singleton.mp ht with rfl
              exact ⟨zero_le_one, Or.inr (Or.inl ⟨l, rfl⟩), QMLPoly.maxDeg_ofLit_le l⟩
            · intro m; simp [deg2BilinearCombPoly, LSPlusStep.evalLine]
        | axiomOne =>
            refine ⟨⟨[], [(1, QMLPoly.one n)], [], (fun _ h => nomatch h), ?_,
              (fun _ h => nomatch h)⟩, fun _ => ⟨rfl, rfl⟩, ?_⟩
            · intro t ht; rcases List.mem_singleton.mp ht with rfl
              exact ⟨zero_le_one, Or.inr (Or.inr rfl), by simp⟩
            · intro m; simp [deg2BilinearCombPoly, LSPlusStep.evalLine]
        | add a b =>
            simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
            dsimp only [LSPlusStep.evalLine] at hkr ⊢
            have ha : (prev.getD a (.zero n)).round ≤ 1 := by omega
            have hb : (prev.getD b (.zero n)).round ≤ 1 := by omega
            obtain ⟨ra, ha0, haeq⟩ := hprev a hsv.1 ha
            obtain ⟨rb, hb0, hbeq⟩ := hprev b hsv.2 hb
            refine ⟨⟨ra.sqTerms ++ rb.sqTerms, ra.linTerms ++ rb.linTerms,
              ra.liftTerms ++ rb.liftTerms, ?_, ?_, ?_⟩, ?_, ?_⟩
            · intro t ht; rcases List.mem_append.mp ht with h | h
              · exact ra.sq_valid t h
              · exact rb.sq_valid t h
            · intro t ht; rcases List.mem_append.mp ht with h | h
              · exact ra.lin_valid t h
              · exact rb.lin_valid t h
            · intro t ht; rcases List.mem_append.mp ht with h | h
              · exact ra.lift_valid t h
              · exact rb.lift_valid t h
            · intro hr0
              have ha' := ha0 (by omega)
              have hb' := hb0 (by omega)
              simp [ha'.1, ha'.2, hb'.1, hb'.2]
            · exact (deg2BilinearCombPoly_append _ _ _ _ _ _).trans
                ((QMLPoly.equiv_add haeq hbeq).trans (QMLPoly.compress_equiv _).symm)
        | scale c a =>
            simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
            dsimp only [LSPlusStep.evalLine] at hkr ⊢
            obtain ⟨ra, ha0, haeq⟩ := hprev a hsv.1 hkr
            refine ⟨⟨ra.sqTerms.map (fun t => (c * t.1, t.2)),
              ra.linTerms.map (fun t => (c * t.1, t.2)),
              ra.liftTerms.map (fun t => (c * t.1, t.2)), ?_, ?_, ?_⟩, ?_, ?_⟩
            · intro t ht; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
              exact ⟨mul_nonneg hsv.2 (ra.sq_valid x hx).1, (ra.sq_valid x hx).2⟩
            · intro t ht; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
              exact ⟨mul_nonneg hsv.2 (ra.lin_valid x hx).1, (ra.lin_valid x hx).2⟩
            · intro t ht; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
              exact ⟨mul_nonneg hsv.2 (ra.lift_valid x hx).1, (ra.lift_valid x hx).2⟩
            · intro hr0
              have ha' := ha0 hr0
              simp [ha'.1, ha'.2]
            · exact (deg2BilinearCombPoly_scale c _ _ _).trans
                ((QMLPoly.equiv_scale c haeq).trans (QMLPoly.compress_equiv _).symm)
        | liftLit l a =>
            simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
            dsimp only [LSPlusStep.evalLine] at hkr ⊢
            have ha0_r : (prev.getD a (.zero n)).round = 0 := by omega
            obtain ⟨ra, ha0, haeq⟩ := hprev a hsv.1 (by omega)
            obtain ⟨hsq0, hlift0⟩ := ha0 ha0_r
            refine ⟨⟨[], [], ra.linTerms.map (fun t => (t.1, l, t.2)),
              (fun _ h => nomatch h), (fun _ h => nomatch h), ?_⟩,
              fun h => by omega, ?_⟩
            · intro t ht; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
              exact ra.lin_valid x hx
            · have hlin : (ra.linTerms.foldr (fun t acc => (t.2.scale t.1).add acc)
                  (QMLPoly.zero n)).Equiv (prev.getD a (.zero n)).poly := by
                have hcb := haeq
                dsimp only [deg2BilinearCombPoly] at hcb
                rw [hsq0, hlift0] at hcb
                refine QMLPoly.Equiv.trans ?_ hcb
                intro m; simp
              have hmul : (((ra.linTerms.map (fun t => (t.1, l, t.2))).foldr
                  (fun t acc => (((QMLPoly.ofLit t.2.1).mul t.2.2).scale t.1).add acc)
                  (QMLPoly.zero n))).Equiv
                  ((QMLPoly.ofLit l).mul (ra.linTerms.foldr (fun t acc => (t.2.scale t.1).add acc)
                    (QMLPoly.zero n))) := by
                clear hlin haeq
                induction ra.linTerms with
                | nil =>
                    intro m
                    rw [QMLPoly.coeff_mul]
                    change ({ terms := [] } : QMLPoly n).coeff m = _
                    have hzero : ({ terms := [] } : QMLPoly n).coeff m = 0 := rfl
                    rw [hzero]
                    symm
                    exact ratSum_zero_of_all (fun _ _ => by simp [QMLPoly.zero, ratSum])
                | cons t rest iht =>
                    simp only [List.map_cons, List.foldr_cons]
                    refine (QMLPoly.equiv_add (QMLPoly.mul_scale_equiv t.1 (QMLPoly.ofLit l) t.2).symm
                      iht).trans ?_
                    exact (QMLPoly.mul_add_equiv (QMLPoly.ofLit l) (t.2.scale t.1) _).symm
              refine (QMLPoly.Equiv.trans ?_ (QMLPoly.equiv_mul (QMLPoly.Equiv.refl _) hlin)).trans
                (QMLPoly.compress_equiv _).symm
              dsimp only [deg2BilinearCombPoly]
              refine (QMLPoly.Equiv.trans ?_ hmul)
              intro m; simp
        | sqCut c q =>
            simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
            dsimp only [LSPlusStep.evalLine] at hkr ⊢
            refine ⟨⟨[(c, q)], [], [], ?_, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩,
              fun h => by omega, ?_⟩
            · intro t ht; rcases List.mem_singleton.mp ht with rfl
              exact hsv
            · refine QMLPoly.Equiv.trans ?_ (QMLPoly.compress_equiv _).symm
              intro m; simp [deg2BilinearCombPoly]
        | projectLinear a =>
            simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
            dsimp only [LSPlusStep.evalLine] at hkr ⊢
            obtain ⟨ra, ha0, haeq⟩ := hprev a hsv.1 hkr
            exact ⟨ra, ha0, haeq.trans (QMLPoly.compress_equiv _).symm⟩

private theorem lsPlusStepShift_sim {n : Nat} (axioms : List (QMLPoly n))
    (pref : List (LSPlusLine n)) (steps : List (LSPlusStep n)) :
    ∀ (acc : List (LSPlusLine n)),
      lsPlusStepsValid axioms acc steps = true →
      lsPlusStepsValid axioms (pref ++ acc) (steps.map (lsPlusStepShift pref.length)) = true ∧
      lsPlusRun (pref ++ acc) (steps.map (lsPlusStepShift pref.length)) = pref ++ lsPlusRun acc steps := by
  induction steps with
  | nil => intro acc _; exact ⟨rfl, rfl⟩
  | cons s ss ih =>
      intro acc hval
      simp only [lsPlusStepsValid, Bool.and_eq_true] at hval
      have hget : ∀ i < acc.length,
          (pref ++ acc).getD (i + pref.length) (.zero n) = acc.getD i (.zero n) := by
        intro i _
        simp only [List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_add_left pref.length i),
          Nat.add_sub_cancel]
      have hvs : (lsPlusStepShift pref.length s).isValid axioms (pref ++ acc) =
          s.isValid axioms acc := by
        cases s with
        | axiomPoly p => rfl
        | axiomLit l => rfl
        | axiomOne => rfl
        | add i j =>
            simp only [lsPlusStepShift, LSPlusStep.isValid, List.length_append]
            have h1 : decide (i + pref.length < pref.length + acc.length) = decide (i < acc.length) := by
              by_cases hi : i < acc.length <;> simp [hi] <;> omega
            have h2 : decide (j + pref.length < pref.length + acc.length) = decide (j < acc.length) := by
              by_cases hj : j < acc.length <;> simp [hj] <;> omega
            rw [h1, h2]
        | scale c i =>
            simp only [lsPlusStepShift, LSPlusStep.isValid, List.length_append]
            have h1 : decide (i + pref.length < pref.length + acc.length) = decide (i < acc.length) := by
              by_cases hi : i < acc.length <;> simp [hi] <;> omega
            rw [h1]
        | liftLit l i =>
            simp only [lsPlusStepShift, LSPlusStep.isValid, List.length_append]
            have h1 : decide (i + pref.length < pref.length + acc.length) = decide (i < acc.length) := by
              by_cases hi : i < acc.length <;> simp [hi] <;> omega
            by_cases hi : i < acc.length
            · rw [h1, hget i hi]
            · simp [h1, hi]
        | sqCut c q => rfl
        | projectLinear i =>
            simp only [lsPlusStepShift, LSPlusStep.isValid, List.length_append]
            have h1 : decide (i + pref.length < pref.length + acc.length) = decide (i < acc.length) := by
              by_cases hi : i < acc.length <;> simp [hi] <;> omega
            by_cases hi : i < acc.length
            · rw [h1, hget i hi]
            · simp [h1, hi]
      have hev : (lsPlusStepShift pref.length s).evalLine (pref ++ acc) = s.evalLine acc := by
        have hsv1 := hval.1
        cases s with
        | axiomPoly p => rfl
        | axiomLit l => rfl
        | axiomOne => rfl
        | add i j =>
            simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv1
            dsimp only [lsPlusStepShift, LSPlusStep.evalLine]
            rw [hget i hsv1.1, hget j hsv1.2]
        | scale c i =>
            simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv1
            dsimp only [lsPlusStepShift, LSPlusStep.evalLine]
            rw [hget i hsv1.1]
        | liftLit l i =>
            simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv1
            dsimp only [lsPlusStepShift, LSPlusStep.evalLine]
            rw [hget i hsv1.1]
        | sqCut c q => rfl
        | projectLinear i =>
            simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv1
            dsimp only [lsPlusStepShift, LSPlusStep.evalLine]
            rw [hget i hsv1.1]
      simp only [List.map_cons, lsPlusStepsValid, lsPlusRun, Bool.and_eq_true, hvs, hev]
      have hrec := ih (acc ++ [s.evalLine acc]) hval.2
      rw [← List.append_assoc] at hrec
      exact ⟨⟨hval.1, hrec.1⟩, hrec.2⟩

/-- Bundled `LS₊` derivation producing a polynomial equivalent to `target` with explicit
degree bound `degB` and round bound `roundB`. -/
structure LSPlusDeriv {n : Nat} (axioms : List (QMLPoly n)) (degB roundB : Nat)
    (target : QMLPoly n) where
  -- Sequence of `LS₊` steps deriving `target`.
  steps : List (LSPlusStep n)
  -- Sequential validity of `steps`.
  valid : lsPlusStepsValid axioms [] steps = true
  -- Non-emptiness of `steps`.
  nonempty : steps ≠ []
  -- Degree bound on the final line.
  last_deg : ((lsPlusRun [] steps).getD (steps.length - 1) (.zero n)).degBound ≤ degB
  -- Round bound on the final line.
  last_round : ((lsPlusRun [] steps).getD (steps.length - 1) (.zero n)).round ≤ roundB
  -- Final derived polynomial is equivalent to `target`.
  derives_target : ((lsPlusRun [] steps).getD (steps.length - 1) (.zero n)).poly.Equiv target

private theorem lsPlusRun_last_eq {n : Nat} (prev : List (LSPlusLine n)) (s : LSPlusStep n) :
    ((lsPlusRun prev [s]).getD prev.length (.zero n)) = s.evalLine prev := by
  simp only [lsPlusRun, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

/-- Convert an `LSPlusDeriv` of degree `1` into an `LSPlusRoundDeriv`. -/
def LSPlusDeriv.toLSPlusRoundDeriv {n r : Nat} {axioms : List (QMLPoly n)} {target : QMLPoly n}
    (D : LSPlusDeriv axioms 1 r target) : LSPlusRoundDeriv axioms r target where
  steps := D.steps
  valid := D.valid
  nonempty := D.nonempty
  last_linear := D.last_deg
  last_round_le := D.last_round
  derives_target := D.derives_target

/-- Convert an `LSPlusDeriv` of `QMLPoly.const n (-denom)` (`0 < denom`) into an `LSPlusProof`. -/
def LSPlusDeriv.toLSPlusProof {n d r : Nat} {axioms : List (QMLPoly n)} {denom : ℚ}
    (hpos : 0 < denom) (D : LSPlusDeriv axioms d r (QMLPoly.const n (-denom))) :
    LSPlusProof axioms where
  denom := denom
  denom_pos := hpos
  steps := D.steps
  valid := D.valid
  nonempty := D.nonempty
  last_refutes := (QMLPoly.equivBool_eq_true_iff _ _).mpr D.derives_target

/-- Round bound of `D.toLSPlusProof hpos` is at most `r`. -/
theorem LSPlusDeriv.toLSPlusProof_rounds_le {n d r : Nat} {axioms : List (QMLPoly n)}
    {denom : ℚ} (hpos : 0 < denom) (D : LSPlusDeriv axioms d r (QMLPoly.const n (-denom))) :
    (D.toLSPlusProof hpos).rounds ≤ r :=
  D.last_round

/-- Size of `D.toLSPlusProof hpos` equals `D.steps.length`. -/
theorem LSPlusDeriv.toLSPlusProof_size {n d r : Nat} {axioms : List (QMLPoly n)}
    {denom : ℚ} (hpos : 0 < denom) (D : LSPlusDeriv axioms d r (QMLPoly.const n (-denom))) :
    (D.toLSPlusProof hpos).size = D.steps.length :=
  rfl

/-- Cast target polynomial equivalence along `QMLPoly.Equiv`. -/
def LSPlusDeriv.castEq {n d r : Nat} {axioms : List (QMLPoly n)} {p q : QMLPoly n}
    (h : p.Equiv q) (D : LSPlusDeriv axioms d r p) : LSPlusDeriv axioms d r q where
  steps := D.steps
  valid := D.valid
  nonempty := D.nonempty
  last_deg := D.last_deg
  last_round := D.last_round
  derives_target := D.derives_target.trans h

/-- Relax degree and round bounds of an `LSPlusDeriv`. -/
def LSPlusDeriv.mono {n d₁ d₂ r₁ r₂ : Nat} {axioms : List (QMLPoly n)} {p : QMLPoly n}
    (hd : d₁ ≤ d₂) (hr : r₁ ≤ r₂) (D : LSPlusDeriv axioms d₁ r₁ p) :
    LSPlusDeriv axioms d₂ r₂ p where
  steps := D.steps
  valid := D.valid
  nonempty := D.nonempty
  last_deg := le_trans D.last_deg hd
  last_round := le_trans D.last_round hr
  derives_target := D.derives_target

/-- Round-`0` derivation of an axiom `p ∈ axioms` (`p.maxDeg ≤ 1`). -/
def LSPlusDeriv.axiomPoly {n : Nat} {axioms : List (QMLPoly n)} {p : QMLPoly n}
    (hp : p ∈ axioms) (hdeg : p.maxDeg ≤ 1) : LSPlusDeriv axioms 1 0 p where
  steps := [.axiomPoly p]
  valid := by simp [lsPlusStepsValid, LSPlusStep.isValid, hp, hdeg]
  nonempty := List.cons_ne_nil _ _
  last_deg := by simp [lsPlusRun, LSPlusStep.evalLine]
  last_round := by simp [lsPlusRun, LSPlusStep.evalLine]
  derives_target := by simp [lsPlusRun, LSPlusStep.evalLine, QMLPoly.Equiv.refl]

/-- Round-`0` derivation of hypercube literal axiom `QMLPoly.ofLit l`. -/
def LSPlusDeriv.axiomLit {n : Nat} (axioms : List (QMLPoly n)) (l : Lit n) :
    LSPlusDeriv axioms 1 0 (QMLPoly.ofLit l) where
  steps := [.axiomLit l]
  valid := by simp [lsPlusStepsValid, LSPlusStep.isValid]
  nonempty := List.cons_ne_nil _ _
  last_deg := by simp [lsPlusRun, LSPlusStep.evalLine]
  last_round := by simp [lsPlusRun, LSPlusStep.evalLine]
  derives_target := by simp [lsPlusRun, LSPlusStep.evalLine, QMLPoly.Equiv.refl]

/-- Round-`0` derivation of constant `1 ≥ 0`. -/
def LSPlusDeriv.axiomOne {n : Nat} (axioms : List (QMLPoly n)) :
    LSPlusDeriv axioms 1 0 (QMLPoly.one n) where
  steps := [.axiomOne]
  valid := by simp [lsPlusStepsValid, LSPlusStep.isValid]
  nonempty := List.cons_ne_nil _ _
  last_deg := by simp [lsPlusRun, LSPlusStep.evalLine]
  last_round := by simp [lsPlusRun, LSPlusStep.evalLine]
  derives_target := by simp [lsPlusRun, LSPlusStep.evalLine, QMLPoly.Equiv.refl]

/-- Round-`0` derivation of `0 ≥ 0`. -/
def LSPlusDeriv.zero {n : Nat} (axioms : List (QMLPoly n)) :
    LSPlusDeriv axioms 1 0 (QMLPoly.zero n) where
  steps := [.axiomOne, .scale 0 0]
  valid := by simp [lsPlusStepsValid, LSPlusStep.isValid, lsPlusRun]
  nonempty := List.cons_ne_nil _ _
  last_deg := by simp [lsPlusRun, LSPlusStep.evalLine]
  last_round := by simp [lsPlusRun, LSPlusStep.evalLine]
  derives_target := by
    have heq : ((lsPlusRun [] [LSPlusStep.axiomOne, LSPlusStep.scale 0 0]).getD 1
        (LSPlusLine.zero n)).poly.Equiv (QMLPoly.zero n) := by
      dsimp only [lsPlusRun, LSPlusStep.evalLine]
      simp only [List.nil_append, List.singleton_append, List.getD_eq_getElem?_getD,
        List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      refine (QMLPoly.compress_equiv _).trans ?_
      intro m
      simp
    simpa [lsPlusRun] using heq

/-- Round-`1` derivation of a rational square cut `(q.mul q).scale c` (`0 ≤ c`, `q.maxDeg ≤ 1`). -/
def LSPlusDeriv.sqCut {n : Nat} (axioms : List (QMLPoly n)) (c : ℚ) (hc : 0 ≤ c)
    (q : QMLPoly n) (hq : q.maxDeg ≤ 1) :
    LSPlusDeriv axioms 2 1 ((q.mul q).scale c) where
  steps := [.sqCut c q]
  valid := by simp [lsPlusStepsValid, LSPlusStep.isValid, hc, hq]
  nonempty := List.cons_ne_nil _ _
  last_deg := by simp [lsPlusRun, LSPlusStep.evalLine]
  last_round := by simp [lsPlusRun, LSPlusStep.evalLine]
  derives_target := by
    simp only [lsPlusRun, List.length_cons, List.length_nil, Nat.add_sub_cancel]
    exact QMLPoly.compress_equiv _

/-- Round-`1` derivation of `c · sqCutMod01 f` for any `AffineForm n` (`0 ≤ c`). -/
def LSPlusDeriv.ofAffineSq {n : Nat} (axioms : List (QMLPoly n)) (c : ℚ) (hc : 0 ≤ c)
    (f : AffineForm n) : LSPlusDeriv axioms 2 1 ((sqCutMod01 f).scale c) :=
  (LSPlusDeriv.sqCut axioms c hc f.toQMLPoly f.toQMLPoly_maxDeg_le).castEq
    (QMLPoly.equiv_scale c (sqCutMod01_equiv f).symm)

private theorem lsPlusRun_snoc_getD {n : Nat} (steps : List (LSPlusStep n)) (s : LSPlusStep n) :
    (lsPlusRun [] (steps ++ [s])).getD ((steps ++ [s]).length - 1) (.zero n) =
      s.evalLine (lsPlusRun [] steps) := by
  rw [lsPlusRun_append, List.length_append, List.length_singleton, Nat.add_sub_cancel]
  have hlen : steps.length = (lsPlusRun [] steps).length := by
    rw [lsPlusRun_length, List.length_nil, Nat.zero_add]
  conv_lhs => arg 2; rw [hlen]
  exact lsPlusRun_last_eq _ _

/-- Scale an `LSPlusDeriv` by `c ≥ 0`. -/
def LSPlusDeriv.scale {n d r : Nat} {axioms : List (QMLPoly n)} {p : QMLPoly n}
    (c : ℚ) (hc : 0 ≤ c) (D : LSPlusDeriv axioms d r p) :
    LSPlusDeriv axioms d r (p.scale c) :=
  have hlen : (lsPlusRun [] D.steps).length = D.steps.length := by
    rw [lsPlusRun_length, List.length_nil, Nat.zero_add]
  have hpos : 0 < D.steps.length := List.length_pos_of_ne_nil D.nonempty
  have hlt : D.steps.length - 1 < (lsPlusRun [] D.steps).length := by
    rw [hlen]; exact Nat.sub_lt hpos Nat.one_pos
  { steps := D.steps ++ [.scale c (D.steps.length - 1)]
    valid := by
      rw [lsPlusStepsValid_append, D.valid]
      simp only [lsPlusStepsValid, LSPlusStep.isValid, hlt, hc, decide_true, Bool.and_self,
        Bool.true_and]
    nonempty := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    last_deg := by
      rw [lsPlusRun_snoc_getD]
      exact D.last_deg
    last_round := by
      rw [lsPlusRun_snoc_getD]
      exact D.last_round
    derives_target := by
      rw [lsPlusRun_snoc_getD]
      dsimp only [LSPlusStep.evalLine]
      exact (QMLPoly.compress_equiv _).trans (QMLPoly.equiv_scale c D.derives_target) }

/-- Add two `LSPlusDeriv`s via shifted block composition. -/
def LSPlusDeriv.add {n d₁ d₂ r₁ r₂ : Nat} {axioms : List (QMLPoly n)} {p₁ p₂ : QMLPoly n}
    (D₁ : LSPlusDeriv axioms d₁ r₁ p₁) (D₂ : LSPlusDeriv axioms d₂ r₂ p₂) :
    LSPlusDeriv axioms (max d₁ d₂) (max r₁ r₂) (p₁.add p₂) :=
  let pref := lsPlusRun [] D₁.steps
  let run₂ := lsPlusRun [] D₂.steps
  let s₂ := D₂.steps.map (lsPlusStepShift D₁.steps.length)
  have hlen₁ : pref.length = D₁.steps.length := by
    dsimp only [pref]; rw [lsPlusRun_length, List.length_nil, Nat.zero_add]
  have hlen₂ : run₂.length = D₂.steps.length := by
    dsimp only [run₂]; rw [lsPlusRun_length, List.length_nil, Nat.zero_add]
  have hpos₁ : 0 < D₁.steps.length := List.length_pos_of_ne_nil D₁.nonempty
  have hpos₂ : 0 < D₂.steps.length := List.length_pos_of_ne_nil D₂.nonempty
  have hsh := lsPlusStepShift_sim axioms pref D₂.steps [] D₂.valid
  have hrun_mid : lsPlusRun [] (D₁.steps ++ s₂) = pref ++ run₂ := by
    rw [lsPlusRun_append]
    dsimp only [s₂]
    rw [← hlen₁]
    simpa [List.append_nil] using hsh.2
  have hidx₁ : D₁.steps.length - 1 < (pref ++ run₂).length := by
    rw [List.length_append, hlen₁]; omega
  have hidx₂ : D₁.steps.length + D₂.steps.length - 1 < (pref ++ run₂).length := by
    rw [List.length_append, hlen₁, hlen₂]; omega
  have hget₁ : (pref ++ run₂).getD (D₁.steps.length - 1) (.zero n) =
      pref.getD (D₁.steps.length - 1) (.zero n) := by
    have hlt₁ : D₁.steps.length - 1 < pref.length := by rw [hlen₁]; exact Nat.sub_lt hpos₁ Nat.one_pos
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt₁]
  have hget₂ : (pref ++ run₂).getD (D₁.steps.length + D₂.steps.length - 1) (.zero n) =
      run₂.getD (D₂.steps.length - 1) (.zero n) := by
    have heq : D₁.steps.length + D₂.steps.length - 1 = pref.length + (D₂.steps.length - 1) := by
      rw [hlen₁]; omega
    rw [heq]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
  { steps := (D₁.steps ++ s₂) ++ [.add (D₁.steps.length - 1) (D₁.steps.length + D₂.steps.length - 1)]
    valid := by
      rw [lsPlusStepsValid_append, lsPlusStepsValid_append, D₁.valid]
      have hsh_v : lsPlusStepsValid axioms pref s₂ = true := by
        dsimp only [s₂]; rw [← hlen₁]
        simpa [List.append_nil] using hsh.1
      rw [hsh_v, hrun_mid]
      simp only [lsPlusStepsValid, LSPlusStep.isValid, hidx₁, hidx₂, Bool.and_self, Bool.true_and]
      rfl
    nonempty := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    last_deg := by
      rw [lsPlusRun_snoc_getD, hrun_mid]
      dsimp only [LSPlusStep.evalLine]
      rw [hget₁, hget₂]
      exact max_le (le_trans D₁.last_deg (le_max_left _ _)) (le_trans D₂.last_deg (le_max_right _ _))
    last_round := by
      rw [lsPlusRun_snoc_getD, hrun_mid]
      dsimp only [LSPlusStep.evalLine]
      rw [hget₁, hget₂]
      exact max_le (le_trans D₁.last_round (le_max_left _ _))
        (le_trans D₂.last_round (le_max_right _ _))
    derives_target := by
      rw [lsPlusRun_snoc_getD, hrun_mid]
      dsimp only [LSPlusStep.evalLine]
      rw [hget₁, hget₂]
      exact (QMLPoly.compress_equiv _).trans (QMLPoly.equiv_add D₁.derives_target D₂.derives_target) }

/-- Lift a degree-`1` `LSPlusDeriv` by literal `l : Lit n`, increasing round bound by `1`. -/
def LSPlusDeriv.liftLit {n r : Nat} {axioms : List (QMLPoly n)} {p : QMLPoly n}
    (l : Lit n) (D : LSPlusDeriv axioms 1 r p) :
    LSPlusDeriv axioms 2 (r + 1) ((QMLPoly.ofLit l).mul p) :=
  have hlen : (lsPlusRun [] D.steps).length = D.steps.length := by
    rw [lsPlusRun_length, List.length_nil, Nat.zero_add]
  have hpos : 0 < D.steps.length := List.length_pos_of_ne_nil D.nonempty
  have hlt : D.steps.length - 1 < (lsPlusRun [] D.steps).length := by
    rw [hlen]; exact Nat.sub_lt hpos Nat.one_pos
  { steps := D.steps ++ [.liftLit l (D.steps.length - 1)]
    valid := by
      rw [lsPlusStepsValid_append, D.valid]
      simp only [lsPlusStepsValid, LSPlusStep.isValid, hlt, D.last_deg, decide_true, Bool.and_self,
        Bool.true_and]
    nonempty := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    last_deg := by
      rw [lsPlusRun_snoc_getD]
      simp [LSPlusStep.evalLine]
    last_round := by
      rw [lsPlusRun_snoc_getD]
      exact Nat.succ_le_succ D.last_round
    derives_target := by
      rw [lsPlusRun_snoc_getD]
      dsimp only [LSPlusStep.evalLine]
      exact (QMLPoly.compress_equiv _).trans
        (QMLPoly.equiv_mul (QMLPoly.Equiv.refl _) D.derives_target) }

/-- Project a line whose quadratic terms have cancelled (`qmlSemDeg p ≤ 1`) to `degBound = 1`. -/
def LSPlusDeriv.projectLinear {n d r : Nat} {axioms : List (QMLPoly n)} {p : QMLPoly n}
    (hp : qmlSemDeg p ≤ 1) (D : LSPlusDeriv axioms d r p) :
    LSPlusDeriv axioms 1 r p :=
  have hlen : (lsPlusRun [] D.steps).length = D.steps.length := by
    rw [lsPlusRun_length, List.length_nil, Nat.zero_add]
  have hpos : 0 < D.steps.length := List.length_pos_of_ne_nil D.nonempty
  have hlt : D.steps.length - 1 < (lsPlusRun [] D.steps).length := by
    rw [hlen]; exact Nat.sub_lt hpos Nat.one_pos
  have hsem : qmlSemDeg ((lsPlusRun [] D.steps).getD (D.steps.length - 1) (.zero n)).poly ≤ 1 := by
    rwa [qmlSemDeg_eq_of_equiv D.derives_target]
  { steps := D.steps ++ [.projectLinear (D.steps.length - 1)]
    valid := by
      rw [lsPlusStepsValid_append, D.valid]
      simp only [lsPlusStepsValid, LSPlusStep.isValid, hlt, hsem, decide_true, Bool.and_self,
        Bool.true_and]
    nonempty := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    last_deg := by
      rw [lsPlusRun_snoc_getD]
      simp [LSPlusStep.evalLine]
    last_round := by
      rw [lsPlusRun_snoc_getD]
      exact D.last_round
    derives_target := by
      rw [lsPlusRun_snoc_getD]
      dsimp only [LSPlusStep.evalLine]
      exact (QMLPoly.compress_equiv _).trans D.derives_target }

/-- Sum a finite list of `LSPlusDeriv`s (`foldr add (QMLPoly.zero n)`). -/
def LSPlusDeriv.sumList {α : Type} {n d r : Nat} {axioms : List (QMLPoly n)}
    (xs : List α) (f : α → QMLPoly n) (h : ∀ x ∈ xs, LSPlusDeriv axioms d r (f x)) :
    LSPlusDeriv axioms (max 1 d) r (xs.foldr (fun x acc => (f x).add acc) (QMLPoly.zero n)) :=
  match xs with
  | [] => (LSPlusDeriv.zero axioms).mono (le_max_left 1 d) (Nat.zero_le r)
  | x :: rest =>
      let head := (h x List.mem_cons_self).mono (le_max_right 1 d) (le_refl r)
      let tail := LSPlusDeriv.sumList rest f (fun y hy => h y (List.mem_cons_of_mem _ hy))
      (head.add tail).mono (by simp) (by simp)

/-- **Exact Round-`1` `LS₊` / Degree-`2` Bilinear `SoS` Characterization (`lsPlus_round1_iff_deg2_sos`):**
A linear axiom system `axioms` admits a `1`-round `LS₊` refutation if and only if it admits a
static degree-`2` bilinear Sum-of-Squares refutation `Deg2BilinearSoSRefutation axioms`. -/
theorem lsPlus_round1_iff_deg2_sos {n : Nat} (axioms : List (QMLPoly n)) :
    (∃ π : LSPlusProof axioms, π.rounds ≤ 1) ↔ Nonempty (Deg2BilinearSoSRefutation axioms) := by
  constructor
  · rintro ⟨π, hround⟩
    have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
    have hlt : π.steps.length - 1 < (lsPlusRun [] π.steps).length := by
      rw [lsPlusRun_length, List.length_nil, Nat.zero_add]
      exact Nat.sub_lt hpos Nat.one_pos
    obtain ⟨rep, _, heq⟩ := lsPlus_round1_to_deg2_aux axioms π.steps [] π.valid
      (fun _ h => False.elim (Nat.not_lt_zero _ h)) (π.steps.length - 1) hlt hround
    let cInv : ℚ := 1 / π.denom
    have hcInv : 0 ≤ cInv := div_nonneg zero_le_one (le_of_lt π.denom_pos)
    have hden_ne : π.denom ≠ 0 := ne_of_gt π.denom_pos
    refine ⟨⟨rep.sqTerms.map (fun t => (cInv * t.1, t.2)),
      rep.linTerms.map (fun t => (cInv * t.1, t.2)),
      rep.liftTerms.map (fun t => (cInv * t.1, t.2)), ?_, ?_, ?_, ?_⟩⟩
    · intro t ht; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
      exact ⟨mul_nonneg hcInv (rep.sq_valid x hx).1, (rep.sq_valid x hx).2⟩
    · intro t ht; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
      exact ⟨mul_nonneg hcInv (rep.lin_valid x hx).1, (rep.lin_valid x hx).2⟩
    · intro t ht; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
      exact ⟨mul_nonneg hcInv (rep.lift_valid x hx).1, (rep.lift_valid x hx).2⟩
    · have href := (QMLPoly.equivBool_eq_true_iff _ _).mp π.last_refutes
      refine (deg2BilinearCombPoly_scale cInv _ _ _).trans ?_
      refine (QMLPoly.equiv_scale cInv (heq.trans href)).trans ?_
      intro m
      simp only [QMLPoly.coeff_scale, QMLPoly.coeff_const]
      by_cases hm : m = Monomial.one n
      · subst hm; simp [cInv, hden_ne]
      · have hm' : Monomial.one n ≠ m := fun e => hm e.symm
        simp [hm, hm']
  · rintro ⟨R⟩
    have mkBoxDeriv : ∀ (p : QMLPoly n), BoxOrAxiom axioms p → p.maxDeg ≤ 1 →
        LSPlusDeriv axioms 1 0 p := by
      intro p hp hd
      by_cases ha : p ∈ axioms
      · exact LSPlusDeriv.axiomPoly ha hd
      · by_cases h1 : p = QMLPoly.one n
        · exact h1 ▸ LSPlusDeriv.axiomOne axioms
        · have hl : ∃ l : Lit n, p = QMLPoly.ofLit l := by
            rcases hp with h | h | h
            · exact False.elim (ha h)
            · exact h
            · exact False.elim (h1 h)
          exact (Classical.choose_spec hl) ▸ LSPlusDeriv.axiomLit axioms (Classical.choose hl)
    have hsq : ∀ t ∈ R.sqTerms, LSPlusDeriv axioms 2 1 ((t.2.mul t.2).scale t.1) := by
      intro t ht
      exact LSPlusDeriv.sqCut axioms t.1 (R.sq_valid t ht).1 t.2 (R.sq_valid t ht).2
    have hlin : ∀ t ∈ R.linTerms, LSPlusDeriv axioms 2 1 (t.2.scale t.1) := by
      intro t ht
      have h := R.lin_valid t ht
      exact ((mkBoxDeriv t.2 h.2.1 h.2.2).scale t.1 h.1).mono (by decide) (Nat.zero_le 1)
    have hlift : ∀ t ∈ R.liftTerms,
        LSPlusDeriv axioms 2 1 (((QMLPoly.ofLit t.2.1).mul t.2.2).scale t.1) := by
      intro t ht
      have h := R.lift_valid t ht
      exact ((mkBoxDeriv t.2.2 h.2.1 h.2.2).liftLit t.2.1).scale t.1 h.1
    let d1 := LSPlusDeriv.sumList R.sqTerms (fun t => (t.2.mul t.2).scale t.1) hsq
    let d2 := LSPlusDeriv.sumList R.linTerms (fun t => t.2.scale t.1) hlin
    let d3 := LSPlusDeriv.sumList R.liftTerms (fun t => ((QMLPoly.ofLit t.2.1).mul t.2.2).scale t.1)
      hlift
    let dAll : LSPlusDeriv axioms 2 1 (deg2BilinearCombPoly R.sqTerms R.linTerms R.liftTerms) :=
      ((d1.add d2).add d3).mono (by simp) (by simp)
    let dRef : LSPlusDeriv axioms 1 1 (QMLPoly.const n (-1)) :=
      (dAll.castEq R.refutes).projectLinear (by
        have hc : (QMLPoly.const n (-1)).maxDeg = 0 := by simp
        exact le_trans (qmlSemDeg_le_maxDeg _) (by omega))
    let π := dRef.toLSPlusProof zero_lt_one
    exact ⟨π, dRef.toLSPlusProof_rounds_le zero_lt_one⟩

private def findEmptyAxTerm {n : Nat} : List (SoSAxiomTerm n) → Option (SoSAxiomTerm n)
  | [] => none
  | t :: rest => if t.clause.isEmpty then some t else findEmptyAxTerm rest

private theorem findEmptyAxTerm_some {n : Nat} {xs : List (SoSAxiomTerm n)} {t : SoSAxiomTerm n}
    (h : findEmptyAxTerm xs = some t) : t ∈ xs ∧ t.clause.isEmpty = true := by
  induction xs with
  | nil => simp [findEmptyAxTerm] at h
  | cons x rest ih =>
      dsimp only [findEmptyAxTerm] at h
      split_ifs at h with hx
      · cases h; exact ⟨List.mem_cons_self, hx⟩
      · obtain ⟨hm, he⟩ := ih h
        exact ⟨List.mem_cons_of_mem _ hm, he⟩

private theorem findEmptyAxTerm_none {n : Nat} {xs : List (SoSAxiomTerm n)}
    (h : findEmptyAxTerm xs = none) : ∀ t ∈ xs, t.clause.isEmpty = false := by
  induction xs with
  | nil => intro t ht; cases ht
  | cons x rest ih =>
      intro t ht
      dsimp only [findEmptyAxTerm] at h
      by_cases hx : x.clause.isEmpty = true
      · simp [hx] at h
      · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h
        rcases List.mem_cons.mp ht with rfl | hr
        · exact Bool.eq_false_iff.mpr hx
        · exact ih h t hr

private def deg2_sosProof_to_lsPlus_deriv {n : Nat} {cnf : CNF n} (π : SoSProof cnf)
    (hdeg : π.degree ≤ 2) : LSPlusDeriv (cnfToQMLAxioms cnf) 2 1 (QMLPoly.const n (-1)) :=
  match hEmpty : findEmptyAxTerm π.axTerms with
  | some t0 =>
      have ht0_spec := findEmptyAxTerm_some hEmpty
      have hc0_mem : t0.clause ∈ cnf :=
        of_decide_eq_true ((List.all_eq_true.mp π.clauses_valid) t0 ht0_spec.1)
      have hax0_mem : QMLPoly.ofClause t0.clause ∈ cnfToQMLAxioms cnf :=
        List.mem_map.mpr ⟨t0.clause, hc0_mem, rfl⟩
      have hc0_deg : (QMLPoly.ofClause t0.clause).maxDeg ≤ 1 := by
        have h1 := QMLPoly.maxDeg_ofClause_le t0.clause
        have h2 : clauseAxDeg t0.clause ≤ 1 := by dsimp only [clauseAxDeg]; split_ifs <;> omega
        omega
      have hc0_nil : t0.clause = [] := by
        cases hc : t0.clause with
        | nil => rfl
        | cons _ _ => simp [hc] at ht0_spec
      have heq0 : (QMLPoly.ofClause t0.clause).Equiv (QMLPoly.const n (-1)) := by
        refine qmlPoly_equiv_of_forall_eval fun a => ?_
        rw [hc0_nil, QMLPoly.ofClause, QMLPoly.evalQ_ofMLPoly, clausePoly_eval_eq, QMLPoly.evalQ_const]
        simp [intSum_nil]
      ((LSPlusDeriv.axiomPoly hax0_mem hc0_deg).castEq heq0).mono (by decide) (Nat.zero_le 1)
  | none =>
      have hnonempty := findEmptyAxTerm_none hEmpty
      have hsq : ∀ t ∈ π.sqTerms,
          LSPlusDeriv (cnfToQMLAxioms cnf) 2 1 ((t.poly.mul t.poly).scale t.coeff) := fun t ht =>
        have htd : t.poly.maxDeg ≤ 1 := by
          have h2 := π.sqTerm_deg_le ht
          omega
        LSPlusDeriv.sqCut (cnfToQMLAxioms cnf) t.coeff t.coeff_nonneg t.poly htd
      have hax : ∀ t ∈ π.axTerms,
          LSPlusDeriv (cnfToQMLAxioms cnf) 2 1
            (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale t.coeff) := fun t ht =>
        have hc_mem : t.clause ∈ cnf :=
          of_decide_eq_true ((List.all_eq_true.mp π.clauses_valid) t ht)
        have hax_mem : QMLPoly.ofClause t.clause ∈ cnfToQMLAxioms cnf :=
          List.mem_map.mpr ⟨t.clause, hc_mem, rfl⟩
        have hcdeg : (QMLPoly.ofClause t.clause).maxDeg ≤ 1 := by
          have h1 := QMLPoly.maxDeg_ofClause_le t.clause
          have h2 : clauseAxDeg t.clause ≤ 1 := by dsimp only [clauseAxDeg]; split_ifs <;> omega
          omega
        have hmdeg : t.mult.maxDeg = 0 := by
          have h1 := π.axTerm_deg_le ht
          have hne := hnonempty t ht
          simp only [clauseAxDeg, hne, Bool.false_eq_true, ↓reduceIte] at h1
          omega
        let c₀ : ℚ := t.mult.coeff (Monomial.one n)
        have hm_eq : t.mult.Equiv (QMLPoly.const n c₀) := by
          intro m
          rw [QMLPoly.coeff_const]
          by_cases hm : m = Monomial.one n
          · subst hm; simp [c₀]
          · simp only [hm, ↓reduceIte]
            by_contra hnz
            have hdm := QMLPoly.deg_le_maxDeg_of_coeff_ne_zero hnz
            rw [hmdeg] at hdm
            have hlen0 : m.vars.length = 0 := Nat.le_zero.mp (by simpa [Monomial.deg] using hdm)
            exact hm (Monomial.ext_mem fun _ => by
              have hn : m.vars = [] := List.eq_nil_of_length_eq_zero hlen0
              simp [Monomial.one, hn])
        have heq_term : ((QMLPoly.ofClause t.clause).scale (t.coeff * (c₀ * c₀))).Equiv
            (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale t.coeff) := by
          refine QMLPoly.Equiv.trans ?_
            (QMLPoly.equiv_scale t.coeff
              (QMLPoly.equiv_mul (QMLPoly.equiv_mul hm_eq hm_eq) (QMLPoly.Equiv.refl _))).symm
          refine qmlPoly_equiv_of_forall_eval fun a => ?_
          simp only [QMLPoly.evalQ_scale, QMLPoly.evalQ_mul, QMLPoly.evalQ_const]
          ring
        have hcoeff_nn : 0 ≤ t.coeff * (c₀ * c₀) := mul_nonneg t.coeff_nonneg (mul_self_nonneg _)
        ((LSPlusDeriv.axiomPoly hax_mem hcdeg).scale (t.coeff * (c₀ * c₀)) hcoeff_nn).mono
          (by decide) (Nat.zero_le 1) |>.castEq heq_term
      let d1 := LSPlusDeriv.sumList π.sqTerms (fun t => (t.poly.mul t.poly).scale t.coeff) hsq
      let d2 := LSPlusDeriv.sumList π.axTerms
        (fun t => ((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale t.coeff) hax
      let href : (sosCombPoly π.sqTerms π.axTerms).Equiv (QMLPoly.const n (-1)) :=
        (QMLPoly.equivBool_eq_true_iff _ _).mp π.refutes
      let dAll : LSPlusDeriv (cnfToQMLAxioms cnf) 2 1 (sosCombPoly π.sqTerms π.axTerms) :=
        (d1.add d2).mono (by decide) (by decide)
      dAll.castEq href

/-- Every degree-`≤ 2` static `SoSProof cnf` compiles directly into a `1`-round `LSPlusCNFProof cnf`. -/
def deg2_sosProof_to_lsPlus_round1 {n : Nat} {cnf : CNF n} (π : SoSProof cnf)
    (hdeg : π.degree ≤ 2) : LSPlusCNFProof cnf :=
  (deg2_sosProof_to_lsPlus_deriv π hdeg).toLSPlusProof zero_lt_one

/-- Round count of `deg2_sosProof_to_lsPlus_round1 π hdeg` is at most `1`. -/
theorem deg2_sosProof_to_lsPlus_round1_rounds_le {n : Nat} {cnf : CNF n} (π : SoSProof cnf)
    (hdeg : π.degree ≤ 2) : (deg2_sosProof_to_lsPlus_round1 π hdeg).rounds ≤ 1 :=
  LSPlusDeriv.toLSPlusProof_rounds_le zero_lt_one (deg2_sosProof_to_lsPlus_deriv π hdeg)

private structure SoSRep {n : Nat} (cnf : CNF n) (r : Nat) (p : QMLPoly n) where
  sqTerms : List (SoSSquareTerm n)
  axTerms : List (SoSAxiomTerm n)
  clauses_valid : axTerms.all (fun t => decide (t.clause ∈ cnf)) = true
  sq_deg : ∀ t ∈ sqTerms, t.poly.maxDeg ≤ r + 1
  ax_deg : ∀ t ∈ axTerms, t.mult.maxDeg ≤ r
  equiv : (sosCombPoly sqTerms axTerms).Equiv p

private theorem sosCombPoly_append_equiv {n : Nat}
    (s₁ s₂ : List (SoSSquareTerm n)) (a₁ a₂ : List (SoSAxiomTerm n)) :
    (sosCombPoly (s₁ ++ s₂) (a₁ ++ a₂)).Equiv
      ((sosCombPoly s₁ a₁).add (sosCombPoly s₂ a₂)) := by
  refine qmlPoly_equiv_of_forall_eval fun a => ?_
  have h1 : ∀ (xs ys : List (SoSSquareTerm n)),
      ((xs ++ ys).foldr (fun t acc => ((t.poly.mul t.poly).scale t.coeff).add acc)
        (QMLPoly.zero n)).evalQ a =
      (xs.foldr (fun t acc => ((t.poly.mul t.poly).scale t.coeff).add acc)
        (QMLPoly.zero n)).evalQ a +
      (ys.foldr (fun t acc => ((t.poly.mul t.poly).scale t.coeff).add acc)
        (QMLPoly.zero n)).evalQ a := by
    intro xs ys; induction xs with
    | nil => simp
    | cons x rest ih => simp only [List.cons_append, List.foldr_cons, QMLPoly.evalQ_add, ih]; ring
  have h2 : ∀ (xs ys : List (SoSAxiomTerm n)),
      ((xs ++ ys).foldr
        (fun t acc => (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale t.coeff).add acc)
        (QMLPoly.zero n)).evalQ a =
      (xs.foldr
        (fun t acc => (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale t.coeff).add acc)
        (QMLPoly.zero n)).evalQ a +
      (ys.foldr
        (fun t acc => (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale t.coeff).add acc)
        (QMLPoly.zero n)).evalQ a := by
    intro xs ys; induction xs with
    | nil => simp
    | cons x rest ih => simp only [List.cons_append, List.foldr_cons, QMLPoly.evalQ_add, ih]; ring
  simp only [sosCombPoly, QMLPoly.evalQ_add, h1, h2]
  ring

private theorem sosCombPoly_scale_equiv {n : Nat} (c : ℚ) (hc : 0 ≤ c)
    (s : List (SoSSquareTerm n)) (a : List (SoSAxiomTerm n)) :
    (sosCombPoly (s.map (fun t => ⟨c * t.coeff, mul_nonneg hc t.coeff_nonneg, t.poly⟩))
      (a.map (fun t => ⟨c * t.coeff, mul_nonneg hc t.coeff_nonneg, t.mult, t.clause⟩))).Equiv
      ((sosCombPoly s a).scale c) := by
  refine qmlPoly_equiv_of_forall_eval fun x => ?_
  have h1 : ∀ (xs : List (SoSSquareTerm n)),
      ((xs.map (fun t => (⟨c * t.coeff, mul_nonneg hc t.coeff_nonneg, t.poly⟩ : SoSSquareTerm n))).foldr
        (fun t acc => ((t.poly.mul t.poly).scale t.coeff).add acc) (QMLPoly.zero n)).evalQ x =
      c * (xs.foldr (fun t acc => ((t.poly.mul t.poly).scale t.coeff).add acc)
        (QMLPoly.zero n)).evalQ x := by
    intro xs; induction xs with
    | nil => simp
    | cons y rest ih =>
        simp only [List.map_cons, List.foldr_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_scale, ih]
        ring
  have h2 : ∀ (xs : List (SoSAxiomTerm n)),
      ((xs.map (fun t => (⟨c * t.coeff, mul_nonneg hc t.coeff_nonneg, t.mult, t.clause⟩ :
          SoSAxiomTerm n))).foldr
        (fun t acc => (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale t.coeff).add acc)
        (QMLPoly.zero n)).evalQ x =
      c * (xs.foldr
        (fun t acc => (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale t.coeff).add acc)
        (QMLPoly.zero n)).evalQ x := by
    intro xs; induction xs with
    | nil => simp
    | cons y rest ih =>
        simp only [List.map_cons, List.foldr_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_scale, ih]
        ring
  simp only [sosCombPoly, QMLPoly.evalQ_scale, QMLPoly.evalQ_add, h1, h2]
  ring

private theorem sosCombPoly_liftLit_equiv {n : Nat} (l : Lit n)
    (s : List (SoSSquareTerm n)) (a : List (SoSAxiomTerm n)) :
    (sosCombPoly (s.map (fun t => ⟨t.coeff, t.coeff_nonneg, (QMLPoly.ofLit l).mul t.poly⟩))
      (a.map (fun t => ⟨t.coeff, t.coeff_nonneg, (QMLPoly.ofLit l).mul t.mult, t.clause⟩))).Equiv
      ((QMLPoly.ofLit l).mul (sosCombPoly s a)) := by
  refine qmlPoly_equiv_of_forall_eval fun x => ?_
  have hl : (QMLPoly.ofLit l).evalQ x * (QMLPoly.ofLit l).evalQ x = (QMLPoly.ofLit l).evalQ x := by
    rw [← QMLPoly.evalQ_mul]
    exact QMLPoly.evalQ_eq_of_equiv (QMLPoly.ofLit_mul_self_equiv l) x
  have h1 : ∀ (xs : List (SoSSquareTerm n)),
      ((xs.map (fun t => (⟨t.coeff, t.coeff_nonneg, (QMLPoly.ofLit l).mul t.poly⟩ :
          SoSSquareTerm n))).foldr
        (fun t acc => ((t.poly.mul t.poly).scale t.coeff).add acc) (QMLPoly.zero n)).evalQ x =
      (QMLPoly.ofLit l).evalQ x * (xs.foldr (fun t acc => ((t.poly.mul t.poly).scale t.coeff).add acc)
        (QMLPoly.zero n)).evalQ x := by
    intro xs; induction xs with
    | nil => simp
    | cons y rest ih =>
        simp only [List.map_cons, List.foldr_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_scale,
          QMLPoly.evalQ_mul, ih]
        set tail := (rest.foldr (fun t acc => ((t.poly.mul t.poly).scale t.coeff).add acc)
          (QMLPoly.zero n)).evalQ x
        calc y.coeff * (((QMLPoly.ofLit l).evalQ x * y.poly.evalQ x) *
                ((QMLPoly.ofLit l).evalQ x * y.poly.evalQ x)) +
              (QMLPoly.ofLit l).evalQ x * tail
            = y.coeff * (((QMLPoly.ofLit l).evalQ x * (QMLPoly.ofLit l).evalQ x) *
                (y.poly.evalQ x * y.poly.evalQ x)) + (QMLPoly.ofLit l).evalQ x * tail := by ring
          _ = y.coeff * ((QMLPoly.ofLit l).evalQ x * (y.poly.evalQ x * y.poly.evalQ x)) +
                (QMLPoly.ofLit l).evalQ x * tail := by rw [hl]
          _ = (QMLPoly.ofLit l).evalQ x * (y.coeff * (y.poly.evalQ x * y.poly.evalQ x) + tail) := by
              ring
  have h2 : ∀ (xs : List (SoSAxiomTerm n)),
      ((xs.map (fun t => (⟨t.coeff, t.coeff_nonneg, (QMLPoly.ofLit l).mul t.mult, t.clause⟩ :
          SoSAxiomTerm n))).foldr
        (fun t acc => (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale t.coeff).add acc)
        (QMLPoly.zero n)).evalQ x =
      (QMLPoly.ofLit l).evalQ x * (xs.foldr
        (fun t acc => (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale t.coeff).add acc)
        (QMLPoly.zero n)).evalQ x := by
    intro xs; induction xs with
    | nil => simp
    | cons y rest ih =>
        simp only [List.map_cons, List.foldr_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_scale,
          QMLPoly.evalQ_mul, ih]
        set tail := (rest.foldr (fun t acc =>
          (((t.mult.mul t.mult).mul (QMLPoly.ofClause t.clause)).scale t.coeff).add acc)
          (QMLPoly.zero n)).evalQ x
        calc y.coeff * ((((QMLPoly.ofLit l).evalQ x * y.mult.evalQ x) *
                ((QMLPoly.ofLit l).evalQ x * y.mult.evalQ x)) *
                (QMLPoly.ofClause y.clause).evalQ x) + (QMLPoly.ofLit l).evalQ x * tail
            = y.coeff * (((QMLPoly.ofLit l).evalQ x * (QMLPoly.ofLit l).evalQ x) *
                (y.mult.evalQ x * y.mult.evalQ x * (QMLPoly.ofClause y.clause).evalQ x)) +
                (QMLPoly.ofLit l).evalQ x * tail := by ring
          _ = y.coeff * ((QMLPoly.ofLit l).evalQ x *
                (y.mult.evalQ x * y.mult.evalQ x * (QMLPoly.ofClause y.clause).evalQ x)) +
                (QMLPoly.ofLit l).evalQ x * tail := by rw [hl]
          _ = (QMLPoly.ofLit l).evalQ x * (y.coeff *
                (y.mult.evalQ x * y.mult.evalQ x * (QMLPoly.ofClause y.clause).evalQ x) + tail) := by
              ring
  simp only [sosCombPoly, QMLPoly.evalQ_mul, QMLPoly.evalQ_add, h1, h2]
  ring

private theorem lsPlusSteps_to_sos_inv {n : Nat} (cnf : CNF n) (steps : List (LSPlusStep n)) :
    ∀ (prev : List (LSPlusLine n)),
      lsPlusStepsValid (cnfToQMLAxioms cnf) prev steps = true →
      (∀ i < prev.length,
        Nonempty (SoSRep cnf (prev.getD i (.zero n)).round (prev.getD i (.zero n)).poly)) →
      ∀ i < (lsPlusRun prev steps).length,
        Nonempty (SoSRep cnf ((lsPlusRun prev steps).getD i (.zero n)).round
          ((lsPlusRun prev steps).getD i (.zero n)).poly) := by
  induction steps with
  | nil => intro prev _ hprev i hi; exact hprev i hi
  | cons s ss ih =>
      intro prev hv hprev i hi
      simp only [lsPlusStepsValid, Bool.and_eq_true] at hv
      refine ih (prev ++ [s.evalLine prev]) hv.2 (fun k hk => ?_) i hi
      rw [List.length_append, List.length_singleton] at hk
      by_cases hlt : k < prev.length
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
        exact hprev k hlt
      · have heq : k = prev.length := by omega
        subst heq
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        have hsv := hv.1
        cases s with
        | axiomPoly p =>
            simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
            obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hsv.1
            refine ⟨⟨[], [⟨1, zero_le_one, QMLPoly.one n, c⟩], ?_, ?_, ?_, ?_⟩⟩
            · simp [hc]
            · intro _ h; cases h
            · intro t ht; rcases List.mem_singleton.mp ht with rfl; simp
            · refine qmlPoly_equiv_of_forall_eval fun a => ?_
              simp [sosCombPoly, LSPlusStep.evalLine]
        | axiomLit l =>
            refine ⟨⟨[⟨1, zero_le_one, QMLPoly.ofLit l⟩], [], rfl, ?_,
              (fun _ h => nomatch h), ?_⟩⟩
            · intro t ht; rcases List.mem_singleton.mp ht with rfl
              exact Nat.le_trans (QMLPoly.maxDeg_ofLit_le l) (Nat.le_refl 1)
            · refine qmlPoly_equiv_of_forall_eval fun a => ?_
              have hl : (QMLPoly.ofLit l).evalQ a * (QMLPoly.ofLit l).evalQ a =
                  (QMLPoly.ofLit l).evalQ a := by
                rw [← QMLPoly.evalQ_mul]
                exact QMLPoly.evalQ_eq_of_equiv (QMLPoly.ofLit_mul_self_equiv l) a
              simp [sosCombPoly, LSPlusStep.evalLine, hl]
        | axiomOne =>
            exact ⟨⟨[⟨1, zero_le_one, QMLPoly.one n⟩], [], rfl,
              (fun t ht => by rcases List.mem_singleton.mp ht with rfl; simp),
              (fun _ h => nomatch h),
              qmlPoly_equiv_of_forall_eval fun _ => by simp [sosCombPoly, LSPlusStep.evalLine]⟩⟩
        | add a b =>
            simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
            obtain ⟨ra⟩ := hprev a hsv.1
            obtain ⟨rb⟩ := hprev b hsv.2
            refine ⟨⟨ra.sqTerms ++ rb.sqTerms, ra.axTerms ++ rb.axTerms, ?_, ?_, ?_, ?_⟩⟩
            · rw [List.all_append, ra.clauses_valid, rb.clauses_valid]; rfl
            · intro t ht; rcases List.mem_append.mp ht with h | h
              · exact le_trans (ra.sq_deg t h) (by simp [LSPlusStep.evalLine])
              · exact le_trans (rb.sq_deg t h) (by simp [LSPlusStep.evalLine])
            · intro t ht; rcases List.mem_append.mp ht with h | h
              · exact le_trans (ra.ax_deg t h) (by simp [LSPlusStep.evalLine])
              · exact le_trans (rb.ax_deg t h) (by simp [LSPlusStep.evalLine])
            · exact (sosCombPoly_append_equiv _ _ _ _).trans
                ((QMLPoly.equiv_add ra.equiv rb.equiv).trans (QMLPoly.compress_equiv _).symm)
        | scale c a =>
            simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
            obtain ⟨ra⟩ := hprev a hsv.1
            refine ⟨⟨ra.sqTerms.map (fun t => ⟨c * t.coeff, mul_nonneg hsv.2 t.coeff_nonneg, t.poly⟩),
              ra.axTerms.map (fun t => ⟨c * t.coeff, mul_nonneg hsv.2 t.coeff_nonneg, t.mult, t.clause⟩),
              ?_, ?_, ?_, ?_⟩⟩
            · rw [List.all_map]; exact ra.clauses_valid
            · intro t ht; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
              exact ra.sq_deg x hx
            · intro t ht; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
              exact ra.ax_deg x hx
            · exact (sosCombPoly_scale_equiv c hsv.2 _ _).trans
                ((QMLPoly.equiv_scale c ra.equiv).trans (QMLPoly.compress_equiv _).symm)
        | liftLit l a =>
            simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
            obtain ⟨ra⟩ := hprev a hsv.1
            refine ⟨⟨ra.sqTerms.map (fun t => ⟨t.coeff, t.coeff_nonneg, (QMLPoly.ofLit l).mul t.poly⟩),
              ra.axTerms.map (fun t => ⟨t.coeff, t.coeff_nonneg, (QMLPoly.ofLit l).mul t.mult, t.clause⟩),
              ?_, ?_, ?_, ?_⟩⟩
            · rw [List.all_map]; exact ra.clauses_valid
            · intro t ht; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
              have h1 := QMLPoly.maxDeg_mul_le (QMLPoly.ofLit l) x.poly
              have h2 := QMLPoly.maxDeg_ofLit_le l
              have h3 := ra.sq_deg x hx
              dsimp only [LSPlusStep.evalLine]
              omega
            · intro t ht; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
              have h1 := QMLPoly.maxDeg_mul_le (QMLPoly.ofLit l) x.mult
              have h2 := QMLPoly.maxDeg_ofLit_le l
              have h3 := ra.ax_deg x hx
              dsimp only [LSPlusStep.evalLine]
              omega
            · exact (sosCombPoly_liftLit_equiv l _ _).trans
                ((QMLPoly.equiv_mul (QMLPoly.Equiv.refl _) ra.equiv).trans
                  (QMLPoly.compress_equiv _).symm)
        | sqCut c q =>
            simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
            exact ⟨⟨[⟨c, hsv.1, q⟩], [], rfl,
              (fun t ht => by rcases List.mem_singleton.mp ht with rfl; exact le_trans hsv.2 (by omega)),
              (fun _ h => nomatch h),
              qmlPoly_equiv_of_forall_eval fun a => by
                simp [sosCombPoly, LSPlusStep.evalLine,
                  QMLPoly.evalQ_eq_of_equiv (QMLPoly.compress_equiv _)]⟩⟩
        | projectLinear a =>
            simp only [LSPlusStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsv
            obtain ⟨ra⟩ := hprev a hsv.1
            exact ⟨⟨ra.sqTerms, ra.axTerms, ra.clauses_valid, ra.sq_deg, ra.ax_deg,
              ra.equiv.trans (QMLPoly.compress_equiv _).symm⟩⟩

/-- Compile any `r`-round `LSPlusCNFProof cnf` into a static `SoSProof cnf` of degree
at most `2 * r + 2`. -/
noncomputable def lsPlusToSoS {n : Nat} {cnf : CNF n} (π : LSPlusCNFProof cnf) : SoSProof cnf :=
  let hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  let hlt : π.steps.length - 1 < (lsPlusRun [] π.steps).length := by
    rw [lsPlusRun_length, List.length_nil, Nat.zero_add]
    exact Nat.sub_lt hpos Nat.one_pos
  let rep := Classical.choice (lsPlusSteps_to_sos_inv cnf π.steps [] π.valid
    (fun _ h => False.elim (Nat.not_lt_zero _ h)) (π.steps.length - 1) hlt)
  let cInv : ℚ := 1 / π.denom
  have hcInv : 0 ≤ cInv := div_nonneg zero_le_one (le_of_lt π.denom_pos)
  { sqTerms := rep.sqTerms.map (fun t => ⟨cInv * t.coeff, mul_nonneg hcInv t.coeff_nonneg, t.poly⟩)
    axTerms := rep.axTerms.map (fun t => ⟨cInv * t.coeff, mul_nonneg hcInv t.coeff_nonneg, t.mult, t.clause⟩)
    clauses_valid := by rw [List.all_map]; exact rep.clauses_valid
    refutes := by
      rw [QMLPoly.equivBool_eq_true_iff]
      have href := (QMLPoly.equivBool_eq_true_iff _ _).mp π.last_refutes
      refine (sosCombPoly_scale_equiv cInv hcInv _ _).trans ?_
      refine (QMLPoly.equiv_scale cInv (rep.equiv.trans href)).trans ?_
      intro m
      have hden_ne : π.denom ≠ 0 := ne_of_gt π.denom_pos
      simp only [QMLPoly.coeff_scale, QMLPoly.coeff_const]
      by_cases hm : m = Monomial.one n
      · subst hm; simp [cInv, hden_ne]
      · have hm' : Monomial.one n ≠ m := fun e => hm e.symm
        simp [hm, hm'] }

/-- **Embedding `r`-Round `LS₊` into Degree-`(2r + 2)` `SoS` (`lsPlus_embeds_in_sos`):**
every `r`-round `LSPlusCNFProof cnf` compiles via `lsPlusToSoS π` to an explicit `SoSProof cnf`
of degree at most `2 * π.rounds + 2`. -/
theorem lsPlus_embeds_in_sos {n : Nat} {cnf : CNF n} (π : LSPlusCNFProof cnf) :
    (lsPlusToSoS π).degree ≤ 2 * π.rounds + 2 := by
  dsimp only [lsPlusToSoS, SoSProof.degree]
  rw [sosCombDegree_le_iff]
  set hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  set hlt : π.steps.length - 1 < (lsPlusRun [] π.steps).length := by
    rw [lsPlusRun_length, List.length_nil, Nat.zero_add]
    exact Nat.sub_lt hpos Nat.one_pos
  set rep := Classical.choice (lsPlusSteps_to_sos_inv cnf π.steps [] π.valid
    (fun _ h => False.elim (Nat.not_lt_zero _ h)) (π.steps.length - 1) hlt)
  constructor
  · intro t ht
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
    have hdx := rep.sq_deg x hx
    change 2 * x.poly.maxDeg ≤ 2 * π.rounds + 2
    dsimp only [LSPlusProof.rounds]
    omega
  · intro t ht
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ht
    have hdx := rep.ax_deg x hx
    have hax : clauseAxDeg x.clause ≤ 1 := by dsimp only [clauseAxDeg]; split_ifs <;> omega
    change 2 * x.mult.maxDeg + clauseAxDeg x.clause ≤ 2 * π.rounds + 2
    dsimp only [LSPlusProof.rounds]
    omega

/-! ## Section 4: `n`-Round `0/1` Completeness of Dynamic `LS₊` (`lsPlus_complete_in_n_rounds`) -/

private theorem evalQ_ofLit_eq {n : Nat} (l : Lit n) (b : Assignment n) :
    (QMLPoly.ofLit l).evalQ b = if l.eval b then 1 else 0 := by
  rw [QMLPoly.ofLit, QMLPoly.evalQ_ofMLPoly, litPoly_eval]
  cases l.eval b <;> rfl

private def prefixLinForm {n : Nat} (m : Nat) (α : Fin n → ℚ) (a : Assignment n) : QMLPoly n :=
  (QMLPoly.const n (-1)).add
    ((List.finRange n).foldr
      (fun i acc => if i.val < m then ((QMLPoly.ofLit ⟨i, !a i⟩).scale (α i)).add acc else acc)
      (QMLPoly.zero n))

private theorem prefixLinForm_evalQ {n : Nat} (m : Nat) (α : Fin n → ℚ) (a b : Assignment n) :
    (prefixLinForm m α a).evalQ b =
      ratSum (List.finRange n)
        (fun i => if i.val < m then α i * (if b i == !a i then 1 else 0) else 0) - 1 := by
  dsimp only [prefixLinForm]
  rw [QMLPoly.evalQ_add, QMLPoly.evalQ_const]
  have hfold : ∀ xs : List (Fin n),
      (xs.foldr
        (fun i acc => if i.val < m then ((QMLPoly.ofLit ⟨i, !a i⟩).scale (α i)).add acc else acc)
        (QMLPoly.zero n)).evalQ b =
      ratSum xs (fun i => if i.val < m then α i * (if b i == !a i then 1 else 0) else 0) := by
    intro xs
    induction xs with
    | nil => simp
    | cons i rest ih =>
        rw [List.foldr_cons, ratSum_cons]
        by_cases him : i.val < m
        · simp only [him, ↓reduceIte, QMLPoly.evalQ_add, QMLPoly.evalQ_scale, ih, evalQ_ofLit_eq]
          dsimp only [Lit.eval]
          by_cases hb : b i = true <;> by_cases ha : a i = true <;> simp [hb, ha]
        · simp only [him, ↓reduceIte, ih, zero_add]
  rw [hfold]
  ring

private theorem prefixLinForm_maxDeg_le {n : Nat} (m : Nat) (α : Fin n → ℚ) (a : Assignment n) :
    (prefixLinForm m α a).maxDeg ≤ 1 := by
  dsimp only [prefixLinForm]
  refine le_trans (QMLPoly.maxDeg_add_le _ _) (max_le (by simp) ?_)
  induction (List.finRange n) with
  | nil => simp
  | cons i rest ih =>
      rw [List.foldr_cons]
      split_ifs
      · refine le_trans (QMLPoly.maxDeg_add_le _ _) (max_le ?_ ih)
        exact le_trans (QMLPoly.maxDeg_scale_le _ _) (QMLPoly.maxDeg_ofLit_le _)
      · exact ih

private theorem prefixLinForm_zero {n : Nat} (α : Fin n → ℚ) (a : Assignment n) :
    (prefixLinForm 0 α a).Equiv (QMLPoly.const n (-1)) := by
  refine qmlPoly_equiv_of_forall_eval fun b => ?_
  rw [prefixLinForm_evalQ, QMLPoly.evalQ_const]
  rw [ratSum_zero_of_all (fun i _ => by simp)]
  ring

private theorem lsPlus_prefix_base {n : Nat} {axioms : List (QMLPoly n)}
    (hax_deg : axioms.all (fun p => decide (p.maxDeg ≤ 1)) = true)
    (hunsat : ∀ a : Assignment n, ∃ ax ∈ axioms, ax.evalQ a < 0)
    (a : Assignment n) :
    ∃ α : Fin n → ℚ, (∀ i, 0 ≤ α i) ∧
      Nonempty (LSPlusDeriv axioms 1 0 (prefixLinForm n α a)) := by
  let ax := Classical.choose (hunsat a)
  have hax_spec := Classical.choose_spec (hunsat a)
  have hax_mem : ax ∈ axioms := hax_spec.1
  have hax_neg : ax.evalQ a < 0 := hax_spec.2
  have hax_d : ax.maxDeg ≤ 1 := of_decide_eq_true ((List.all_eq_true.mp hax_deg) ax hax_mem)
  let δ : ℚ := -ax.evalQ a
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let f : AffineForm n := AffineForm.ofQMLPoly ax
  let sCoeff : Fin n → ℚ := fun i => if a i then -f.coeff i else f.coeff i
  let α : Fin n → ℚ := fun i => max (sCoeff i / δ) 0
  let pad : Fin n → ℚ := fun i => max 0 (-sCoeff i)
  have hα_nn : ∀ i, 0 ≤ α i := fun i => le_max_right _ _
  have hpad_nn : ∀ i, 0 ≤ pad i := fun i => le_max_left _ _
  let dAx := LSPlusDeriv.axiomPoly hax_mem hax_d
  let dPads := LSPlusDeriv.sumList (List.finRange n)
    (fun i => (QMLPoly.ofLit ⟨i, !a i⟩).scale (pad i))
    (fun i _ => (LSPlusDeriv.axiomLit axioms ⟨i, !a i⟩).scale (pad i) (hpad_nn i))
  have hδ_inv : 0 ≤ 1 / δ := div_nonneg zero_le_one (le_of_lt hδ)
  let dAll : LSPlusDeriv axioms 1 0
      ((ax.add ((List.finRange n).foldr
        (fun i acc => (((QMLPoly.ofLit ⟨i, !a i⟩).scale (pad i)).add acc))
        (QMLPoly.zero n))).scale (1 / δ)) :=
    ((dAx.add dPads).scale (1 / δ) hδ_inv).mono (by simp) (by simp)
  have heq : (((ax.add ((List.finRange n).foldr
      (fun i acc => (((QMLPoly.ofLit ⟨i, !a i⟩).scale (pad i)).add acc))
      (QMLPoly.zero n))).scale (1 / δ))).Equiv (prefixLinForm n α a) := by
    refine qmlPoly_equiv_of_forall_eval fun b => ?_
    have hax_eq : ax.evalQ b = f.evalQ b := by
      have hf := qmlPoly_semDeg_le_one_equiv_affineForm (le_trans (qmlSemDeg_le_maxDeg ax) hax_d)
      rw [QMLPoly.evalQ_eq_of_equiv hf b, f.toQMLPoly_evalQ]
    have hax_a : ax.evalQ a = f.evalQ a := by
      have hf := qmlPoly_semDeg_le_one_equiv_affineForm (le_trans (qmlSemDeg_le_maxDeg ax) hax_d)
      rw [QMLPoly.evalQ_eq_of_equiv hf a, f.toQMLPoly_evalQ]
    have hdiff : f.evalQ b - f.evalQ a =
        ratSum (List.finRange n) (fun i => sCoeff i * (if b i == !a i then 1 else 0)) := by
      dsimp only [AffineForm.evalQ]
      have hsub : ratSum (List.finRange n) (fun i => if b i then f.coeff i else 0) -
          ratSum (List.finRange n) (fun i => if a i then f.coeff i else 0) =
          ratSum (List.finRange n) (fun i =>
            (if b i then f.coeff i else 0) - (if a i then f.coeff i else 0)) := by
        clear hax_eq hax_a
        induction (List.finRange n) with
        | nil => simp
        | cons x rest ih => simp only [ratSum_cons]; linarith [ih]
      have hr : f.const + ratSum (List.finRange n) (fun i => if b i then f.coeff i else 0) -
          (f.const + ratSum (List.finRange n) (fun i => if a i then f.coeff i else 0)) =
          ratSum (List.finRange n) (fun i =>
            (if b i then f.coeff i else 0) - (if a i then f.coeff i else 0)) := by
        rw [← hsub]; ring
      rw [hr]
      refine ratSum_congr fun i _ => ?_
      dsimp only [sCoeff]
      cases hbi : b i <;> cases hai : a i <;> simp
    have hfold_pad : ((List.finRange n).foldr
        (fun i acc => ((QMLPoly.ofLit ⟨i, !a i⟩).scale (pad i)).add acc) (QMLPoly.zero n)).evalQ b =
        ratSum (List.finRange n) (fun i => pad i * (if b i == !a i then 1 else 0)) := by
      induction (List.finRange n) with
      | nil => simp
      | cons i rest ih =>
          rw [List.foldr_cons, QMLPoly.evalQ_add, QMLPoly.evalQ_scale, QMLPoly.ofLit,
            QMLPoly.evalQ_ofMLPoly, litPoly_eval, ratSum_cons, ih]
          dsimp only [Lit.eval]
          by_cases hb : b i <;> by_cases ha : a i <;> simp [hb, ha]
    rw [QMLPoly.evalQ_scale, QMLPoly.evalQ_add, hfold_pad, hax_eq, prefixLinForm_evalQ]
    have hax_rewrite : f.evalQ b = -δ + (f.evalQ b - f.evalQ a) := by
      dsimp only [δ]; rw [hax_a]; ring
    rw [hax_rewrite, hdiff]
    have hsum_comb :
        (-δ + ratSum (List.finRange n) (fun i => sCoeff i * (if b i == !a i then 1 else 0)) +
          ratSum (List.finRange n) (fun i => pad i * (if b i == !a i then 1 else 0))) * (1 / δ) =
        ratSum (List.finRange n) (fun i =>
          if i.val < n then α i * (if b i == !a i then 1 else 0) else 0) - 1 := by
      have hne0 : δ ≠ 0 := ne_of_gt hδ
      have hsum_add : ratSum (List.finRange n) (fun i => sCoeff i * (if b i == !a i then 1 else 0)) +
          ratSum (List.finRange n) (fun i => pad i * (if b i == !a i then 1 else 0)) =
          ratSum (List.finRange n) (fun i => (sCoeff i + pad i) * (if b i == !a i then 1 else 0)) := by
        rw [← ratSum_add]
        exact ratSum_congr fun i _ => by ring
      rw [add_assoc (-δ), hsum_add, add_mul]
      have h1 : (-δ) * (1 / δ) = -1 := by field_simp [hne0]
      have hr : ratSum (List.finRange n)
          (fun i => (sCoeff i + pad i) * (if b i == !a i then 1 else 0) * (1 / δ)) =
          ratSum (List.finRange n) (fun i =>
            if i.val < n then α i * (if b i == !a i then 1 else 0) else 0) := by
        refine ratSum_congr fun i _ => ?_
        have hi : i.val < n := i.isLt
        simp only [hi, ↓reduceIte]
        dsimp only [α, pad]
        by_cases hs : 0 ≤ sCoeff i
        · have hns : -sCoeff i ≤ 0 := by linarith
          have hs_div : 0 ≤ sCoeff i / δ := div_nonneg hs (le_of_lt hδ)
          rw [max_eq_left hns, add_zero, max_eq_left hs_div]
          ring
        · have hlt : sCoeff i < 0 := lt_of_not_ge hs
          have hps : 0 ≤ -sCoeff i := by linarith
          have hs_div : sCoeff i / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (le_of_lt hlt) (le_of_lt hδ)
          rw [max_eq_right hps, add_neg_cancel, max_eq_right hs_div]
          ring
      rw [← ratSum_mul_right, hr, h1]
      ring
    rw [mul_comm (1 / δ), hsum_comb]
  exact ⟨α, hα_nn, ⟨dAll.castEq heq⟩⟩

private theorem lsPlus_prefix_elim {n m r : Nat} {axioms : List (QMLPoly n)} (hm : m < n)
    (ih : ∀ a : Assignment n, ∃ α : Fin n → ℚ, (∀ i, 0 ≤ α i) ∧
      Nonempty (LSPlusDeriv axioms 1 r (prefixLinForm (m + 1) α a)))
    (a : Assignment n) :
    ∃ M : Fin n → ℚ, (∀ i, 0 ≤ M i) ∧
      Nonempty (LSPlusDeriv axioms 1 (r + 1) (prefixLinForm m M a)) := by
  let vm : Fin n := ⟨m, hm⟩
  let a₀ : Assignment n := fun v => if v = vm then false else a v
  let a₁ : Assignment n := fun v => if v = vm then true else a v
  obtain ⟨α₀, hα₀_nn, ⟨D₀⟩⟩ := ih a₀
  obtain ⟨α₁, hα₁_nn, ⟨D₁⟩⟩ := ih a₁
  let M : Fin n → ℚ := fun i => max (α₀ i) (α₁ i)
  have hM_nn : ∀ i, 0 ≤ M i := fun i => le_trans (hα₀_nn i) (le_max_left _ _)
  let d0Lift := D₀.liftLit ⟨vm, false⟩
  let d1Lift := D₁.liftLit ⟨vm, true⟩
  let pad0 := LSPlusDeriv.sumList (d := 2) (r := 1) (List.finRange n)
    (fun i => if i.val < m then ((QMLPoly.ofLit ⟨vm, false⟩).mul (QMLPoly.ofLit ⟨i, !a i⟩)).scale
        (M i - α₀ i) else QMLPoly.zero n)
    (fun i _ => by
      split_ifs
      · have hnn : 0 ≤ M i - α₀ i := sub_nonneg.mpr (le_max_left _ _)
        exact ((LSPlusDeriv.axiomLit axioms ⟨i, !a i⟩).liftLit ⟨vm, false⟩).scale (M i - α₀ i) hnn
      · exact (LSPlusDeriv.zero axioms).mono (by decide) (Nat.zero_le 1))
  let pad1 := LSPlusDeriv.sumList (d := 2) (r := 1) (List.finRange n)
    (fun i => if i.val < m then ((QMLPoly.ofLit ⟨vm, true⟩).mul (QMLPoly.ofLit ⟨i, !a i⟩)).scale
        (M i - α₁ i) else QMLPoly.zero n)
    (fun i _ => by
      split_ifs
      · have hnn : 0 ≤ M i - α₁ i := sub_nonneg.mpr (le_max_right _ _)
        exact ((LSPlusDeriv.axiomLit axioms ⟨i, !a i⟩).liftLit ⟨vm, true⟩).scale (M i - α₁ i) hnn
      · exact (LSPlusDeriv.zero axioms).mono (by decide) (Nat.zero_le 1))
  let dComb : LSPlusDeriv axioms 2 (r + 1)
      ((((QMLPoly.ofLit ⟨vm, false⟩).mul (prefixLinForm (m + 1) α₀ a₀)).add
        ((List.finRange n).foldr (fun i acc =>
          (if i.val < m then ((QMLPoly.ofLit ⟨vm, false⟩).mul (QMLPoly.ofLit ⟨i, !a i⟩)).scale
            (M i - α₀ i) else QMLPoly.zero n).add acc) (QMLPoly.zero n))).add
        (((QMLPoly.ofLit ⟨vm, true⟩).mul (prefixLinForm (m + 1) α₁ a₁)).add
        ((List.finRange n).foldr (fun i acc =>
          (if i.val < m then ((QMLPoly.ofLit ⟨vm, true⟩).mul (QMLPoly.ofLit ⟨i, !a i⟩)).scale
            (M i - α₁ i) else QMLPoly.zero n).add acc) (QMLPoly.zero n)))) :=
    ((d0Lift.add (pad0.mono (d₂ := 2) (r₂ := r + 1) (by decide) (by omega))).add
      (d1Lift.add (pad1.mono (d₂ := 2) (r₂ := r + 1) (by decide) (by omega)))).mono
      (by omega) (by omega)
  have heq : (((((QMLPoly.ofLit ⟨vm, false⟩).mul (prefixLinForm (m + 1) α₀ a₀)).add
      ((List.finRange n).foldr (fun i acc =>
        (if i.val < m then ((QMLPoly.ofLit ⟨vm, false⟩).mul (QMLPoly.ofLit ⟨i, !a i⟩)).scale
          (M i - α₀ i) else QMLPoly.zero n).add acc) (QMLPoly.zero n))).add
      (((QMLPoly.ofLit ⟨vm, true⟩).mul (prefixLinForm (m + 1) α₁ a₁)).add
      ((List.finRange n).foldr (fun i acc =>
        (if i.val < m then ((QMLPoly.ofLit ⟨vm, true⟩).mul (QMLPoly.ofLit ⟨i, !a i⟩)).scale
          (M i - α₁ i) else QMLPoly.zero n).add acc) (QMLPoly.zero n))))).Equiv
      (prefixLinForm m M a) := by
    refine qmlPoly_equiv_of_forall_eval fun b => ?_
    have hfold0 : ((List.finRange n).foldr (fun i acc =>
        (if i.val < m then ((QMLPoly.ofLit ⟨vm, false⟩).mul (QMLPoly.ofLit ⟨i, !a i⟩)).scale
          (M i - α₀ i) else QMLPoly.zero n).add acc) (QMLPoly.zero n)).evalQ b =
        (QMLPoly.ofLit ⟨vm, false⟩).evalQ b * ratSum (List.finRange n)
          (fun i => if i.val < m then (M i - α₀ i) * (if b i == !a i then 1 else 0) else 0) := by
      induction (List.finRange n) with
      | nil => simp
      | cons i rest ih =>
          rw [List.foldr_cons, ratSum_cons, mul_add]
          by_cases him : i.val < m
          · simp only [him, ↓reduceIte, QMLPoly.evalQ_add, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul,
              ih, evalQ_ofLit_eq ⟨i, !a i⟩]
            dsimp only [Lit.eval]
            by_cases hb : b i = true <;> by_cases ha : a i = true <;> simp [hb, ha] <;> ring
          · simp only [him, ↓reduceIte, QMLPoly.evalQ_add, QMLPoly.evalQ_zero, zero_add, ih]
            ring
    have hfold1 : ((List.finRange n).foldr (fun i acc =>
        (if i.val < m then ((QMLPoly.ofLit ⟨vm, true⟩).mul (QMLPoly.ofLit ⟨i, !a i⟩)).scale
          (M i - α₁ i) else QMLPoly.zero n).add acc) (QMLPoly.zero n)).evalQ b =
        (QMLPoly.ofLit ⟨vm, true⟩).evalQ b * ratSum (List.finRange n)
          (fun i => if i.val < m then (M i - α₁ i) * (if b i == !a i then 1 else 0) else 0) := by
      induction (List.finRange n) with
      | nil => simp
      | cons i rest ih =>
          rw [List.foldr_cons, ratSum_cons, mul_add]
          by_cases him : i.val < m
          · simp only [him, ↓reduceIte, QMLPoly.evalQ_add, QMLPoly.evalQ_scale, QMLPoly.evalQ_mul,
              ih, evalQ_ofLit_eq ⟨i, !a i⟩]
            dsimp only [Lit.eval]
            by_cases hb : b i = true <;> by_cases ha : a i = true <;> simp [hb, ha] <;> ring
          · simp only [him, ↓reduceIte, QMLPoly.evalQ_add, QMLPoly.evalQ_zero, zero_add, ih]
            ring
    simp only [QMLPoly.evalQ_add, QMLPoly.evalQ_mul, hfold0, hfold1,
      prefixLinForm_evalQ]
    have hlf : (QMLPoly.ofLit ⟨vm, false⟩).evalQ b = if b vm then 0 else 1 := by
      rw [evalQ_ofLit_eq]
      dsimp only [Lit.eval]
      by_cases hb : b vm = true <;> simp [hb]
    have hlt : (QMLPoly.ofLit ⟨vm, true⟩).evalQ b = if b vm then 1 else 0 := by
      rw [evalQ_ofLit_eq]
      dsimp only [Lit.eval]
      by_cases hb : b vm = true <;> simp [hb]
    rw [hlf, hlt]
    cases hbm : b vm
    · simp only [Bool.false_eq_true, ↓reduceIte, one_mul, zero_mul, add_zero]
      have hsum0 : ratSum (List.finRange n) (fun i =>
          if i.val < m + 1 then α₀ i * (if b i == !a₀ i then 1 else 0) else 0) =
          ratSum (List.finRange n) (fun i =>
            if i.val < m then α₀ i * (if b i == !a i then 1 else 0) else 0) := by
        refine ratSum_congr fun i _ => ?_
        by_cases him : i.val < m
        · have him1 : i.val < m + 1 := Nat.lt_succ_of_lt him
          have hne : i ≠ vm := fun h => by have := congrArg Fin.val h; dsimp only [vm] at this; omega
          simp [him, him1, a₀, hne]
        · by_cases hiv : i = vm
          · subst hiv
            have h1 : vm.val < m + 1 := Nat.lt_succ_self m
            have ha0 : a₀ vm = false := by simp [a₀]
            simp [him, h1, ha0, hbm]
          · have h1 : ¬ i.val < m + 1 := by
              have hne_val : i.val ≠ m := fun h => hiv (Fin.ext h)
              omega
            simp [him, h1]
      rw [hsum0]
      have hcomb : ratSum (List.finRange n)
          (fun i => if i.val < m then α₀ i * (if b i == !a i then 1 else 0) else 0) +
          ratSum (List.finRange n)
          (fun i => if i.val < m then (M i - α₀ i) * (if b i == !a i then 1 else 0) else 0) =
          ratSum (List.finRange n)
          (fun i => if i.val < m then M i * (if b i == !a i then 1 else 0) else 0) := by
        rw [← ratSum_add]
        refine ratSum_congr fun i _ => ?_
        split_ifs <;> ring
      linarith
    · simp only [↓reduceIte, zero_mul, one_mul, zero_add]
      have hsum1 : ratSum (List.finRange n) (fun i =>
          if i.val < m + 1 then α₁ i * (if b i == !a₁ i then 1 else 0) else 0) =
          ratSum (List.finRange n) (fun i =>
            if i.val < m then α₁ i * (if b i == !a i then 1 else 0) else 0) := by
        refine ratSum_congr fun i _ => ?_
        by_cases him : i.val < m
        · have him1 : i.val < m + 1 := Nat.lt_succ_of_lt him
          have hne : i ≠ vm := fun h => by have := congrArg Fin.val h; dsimp only [vm] at this; omega
          simp [him, him1, a₁, hne]
        · by_cases hiv : i = vm
          · subst hiv
            have h1 : vm.val < m + 1 := Nat.lt_succ_self m
            have ha1 : a₁ vm = true := by simp [a₁]
            simp [him, h1, ha1, hbm]
          · have h1 : ¬ i.val < m + 1 := by
              have hne_val : i.val ≠ m := fun h => hiv (Fin.ext h)
              omega
            simp [him, h1]
      rw [hsum1]
      have hcomb : ratSum (List.finRange n)
          (fun i => if i.val < m then α₁ i * (if b i == !a i then 1 else 0) else 0) +
          ratSum (List.finRange n)
          (fun i => if i.val < m then (M i - α₁ i) * (if b i == !a i then 1 else 0) else 0) =
          ratSum (List.finRange n)
          (fun i => if i.val < m then M i * (if b i == !a i then 1 else 0) else 0) := by
        rw [← ratSum_add]
        refine ratSum_congr fun i _ => ?_
        split_ifs <;> ring
      linarith
  have hsem : qmlSemDeg (prefixLinForm m M a) ≤ 1 :=
    le_trans (qmlSemDeg_le_maxDeg _) (prefixLinForm_maxDeg_le m M a)
  exact ⟨M, hM_nn, ⟨(dComb.castEq heq).projectLinear hsem⟩⟩

/-- **`n`-Round `0/1` Completeness of Dynamic `LS₊` (`lsPlus_complete_in_n_rounds`):**
every finite system `axioms` of linear inequalities (`p.maxDeg ≤ 1`) with no `{0, 1}^n` solution
admits an `LSPlusProof axioms` refutation in at most `n` lift-and-project rounds. -/
theorem lsPlus_complete_in_n_rounds {n : Nat} (axioms : List (QMLPoly n))
    (hax_deg : axioms.all (fun p => decide (p.maxDeg ≤ 1)) = true)
    (hunsat : ∀ a : Assignment n, ∃ ax ∈ axioms, ax.evalQ a < 0) :
    ∃ π : LSPlusProof axioms, π.rounds ≤ n := by
  have hstep : ∀ k : Nat, k ≤ n →
      ∀ a : Assignment n, ∃ α : Fin n → ℚ, (∀ i, 0 ≤ α i) ∧
        Nonempty (LSPlusDeriv axioms 1 k (prefixLinForm (n - k) α a)) := by
    intro k
    induction k with
    | zero =>
        intro _ a
        rw [Nat.sub_zero]
        exact lsPlus_prefix_base hax_deg hunsat a
    | succ k' ih =>
        intro hle a
        have hm : n - (k' + 1) < n := by omega
        have heq : n - (k' + 1) + 1 = n - k' := by omega
        have hprev := ih (Nat.le_of_succ_le hle)
        rw [← heq] at hprev
        exact lsPlus_prefix_elim hm hprev a
  obtain ⟨α, _, ⟨D⟩⟩ := hstep n (Nat.le_refl n) (fun _ => false)
  rw [Nat.sub_self] at D
  let D1 := D.castEq (prefixLinForm_zero α (fun _ => false))
  exact ⟨D1.toLSPlusProof zero_lt_one, D1.toLSPlusProof_rounds_le zero_lt_one⟩

/-- Every unsatisfiable `cnf : CNF n` admits an `LSPlusCNFProof cnf` in at most `n` rounds. -/
theorem lsPlus_cnf_complete_in_n_rounds {n : Nat} (cnf : CNF n) (hunsat : cnf.Unsatisfiable) :
    ∃ π : LSPlusCNFProof cnf, π.rounds ≤ n := by
  refine lsPlus_complete_in_n_rounds (cnfToQMLAxioms cnf) (cnfToQMLAxioms_maxDeg_le cnf) ?_
  intro a
  have hf := hunsat a
  have hex : ∃ c ∈ cnf, c.eval a = false := by
    have hnot : ¬ (cnf.eval a = true) := by rw [hf]; decide
    by_contra hnone
    apply hnot
    rw [CNF.eval_eq_true_iff]
    intro c hc
    cases hce : c.eval a with
    | true => rfl
    | false => exact False.elim (hnone ⟨c, hc, hce⟩)
  obtain ⟨c, hc, hcf⟩ := hex
  refine ⟨QMLPoly.ofClause c, List.mem_map.mpr ⟨c, hc, rfl⟩, ?_⟩
  by_contra hge
  have htrue := (QMLPoly.evalQ_ofClause_nonneg c a).mp (le_of_not_gt hge)
  rw [htrue] at hcf
  cases hcf

/-- Every `PolySystem n` with empty integer hull admits an `LS₊` refutation in at most `n` rounds. -/
theorem lsPlus_polySystem_complete_in_n_rounds {n : Nat} (P : PolySystem n)
    (hunsat : ∀ a : Assignment n, ¬ IntSol P a) :
    HasLSPlusPolyRefutation n P ∧ ∃ π : LSPlusProof (polySystemToQMLAxioms P), π.rounds ≤ n := by
  have hax : ∀ a : Assignment n, ∃ ax ∈ polySystemToQMLAxioms P, ax.evalQ a < 0 := by
    intro a
    by_contra hnone
    apply hunsat a
    intro l hl
    have hnn : 0 ≤ (cpLineqToQMLPoly l).evalQ a := by
      by_contra hlt
      exact hnone ⟨cpLineqToQMLPoly l, List.mem_map.mpr ⟨l, hl, rfl⟩, lt_of_not_ge hlt⟩
    exact (cpLineqToQMLPoly_evalQ_nonneg_iff l a).mp hnn
  obtain ⟨π, hr⟩ := lsPlus_complete_in_n_rounds (polySystemToQMLAxioms P)
    (polySystemToQMLAxioms_maxDeg_le P) hax
  -- Also build `LSPlusRoundDeriv` of `QMLPoly.const n (-1)` directly:
  have hstep : ∀ k : Nat, k ≤ n →
      ∀ a : Assignment n, ∃ α : Fin n → ℚ, (∀ i, 0 ≤ α i) ∧
        Nonempty (LSPlusDeriv (polySystemToQMLAxioms P) 1 k (prefixLinForm (n - k) α a)) := by
    intro k
    induction k with
    | zero => intro _ a; rw [Nat.sub_zero]; exact lsPlus_prefix_base (polySystemToQMLAxioms_maxDeg_le P) hax a
    | succ k' ih =>
        intro hle a
        have hm : n - (k' + 1) < n := by omega
        have heq : n - (k' + 1) + 1 = n - k' := by omega
        have hprev := ih (Nat.le_of_succ_le hle)
        rw [← heq] at hprev
        exact lsPlus_prefix_elim hm hprev a
  obtain ⟨α, _, ⟨D⟩⟩ := hstep n (Nat.le_refl n) (fun _ => false)
  rw [Nat.sub_self] at D
  exact ⟨⟨(D.castEq (prefixLinForm_zero α (fun _ => false))).toLSPlusRoundDeriv⟩, π, hr⟩

end PNP.LovaszSchrijverPSDCore

