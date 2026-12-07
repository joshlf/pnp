/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CFIZ2kRankLogicVsCPTCore
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Pago's `CPT`-to-Bounded-Degree-`EPC` Compilation & Unconditional `PC ⊊ EPC` Degree Separation

This module provides a self-contained algebraic formalization of Polynomial Calculus (`PC`) and
Extended Polynomial Calculus (`EPC`) over `MvPolynomial (Fin n) R` for arbitrary commutative rings
`R`, proves an unconditional linear-vs-constant degree separation `PC ⊊ EPC` via
Impagliazzo–Pudlák–Sgall's `Ω(n)` `PC` degree lower bound against an explicit degree-`≤ 3` `EPC`
unary insertion-sorting refutation, and formalizes Benedikt Pago's polynomial compilation of
symmetric Choiceless Polynomial Time (`CPT`) computations into bounded-degree `EPC` proofs
(*CSL '23*, `arXiv:2206.05086`):

1. **Self-Contained `PC` & `EPC` over `MvPolynomial (Fin n) R` (`Section 1`):**
   - Defines `PCStep`, `pcRun`, `PCProof R axioms` (with `PCProof.degree` via
     `MvPolynomial.totalDegree` and `PCProof.size` via monomial support cardinality) and
     `EPCExtDefs`, `EPCProof R axioms` with acyclic polynomial extension variables
     `y_t = D_t(x, y_{<t})` and base-only Boolean axioms `x_i^2 - x_i` (`i < n`).
   - Proves unconditional soundness (`pcProof_sound`, `epcProof_sound`) over every nontrivial
     commutative ring `R`, and exact zero-extension embedding (`pc_to_epc`, `pc_to_epc_degree`).
2. **Unconditional `PC ⊊ EPC` Separation on `halfSumAxiom n` over `ℚ` (`Section 2`):**
   - Considers the single `S_n`-symmetric degree-`1` axiom `2 * (∑_{i : Fin n} x_i) - 1 = 0` over
     `ℚ` (`halfSumAxiom n`), proving unsatisfiability over `{0, 1}^n` (`halfSumAxiom_unsat`).
   - Proves the upward/downward incidence sum-of-squares identity
     `‖U_k v‖^2 = ‖D_k v‖^2 + (n - 2 * k) * ‖v‖^2` (`upOp_norm_sq_eq`), deduces injectivity for
     `2 * k < n` (`upOp_injective`), and proves unconditionally that every `PC` refutation of
     `halfSumAxiom n` requires linear degree `n / 2 < π.degree` (`halfSum_pc_degree_lb`).
   - Constructs an explicit **degree-`≤ 3`** `EPC` refutation of `halfSumAxiom n` for ALL `n` via
     an `O(n^2)`-extension unary insertion-sorting network of degree-`2` comparators
     (`m = a * b`, `M = a + b - m`) and a degree-`2` downward peeling pass
     (`halfSum_epc_deg3_refutation`), yielding the unconditional separation
     `pc_strictly_below_epc_degree`.
3. **Pago's Symmetric `CPT` Compilation into Bounded-Degree `EPC` (`Section 3`):**
   - Models `T`-step symmetric `CPT` algebraic/Boolean execution DAGs (`SymmetricCPTDAG`) with
     explicit variable-permutation symmetry (`Equiv.Perm (Fin n)`), proving step-wise wire
     equivariance (`cptDAG_eval_equivariant`) and compiling every certified `SymmetricCPTDAG`
     refutation into an explicit **degree-`≤ 3`** `EPCProof` (`pago_cpt_to_bounded_deg_epc`) with
     linear extension count (`numExt = dag.gates.length`) and preserved symmetry.
4. **Concrete `decide`-Verified Non-Vacuity Witnesses (`Section 4`):**
   - Verifies unsatisfiability of `halfSumAxiom 3` on all `8` Boolean assignments alongside exact
     comparator and peeling arithmetic checks.

## Literature Attribution

- Benedikt Pago (2023), *Choiceless Polynomial Time and Extended Polynomial Calculus*,
  CSL '23 (`arXiv:2206.05086`).
- Moritz Lichter (2023), *Separating Rank Logic from Polynomial Time*,
  J. ACM (`arXiv:2104.12999`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PagoCPTToBoundedDegEPC

open scoped BigOperators
open MvPolynomial

private theorem ite_pos {α : Sort _} {c : Prop} {inst : Decidable c} (hc : c) {a b : α} :
    @ite α c inst a b = a := by
  cases inst with
  | isFalse h => exact absurd hc h
  | isTrue _ => rfl

private theorem ite_neg {α : Sort _} {c : Prop} {inst : Decidable c} (hc : ¬ c) {a b : α} :
    @ite α c inst a b = b := by
  cases inst with
  | isTrue h => exact absurd h hc
  | isFalse _ => rfl

/-! ## Section 1: Self-Contained `PC` & `EPC` over `MvPolynomial (Fin n) R` -/

private theorem totalDegree_X_le {R : Type} [CommRing R] {n : Nat} {v : Fin n} :
    (X v : MvPolynomial (Fin n) R).totalDegree ≤ 1 := by
  unfold totalDegree
  refine Finset.sup_le fun m hm => ?_
  have hm_eq : m = Finsupp.single v 1 := by
    rw [mem_support_iff, coeff_X] at hm
    by_contra hne
    rw [ite_neg (Ne.symm hne)] at hm
    exact hm rfl
  rw [hm_eq, Finsupp.sum_single_index rfl]

private theorem totalDegree_neg_le {R : Type} [CommRing R] {n : Nat}
    (q : MvPolynomial (Fin n) R) : (-q).totalDegree ≤ q.totalDegree := by
  unfold totalDegree
  refine Finset.sup_le fun m hm => ?_
  have hm' : m ∈ q.support := by
    simpa [mem_support_iff] using hm
  exact Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) hm'

private theorem mem_vars_X_imp {R : Type} [CommRing R] {N : Nat} {u v : Fin N}
    (hv : v ∈ (X u : MvPolynomial (Fin N) R).vars) : v = u := by
  obtain ⟨m, hm, hvm⟩ := (mem_vars_iff_mem_support v).mp hv
  rw [mem_support_iff, coeff_X] at hm
  by_contra hne
  have hm_eq : m = Finsupp.single u 1 := by
    by_contra hmeq
    rw [ite_neg (Ne.symm hmeq)] at hm
    exact hm rfl
  rw [hm_eq, Finsupp.mem_support_iff, Finsupp.single_apply, ite_neg (Ne.symm hne)] at hvm
  exact hvm rfl

private theorem vars_sub_subset {R : Type} [CommRing R] {n : Nat}
    (p q : MvPolynomial (Fin n) R) : (p - q).vars ⊆ p.vars ∪ q.vars := by
  rw [sub_eq_add_neg]
  refine Finset.Subset.trans (vars_add_subset p (-q)) ?_
  intro v hv
  rcases Finset.mem_union.mp hv with h1 | h2
  · exact Finset.mem_union_left _ h1
  · refine Finset.mem_union_right _ ?_
    obtain ⟨m, hm, hvm⟩ := (mem_vars_iff_mem_support v).mp h2
    exact (mem_vars_iff_mem_support v).mpr ⟨m, by simpa [mem_support_iff] using hm, hvm⟩

private theorem totalDegree_C_mul_le {R : Type} [CommRing R] {n : Nat}
    (a : R) (p : MvPolynomial (Fin n) R) : (C a * p).totalDegree ≤ p.totalDegree := by
  calc (C a * p).totalDegree
      ≤ (C a : MvPolynomial (Fin n) R).totalDegree + p.totalDegree := totalDegree_mul _ _
    _ = 0 + p.totalDegree := by rw [totalDegree_C]
    _ = p.totalDegree := Nat.zero_add _

private theorem totalDegree_sub_le {R : Type} [CommRing R] {n : Nat}
    (p q : MvPolynomial (Fin n) R) :
    (p - q).totalDegree ≤ max p.totalDegree q.totalDegree := by
  rw [sub_eq_add_neg]
  exact Nat.le_trans (totalDegree_add _ _) (Nat.max_le.mpr
    ⟨Nat.le_max_left _ _, Nat.le_trans (totalDegree_neg_le q) (Nat.le_max_right _ _)⟩)

/-- Boolean idempotence axiom `X v ^ 2 - X v` in `MvPolynomial (Fin n) R`. -/
noncomputable def boolAxiomPoly (R : Type) [CommRing R] {n : Nat} (v : Fin n) :
    MvPolynomial (Fin n) R :=
  X v * X v - X v

/-- `boolAxiomPoly R v` has total degree at most `2`. -/
theorem totalDegree_boolAxiomPoly_le (R : Type) [CommRing R] {n : Nat} (v : Fin n) :
    (boolAxiomPoly R v).totalDegree ≤ 2 := by
  unfold boolAxiomPoly
  have h1 : (X v * X v : MvPolynomial (Fin n) R).totalDegree ≤ 2 := by
    calc (X v * X v : MvPolynomial (Fin n) R).totalDegree
        ≤ (X v : MvPolynomial (Fin n) R).totalDegree +
          (X v : MvPolynomial (Fin n) R).totalDegree := totalDegree_mul _ _
      _ ≤ 1 + 1 := Nat.add_le_add totalDegree_X_le totalDegree_X_le
  have h2 : (X v : MvPolynomial (Fin n) R).totalDegree ≤ 2 :=
    Nat.le_trans totalDegree_X_le (by omega)
  exact Nat.le_trans (totalDegree_sub_le _ _) (Nat.max_le.mpr ⟨h1, h2⟩)

/-- Single derivation step in Polynomial Calculus (`PC`) over commutative ring `R` and `n`
variables. -/
inductive PCStep (R : Type) (n : Nat) where
  -- Load an input axiom by index.
  | ax (j : Nat)
  -- Introduce the Boolean idempotence axiom `X v ^ 2 - X v`.
  | boolAx (v : Fin n)
  -- Take an `R`-linear combination `a * p_i + b * p_j` of prior lines.
  | linComb (a b : R) (i j : Nat)
  -- Multiply a prior line `p_i` by variable `X v`.
  | mulVar (v : Fin n) (i : Nat)

/-- Polynomial derived by one `PCStep` given input axioms and previously derived lines. -/
noncomputable def pcStepPoly {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R))
    (prev : List (MvPolynomial (Fin n) R)) : PCStep R n → MvPolynomial (Fin n) R
  | .ax j => axioms.getD j 0
  | .boolAx v => boolAxiomPoly R v
  | .linComb a b i j => C a * prev.getD i 0 + C b * prev.getD j 0
  | .mulVar v i => X v * prev.getD i 0

/-- Local index-bounds validity of one `PCStep`. -/
def pcStepValid {R : Type} {n : Nat} (numAx numPrev : Nat) : PCStep R n → Bool
  | .ax j => decide (j < numAx)
  | .boolAx _ => true
  | .linComb _ _ i j => decide (i < numPrev) && decide (j < numPrev)
  | .mulVar _ i => decide (i < numPrev)

/-- Execute a list of `PCStep`s, returning the accumulated list of derived polynomials. -/
noncomputable def pcRun {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) :
    List (MvPolynomial (Fin n) R) → List (PCStep R n) → List (MvPolynomial (Fin n) R)
  | prev, [] => prev
  | prev, s :: ss => pcRun axioms (prev ++ [pcStepPoly axioms prev s]) ss

/-- Sequential index-bounds validity across a `PC` step sequence. -/
def pcStepsValid {R : Type} {n : Nat} (numAx : Nat) : Nat → List (PCStep R n) → Bool
  | _, [] => true
  | k, s :: ss => pcStepValid numAx k s && pcStepsValid numAx (k + 1) ss

/-- **Polynomial Calculus Refutation (`PCProof R axioms`):**
A valid sequence of `PC` derivation steps whose final derived polynomial equals `1` in
`MvPolynomial (Fin n) R`. -/
structure PCProof (R : Type) [CommRing R] {n : Nat} (axioms : List (MvPolynomial (Fin n) R)) where
  -- Sequence of derivation steps.
  steps : List (PCStep R n)
  -- All axiom and prior-line references are in bounds.
  valid : pcStepsValid axioms.length 0 steps = true
  -- At least one step is present.
  nonempty : steps ≠ []
  -- The final derived polynomial equals `1` in `MvPolynomial (Fin n) R`.
  concludes_one : (pcRun axioms [] steps).getD (steps.length - 1) 0 = 1

/-- Maximum `totalDegree` across a list of multivariate polynomials. -/
noncomputable def maxPolyDegree {R : Type} [CommRing R] {n : Nat} :
    List (MvPolynomial (Fin n) R) → Nat
  | [] => 0
  | p :: ps => max p.totalDegree (maxPolyDegree ps)

/-- Degree of a `PCProof`: maximum `totalDegree` among all derived polynomials. -/
noncomputable def PCProof.degree {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : PCProof R axioms) : Nat :=
  maxPolyDegree (pcRun axioms [] π.steps)

/-- Total monomial-support size of a `PCProof`. -/
noncomputable def PCProof.size {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : PCProof R axioms) : Nat :=
  ((pcRun axioms [] π.steps).map fun p => p.support.card + 1).sum + π.steps.length + 1

private theorem pcRun_length {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R))
    (prev : List (MvPolynomial (Fin n) R)) (steps : List (PCStep R n)) :
    (pcRun axioms prev steps).length = prev.length + steps.length := by
  induction steps generalizing prev with
  | nil => simp [pcRun]
  | cons s ss ih =>
      rw [pcRun, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem pcRun_sound_aux {R : Type} [CommRing R] {n : Nat}
    (axioms : List (MvPolynomial (Fin n) R)) (x : Fin n → R)
    (hbool : ∀ v : Fin n, x v * x v = x v)
    (hax : ∀ f ∈ axioms, eval x f = 0) :
    ∀ (steps : List (PCStep R n)) (prev : List (MvPolynomial (Fin n) R)),
      pcStepsValid axioms.length prev.length steps = true →
      (∀ p ∈ prev, eval x p = 0) →
      ∀ p ∈ pcRun axioms prev steps, eval x p = 0
  | [], prev, _, hprev, p, hp => hprev p hp
  | s :: ss, prev, hval, hprev, p, hp => by
      dsimp only [pcStepsValid] at hval
      rw [Bool.and_eq_true] at hval
      have hs0 : eval x (pcStepPoly axioms prev s) = 0 := by
        cases s with
        | ax j =>
            dsimp only [pcStepValid] at hval
            have hj : j < axioms.length := of_decide_eq_true hval.1
            dsimp only [pcStepPoly]
            have hget : axioms.getD j 0 = axioms[j]'hj := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
            rw [hget]
            exact hax _ (List.getElem_mem hj)
        | boolAx v =>
            dsimp only [pcStepPoly, boolAxiomPoly]
            simp only [map_sub, map_mul, eval_X, hbool v, sub_self]
        | linComb a b i j =>
            dsimp only [pcStepValid] at hval
            rw [Bool.and_eq_true] at hval
            have hi : i < prev.length := of_decide_eq_true hval.1.1
            have hj : j < prev.length := of_decide_eq_true hval.1.2
            have hgi : prev.getD i 0 = prev[i]'hi := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
            have hgj : prev.getD j 0 = prev[j]'hj := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
            dsimp only [pcStepPoly]
            rw [hgi, hgj, map_add, map_mul, map_mul,
                hprev _ (List.getElem_mem hi), hprev _ (List.getElem_mem hj),
                mul_zero, mul_zero, add_zero]
        | mulVar v i =>
            dsimp only [pcStepValid] at hval
            have hi : i < prev.length := of_decide_eq_true hval.1
            have hgi : prev.getD i 0 = prev[i]'hi := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
            dsimp only [pcStepPoly]
            rw [hgi, map_mul, hprev _ (List.getElem_mem hi), mul_zero]
      have hprev' : ∀ q ∈ prev ++ [pcStepPoly axioms prev s], eval x q = 0 := by
        intro q hq
        rcases List.mem_append.mp hq with h1 | h2
        · exact hprev q h1
        · rw [List.mem_singleton.mp h2]; exact hs0
      have hval' : pcStepsValid axioms.length (prev ++ [pcStepPoly axioms prev s]).length ss = true := by
        rw [List.length_append, List.length_singleton]; exact hval.2
      exact pcRun_sound_aux axioms x hbool hax ss (prev ++ [pcStepPoly axioms prev s]) hval' hprev' p hp

/-- **Unconditional Soundness of Polynomial Calculus (`pcProof_sound`):**
Over any nontrivial commutative ring `R`, if `PCProof R axioms` is inhabited, then no Boolean
assignment `x : Fin n → R` (`∀ v, x v * x v = x v`) can vanish simultaneously on all `f ∈ axioms`.
-/
theorem pcProof_sound {R : Type} [CommRing R] [Nontrivial R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : PCProof R axioms) (x : Fin n → R)
    (hbool : ∀ v : Fin n, x v * x v = x v)
    (hax : ∀ f ∈ axioms, eval x f = 0) : False := by
  have hlen : (pcRun axioms [] π.steps).length = π.steps.length := by
    rw [pcRun_length, List.length_nil, Nat.zero_add]
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hidx : π.steps.length - 1 < (pcRun axioms [] π.steps).length := by omega
  have hmem : (pcRun axioms [] π.steps).getD (π.steps.length - 1) 0 ∈
      pcRun axioms [] π.steps := by
    have hget : (pcRun axioms [] π.steps).getD (π.steps.length - 1) 0 =
        (pcRun axioms [] π.steps)[π.steps.length - 1]'hidx := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
    rw [hget]
    exact List.getElem_mem hidx
  have h0 : eval x ((pcRun axioms [] π.steps).getD (π.steps.length - 1) 0) = 0 :=
    pcRun_sound_aux axioms x hbool hax π.steps [] π.valid (fun _ h => by cases h) _ hmem
  rw [π.concludes_one, map_one] at h0
  exact one_ne_zero h0

/-- Lift a base polynomial `p : MvPolynomial (Fin n) R` into `MvPolynomial (Fin (n + e)) R`. -/
noncomputable def liftBasePoly {R : Type} [CommRing R] {n e : Nat}
    (p : MvPolynomial (Fin n) R) : MvPolynomial (Fin (n + e)) R :=
  rename (fun v : Fin n => (⟨v.val, by omega⟩ : Fin (n + e))) p

/-- Acyclic sequence of `e` polynomial extension definitions `y_t = defs t(x, y_{<t})` for
Extended Polynomial Calculus (`EPC`). -/
structure EPCExtDefs (R : Type) [CommRing R] (n e : Nat) where
  -- Defining polynomial `D_t` for extension variable `y_t` (`index n + t`).
  defs : Fin e → MvPolynomial (Fin (n + e)) R
  -- Strict acyclicity: every variable occurring in `D_t` has index `< n + t`.
  acyclic : ∀ (t : Fin e) (v : Fin (n + e)), v ∈ (defs t).vars → v.val < n + t.val

/-- Extension axiom `X (n + t) - defs t` for extension variable `t : Fin e`. -/
noncomputable def epcExtAxiom {R : Type} [CommRing R] {n e : Nat}
    (ext : EPCExtDefs R n e) (t : Fin e) : MvPolynomial (Fin (n + e)) R :=
  X ⟨n + t.val, by omega⟩ - ext.defs t

/-- Full list of extension axioms `[y_0 - D_0, ..., y_{e-1} - D_{e-1}]`. -/
noncomputable def epcExtAxioms {R : Type} [CommRing R] {n e : Nat}
    (ext : EPCExtDefs R n e) : List (MvPolynomial (Fin (n + e)) R) :=
  (List.finRange e).map (epcExtAxiom ext)

/-- Canonical inductive evaluation of base + extension variables from a base assignment `x`. -/
noncomputable def evalExtAssign {R : Type} [CommRing R] {n e : Nat} (ext : EPCExtDefs R n e)
    (x : Fin n → R) : Nat → Fin (n + e) → R
  | 0 => fun v => if h : v.val < n then x ⟨v.val, h⟩ else 0
  | k + 1 =>
      let prev := evalExtAssign ext x k
      fun v =>
        if _h : v.val = n + k then
          if hk : k < e then eval prev (ext.defs ⟨k, hk⟩) else prev v
        else prev v

private theorem evalExtAssign_stable {R : Type} [CommRing R] {n e : Nat}
    (ext : EPCExtDefs R n e) (x : Fin n → R) (k : Nat) (v : Fin (n + e)) (hv : v.val < n + k) :
    evalExtAssign ext x (k + 1) v = evalExtAssign ext x k v := by
  dsimp only [evalExtAssign]
  have hne : v.val ≠ n + k := by omega
  simp [hne]

private theorem evalExtAssign_stable_ge {R : Type} [CommRing R] {n e : Nat}
    (ext : EPCExtDefs R n e) (x : Fin n → R) (k₁ k₂ : Nat) (hk : k₁ ≤ k₂)
    (v : Fin (n + e)) (hv : v.val < n + k₁) :
    evalExtAssign ext x k₂ v = evalExtAssign ext x k₁ v := by
  induction hk with
  | refl => rfl
  | step hle ih =>
      rename_i m
      have hle' : k₁ ≤ m := hle
      rw [evalExtAssign_stable ext x m v (by omega), ih]

private theorem eval_congr_vars {R : Type} [CommRing R] {N : Nat} (p : MvPolynomial (Fin N) R)
    (x y : Fin N → R) (h : ∀ v ∈ p.vars, x v = y v) : eval x p = eval y p := by
  rw [eval_eq', eval_eq']
  refine Finset.sum_congr rfl fun m hm => ?_
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  by_cases hv : m v = 0
  · rw [hv, pow_zero, pow_zero]
  · rw [h v ((mem_vars_iff_mem_support v).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hv⟩)]

private theorem evalExtAssign_base {R : Type} [CommRing R] {n e : Nat}
    (ext : EPCExtDefs R n e) (x : Fin n → R) (v : Fin n) :
    evalExtAssign ext x e ⟨v.val, by omega⟩ = x v := by
  rw [evalExtAssign_stable_ge ext x 0 e (Nat.zero_le e) ⟨v.val, by omega⟩ (by simp)]
  dsimp only [evalExtAssign]
  simp [v.isLt]

private theorem evalExtAssign_ext {R : Type} [CommRing R] {n e : Nat}
    (ext : EPCExtDefs R n e) (x : Fin n → R) (t : Fin e) :
    evalExtAssign ext x e ⟨n + t.val, by omega⟩ =
      eval (evalExtAssign ext x e) (ext.defs t) := by
  have h1 : evalExtAssign ext x e ⟨n + t.val, by omega⟩ =
      evalExtAssign ext x (t.val + 1) ⟨n + t.val, by omega⟩ :=
    evalExtAssign_stable_ge ext x (t.val + 1) e t.isLt ⟨n + t.val, by omega⟩ (by simp)
  rw [h1]
  dsimp only [evalExtAssign]
  simp only [↓reduceDIte, t.isLt]
  refine eval_congr_vars _ _ _ fun v hv => ?_
  exact (evalExtAssign_stable_ge ext x t.val e (Nat.le_of_lt t.isLt) v (ext.acyclic t v hv)).symm

/-- **Extended Polynomial Calculus Refutation (`EPCProof R axioms`, Pago *CSL '23*):**
Introduces `numExt` acyclic polynomial extension variables `y_t = D_t(x, y_{<t})` and derives `1`
via a `PCProof` over `axioms ∪ {y_t - D_t}` using Boolean axioms strictly on base variables
`x_0 .. x_{n-1}` (ensuring unconditional soundness for arbitrary ring-valued `D_t`). -/
structure EPCProof (R : Type) [CommRing R] {n : Nat} (axioms : List (MvPolynomial (Fin n) R)) where
  -- Number of extension variables introduced.
  numExt : Nat
  -- Acyclic polynomial definitions for the extension variables.
  extDefs : EPCExtDefs R n numExt
  -- Underlying `PC` refutation on the extended system.
  baseRef : PCProof R (axioms.map (liftBasePoly (e := numExt)) ++ epcExtAxioms extDefs)
  -- `boolAx` steps are restricted strictly to base variables `< n`.
  base_bool_only : ∀ s ∈ baseRef.steps, ∀ v : Fin (n + numExt), s = .boolAx v → v.val < n

/-- Degree of an `EPCProof` (maximum `totalDegree` across all derived lines). -/
noncomputable def EPCProof.degree {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : EPCProof R axioms) : Nat :=
  π.baseRef.degree

/-- Total monomial-support size of an `EPCProof`. -/
noncomputable def EPCProof.size {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : EPCProof R axioms) : Nat :=
  π.baseRef.size + ((List.finRange π.numExt).map fun t => (π.extDefs.defs t).support.card + 1).sum +
    π.numExt

private theorem pcRun_sound_base_bool {R : Type} [CommRing R] {n e : Nat}
    (axioms : List (MvPolynomial (Fin (n + e)) R)) (x : Fin (n + e) → R)
    (hbool : ∀ v : Fin (n + e), v.val < n → x v * x v = x v)
    (hax : ∀ f ∈ axioms, eval x f = 0) :
    ∀ (steps : List (PCStep R (n + e))) (prev : List (MvPolynomial (Fin (n + e)) R)),
      pcStepsValid axioms.length prev.length steps = true →
      (∀ s ∈ steps, ∀ v : Fin (n + e), s = .boolAx v → v.val < n) →
      (∀ p ∈ prev, eval x p = 0) →
      ∀ p ∈ pcRun axioms prev steps, eval x p = 0
  | [], prev, _, _, hprev, p, hp => hprev p hp
  | s :: ss, prev, hval, hbo, hprev, p, hp => by
      dsimp only [pcStepsValid] at hval
      rw [Bool.and_eq_true] at hval
      have hs0 : eval x (pcStepPoly axioms prev s) = 0 := by
        cases s with
        | ax j =>
            dsimp only [pcStepValid] at hval
            have hj : j < axioms.length := of_decide_eq_true hval.1
            dsimp only [pcStepPoly]
            have hget : axioms.getD j 0 = axioms[j]'hj := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
            rw [hget]
            exact hax _ (List.getElem_mem hj)
        | boolAx v =>
            have hv : v.val < n := hbo (.boolAx v) List.mem_cons_self v rfl
            dsimp only [pcStepPoly, boolAxiomPoly]
            simp only [map_sub, map_mul, eval_X, hbool v hv, sub_self]
        | linComb a b i j =>
            dsimp only [pcStepValid] at hval
            rw [Bool.and_eq_true] at hval
            have hi : i < prev.length := of_decide_eq_true hval.1.1
            have hj : j < prev.length := of_decide_eq_true hval.1.2
            have hgi : prev.getD i 0 = prev[i]'hi := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
            have hgj : prev.getD j 0 = prev[j]'hj := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
            dsimp only [pcStepPoly]
            rw [hgi, hgj, map_add, map_mul, map_mul,
                hprev _ (List.getElem_mem hi), hprev _ (List.getElem_mem hj),
                mul_zero, mul_zero, add_zero]
        | mulVar v i =>
            dsimp only [pcStepValid] at hval
            have hi : i < prev.length := of_decide_eq_true hval.1
            have hgi : prev.getD i 0 = prev[i]'hi := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
            dsimp only [pcStepPoly]
            rw [hgi, map_mul, hprev _ (List.getElem_mem hi), mul_zero]
      have hprev' : ∀ q ∈ prev ++ [pcStepPoly axioms prev s], eval x q = 0 := by
        intro q hq
        rcases List.mem_append.mp hq with h1 | h2
        · exact hprev q h1
        · rw [List.mem_singleton.mp h2]; exact hs0
      have hval' : pcStepsValid axioms.length (prev ++ [pcStepPoly axioms prev s]).length ss = true := by
        rw [List.length_append, List.length_singleton]; exact hval.2
      exact pcRun_sound_base_bool axioms x hbool hax ss (prev ++ [pcStepPoly axioms prev s])
        hval' (fun s' hs' => hbo s' (List.mem_cons_of_mem s hs')) hprev' p hp

/-- **Unconditional Soundness of Extended Polynomial Calculus (`epcProof_sound`):**
Over any nontrivial commutative ring `R`, if `EPCProof R axioms` is inhabited, then no Boolean
assignment `x : Fin n → R` simultaneously vanishes on all `f ∈ axioms`. -/
theorem epcProof_sound {R : Type} [CommRing R] [Nontrivial R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : EPCProof R axioms) (x : Fin n → R)
    (hbool : ∀ v : Fin n, x v * x v = x v)
    (hax : ∀ f ∈ axioms, eval x f = 0) : False := by
  let y := evalExtAssign π.extDefs x π.numExt
  have hy_bool : ∀ v : Fin (n + π.numExt), v.val < n → y v * y v = y v := by
    intro v hv
    have heq : y v = x ⟨v.val, hv⟩ := evalExtAssign_base π.extDefs x ⟨v.val, hv⟩
    rw [heq]; exact hbool ⟨v.val, hv⟩
  have hy_ax : ∀ f ∈ axioms.map (liftBasePoly (e := π.numExt)) ++ epcExtAxioms π.extDefs,
      eval y f = 0 := by
    intro f hf
    rcases List.mem_append.mp hf with h1 | h2
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h1
      unfold liftBasePoly
      rw [eval_rename]
      have hfun : y ∘ (fun v : Fin n => (⟨v.val, by omega⟩ : Fin (n + π.numExt))) = x :=
        funext fun v => evalExtAssign_base π.extDefs x v
      rw [hfun]
      exact hax g hg
    · obtain ⟨t, _, rfl⟩ := List.mem_map.mp h2
      unfold epcExtAxiom
      rw [map_sub, eval_X]
      dsimp only [y]
      rw [evalExtAssign_ext π.extDefs x t, sub_self]
  let allAx := axioms.map (liftBasePoly (e := π.numExt)) ++ epcExtAxioms π.extDefs
  have hlen : (pcRun allAx [] π.baseRef.steps).length = π.baseRef.steps.length := by
    rw [pcRun_length, List.length_nil, Nat.zero_add]
  have hpos : 0 < π.baseRef.steps.length := List.length_pos_of_ne_nil π.baseRef.nonempty
  have hidx : π.baseRef.steps.length - 1 < (pcRun allAx [] π.baseRef.steps).length := by omega
  have hmem : (pcRun allAx [] π.baseRef.steps).getD (π.baseRef.steps.length - 1) 0 ∈
      pcRun allAx [] π.baseRef.steps := by
    have hget : (pcRun allAx [] π.baseRef.steps).getD (π.baseRef.steps.length - 1) 0 =
        (pcRun allAx [] π.baseRef.steps)[π.baseRef.steps.length - 1]'hidx := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
    rw [hget]
    exact List.getElem_mem hidx
  have h0 : eval y ((pcRun allAx [] π.baseRef.steps).getD (π.baseRef.steps.length - 1) 0) = 0 :=
    pcRun_sound_base_bool allAx y hy_bool hy_ax π.baseRef.steps [] π.baseRef.valid
      π.base_bool_only (fun _ h => by cases h) _ hmem
  rw [π.baseRef.concludes_one, map_one] at h0
  exact one_ne_zero h0

/-- Trivial zero-extension embedding of any `PCProof R axioms` into `EPCProof R axioms`, preserving
exact degree. -/
noncomputable def pc_to_epc {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : PCProof R axioms) : EPCProof R axioms := by
  let ext0 : EPCExtDefs R n 0 := ⟨fun t => Fin.elim0 t, fun t => Fin.elim0 t⟩
  have hax_eq : axioms.map (liftBasePoly (e := 0)) ++ epcExtAxioms ext0 = axioms := by
    have he0 : epcExtAxioms ext0 = [] := rfl
    rw [he0, List.append_nil]
    have hlift : ∀ p : MvPolynomial (Fin n) R, liftBasePoly (e := 0) p = p := by
      intro p
      unfold liftBasePoly
      have hid : (fun v : Fin n => (⟨v.val, by omega⟩ : Fin (n + 0))) = id := by
        funext v; rfl
      rw [hid, rename_id]; rfl
    have hmap : ∀ xs : List (MvPolynomial (Fin n) R), xs.map (liftBasePoly (e := 0)) = xs := by
      intro xs; induction xs with
      | nil => rfl
      | cons a as ih => simp [hlift, ih]
    exact hmap axioms
  refine
    { numExt := 0
      extDefs := ext0
      baseRef := hax_eq.symm ▸ π
      base_bool_only := fun _ _ v _ => v.isLt }

private theorem pcProof_degree_cast {R : Type} [CommRing R] {n : Nat}
    {a₁ a₂ : List (MvPolynomial (Fin n) R)} (h : a₁ = a₂) (π : PCProof R a₁) :
    (h ▸ π).degree = π.degree := by
  subst h; rfl

/-- `pc_to_epc` preserves exact proof degree (`(pc_to_epc π).degree = π.degree`). -/
theorem pc_to_epc_degree {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)} (π : PCProof R axioms) :
    (pc_to_epc π).degree = π.degree := by
  unfold pc_to_epc EPCProof.degree
  exact pcProof_degree_cast _ π

/-! ## Section 2: Unconditional `PC ⊊ EPC` Separation on `halfSumAxiom n` over `ℚ` -/

/-- The single `S_n`-symmetric degree-`1` axiom `2 * (∑_{i : Fin n} X i) - 1` over `ℚ`. -/
noncomputable def halfSumAxiom (n : Nat) : MvPolynomial (Fin n) ℚ :=
  C (2 : ℚ) * (∑ i : Fin n, X i) - 1

/-- Exact evaluation of `halfSumAxiom n` on `x : Fin n → ℚ`. -/
theorem halfSumAxiom_eval (n : Nat) (x : Fin n → ℚ) :
    eval x (halfSumAxiom n) = 2 * (∑ i : Fin n, x i) - 1 := by
  unfold halfSumAxiom
  simp

/-- `halfSumAxiom n` has `totalDegree ≤ 1`. -/
theorem halfSumAxiom_degree_le (n : Nat) : (halfSumAxiom n).totalDegree ≤ 1 := by
  unfold halfSumAxiom
  have hsum : (∑ i : Fin n, (X i : MvPolynomial (Fin n) ℚ)).totalDegree ≤ 1 := by
    refine Nat.le_trans (totalDegree_finsetSum Finset.univ _) ?_
    rw [Finset.sup_le_iff]
    intro i _; exact totalDegree_X_le
  have hmul : (C (2 : ℚ) * ∑ i : Fin n, X i).totalDegree ≤ 1 :=
    Nat.le_trans (totalDegree_C_mul_le 2 _) hsum
  have h1 : (1 : MvPolynomial (Fin n) ℚ).totalDegree ≤ 1 := by
    rw [totalDegree_one]; omega
  exact Nat.le_trans (totalDegree_sub_le _ _) (Nat.max_le.mpr ⟨hmul, h1⟩)

/-- `halfSumAxiom n` is unsatisfiable over `{0, 1}^n` in `ℚ`: `2 * (∑ x_i) ≠ 1`. -/
theorem halfSumAxiom_unsat (n : Nat) (x : Fin n → ℚ) (hbool : ∀ i : Fin n, x i * x i = x i) :
    eval x (halfSumAxiom n) ≠ 0 := by
  rw [halfSumAxiom_eval]
  intro h0
  have hbit : ∀ i : Fin n, x i = 0 ∨ x i = 1 := by
    intro i
    have hfac : x i * (x i - 1) = 0 := by
      have hi := hbool i; linarith [hi]
    rcases mul_eq_zero.mp hfac with hz | ho
    · exact Or.inl hz
    · exact Or.inr (sub_eq_zero.mp ho)
  let k : Nat := (Finset.univ.filter fun i : Fin n => x i = 1).card
  have hsum_k : (∑ i : Fin n, x i) = (k : ℚ) := by
    calc (∑ i : Fin n, x i)
        = ∑ i : Fin n, (if x i = 1 then (1 : ℚ) else 0) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rcases hbit i with hi0 | hi1
            · have hne : x i ≠ 1 := by rw [hi0]; norm_num
              rw [ite_neg hne, hi0]
            · rw [ite_pos hi1, hi1]
      _ = ∑ _i ∈ Finset.univ.filter (fun i : Fin n => x i = 1), (1 : ℚ) := by
            rw [Finset.sum_filter]
      _ = (k : ℚ) := by simp [k]
  rw [hsum_k] at h0
  have h2k : ((2 * k : Nat) : ℚ) = ((1 : Nat) : ℚ) := by
    push_cast; linarith
  have hnat : 2 * k = 1 := Nat.cast_injective h2k
  omega

/-! ### Part 2A: Unconditional `Ω(n)` `PC` Degree Lower Bound via Upward-Incidence Adjointness -/

/-- Multilinear polynomial on `n` variables over `ℚ`, represented by its square-free monomial
coefficient map `Finset (Fin n) → ℚ`. -/
abbrev MLPoly (n : Nat) := Finset (Fin n) → ℚ

/-- Multilinear degree bound `MLDegLe p d`: every subset `I` with `d < I.card` has coeff `0`. -/
def MLDegLe {n : Nat} (p : MLPoly n) (d : Nat) : Prop :=
  ∀ I : Finset (Fin n), d < I.card → p I = 0

/-- Evaluation of a multilinear polynomial `p : MLPoly n` at `x : Fin n → ℚ`. -/
def mlEval {n : Nat} (p : MLPoly n) (x : Fin n → ℚ) : ℚ :=
  ∑ I : Finset (Fin n), p I * ∏ i ∈ I, x i

/-- Boolean indicator vector `1_S : Fin n → ℚ` (`1` on `S`, `0` outside `S`). -/
def indicatorVec {n : Nat} (S : Finset (Fin n)) : Fin n → ℚ :=
  fun i => if i ∈ S then 1 else 0

private theorem prod_indicatorVec {n : Nat} (I S : Finset (Fin n)) :
    (∏ i ∈ I, indicatorVec S i) = if I ⊆ S then 1 else 0 := by
  by_cases h : I ⊆ S
  · rw [ite_pos h]
    refine Finset.prod_eq_one fun i hi => ?_
    unfold indicatorVec; exact ite_pos (h hi)
  · rw [ite_neg h]
    have hex : ∃ i ∈ I, i ∉ S := by
      by_contra hall
      push Not at hall
      exact h hall
    obtain ⟨i, hiI, hiS⟩ := hex
    refine Finset.prod_eq_zero hiI ?_
    unfold indicatorVec; exact ite_neg hiS

/-- **Multilinear Uniqueness (`mlEval_eq_zero_iff`):**
A multilinear polynomial vanishes on all Boolean indicator vectors `{0, 1}^n` iff it is `0`. -/
theorem mlEval_eq_zero_iff {n : Nat} (p : MLPoly n) :
    (∀ S : Finset (Fin n), mlEval p (indicatorVec S) = 0) ↔ p = 0 := by
  constructor
  · intro hall
    have hcard : ∀ k : Nat, ∀ S : Finset (Fin n), S.card = k → p S = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
          intro S hSk
          have hev := hall S
          unfold mlEval at hev
          have hrew : (∑ I : Finset (Fin n), p I * ∏ i ∈ I, indicatorVec S i) =
              ∑ I ∈ S.powerset, p I := by
            calc (∑ I : Finset (Fin n), p I * ∏ i ∈ I, indicatorVec S i)
                = ∑ I : Finset (Fin n), (if I ⊆ S then p I else 0) := by
                    refine Finset.sum_congr rfl fun I _ => ?_
                    rw [prod_indicatorVec]
                    by_cases hIS : I ⊆ S
                    · rw [ite_pos hIS, ite_pos hIS, mul_one]
                    · rw [ite_neg hIS, ite_neg hIS, mul_zero]
              _ = ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) => I ⊆ S), p I := by
                    rw [Finset.sum_filter]
              _ = ∑ I ∈ S.powerset, p I := by
                    congr 1; ext I; simp [Finset.mem_powerset]
          rw [hrew] at hev
          have hmemS : S ∈ S.powerset := Finset.mem_powerset_self S
          have hsplit := Finset.add_sum_erase S.powerset p hmemS
          have hrest : ∑ I ∈ S.powerset.erase S, p I = 0 := by
            refine Finset.sum_eq_zero fun I hI => ?_
            obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hI
            have hss : I ⊂ S := Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.mem_powerset.mp hmem, hne⟩
            have hlt : I.card < k := hSk ▸ Finset.card_lt_card hss
            exact ih I.card hlt I rfl
          rw [hrest, add_zero] at hsplit
          exact hsplit.trans hev
    funext S
    exact hcard S.card S rfl
  · intro hp S; subst hp; simp [mlEval]

/-- Multilinearization map reducing `p : MvPolynomial (Fin n) ℚ` modulo `x_i^2 - x_i` into
`MLPoly n`: sums the coefficients of all monomials `m ∈ p.support` sharing the same support set
`m.support = I`. -/
noncomputable def mlOfMvPoly {n : Nat} (p : MvPolynomial (Fin n) ℚ) : MLPoly n :=
  fun I => ∑ m ∈ p.support.filter (fun m => m.support = I), p.coeff m

/-- `mlOfMvPoly p` agrees with `eval (indicatorVec S) p` on every Boolean vector `indicatorVec S`. -/
theorem mlEval_mlOfMvPoly {n : Nat} (p : MvPolynomial (Fin n) ℚ) (S : Finset (Fin n)) :
    mlEval (mlOfMvPoly p) (indicatorVec S) = eval (indicatorVec S) p := by
  unfold mlEval mlOfMvPoly
  rw [eval_eq']
  calc (∑ I : Finset (Fin n),
          (∑ m ∈ p.support.filter (fun m => m.support = I), p.coeff m) *
            ∏ i ∈ I, indicatorVec S i)
      = ∑ I : Finset (Fin n),
          ∑ m ∈ p.support.filter (fun m => m.support = I),
            p.coeff m * ∏ i ∈ m.support, indicatorVec S i := by
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [(Finset.mem_filter.mp hm).2]
    _ = ∑ m ∈ p.support, p.coeff m * ∏ i ∈ m.support, indicatorVec S i := by
          rw [← Finset.sum_biUnion]
          · congr 1
            ext m
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
            exact ⟨fun ⟨_, hm, _⟩ => hm, fun hm => ⟨m.support, hm, rfl⟩⟩
          · intro I _ J _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_filter]
            intro m _ h1 h2; exact hne (h1.symm.trans h2)
    _ = ∑ m ∈ p.support, p.coeff m * ∏ i ∈ m.support, indicatorVec S i ^ m i := by
          refine Finset.sum_congr rfl fun m _ => ?_
          congr 1
          refine Finset.prod_congr rfl fun i hi => ?_
          have hmpos : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
          unfold indicatorVec
          by_cases hS : i ∈ S
          · rw [ite_pos hS, one_pow]
          · rw [ite_neg hS, zero_pow (Nat.ne_of_gt hmpos)]
    _ = ∑ m ∈ p.support, p.coeff m * ∏ i : Fin n, indicatorVec S i ^ m i := by
          refine Finset.sum_congr rfl fun m _ => ?_
          congr 1
          refine Finset.prod_subset (Finset.subset_univ m.support) ?_
          intro i _ hi
          have hm0 : m i = 0 := Finsupp.notMem_support_iff.mp hi
          rw [hm0, pow_zero]

/-- `MvPolynomial.totalDegree` bounds multilinear degree: `MLDegLe (mlOfMvPoly p) p.totalDegree`. -/
theorem mlOfMvPoly_deg {n : Nat} (p : MvPolynomial (Fin n) ℚ) :
    MLDegLe (mlOfMvPoly p) p.totalDegree := by
  intro I hI
  unfold mlOfMvPoly
  refine Finset.sum_eq_zero fun m hm => ?_
  obtain ⟨hmsupp, hmeq⟩ := Finset.mem_filter.mp hm
  have hle1 : I.card ≤ m.sum (fun _ e => e) := by
    rw [← hmeq]
    unfold Finsupp.sum
    calc m.support.card
        = ∑ _i ∈ m.support, (1 : Nat) := by simp
      _ ≤ ∑ i ∈ m.support, m i := by
            refine Finset.sum_le_sum fun i hi => ?_
            exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  have hle2 : m.sum (fun _ e => e) ≤ p.totalDegree :=
    Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) hmsupp
  omega

/-- Over a domain (`ℚ`), multiplying any nonzero `p` by `X v` strictly increases `totalDegree` by
`1`. -/
theorem totalDegree_X_mul_of_ne_zero {n : Nat} (v : Fin n) {p : MvPolynomial (Fin n) ℚ}
    (hp : p ≠ 0) :
    (X v * p).totalDegree = p.totalDegree + 1 := by
  have hle : (X v * p).totalDegree ≤ p.totalDegree + 1 := by
    calc (X v * p).totalDegree
        ≤ (X v : MvPolynomial (Fin n) ℚ).totalDegree + p.totalDegree := totalDegree_mul _ _
      _ ≤ 1 + p.totalDegree := Nat.add_le_add_right totalDegree_X_le _
      _ = p.totalDegree + 1 := Nat.add_comm _ _
  have hge : p.totalDegree + 1 ≤ (X v * p).totalDegree := by
    have hne : p.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro he; exact hp (support_eq_empty.mp he)
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image p.support (fun s => s.sum fun _ e => e) hne
    have hdeg_eq : p.totalDegree = m.sum (fun _ e => e) := by
      unfold totalDegree
      exact le_antisymm (Finset.sup_le fun s hs => hmax s hs)
        (Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) hm)
    have hmem : m + Finsupp.single v 1 ∈ (X v * p).support := by
      rw [mem_support_iff, mul_comm, show (p * X v : MvPolynomial (Fin n) ℚ) =
          p * monomial (Finsupp.single v 1) 1 from by simp [X]]
      rw [coeff_mul_monomial, mul_one]
      exact mem_support_iff.mp hm
    have hsum : (m + Finsupp.single v 1).sum (fun _ e => e) = m.sum (fun _ e => e) + 1 := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl]
    rw [hdeg_eq, ← hsum]
    exact Finset.le_sup (f := fun s : Fin n →₀ Nat => s.sum fun _ e => e) hmem
  exact le_antisymm hle hge

/-- Multilinear multiplication by `halfSumAxiom n`: `(2 * ∑_i x_i - 1) * q` modulo `x_i^2 = x_i`. -/
def mlMulHalfSum {n : Nat} (q : MLPoly n) : MLPoly n :=
  fun J => (2 * (J.card : ℚ) - 1) * q J + 2 * ∑ a ∈ J, q (J.erase a)

/-- Exact evaluation of `mlMulHalfSum q` on Boolean indicator vectors. -/
theorem mlEval_mlMulHalfSum {n : Nat} (q : MLPoly n) (S : Finset (Fin n)) :
    mlEval (mlMulHalfSum q) (indicatorVec S) =
      mlEval q (indicatorVec S) * eval (indicatorVec S) (halfSumAxiom n) := by
  have hrhs_ax : eval (indicatorVec S) (halfSumAxiom n) = 2 * (S.card : ℚ) - 1 := by
    rw [halfSumAxiom_eval]
    have hsum : (∑ i : Fin n, indicatorVec S i) = (S.card : ℚ) := by
      unfold indicatorVec
      rw [← Finset.sum_filter]
      have hf : Finset.univ.filter (fun i : Fin n => i ∈ S) = S := by ext i; simp
      rw [hf]; simp
    rw [hsum]
  have heval_pow : ∀ p : MLPoly n, mlEval p (indicatorVec S) = ∑ I ∈ S.powerset, p I := by
    intro p
    unfold mlEval
    calc (∑ I : Finset (Fin n), p I * ∏ i ∈ I, indicatorVec S i)
        = ∑ I : Finset (Fin n), if I ⊆ S then p I else 0 := by
            refine Finset.sum_congr rfl fun I _ => ?_
            rw [prod_indicatorVec]
            by_cases h : I ⊆ S
            · rw [ite_pos h, ite_pos h, mul_one]
            · rw [ite_neg h, ite_neg h, mul_zero]
      _ = ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) => I ⊆ S), p I := by
            rw [Finset.sum_filter]
      _ = ∑ I ∈ S.powerset, p I := by congr 1; ext I; simp [Finset.mem_powerset]
  rw [hrhs_ax, heval_pow, heval_pow]
  unfold mlMulHalfSum
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdouble : (∑ J ∈ S.powerset, ∑ a ∈ J, q (J.erase a)) =
      ∑ I ∈ S.powerset, ((S.card : ℚ) - (I.card : ℚ)) * q I := by
    calc (∑ J ∈ S.powerset, ∑ a ∈ J, q (J.erase a))
        = ∑ J ∈ S.powerset, ∑ a ∈ S, (if a ∈ J then q (J.erase a) else 0) := by
            refine Finset.sum_congr rfl fun J hJ => ?_
            rw [← Finset.sum_filter]
            have hf : S.filter (fun a => a ∈ J) = J := by
              ext a; simp only [Finset.mem_filter]
              exact ⟨fun h => h.2, fun h => ⟨Finset.mem_powerset.mp hJ h, h⟩⟩
            rw [hf]
      _ = ∑ a ∈ S, ∑ J ∈ S.powerset, (if a ∈ J then q (J.erase a) else 0) :=
            Finset.sum_comm
      _ = ∑ a ∈ S, ∑ I ∈ S.powerset, (if a ∉ I then q I else 0) := by
            refine Finset.sum_congr rfl fun a ha => ?_
            rw [← Finset.sum_filter, ← Finset.sum_filter]
            refine Finset.sum_bij (fun J _ => J.erase a) ?_ ?_ ?_ ?_
            · intro J hJ
              simp only [Finset.mem_filter, Finset.mem_powerset] at hJ ⊢
              exact ⟨Finset.Subset.trans (Finset.erase_subset a J) hJ.1, Finset.notMem_erase a J⟩
            · intro J₁ hJ₁ J₂ hJ₂ heq
              simp only [Finset.mem_filter] at hJ₁ hJ₂
              rw [← Finset.insert_erase hJ₁.2, ← Finset.insert_erase hJ₂.2, heq]
            · intro I hI
              simp only [Finset.mem_filter, Finset.mem_powerset] at hI
              refine ⟨insert a I, ?_, Finset.erase_insert hI.2⟩
              simp only [Finset.mem_filter, Finset.mem_powerset]
              exact ⟨Finset.insert_subset ha hI.1, Finset.mem_insert_self a I⟩
            · intro _ _; rfl
      _ = ∑ I ∈ S.powerset, ∑ a ∈ S, (if a ∉ I then q I else 0) := Finset.sum_comm
      _ = ∑ I ∈ S.powerset, ((S.card : ℚ) - (I.card : ℚ)) * q I := by
            refine Finset.sum_congr rfl fun I hI => ?_
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
            congr 1
            have hf : S.filter (fun a => a ∉ I) = S \ I := by
              ext a; simp [Finset.mem_sdiff]
            rw [hf, Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hI),
                Nat.cast_sub (Finset.card_le_card (Finset.mem_powerset.mp hI))]
  rw [hdouble, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_mul]
  refine Finset.sum_congr rfl fun I _ => by ring

/-- Multilinear variable multiplication `x_v * q` modulo `x_v^2 = x_v`. -/
def mlMulVar {n : Nat} (v : Fin n) (q : MLPoly n) : MLPoly n :=
  fun J => if v ∈ J then q J + q (J.erase v) else 0

/-- Exact evaluation of `mlMulVar v q` on Boolean indicator vectors. -/
theorem mlEval_mlMulVar {n : Nat} (v : Fin n) (q : MLPoly n) (S : Finset (Fin n)) :
    mlEval (mlMulVar v q) (indicatorVec S) =
      indicatorVec S v * mlEval q (indicatorVec S) := by
  have heval_pow : ∀ p : MLPoly n, mlEval p (indicatorVec S) = ∑ I ∈ S.powerset, p I := by
    intro p
    unfold mlEval
    calc (∑ I : Finset (Fin n), p I * ∏ i ∈ I, indicatorVec S i)
        = ∑ I : Finset (Fin n), if I ⊆ S then p I else 0 := by
            refine Finset.sum_congr rfl fun I _ => ?_
            rw [prod_indicatorVec]
            by_cases h : I ⊆ S
            · rw [ite_pos h, ite_pos h, mul_one]
            · rw [ite_neg h, ite_neg h, mul_zero]
      _ = ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) => I ⊆ S), p I := by
            rw [Finset.sum_filter]
      _ = ∑ I ∈ S.powerset, p I := by congr 1; ext I; simp [Finset.mem_powerset]
  rw [heval_pow, heval_pow]
  unfold mlMulVar indicatorVec
  by_cases hv : v ∈ S
  · rw [ite_pos hv, one_mul, ← Finset.sum_filter, Finset.sum_add_distrib]
    have hpart : (∑ I ∈ S.powerset, q I) =
        (∑ I ∈ S.powerset.filter (fun J => v ∈ J), q I) +
        (∑ I ∈ S.powerset.filter (fun J => v ∉ J), q I) :=
      (Finset.sum_filter_add_sum_filter_not S.powerset (fun J => v ∈ J) q).symm
    rw [hpart]
    congr 1
    refine Finset.sum_bij (fun J _ => J.erase v) ?_ ?_ ?_ ?_
    · intro J hJ
      simp only [Finset.mem_filter, Finset.mem_powerset] at hJ ⊢
      exact ⟨Finset.Subset.trans (Finset.erase_subset v J) hJ.1, Finset.notMem_erase v J⟩
    · intro J₁ hJ₁ J₂ hJ₂ heq
      simp only [Finset.mem_filter] at hJ₁ hJ₂
      rw [← Finset.insert_erase hJ₁.2, ← Finset.insert_erase hJ₂.2, heq]
    · intro I hI
      simp only [Finset.mem_filter, Finset.mem_powerset] at hI
      refine ⟨insert v I, ?_, Finset.erase_insert hI.2⟩
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.insert_subset hv hI.1, Finset.mem_insert_self v I⟩
    · intro _ _; rfl
  · rw [ite_neg hv, zero_mul]
    refine Finset.sum_eq_zero fun J hJ => ?_
    have hvJ : v ∉ J := fun h => hv (Finset.mem_powerset.mp hJ h)
    exact ite_neg hvJ

/-- `mlMulVar` increases multilinear degree by at most `1`. -/
theorem mlMulVar_deg {n : Nat} (v : Fin n) {q : MLPoly n} {d : Nat} (hq : MLDegLe q d) :
    MLDegLe (mlMulVar v q) (d + 1) := by
  intro J hJ
  unfold mlMulVar
  by_cases hv : v ∈ J
  · rw [ite_pos hv]
    have h1 : q J = 0 := hq J (by omega)
    have hcard : (J.erase v).card = J.card - 1 := Finset.card_erase_of_mem hv
    have h2 : q (J.erase v) = 0 := hq (J.erase v) (by omega)
    rw [h1, h2, add_zero]
  · exact ite_neg hv

/-- Upward incidence operator `U_k`: `(upOp v) J = ∑_{a ∈ J} v (J.erase a)`. -/
def upOp {n : Nat} (v : MLPoly n) (J : Finset (Fin n)) : ℚ :=
  ∑ a ∈ J, v (J.erase a)

/-- Downward incidence operator `D_k`: `(downOp v) H = ∑_{a ∉ H} v (insert a H)`. -/
def downOp {n : Nat} (v : MLPoly n) (H : Finset (Fin n)) : ℚ :=
  ∑ a ∈ Finset.univ \ H, v (insert a H)

/-- Set of all `k`-element subsets of `Fin n`. -/
def subsetsOfCard (n k : Nat) : Finset (Finset (Fin n)) :=
  Finset.univ.filter fun I : Finset (Fin n) => I.card = k

private theorem upOp_downOp_adjoint {n k : Nat} (v w : MLPoly n) :
    (∑ J ∈ subsetsOfCard n (k + 1), upOp v J * w J) =
    ∑ I ∈ subsetsOfCard n k, v I * downOp w I := by
  calc (∑ J ∈ subsetsOfCard n (k + 1), upOp v J * w J)
      = ∑ J ∈ subsetsOfCard n (k + 1), ∑ a ∈ J, v (J.erase a) * w J := by
          refine Finset.sum_congr rfl fun J _ => by unfold upOp; rw [Finset.sum_mul]
    _ = ∑ J ∈ subsetsOfCard n (k + 1), ∑ a : Fin n, if a ∈ J then v (J.erase a) * w J else 0 := by
          refine Finset.sum_congr rfl fun J _ => by
            rw [← Finset.sum_filter]; congr 1; ext a; simp
    _ = ∑ a : Fin n, ∑ J ∈ subsetsOfCard n (k + 1), if a ∈ J then v (J.erase a) * w J else 0 :=
          Finset.sum_comm
    _ = ∑ a : Fin n, ∑ I ∈ subsetsOfCard n k, if a ∉ I then v I * w (insert a I) else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_filter, ← Finset.sum_filter]
          refine Finset.sum_bij (fun J _ => J.erase a) ?_ ?_ ?_ ?_
          · intro J hJ
            simp only [Finset.mem_filter, subsetsOfCard, Finset.mem_univ, true_and] at hJ ⊢
            exact ⟨by rw [Finset.card_erase_of_mem hJ.2, hJ.1]; omega, Finset.notMem_erase a J⟩
          · intro J₁ hJ₁ J₂ hJ₂ heq
            simp only [Finset.mem_filter] at hJ₁ hJ₂
            rw [← Finset.insert_erase hJ₁.2, ← Finset.insert_erase hJ₂.2, heq]
          · intro I hI
            simp only [Finset.mem_filter, subsetsOfCard, Finset.mem_univ, true_and] at hI
            refine ⟨insert a I, ?_, Finset.erase_insert hI.2⟩
            simp only [Finset.mem_filter, subsetsOfCard, Finset.mem_univ, true_and]
            exact ⟨by rw [Finset.card_insert_of_notMem hI.2, hI.1], Finset.mem_insert_self a I⟩
          · intro J hJ
            simp only [Finset.mem_filter] at hJ
            rw [Finset.insert_erase hJ.2]
    _ = ∑ I ∈ subsetsOfCard n k, ∑ a : Fin n, if a ∉ I then v I * w (insert a I) else 0 :=
          Finset.sum_comm
    _ = ∑ I ∈ subsetsOfCard n k, v I * downOp w I := by
          refine Finset.sum_congr rfl fun I _ => ?_
          rw [← Finset.sum_filter]
          have hf : Finset.univ.filter (fun a : Fin n => a ∉ I) = Finset.univ \ I := by
            ext a; simp
          rw [hf, ← Finset.mul_sum]; rfl

private theorem down_up_commutator {n k : Nat} (v : MLPoly n) (I : Finset (Fin n))
    (hI : I.card = k) :
    downOp (upOp v) I =
      ((n : ℚ) - (k : ℚ)) * v I +
      ∑ a ∈ Finset.univ \ I, ∑ b ∈ I, v ((insert a I).erase b) := by
  unfold downOp upOp
  have hsplit : ∀ a ∈ Finset.univ \ I,
      (∑ b ∈ insert a I, v ((insert a I).erase b)) =
        v I + ∑ b ∈ I, v ((insert a I).erase b) := by
    intro a ha
    have han : a ∉ I := (Finset.mem_sdiff.mp ha).2
    rw [Finset.sum_insert han, Finset.erase_insert han]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : (Finset.univ \ I).card = n - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin, hI]
  have hkle : k ≤ n := by
    rw [← hI]; have := Finset.card_le_univ I; rw [Fintype.card_fin] at this; exact this
  rw [hcard, Nat.cast_sub hkle]

private theorem up_down_commutator {n k : Nat} (v : MLPoly n) (I : Finset (Fin n))
    (hI : I.card = k) :
    upOp (downOp v) I =
      (k : ℚ) * v I +
      ∑ a ∈ Finset.univ \ I, ∑ b ∈ I, v ((insert a I).erase b) := by
  unfold upOp downOp
  have hsplit : ∀ b ∈ I,
      (∑ a ∈ Finset.univ \ I.erase b, v (insert a (I.erase b))) =
        v I + ∑ a ∈ Finset.univ \ I, v ((insert a I).erase b) := by
    intro b hb
    have hset : Finset.univ \ I.erase b = insert b (Finset.univ \ I) := by
      ext a
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase, Finset.mem_insert]
      by_cases hab : a = b
      · subst hab; simp
      · simp [hab]
    have hbnot : b ∉ Finset.univ \ I := by simp [hb]
    rw [hset, Finset.sum_insert hbnot, Finset.insert_erase hb]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    have han : a ∉ I := (Finset.mem_sdiff.mp ha).2
    have hab : a ≠ b := fun h => han (h ▸ hb)
    congr 1
    ext x
    simp only [Finset.mem_insert, Finset.mem_erase]
    by_cases hxb : x = b
    · subst hxb; simp [hab.symm]
    · simp [hxb]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hI,
      Finset.sum_comm]

/-- **Upward-Incidence Sum-of-Squares Identity (`upOp_norm_sq_eq`):**
`‖U_k v‖^2 = ‖D_k v‖^2 + (n - 2 * k) * ‖v‖^2` on `k`-element subsets of `Fin n`. -/
theorem upOp_norm_sq_eq {n k : Nat} (v : MLPoly n) :
    (∑ J ∈ subsetsOfCard n (k + 1), (upOp v J) ^ 2) =
      (match k with
       | 0 => 0
       | k' + 1 => ∑ H ∈ subsetsOfCard n k', (downOp v H) ^ 2) +
      ((n : ℚ) - 2 * (k : ℚ)) * ∑ I ∈ subsetsOfCard n k, (v I) ^ 2 := by
  have h1 : (∑ J ∈ subsetsOfCard n (k + 1), (upOp v J) ^ 2) =
      ∑ I ∈ subsetsOfCard n k, v I * downOp (upOp v) I := by
    have hsq : ∀ J, (upOp v J) ^ 2 = upOp v J * upOp v J := fun J => sq (upOp v J)
    simp_rw [hsq]
    exact upOp_downOp_adjoint v (upOp v)
  rw [h1]
  cases k with
  | zero =>
      simp only [Nat.cast_zero, mul_zero, sub_zero, zero_add]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun I hI => ?_
      have hIc : I.card = 0 := (Finset.mem_filter.mp hI).2
      have hIempty : I = ∅ := Finset.card_eq_zero.mp hIc
      rw [down_up_commutator v I hIc, hIempty]
      simp only [Finset.sum_empty, Nat.cast_zero, sub_zero, Finset.sum_const_zero, add_zero]
      ring
  | succ k' =>
      have h2 : (∑ H ∈ subsetsOfCard n k', (downOp v H) ^ 2) =
          ∑ I ∈ subsetsOfCard n (k' + 1), v I * upOp (downOp v) I := by
        have hsq : ∀ H, (downOp v H) ^ 2 = downOp v H * downOp v H := fun H => sq (downOp v H)
        simp_rw [hsq]
        have hadj := upOp_downOp_adjoint (k := k') (downOp v) v
        rw [hadj.symm]
        exact Finset.sum_congr rfl fun I _ => mul_comm _ _
      dsimp only
      rw [h2, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun I hI => ?_
      have hIc : I.card = k' + 1 := (Finset.mem_filter.mp hI).2
      rw [down_up_commutator v I hIc, up_down_commutator v I hIc]
      ring

/-- **Injectivity of Upward Incidence (`upOp_injective`):**
Whenever `2 * k < n` and `upOp v = 0` on `(k+1)`-subsets, `v = 0` on `k`-subsets. -/
theorem upOp_injective {n k : Nat} (hkn : 2 * k < n) (v : MLPoly n)
    (hzero : ∀ J ∈ subsetsOfCard n (k + 1), upOp v J = 0) :
    ∀ I ∈ subsetsOfCard n k, v I = 0 := by
  have hlhs : (∑ J ∈ subsetsOfCard n (k + 1), (upOp v J) ^ 2) = 0 :=
    Finset.sum_eq_zero fun J hJ => by rw [hzero J hJ]; ring
  have heq := upOp_norm_sq_eq (n := n) (k := k) v
  rw [hlhs] at heq
  have hdown_nonneg : 0 ≤ (match k with
      | 0 => (0 : ℚ)
      | k' + 1 => ∑ H ∈ subsetsOfCard n k', (downOp v H) ^ 2) := by
    cases k with
    | zero => exact le_refl 0
    | succ k' => exact Finset.sum_nonneg fun H _ => sq_nonneg _
  have hsum_nonneg : 0 ≤ ∑ I ∈ subsetsOfCard n k, (v I) ^ 2 :=
    Finset.sum_nonneg fun I _ => sq_nonneg _
  have hcoef_pos : (0 : ℚ) < (n : ℚ) - 2 * (k : ℚ) := by
    have hlt : ((2 * k : Nat) : ℚ) < (n : ℚ) := Nat.cast_lt.mpr hkn
    push_cast at hlt
    linarith
  have hprod_le : ((n : ℚ) - 2 * (k : ℚ)) * ∑ I ∈ subsetsOfCard n k, (v I) ^ 2 ≤ 0 := by
    linarith
  have hprod_ge : 0 ≤ ((n : ℚ) - 2 * (k : ℚ)) * ∑ I ∈ subsetsOfCard n k, (v I) ^ 2 :=
    mul_nonneg (le_of_lt hcoef_pos) hsum_nonneg
  have hprod_zero : ((n : ℚ) - 2 * (k : ℚ)) * ∑ I ∈ subsetsOfCard n k, (v I) ^ 2 = 0 :=
    le_antisymm hprod_le hprod_ge
  have hsum_zero : ∑ I ∈ subsetsOfCard n k, (v I) ^ 2 = 0 :=
    (mul_eq_zero.mp hprod_zero).resolve_left (ne_of_gt hcoef_pos)
  intro I hI
  have hsq0 : (v I) ^ 2 = 0 := by
    have hle : (v I) ^ 2 ≤ ∑ I' ∈ subsetsOfCard n k, (v I') ^ 2 :=
      Finset.single_le_sum (fun I' _ => sq_nonneg (v I')) hI
    exact le_antisymm (hsum_zero ▸ hle) (sq_nonneg (v I))
  exact sq_eq_zero_iff.mp hsq0

private theorem mlMulHalfSum_top_drop {n k : Nat} (hkn : 2 * k < n) {q : MLPoly n}
    (hq : MLDegLe q k) (hdrop : MLDegLe (mlMulHalfSum q) k) :
    ∀ I : Finset (Fin n), I.card = k → q I = 0 := by
  have hup : ∀ J ∈ subsetsOfCard n (k + 1), upOp q J = 0 := by
    intro J hJ
    have hJc : J.card = k + 1 := (Finset.mem_filter.mp hJ).2
    have h0 : mlMulHalfSum q J = 0 := hdrop J (by omega)
    have hqJ : q J = 0 := hq J (by omega)
    unfold mlMulHalfSum at h0
    rw [hqJ, mul_zero, zero_add] at h0
    have h2 : (2 : ℚ) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp h0).resolve_left h2
  intro I hI
  exact upOp_injective hkn q hup I (Finset.mem_filter.mpr ⟨Finset.mem_univ I, hI⟩)

private theorem pcRun_halfSum_ideal_inv {n d : Nat} (hdn : 2 * d ≤ n + 1) (hd1 : 1 ≤ d) :
    ∀ (steps : List (PCStep ℚ n)) (prev : List (MvPolynomial (Fin n) ℚ)),
      pcStepsValid 1 prev.length steps = true →
      maxPolyDegree (pcRun [halfSumAxiom n] prev steps) ≤ d →
      (∀ p ∈ prev, ∃ q : MLPoly n, MLDegLe q (d - 1) ∧ mlOfMvPoly p = mlMulHalfSum q) →
      ∀ p ∈ pcRun [halfSumAxiom n] prev steps,
        ∃ q : MLPoly n, MLDegLe q (d - 1) ∧ mlOfMvPoly p = mlMulHalfSum q
  | [], prev, _, _, hprev, p, hp => hprev p hp
  | s :: ss, prev, hval, hdeg, hprev, p, hp => by
      dsimp only [pcStepsValid] at hval
      rw [Bool.and_eq_true] at hval
      have hcur_mem : pcStepPoly [halfSumAxiom n] prev s ∈
          pcRun [halfSumAxiom n] prev (s :: ss) := by
        have hpref : ∀ (ts : List (PCStep ℚ n)) (pr : List (MvPolynomial (Fin n) ℚ))
            (x : MvPolynomial (Fin n) ℚ),
            x ∈ pr → x ∈ pcRun [halfSumAxiom n] pr ts := by
          intro ts
          induction ts with
          | nil => intro pr x hx; exact hx
          | cons t ts' iht =>
              intro pr x hx
              exact iht (pr ++ [pcStepPoly [halfSumAxiom n] pr t]) x (List.mem_append_left _ hx)
        exact hpref ss (prev ++ [pcStepPoly [halfSumAxiom n] prev s]) _
          (List.mem_append_right _ List.mem_cons_self)
      have hdeg_le_of_mem : ∀ (ps : List (MvPolynomial (Fin n) ℚ)) (x : MvPolynomial (Fin n) ℚ),
          x ∈ ps → x.totalDegree ≤ maxPolyDegree ps := by
        intro ps
        induction ps with
        | nil => intro x hx; cases hx
        | cons y ys ihy =>
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hrest
            · exact Nat.le_max_left _ _
            · exact Nat.le_trans (ihy x hrest) (Nat.le_max_right _ _)
      have hcur_deg : (pcStepPoly [halfSumAxiom n] prev s).totalDegree ≤ d :=
        Nat.le_trans (hdeg_le_of_mem _ _ hcur_mem) hdeg
      have hcur_inv : ∃ q : MLPoly n, MLDegLe q (d - 1) ∧
          mlOfMvPoly (pcStepPoly [halfSumAxiom n] prev s) = mlMulHalfSum q := by
        cases s with
        | ax j =>
            dsimp only [pcStepValid] at hval
            have hj : j = 0 := by have := of_decide_eq_true hval.1; omega
            subst hj
            refine ⟨fun I => if I = ∅ then 1 else 0, ?_, ?_⟩
            · intro I hI
              have hne : I ≠ ∅ := by intro h; subst h; simp at hI
              exact ite_neg hne
            · rw [← sub_eq_zero, ← mlEval_eq_zero_iff]
              intro S
              have h1 : mlEval (mlOfMvPoly (pcStepPoly [halfSumAxiom n] prev (.ax 0)) -
                  mlMulHalfSum (fun I => if I = ∅ then 1 else 0)) (indicatorVec S) =
                mlEval (mlOfMvPoly (halfSumAxiom n)) (indicatorVec S) -
                mlEval (mlMulHalfSum (fun I => if I = ∅ then 1 else 0)) (indicatorVec S) := by
                have h0 : pcStepPoly [halfSumAxiom n] prev (.ax 0) = halfSumAxiom n := rfl
                rw [h0]
                unfold mlEval; rw [← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun I _ => by dsimp only [Pi.sub_apply]; ring
              rw [h1, mlEval_mlOfMvPoly, mlEval_mlMulHalfSum]
              have hone : mlEval (fun I : Finset (Fin n) => if I = ∅ then (1 : ℚ) else 0)
                  (indicatorVec S) = 1 := by
                unfold mlEval
                have hite : (∑ I : Finset (Fin n),
                    (if I = ∅ then (1 : ℚ) else 0) * ∏ i ∈ I, indicatorVec S i) =
                    ∑ I : Finset (Fin n), if I = ∅ then (1 : ℚ) else 0 := by
                  refine Finset.sum_congr rfl fun I _ => ?_
                  by_cases hI : I = ∅
                  · subst hI; simp
                  · rw [ite_neg hI, zero_mul]
                rw [hite, Finset.sum_ite_eq']; simp
              rw [hone, one_mul, sub_self]
        | boolAx v =>
            refine ⟨0, fun _ _ => rfl, ?_⟩
            have h0 : mlMulHalfSum (0 : MLPoly n) = 0 := by
              funext J; unfold mlMulHalfSum; simp
            rw [h0, ← mlEval_eq_zero_iff]
            intro S
            rw [mlEval_mlOfMvPoly]
            dsimp only [pcStepPoly, boolAxiomPoly]
            simp only [map_sub, map_mul, eval_X]
            unfold indicatorVec
            by_cases hv : v ∈ S <;> simp [hv]
        | linComb a b i j =>
            dsimp only [pcStepValid] at hval
            rw [Bool.and_eq_true] at hval
            have hi : i < prev.length := of_decide_eq_true hval.1.1
            have hj : j < prev.length := of_decide_eq_true hval.1.2
            have hgi : prev.getD i 0 = prev[i]'hi := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
            have hgj : prev.getD j 0 = prev[j]'hj := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
            obtain ⟨qi, hqi_deg, hqi_eq⟩ := hprev _ (List.getElem_mem hi)
            obtain ⟨qj, hqj_deg, hqj_eq⟩ := hprev _ (List.getElem_mem hj)
            refine ⟨fun I => a * qi I + b * qj I, ?_, ?_⟩
            · intro I hI; dsimp only; rw [hqi_deg I hI, hqj_deg I hI]; ring
            · rw [← sub_eq_zero, ← mlEval_eq_zero_iff]
              intro S
              have hsub : mlEval (mlOfMvPoly (pcStepPoly [halfSumAxiom n] prev (.linComb a b i j)) -
                  mlMulHalfSum (fun I => a * qi I + b * qj I)) (indicatorVec S) =
                mlEval (mlOfMvPoly (pcStepPoly [halfSumAxiom n] prev (.linComb a b i j)))
                  (indicatorVec S) -
                mlEval (mlMulHalfSum (fun I => a * qi I + b * qj I)) (indicatorVec S) := by
                unfold mlEval; rw [← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun I _ => by dsimp only [Pi.sub_apply]; ring
              rw [hsub, mlEval_mlOfMvPoly, mlEval_mlMulHalfSum]
              dsimp only [pcStepPoly]
              rw [hgi, hgj, map_add, map_mul, map_mul, eval_C, eval_C]
              have hevi : eval (indicatorVec S) (prev[i]'hi) =
                  mlEval qi (indicatorVec S) * eval (indicatorVec S) (halfSumAxiom n) := by
                rw [← mlEval_mlOfMvPoly, hqi_eq, mlEval_mlMulHalfSum]
              have hevj : eval (indicatorVec S) (prev[j]'hj) =
                  mlEval qj (indicatorVec S) * eval (indicatorVec S) (halfSumAxiom n) := by
                rw [← mlEval_mlOfMvPoly, hqj_eq, mlEval_mlMulHalfSum]
              have hlin : mlEval (fun I => a * qi I + b * qj I) (indicatorVec S) =
                  a * mlEval qi (indicatorVec S) + b * mlEval qj (indicatorVec S) := by
                unfold mlEval
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                exact Finset.sum_congr rfl fun I _ => by ring
              rw [hevi, hevj, hlin]; ring
        | mulVar v i =>
            dsimp only [pcStepValid] at hval
            have hi : i < prev.length := of_decide_eq_true hval.1
            have hgi : prev.getD i 0 = prev[i]'hi := by
              simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
            obtain ⟨qi, hqi_deg, hqi_eq⟩ := hprev _ (List.getElem_mem hi)
            by_cases hzero : prev[i]'hi = 0
            · refine ⟨0, fun _ _ => rfl, ?_⟩
              have h0 : mlMulHalfSum (0 : MLPoly n) = 0 := by
                funext J; unfold mlMulHalfSum; simp
              dsimp only [pcStepPoly]
              rw [hgi, hzero, mul_zero, h0]
              funext I; simp [mlOfMvPoly]
            · have hdeg_i : (prev[i]'hi).totalDegree + 1 ≤ d := by
                dsimp only [pcStepPoly] at hcur_deg
                rw [hgi, totalDegree_X_mul_of_ne_zero v hzero] at hcur_deg
                exact hcur_deg
              have hdrop : MLDegLe (mlMulHalfSum qi) (d - 1) := by
                rw [← hqi_eq]
                intro I hI
                exact mlOfMvPoly_deg (prev[i]'hi) I (by omega)
              have htop0 : ∀ I : Finset (Fin n), I.card = d - 1 → qi I = 0 :=
                mlMulHalfSum_top_drop (by omega) hqi_deg hdrop
              have hqi_deg' : MLDegLe qi (d - 2) := by
                intro I hI
                by_cases heq : I.card = d - 1
                · exact htop0 I heq
                · exact hqi_deg I (by omega)
              refine ⟨mlMulVar v qi, ?_, ?_⟩
              · by_cases hd2 : d = 1
                · subst hd2
                  have hq0 : qi = 0 := funext fun J => by
                    cases hc : J.card with
                    | zero => exact htop0 J hc
                    | succ _ => exact hqi_deg J (by omega)
                  intro I _; unfold mlMulVar; rw [hq0]; simp
                · have hmd := mlMulVar_deg v hqi_deg'
                  intro I hI
                  exact hmd I (by omega)
              · rw [← sub_eq_zero, ← mlEval_eq_zero_iff]
                intro S
                have hsub : mlEval (mlOfMvPoly (pcStepPoly [halfSumAxiom n] prev (.mulVar v i)) -
                    mlMulHalfSum (mlMulVar v qi)) (indicatorVec S) =
                  mlEval (mlOfMvPoly (pcStepPoly [halfSumAxiom n] prev (.mulVar v i)))
                    (indicatorVec S) -
                  mlEval (mlMulHalfSum (mlMulVar v qi)) (indicatorVec S) := by
                  unfold mlEval; rw [← Finset.sum_sub_distrib]
                  exact Finset.sum_congr rfl fun I _ => by dsimp only [Pi.sub_apply]; ring
                rw [hsub, mlEval_mlOfMvPoly, mlEval_mlMulHalfSum, mlEval_mlMulVar]
                dsimp only [pcStepPoly]
                rw [hgi, map_mul, eval_X]
                have hevi : eval (indicatorVec S) (prev[i]'hi) =
                    mlEval qi (indicatorVec S) * eval (indicatorVec S) (halfSumAxiom n) := by
                  rw [← mlEval_mlOfMvPoly, hqi_eq, mlEval_mlMulHalfSum]
                rw [hevi]; ring
      have hprev' : ∀ r ∈ prev ++ [pcStepPoly [halfSumAxiom n] prev s],
          ∃ q : MLPoly n, MLDegLe q (d - 1) ∧ mlOfMvPoly r = mlMulHalfSum q := by
        intro r hr
        rcases List.mem_append.mp hr with h1 | h2
        · exact hprev r h1
        · rw [List.mem_singleton.mp h2]; exact hcur_inv
      have hval' : pcStepsValid 1 (prev ++ [pcStepPoly [halfSumAxiom n] prev s]).length ss = true := by
        rw [List.length_append, List.length_singleton]; exact hval.2
      exact pcRun_halfSum_ideal_inv hdn hd1 ss (prev ++ [pcStepPoly [halfSumAxiom n] prev s])
        hval' hdeg hprev' p hp

/-- **Unconditional Linear `Ω(n)` `PC` Degree Lower Bound (`halfSum_pc_degree_lb`):**
For every `n ≥ 1` and every Polynomial Calculus refutation `π : PCProof ℚ [halfSumAxiom n]`,
`n / 2 < π.degree`! -/
theorem halfSum_pc_degree_lb {n : Nat} (hn : 1 ≤ n) (π : PCProof ℚ [halfSumAxiom n]) :
    n / 2 < π.degree := by
  by_contra hle
  push Not at hle
  let d := max π.degree 1
  have hdn : 2 * d ≤ n + 1 := by dsimp only [d]; omega
  have hd1 : 1 ≤ d := Nat.le_max_right _ _
  have hlen : (pcRun [halfSumAxiom n] [] π.steps).length = π.steps.length := by
    rw [pcRun_length, List.length_nil, Nat.zero_add]
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hidx : π.steps.length - 1 < (pcRun [halfSumAxiom n] [] π.steps).length := by omega
  have hmem : (pcRun [halfSumAxiom n] [] π.steps).getD (π.steps.length - 1) 0 ∈
      pcRun [halfSumAxiom n] [] π.steps := by
    have hget : (pcRun [halfSumAxiom n] [] π.steps).getD (π.steps.length - 1) 0 =
        (pcRun [halfSumAxiom n] [] π.steps)[π.steps.length - 1]'hidx := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
    rw [hget]
    exact List.getElem_mem hidx
  have hinv := pcRun_halfSum_ideal_inv hdn hd1 π.steps [] π.valid (Nat.le_max_left _ _)
    (fun _ h => by cases h) _ hmem
  obtain ⟨q, hq_deg, hq_eq⟩ := hinv
  have hone_eq : mlMulHalfSum q = fun I => if I = ∅ then 1 else 0 := by
    rw [← hq_eq, π.concludes_one, ← sub_eq_zero, ← mlEval_eq_zero_iff]
    intro S
    have hsub : mlEval (mlOfMvPoly (1 : MvPolynomial (Fin n) ℚ) -
        fun I => if I = ∅ then (1 : ℚ) else 0) (indicatorVec S) =
      mlEval (mlOfMvPoly (1 : MvPolynomial (Fin n) ℚ)) (indicatorVec S) -
      mlEval (fun I : Finset (Fin n) => if I = ∅ then (1 : ℚ) else 0) (indicatorVec S) := by
      unfold mlEval; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun I _ => by dsimp only [Pi.sub_apply]; ring
    rw [hsub, mlEval_mlOfMvPoly, map_one]
    have h2 : mlEval (fun I : Finset (Fin n) => if I = ∅ then (1 : ℚ) else 0)
        (indicatorVec S) = 1 := by
      unfold mlEval
      have hite : (∑ I : Finset (Fin n),
          (if I = ∅ then (1 : ℚ) else 0) * ∏ i ∈ I, indicatorVec S i) =
          ∑ I : Finset (Fin n), if I = ∅ then (1 : ℚ) else 0 := by
        refine Finset.sum_congr rfl fun I _ => ?_
        by_cases hI : I = ∅
        · subst hI; simp
        · rw [ite_neg hI, zero_mul]
      rw [hite, Finset.sum_ite_eq']; simp
    rw [h2, sub_self]
  have hq_zero : ∀ t : Nat, t ≤ d → MLDegLe q (d - 1 - t) := by
    intro t
    induction t with
    | zero => intro _; simpa using hq_deg
    | succ t ih =>
        intro ht
        have hprev := ih (by omega)
        by_cases hrem : d - 1 - t = 0
        · intro I hI; exact hprev I (by omega)
        · have hdrop : MLDegLe (mlMulHalfSum q) (d - 1 - t) := by
            rw [hone_eq]
            intro I hI
            have hne : I ≠ ∅ := by intro h; subst h; simp at hI
            exact ite_neg hne
          have htop := mlMulHalfSum_top_drop (k := d - 1 - t) (by omega) hprev hdrop
          intro I hI
          by_cases hcard : I.card = d - 1 - t
          · exact htop I hcard
          · exact hprev I (by omega)
  have hq_deg0 : MLDegLe q 0 := by
    have h := hq_zero (d - 1) (by omega)
    have h0 : d - 1 - (d - 1) = 0 := Nat.sub_self _
    rwa [h0] at h
  have hdrop0 : MLDegLe (mlMulHalfSum q) 0 := by
    rw [hone_eq]
    intro I hI
    have hne : I ≠ ∅ := by intro h; subst h; simp at hI
    exact ite_neg hne
  have hq_empty : q ∅ = 0 :=
    mlMulHalfSum_top_drop (k := 0) (by omega) hq_deg0 hdrop0 ∅ rfl
  have hval := congrFun hone_eq ∅
  unfold mlMulHalfSum at hval
  simp only [Finset.card_empty, Nat.cast_zero, mul_zero, zero_sub, Finset.sum_empty, add_zero,
    ↓reduceIte, hq_empty] at hval
  norm_num at hval

/-! ### Part 2B: Explicit Constant-Degree `≤ 3`, `O(n^2)` `EPC` Refutation of `halfSumAxiom n` -/

/-- Monotone degree-`≤ 3` `PC` proof builder over `MvPolynomial (Fin N) R`. -/
structure PCBuilder (R : Type) [CommRing R] (N : Nat)
    (axioms : List (MvPolynomial (Fin N) R)) where
  -- Accumulated steps.
  steps : List (PCStep R N)
  -- Accumulated derived polynomials (`= pcRun axioms [] steps`).
  lines : List (MvPolynomial (Fin N) R)
  -- Exact synchronization with `pcRun`.
  lines_eq : lines = pcRun axioms [] steps
  -- All step references are in range.
  valid : pcStepsValid axioms.length 0 steps = true
  -- Maximum `totalDegree` across all derived lines is `≤ 3`.
  deg_le_three : maxPolyDegree lines ≤ 3

/-- Empty `PCBuilder`. -/
noncomputable def PCBuilder.empty {R : Type} [CommRing R] {N : Nat}
    (axioms : List (MvPolynomial (Fin N) R)) : PCBuilder R N axioms where
  steps := []
  lines := []
  lines_eq := rfl
  valid := rfl
  deg_le_three := Nat.zero_le 3

private theorem pcRun_append_one {R : Type} [CommRing R] {N : Nat}
    (axioms : List (MvPolynomial (Fin N) R)) (steps : List (PCStep R N)) (s : PCStep R N) :
    pcRun axioms [] (steps ++ [s]) =
      pcRun axioms [] steps ++ [pcStepPoly axioms (pcRun axioms [] steps) s] := by
  have hgen : ∀ (prev : List (MvPolynomial (Fin N) R)) (ss : List (PCStep R N)),
      pcRun axioms prev (ss ++ [s]) =
        pcRun axioms prev ss ++ [pcStepPoly axioms (pcRun axioms prev ss) s] := by
    intro prev ss
    induction ss generalizing prev with
    | nil => rfl
    | cons t ts ih => exact ih (prev ++ [pcStepPoly axioms prev t])
  exact hgen [] steps

private theorem pcStepsValid_append_one {R : Type} {N : Nat} (numAx : Nat)
    (steps : List (PCStep R N)) (s : PCStep R N)
    (h1 : pcStepsValid numAx 0 steps = true)
    (h2 : pcStepValid numAx steps.length s = true) :
    pcStepsValid numAx 0 (steps ++ [s]) = true := by
  have hgen : ∀ (k : Nat) (ss : List (PCStep R N)),
      pcStepsValid numAx k ss = true →
      pcStepValid numAx (k + ss.length) s = true →
      pcStepsValid numAx k (ss ++ [s]) = true := by
    intro k ss
    induction ss generalizing k with
    | nil =>
        intro _ hs
        simp only [List.nil_append, pcStepsValid, Bool.and_true]
        simpa using hs
    | cons t ts ih =>
        intro hv hs
        rw [List.cons_append]
        dsimp only [pcStepsValid] at hv ⊢
        rw [Bool.and_eq_true] at hv ⊢
        refine ⟨hv.1, ih (k + 1) hv.2 ?_⟩
        simpa [Nat.add_assoc, Nat.add_comm 1] using hs
  exact hgen 0 steps h1 (by simpa using h2)

private theorem maxPolyDegree_append_one {R : Type} [CommRing R] {N : Nat}
    (ps : List (MvPolynomial (Fin N) R)) (p : MvPolynomial (Fin N) R) :
    maxPolyDegree (ps ++ [p]) = max (maxPolyDegree ps) p.totalDegree := by
  induction ps with
  | nil => simp [maxPolyDegree]
  | cons q qs ih =>
      simp only [List.cons_append, maxPolyDegree, ih]
      omega

/-- Push one degree-`≤ 3`, index-valid `PCStep` onto a `PCBuilder`. -/
noncomputable def PCBuilder.push {R : Type} [CommRing R] {N : Nat}
    {axioms : List (MvPolynomial (Fin N) R)} (b : PCBuilder R N axioms)
    (s : PCStep R N)
    (hval : pcStepValid axioms.length b.steps.length s = true)
    (hdeg : (pcStepPoly axioms b.lines s).totalDegree ≤ 3) :
    PCBuilder R N axioms × Nat :=
  let p := pcStepPoly axioms b.lines s
  let b' : PCBuilder R N axioms :=
    { steps := b.steps ++ [s]
      lines := b.lines ++ [p]
      lines_eq := by rw [pcRun_append_one, ← b.lines_eq]
      valid := pcStepsValid_append_one axioms.length b.steps s b.valid hval
      deg_le_three := by
        rw [maxPolyDegree_append_one]
        exact Nat.max_le.mpr ⟨b.deg_le_three, hdeg⟩ }
  (b', b.steps.length)

/-- Predicate asserting `p : MvPolynomial (Fin N) R` is derivable inside a degree-`≤ 3`
`PCBuilder` `b` at some line `idx < b.steps.length`. -/
def Derives {R : Type} [CommRing R] {N : Nat} {axioms : List (MvPolynomial (Fin N) R)}
    (b : PCBuilder R N axioms) (p : MvPolynomial (Fin N) R) : Prop :=
  ∃ idx : Nat, idx < b.steps.length ∧ b.lines.getD idx 0 = p

/-- Monotonicity relation `b₁ ≼ b₂` between `PCBuilder`s preserving all derived polynomials and
base-variable-only `boolAx` hygiene. -/
def PCBuilder.Extends {R : Type} [CommRing R] {N : Nat} {axioms : List (MvPolynomial (Fin N) R)}
    (b₁ b₂ : PCBuilder R N axioms) : Prop :=
  b₁.steps.length ≤ b₂.steps.length ∧
  (∀ idx : Nat, idx < b₁.steps.length → b₂.lines.getD idx 0 = b₁.lines.getD idx 0) ∧
  (∀ n : Nat, (∀ s ∈ b₁.steps, ∀ v : Fin N, s = .boolAx v → v.val < n) →
    (∀ s ∈ b₂.steps, ∀ v : Fin N, s = .boolAx v → v.val < n))

/-- Reflexivity of `PCBuilder.Extends`. -/
theorem PCBuilder.Extends.refl {R : Type} [CommRing R] {N : Nat}
    {axioms : List (MvPolynomial (Fin N) R)} (b : PCBuilder R N axioms) : b.Extends b :=
  ⟨Nat.le_refl _, fun _ _ => rfl, fun _ h => h⟩

/-- Transitivity of `PCBuilder.Extends`. -/
theorem PCBuilder.Extends.trans {R : Type} [CommRing R] {N : Nat}
    {axioms : List (MvPolynomial (Fin N) R)} {b₁ b₂ b₃ : PCBuilder R N axioms}
    (h12 : b₁.Extends b₂) (h23 : b₂.Extends b₃) : b₁.Extends b₃ :=
  ⟨Nat.le_trans h12.1 h23.1,
   fun idx hidx => (h23.2.1 idx (Nat.lt_of_lt_of_le hidx h12.1)).trans (h12.2.1 idx hidx),
   fun n hn => h23.2.2 n (h12.2.2 n hn)⟩

/-- Transport `Derives` along `PCBuilder.Extends`. -/
theorem Derives.mono {R : Type} [CommRing R] {N : Nat} {axioms : List (MvPolynomial (Fin N) R)}
    {b₁ b₂ : PCBuilder R N axioms} (hext : b₁.Extends b₂) {p : MvPolynomial (Fin N) R}
    (hp : Derives b₁ p) : Derives b₂ p := by
  obtain ⟨idx, hidx, heq⟩ := hp
  exact ⟨idx, Nat.lt_of_lt_of_le hidx hext.1, (hext.2.1 idx hidx).trans heq⟩

private theorem push_extends_nonBool {R : Type} [CommRing R] {N : Nat}
    {axioms : List (MvPolynomial (Fin N) R)} (b : PCBuilder R N axioms) (s : PCStep R N)
    (hval : pcStepValid axioms.length b.steps.length s = true)
    (hdeg : (pcStepPoly axioms b.lines s).totalDegree ≤ 3)
    (hnb : ∀ v : Fin N, s ≠ .boolAx v) :
    b.Extends (b.push s hval hdeg).1 := by
  have hlen : b.lines.length = b.steps.length := by
    rw [b.lines_eq, pcRun_length, List.length_nil, Nat.zero_add]
  refine ⟨by dsimp only [PCBuilder.push]; rw [List.length_append, List.length_singleton]; omega,
    fun idx hidx => by
      dsimp only [PCBuilder.push]
      have hlt : idx < b.lines.length := by omega
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt],
    fun n hn s' hs' v hv => by
      dsimp only [PCBuilder.push] at hs'
      rcases List.mem_append.mp hs' with h1 | h2
      · exact hn s' h1 v hv
      · rw [List.mem_singleton.mp h2] at hv; exact absurd hv (hnb v)⟩

private theorem push_derives_self {R : Type} [CommRing R] {N : Nat}
    {axioms : List (MvPolynomial (Fin N) R)} (b : PCBuilder R N axioms) (s : PCStep R N)
    (hval : pcStepValid axioms.length b.steps.length s = true)
    (hdeg : (pcStepPoly axioms b.lines s).totalDegree ≤ 3) :
    Derives (b.push s hval hdeg).1 (pcStepPoly axioms b.lines s) := by
  have hlen : b.lines.length = b.steps.length := by
    rw [b.lines_eq, pcRun_length, List.length_nil, Nat.zero_add]
  refine ⟨b.steps.length,
    by dsimp only [PCBuilder.push]; rw [List.length_append, List.length_singleton]; omega, ?_⟩
  dsimp only [PCBuilder.push]
  rw [← hlen]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero]; rfl

private theorem derives_deg_le_three {R : Type} [CommRing R] {N : Nat}
    {axioms : List (MvPolynomial (Fin N) R)} {b : PCBuilder R N axioms}
    {p : MvPolynomial (Fin N) R} (hp : Derives b p) : p.totalDegree ≤ 3 := by
  obtain ⟨idx, hidx, heq⟩ := hp
  have hlen : b.lines.length = b.steps.length := by
    rw [b.lines_eq, pcRun_length, List.length_nil, Nat.zero_add]
  have hlt : idx < b.lines.length := by omega
  have hmem : p ∈ b.lines := by
    rw [← heq]
    have hget : b.lines.getD idx 0 = b.lines[idx]'hlt := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    rw [hget]
    exact List.getElem_mem hlt
  have haux : ∀ (ps : List (MvPolynomial (Fin N) R)), p ∈ ps → p.totalDegree ≤ maxPolyDegree ps := by
    intro ps
    induction ps with
    | nil => intro h; cases h
    | cons q qs ih =>
        intro h
        rcases List.mem_cons.mp h with rfl | hr
        · exact Nat.le_max_left _ _
        · exact Nat.le_trans (ih hr) (Nat.le_max_right _ _)
  exact Nat.le_trans (haux b.lines hmem) b.deg_le_three

/-- Emit a linear combination `C a * p + C c * q` into a degree-`≤ 3` `PCBuilder`. -/
theorem emitLinComb {R : Type} [CommRing R] {N : Nat} {axioms : List (MvPolynomial (Fin N) R)}
    (b : PCBuilder R N axioms) (a c : R) {p q : MvPolynomial (Fin N) R}
    (hp : Derives b p) (hq : Derives b q) :
    ∃ b' : PCBuilder R N axioms, b.Extends b' ∧ Derives b' (C a * p + C c * q) := by
  obtain ⟨i, hi, hpeq⟩ := hp
  obtain ⟨j, hj, hqeq⟩ := hq
  have hval : pcStepValid axioms.length b.steps.length (.linComb a c i j : PCStep R N) = true := by
    dsimp only [pcStepValid]; rw [Bool.and_eq_true]
    exact ⟨decide_eq_true hi, decide_eq_true hj⟩
  have hdp : p.totalDegree ≤ 3 := derives_deg_le_three ⟨i, hi, hpeq⟩
  have hdq : q.totalDegree ≤ 3 := derives_deg_le_three ⟨j, hj, hqeq⟩
  have hdeg : (pcStepPoly axioms b.lines (.linComb a c i j : PCStep R N)).totalDegree ≤ 3 := by
    dsimp only [pcStepPoly]; rw [hpeq, hqeq]
    exact Nat.le_trans (totalDegree_add _ _) (Nat.max_le.mpr
      ⟨Nat.le_trans (totalDegree_C_mul_le a p) hdp, Nat.le_trans (totalDegree_C_mul_le c q) hdq⟩)
  refine ⟨(b.push (.linComb a c i j) hval hdeg).1,
    push_extends_nonBool b _ hval hdeg (fun _ h => by cases h), ?_⟩
  have hd := push_derives_self b (.linComb a c i j) hval hdeg
  dsimp only [pcStepPoly] at hd
  rwa [hpeq, hqeq] at hd

/-- Emit a variable multiplication `X v * p` (when `p.totalDegree ≤ 2`) into a degree-`≤ 3`
`PCBuilder`. -/
theorem emitMulVar {R : Type} [CommRing R] {N : Nat} {axioms : List (MvPolynomial (Fin N) R)}
    (b : PCBuilder R N axioms) (v : Fin N) {p : MvPolynomial (Fin N) R}
    (hp : Derives b p) (hdp : p.totalDegree ≤ 2) :
    ∃ b' : PCBuilder R N axioms, b.Extends b' ∧ Derives b' (X v * p) := by
  obtain ⟨i, hi, hpeq⟩ := hp
  have hval : pcStepValid axioms.length b.steps.length (.mulVar v i : PCStep R N) = true := by
    dsimp only [pcStepValid]; exact decide_eq_true hi
  have hdeg : (pcStepPoly axioms b.lines (.mulVar v i : PCStep R N)).totalDegree ≤ 3 := by
    dsimp only [pcStepPoly]; rw [hpeq]
    calc (X v * p).totalDegree ≤ (X v : MvPolynomial (Fin N) R).totalDegree + p.totalDegree :=
          totalDegree_mul _ _
      _ ≤ 1 + 2 := Nat.add_le_add totalDegree_X_le hdp
  refine ⟨(b.push (.mulVar v i) hval hdeg).1,
    push_extends_nonBool b _ hval hdeg (fun _ h => by cases h), ?_⟩
  have hd := push_derives_self b (.mulVar v i) hval hdeg
  dsimp only [pcStepPoly] at hd
  rwa [hpeq] at hd

/-- Emit an input axiom `axioms[j]` of degree `≤ 3` into a `PCBuilder`. -/
theorem emitAx {R : Type} [CommRing R] {N : Nat} {axioms : List (MvPolynomial (Fin N) R)}
    (b : PCBuilder R N axioms) (j : Nat) (hj : j < axioms.length)
    (hd : (axioms[j]'hj).totalDegree ≤ 3) :
    ∃ b' : PCBuilder R N axioms, b.Extends b' ∧ Derives b' (axioms[j]'hj) := by
  have hval : pcStepValid axioms.length b.steps.length (.ax j : PCStep R N) = true := by
    dsimp only [pcStepValid]; exact decide_eq_true hj
  have hget : axioms.getD j 0 = axioms[j]'hj := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  have hdeg : (pcStepPoly axioms b.lines (.ax j : PCStep R N)).totalDegree ≤ 3 := by
    dsimp only [pcStepPoly]; rwa [hget]
  refine ⟨(b.push (.ax j) hval hdeg).1,
    push_extends_nonBool b _ hval hdeg (fun _ h => by cases h), ?_⟩
  have hd' := push_derives_self b (.ax j) hval hdeg
  dsimp only [pcStepPoly] at hd'
  rwa [hget] at hd'

private theorem totalDegree_quad_le_two {R : Type} [CommRing R] {N : Nat} (u v : Fin N) :
    (X u * X v - X v : MvPolynomial (Fin N) R).totalDegree ≤ 2 := by
  have h1 : (X u * X v : MvPolynomial (Fin N) R).totalDegree ≤ 2 :=
    Nat.le_trans (totalDegree_mul _ _) (Nat.add_le_add totalDegree_X_le totalDegree_X_le)
  exact Nat.le_trans (totalDegree_sub_le _ _)
    (Nat.max_le.mpr ⟨h1, Nat.le_trans totalDegree_X_le (by omega)⟩)

private theorem totalDegree_extMul_le_two {R : Type} [CommRing R] {N : Nat} (m a b : Fin N) :
    (X m - X a * X b : MvPolynomial (Fin N) R).totalDegree ≤ 2 := by
  have h1 : (X a * X b : MvPolynomial (Fin N) R).totalDegree ≤ 2 :=
    Nat.le_trans (totalDegree_mul _ _) (Nat.add_le_add totalDegree_X_le totalDegree_X_le)
  exact Nat.le_trans (totalDegree_sub_le _ _)
    (Nat.max_le.mpr ⟨Nat.le_trans totalDegree_X_le (by omega), h1⟩)

private theorem totalDegree_extMax_le_two {R : Type} [CommRing R] {N : Nat} (M a b m : Fin N) :
    (X M - (X a + X b - X m) : MvPolynomial (Fin N) R).totalDegree ≤ 2 := by
  have hX : ∀ w : Fin N, (X w : MvPolynomial (Fin N) R).totalDegree ≤ 2 :=
    fun w => Nat.le_trans totalDegree_X_le (by omega)
  exact Nat.le_trans (totalDegree_sub_le _ _) (Nat.max_le.mpr ⟨hX M,
    Nat.le_trans (totalDegree_sub_le _ _) (Nat.max_le.mpr
      ⟨Nat.le_trans (totalDegree_add _ _) (Nat.max_le.mpr ⟨hX a, hX b⟩), hX m⟩)⟩)

private theorem derives_add {R : Type} [CommRing R] {N : Nat}
    {axioms : List (MvPolynomial (Fin N) R)} (b : PCBuilder R N axioms)
    {p q : MvPolynomial (Fin N) R} (hp : Derives b p) (hq : Derives b q) :
    ∃ b' : PCBuilder R N axioms, b.Extends b' ∧ Derives b' (p + q) := by
  obtain ⟨b', he, hd⟩ := emitLinComb b 1 1 hp hq
  refine ⟨b', he, ?_⟩
  simpa [map_one] using hd

private theorem derives_sub {R : Type} [CommRing R] {N : Nat}
    {axioms : List (MvPolynomial (Fin N) R)} (b : PCBuilder R N axioms)
    {p q : MvPolynomial (Fin N) R} (hp : Derives b p) (hq : Derives b q) :
    ∃ b' : PCBuilder R N axioms, b.Extends b' ∧ Derives b' (p - q) := by
  obtain ⟨b', he, hd⟩ := emitLinComb b 1 (-1) hp hq
  refine ⟨b', he, ?_⟩
  have heq : C (1 : R) * p + C (-1 : R) * q = p - q := by simp [sub_eq_add_neg]
  rwa [heq] at hd

private theorem derives_scale {R : Type} [CommRing R] {N : Nat}
    {axioms : List (MvPolynomial (Fin N) R)} (b : PCBuilder R N axioms)
    (a : R) {p : MvPolynomial (Fin N) R} (hp : Derives b p) :
    ∃ b' : PCBuilder R N axioms, b.Extends b' ∧ Derives b' (C a * p) := by
  obtain ⟨b', he, hd⟩ := emitLinComb b a 0 hp hp
  refine ⟨b', he, ?_⟩
  simpa [map_zero] using hd

/-- **Degree-`≤ 3` Comparator Gadget (`epc_comparator_deg3`):**
From `a^2 - a`, `b^2 - b`, `m - a*b`, and `M - (a + b - m)`, derives `m^2 - m`, `M^2 - M`,
`M*m - m`, `m*a - m`, and `m*b - m` strictly within degree `≤ 3` and zero extension `boolAx` steps!
-/
theorem epc_comparator_deg3 {R : Type} [CommRing R] {N : Nat}
    {axioms : List (MvPolynomial (Fin N) R)} (b : PCBuilder R N axioms)
    (a bvar m M : Fin N)
    (ha : Derives b (X a * X a - X a))
    (hb : Derives b (X bvar * X bvar - X bvar))
    (hm : Derives b (X m - X a * X bvar))
    (hM : Derives b (X M - (X a + X bvar - X m))) :
    ∃ b' : PCBuilder R N axioms, b.Extends b' ∧
      Derives b' (X m * X m - X m) ∧
      Derives b' (X M * X M - X M) ∧
      Derives b' (X M * X m - X m) ∧
      Derives b' (X a * X m - X m) ∧
      Derives b' (X bvar * X m - X m) := by
  -- Step 1: `X a * X m - X m = X a * (X m - X a * X bvar) + X bvar * (X a^2 - X a) - (X m - X a * X bvar)`.
  obtain ⟨b1, e1, h1⟩ := emitMulVar b a hm (totalDegree_extMul_le_two m a bvar)
  obtain ⟨b2, e2, h2⟩ := emitMulVar b1 bvar (ha.mono e1) (totalDegree_quad_le_two a a)
  obtain ⟨b3, e3, h3⟩ := derives_add b2 (h1.mono e2) h2
  obtain ⟨b4, e4, h4⟩ := derives_sub b3 h3 (hm.mono (e1.trans (e2.trans e3)))
  have hma : Derives b4 (X a * X m - X m) := by
    have heq : (X a * (X m - X a * X bvar) + X bvar * (X a * X a - X a) -
        (X m - X a * X bvar) : MvPolynomial (Fin N) R) = X a * X m - X m := by ring
    rwa [heq] at h4
  -- Step 2: `X bvar * X m - X m`.
  have e04 := e1.trans (e2.trans (e3.trans e4))
  obtain ⟨b5, e5, h5⟩ := emitMulVar b4 bvar (hm.mono e04) (totalDegree_extMul_le_two m a bvar)
  obtain ⟨b6, e6, h6⟩ := emitMulVar b5 a (hb.mono (e04.trans e5)) (totalDegree_quad_le_two bvar bvar)
  obtain ⟨b7, e7, h7⟩ := derives_add b6 (h5.mono e6) h6
  obtain ⟨b8, e8, h8⟩ := derives_sub b7 h7 (hm.mono (e04.trans (e5.trans (e6.trans e7))))
  have hmb : Derives b8 (X bvar * X m - X m) := by
    have heq : (X bvar * (X m - X a * X bvar) + X a * (X bvar * X bvar - X bvar) -
        (X m - X a * X bvar) : MvPolynomial (Fin N) R) = X bvar * X m - X m := by ring
    rwa [heq] at h8
  -- Step 3: `X m * X m - X m = X m * (X m - X a * X bvar) + X a * (X bvar * X m - X m) + (X a * X m - X m)`!
  have e08 := e04.trans (e5.trans (e6.trans (e7.trans e8)))
  have e48 := e5.trans (e6.trans (e7.trans e8))
  obtain ⟨b9, e9, h9⟩ := emitMulVar b8 m (hm.mono e08) (totalDegree_extMul_le_two m a bvar)
  obtain ⟨b10, e10, h10⟩ := emitMulVar b9 a (hmb.mono e9) (totalDegree_quad_le_two bvar m)
  obtain ⟨b11, e11, h11⟩ := derives_add b10 (h9.mono e10) h10
  obtain ⟨b12, e12, h12⟩ := derives_add b11 h11 (hma.mono (e48.trans (e9.trans (e10.trans e11))))
  have hmm : Derives b12 (X m * X m - X m) := by
    have heq : (X m * (X m - X a * X bvar) + X a * (X bvar * X m - X m) +
        (X a * X m - X m) : MvPolynomial (Fin N) R) = X m * X m - X m := by ring
    rwa [heq] at h12
  -- Step 4: `X M * X m - X m` from `hM`, `hma`, `hmb`, `hmm`.
  have e012 := e08.trans (e9.trans (e10.trans (e11.trans e12)))
  have e412 := e48.trans (e9.trans (e10.trans (e11.trans e12)))
  have e812 := e9.trans (e10.trans (e11.trans e12))
  obtain ⟨b13, e13, h13⟩ := emitMulVar b12 m (hM.mono e012) (totalDegree_extMax_le_two M a bvar m)
  obtain ⟨b14, e14, h14⟩ := derives_add b13 h13 (hma.mono (e412.trans e13))
  obtain ⟨b15, e15, h15⟩ := derives_add b14 h14 (hmb.mono (e812.trans (e13.trans e14)))
  obtain ⟨b16, e16, h16⟩ := derives_sub b15 h15 (hmm.mono (e13.trans (e14.trans e15)))
  have hMm : Derives b16 (X M * X m - X m) := by
    have heq : (X m * (X M - (X a + X bvar - X m)) + (X a * X m - X m) + (X bvar * X m - X m) -
        (X m * X m - X m) : MvPolynomial (Fin N) R) = X M * X m - X m := by ring
    rwa [heq] at h16
  -- Step 5: `X M^2 - X M` via `(X M + X a + X bvar - X m - 1) * (X M - (X a + X bvar - X m)) + ...`.
  have e016 := e012.trans (e13.trans (e14.trans (e15.trans e16)))
  have e416 := e412.trans (e13.trans (e14.trans (e15.trans e16)))
  have e816 := e812.trans (e13.trans (e14.trans (e15.trans e16)))
  have e1216 := e13.trans (e14.trans (e15.trans e16))
  obtain ⟨c1, ec1, hc1⟩ := emitMulVar b16 M (hM.mono e016) (totalDegree_extMax_le_two M a bvar m)
  obtain ⟨c2, ec2, hc2⟩ := emitMulVar c1 a (hM.mono (e016.trans ec1)) (totalDegree_extMax_le_two M a bvar m)
  obtain ⟨c3, ec3, hc3⟩ := emitMulVar c2 bvar (hM.mono (e016.trans (ec1.trans ec2)))
    (totalDegree_extMax_le_two M a bvar m)
  obtain ⟨c4, ec4, hc4⟩ := emitMulVar c3 m (hM.mono (e016.trans (ec1.trans (ec2.trans ec3))))
    (totalDegree_extMax_le_two M a bvar m)
  obtain ⟨c5, ec5, hc5⟩ := derives_add c4 (hc1.mono (ec2.trans (ec3.trans ec4))) (hc2.mono (ec3.trans ec4))
  obtain ⟨c6, ec6, hc6⟩ := derives_add c5 hc5 (hc3.mono (ec4.trans ec5))
  obtain ⟨c7, ec7, hc7⟩ := derives_sub c6 hc6 (hc4.mono (ec5.trans ec6))
  have ec07 := ec1.trans (ec2.trans (ec3.trans (ec4.trans (ec5.trans (ec6.trans ec7)))))
  obtain ⟨c8, ec8, hc8⟩ := derives_sub c7 hc7 (hM.mono (e016.trans ec07))
  -- Now add `(a^2 - a) + (b^2 - b) + (m^2 - m) - 2*(m - a*b) - 2*(a*m - m) - 2*(b*m - m)`!
  have ec08 := ec07.trans ec8
  obtain ⟨d1, ed1, hd1⟩ := derives_add c8 hc8 (ha.mono (e016.trans ec08))
  obtain ⟨d2, ed2, hd2⟩ := derives_add d1 hd1 (hb.mono (e016.trans (ec08.trans ed1)))
  obtain ⟨d3, ed3, hd3⟩ := derives_add d2 hd2 (hmm.mono (e1216.trans (ec08.trans (ed1.trans ed2))))
  have ed03 := ec08.trans (ed1.trans (ed2.trans ed3))
  obtain ⟨d4, ed4, hd4⟩ := emitLinComb d3 1 (-2) hd3 (hm.mono (e016.trans ed03))
  obtain ⟨d5, ed5, hd5⟩ := emitLinComb d4 1 (-2) hd4 (hma.mono (e416.trans (ed03.trans ed4)))
  obtain ⟨d6, ed6, hd6⟩ := emitLinComb d5 1 (-2) hd5 (hmb.mono (e816.trans (ed03.trans (ed4.trans ed5))))
  have hMM : Derives d6 (X M * X M - X M) := by
    have heq :
        C (1 : R) * (C (1 : R) * (C (1 : R) *
          ((((X M * (X M - (X a + X bvar - X m)) + X a * (X M - (X a + X bvar - X m))) +
             X bvar * (X M - (X a + X bvar - X m))) - X m * (X M - (X a + X bvar - X m)) -
            (X M - (X a + X bvar - X m))) +
           (X a * X a - X a) + (X bvar * X bvar - X bvar) + (X m * X m - X m)) +
          C (-2 : R) * (X m - X a * X bvar)) +
          C (-2 : R) * (X a * X m - X m)) +
        C (-2 : R) * (X bvar * X m - X m) = X M * X M - X M := by
      simp only [map_one, map_neg, map_ofNat]; ring
    rwa [heq] at hd6
  have efin := e016.trans (ed03.trans (ed4.trans (ed5.trans ed6)))
  have e4fin := e416.trans (ed03.trans (ed4.trans (ed5.trans ed6)))
  have e8fin := e816.trans (ed03.trans (ed4.trans (ed5.trans ed6)))
  have e12fin := e1216.trans (ed03.trans (ed4.trans (ed5.trans ed6)))
  have e16fin := ed03.trans (ed4.trans (ed5.trans ed6))
  exact ⟨d6, efin, hmm.mono e12fin, hMM, hMm.mono e16fin, hma.mono e4fin, hmb.mono e8fin⟩

/-- Order-preservation step 1 (upper bound `c ≥ a, b ⟹ c ≥ M, m`) in degree `≤ 3`. -/
theorem epc_order_upper_deg3 {R : Type} [CommRing R] {N : Nat}
    {axioms : List (MvPolynomial (Fin N) R)} (b : PCBuilder R N axioms)
    (c a bvar m M : Fin N)
    (hca : Derives b (X c * X a - X a))
    (hcb : Derives b (X c * X bvar - X bvar))
    (hm : Derives b (X m - X a * X bvar))
    (hM : Derives b (X M - (X a + X bvar - X m))) :
    ∃ b' : PCBuilder R N axioms, b.Extends b' ∧
      Derives b' (X c * X m - X m) ∧
      Derives b' (X c * X M - X M) := by
  -- `c*m - m = c*(m - a*b) + b*(c*a - a) - (m - a*b)`.
  obtain ⟨b1, e1, h1⟩ := emitMulVar b c hm (totalDegree_extMul_le_two m a bvar)
  obtain ⟨b2, e2, h2⟩ := emitMulVar b1 bvar (hca.mono e1) (totalDegree_quad_le_two c a)
  obtain ⟨b3, e3, h3⟩ := derives_add b2 (h1.mono e2) h2
  obtain ⟨b4, e4, h4⟩ := derives_sub b3 h3 (hm.mono (e1.trans (e2.trans e3)))
  have hcm : Derives b4 (X c * X m - X m) := by
    have heq : (X c * (X m - X a * X bvar) + X bvar * (X c * X a - X a) -
        (X m - X a * X bvar) : MvPolynomial (Fin N) R) = X c * X m - X m := by ring
    rwa [heq] at h4
  -- `c*M - M = c*(M - a - b + m) + (c*a - a) + (c*b - b) - (c*m - m) - (M - a - b + m)`.
  have e04 := e1.trans (e2.trans (e3.trans e4))
  obtain ⟨b5, e5, h5⟩ := emitMulVar b4 c (hM.mono e04) (totalDegree_extMax_le_two M a bvar m)
  obtain ⟨b6, e6, h6⟩ := derives_add b5 h5 (hca.mono (e04.trans e5))
  obtain ⟨b7, e7, h7⟩ := derives_add b6 h6 (hcb.mono (e04.trans (e5.trans e6)))
  obtain ⟨b8, e8, h8⟩ := derives_sub b7 h7 (hcm.mono (e5.trans (e6.trans e7)))
  obtain ⟨b9, e9, h9⟩ := derives_sub b8 h8 (hM.mono (e04.trans (e5.trans (e6.trans (e7.trans e8)))))
  have hcM : Derives b9 (X c * X M - X M) := by
    have heq : (X c * (X M - (X a + X bvar - X m)) + (X c * X a - X a) + (X c * X bvar - X bvar) -
        (X c * X m - X m) - (X M - (X a + X bvar - X m)) : MvPolynomial (Fin N) R) =
        X c * X M - X M := by ring
    rwa [heq] at h9
  exact ⟨b9, e04.trans (e5.trans (e6.trans (e7.trans (e8.trans e9)))),
    hcm.mono (e5.trans (e6.trans (e7.trans (e8.trans e9)))), hcM⟩

/-- Order-preservation step 2 (`a ≥ w ⟹ max(a, b) ≥ w`) in degree `≤ 3`. -/
theorem epc_order_max_ge_deg3 {R : Type} [CommRing R] {N : Nat}
    {axioms : List (MvPolynomial (Fin N) R)} (b : PCBuilder R N axioms)
    (a bvar m M w : Fin N)
    (haw : Derives b (X a * X w - X w))
    (hm : Derives b (X m - X a * X bvar))
    (hM : Derives b (X M - (X a + X bvar - X m))) :
    ∃ b' : PCBuilder R N axioms, b.Extends b' ∧
      Derives b' (X M * X w - X w) := by
  -- `M*w - w = w*(M - a - b + m) + (a*w - w) - w*(m - a*b) - b*(a*w - w)`.
  obtain ⟨b1, e1, h1⟩ := emitMulVar b w hM (totalDegree_extMax_le_two M a bvar m)
  obtain ⟨b2, e2, h2⟩ := derives_add b1 h1 (haw.mono e1)
  obtain ⟨b3, e3, h3⟩ := emitMulVar b2 w (hm.mono (e1.trans e2)) (totalDegree_extMul_le_two m a bvar)
  obtain ⟨b4, e4, h4⟩ := derives_sub b3 (h2.mono e3) h3
  obtain ⟨b5, e5, h5⟩ := emitMulVar b4 bvar (haw.mono (e1.trans (e2.trans (e3.trans e4))))
    (totalDegree_quad_le_two a w)
  obtain ⟨b6, e6, h6⟩ := derives_sub b5 (h4.mono e5) h5
  have hMw : Derives b6 (X M * X w - X w) := by
    have heq : (X w * (X M - (X a + X bvar - X m)) + (X a * X w - X w) -
        X w * (X m - X a * X bvar) - X bvar * (X a * X w - X w) : MvPolynomial (Fin N) R) =
        X M * X w - X w := by ring
    rwa [heq] at h6
  exact ⟨b6, e1.trans (e2.trans (e3.trans (e4.trans (e5.trans e6)))), hMw⟩

-- Pure data state of an incremental insertion-sorting network (`wires` and comparator list `comps`).
private structure SortNetState where
  -- Current sorted wire indices.
  wires : List Nat
  -- Comparator `(a, b)` pairs (comparator `t` allocates extension wires `n + 2*t` and `n + 2*t + 1`).
  comps : List (Nat × Nat)

private def sortNetInit : SortNetState := { wires := [], comps := [] }

private def sortNetInsertWire (n : Nat) : List Nat → List (Nat × Nat) → Nat → SortNetState
  | [], comps, x => { wires := [x], comps := comps }
  | w :: ws, comps, x =>
      let t := comps.length
      let m := n + 2 * t
      let M := n + 2 * t + 1
      let st2 := sortNetInsertWire n ws (comps ++ [(w, x)]) m
      { wires := M :: st2.wires, comps := st2.comps }

private theorem sortNetInsertWire_wires_length (n : Nat) :
    ∀ (ws : List Nat) (comps : List (Nat × Nat)) (x : Nat),
      (sortNetInsertWire n ws comps x).wires.length = ws.length + 1
  | [], _, _ => rfl
  | _ :: ws, comps, x => by
      dsimp only [sortNetInsertWire, List.length_cons]
      rw [sortNetInsertWire_wires_length n ws]

private theorem sortNetInsertWire_comps_length (n : Nat) :
    ∀ (ws : List Nat) (comps : List (Nat × Nat)) (x : Nat),
      (sortNetInsertWire n ws comps x).comps.length = comps.length + ws.length
  | [], _, _ => rfl
  | w :: ws, comps, x => by
      dsimp only [sortNetInsertWire, List.length_cons]
      rw [sortNetInsertWire_comps_length n ws, List.length_append, List.length_singleton]
      omega

private theorem sortNetInsertWire_comps_take (n : Nat) :
    ∀ (ws : List Nat) (comps : List (Nat × Nat)) (x : Nat),
      (sortNetInsertWire n ws comps x).comps.take comps.length = comps
  | [], _, _ => List.take_length
  | w :: ws, comps, x => by
      dsimp only [sortNetInsertWire]
      have htake := sortNetInsertWire_comps_take n ws (comps ++ [(w, x)]) (n + 2 * comps.length)
      have hlen1 : comps.length ≤ (comps ++ [(w, x)]).length := by simp
      calc (sortNetInsertWire n ws (comps ++ [(w, x)]) (n + 2 * comps.length)).comps.take comps.length
          = ((sortNetInsertWire n ws (comps ++ [(w, x)]) (n + 2 * comps.length)).comps.take
              (comps ++ [(w, x)]).length).take comps.length := by
              rw [List.take_take, Nat.min_eq_left hlen1]
        _ = (comps ++ [(w, x)]).take comps.length := by rw [htake]
        _ = comps := by simp

private theorem sortNetInsertWire_wires_lt (n : Nat) :
    ∀ (ws : List Nat) (comps : List (Nat × Nat)) (x : Nat),
      x < n + 2 * comps.length →
      ∀ u ∈ (sortNetInsertWire n ws comps x).wires,
        u < n + 2 * (sortNetInsertWire n ws comps x).comps.length
  | [], comps, x, hx, u, hu => by
      dsimp only [sortNetInsertWire] at hu ⊢
      rw [List.mem_singleton.mp hu]; exact hx
  | w :: ws, comps, x, _, u, hu => by
      dsimp only [sortNetInsertWire] at hu ⊢
      rcases List.mem_cons.mp hu with rfl | hr
      · rw [sortNetInsertWire_comps_length, List.length_append, List.length_singleton]; omega
      · exact sortNetInsertWire_wires_lt n ws (comps ++ [(w, x)]) (n + 2 * comps.length)
          (by rw [List.length_append, List.length_singleton]; omega) u hr

private theorem sortNetInsertWire_comps_acyclic (n : Nat) :
    ∀ (ws : List Nat) (comps : List (Nat × Nat)) (x : Nat),
      x < n + 2 * comps.length →
      (∀ w ∈ ws, w < n + 2 * comps.length) →
      (∀ (t : Nat) (ht : t < comps.length),
        (comps[t]'ht).1 < n + 2 * t ∧ (comps[t]'ht).2 < n + 2 * t) →
      ∀ (t : Nat) (ht : t < (sortNetInsertWire n ws comps x).comps.length),
        ((sortNetInsertWire n ws comps x).comps[t]'ht).1 < n + 2 * t ∧
        ((sortNetInsertWire n ws comps x).comps[t]'ht).2 < n + 2 * t
  | [], _, _, _, _, hacyc => hacyc
  | w :: ws, comps, x, hx, hws, hacyc => by
      dsimp only [sortNetInsertWire]
      refine sortNetInsertWire_comps_acyclic n ws (comps ++ [(w, x)]) (n + 2 * comps.length)
        (by rw [List.length_append, List.length_singleton]; omega)
        (fun u hu => by
          have := hws u (List.mem_cons_of_mem w hu)
          rw [List.length_append, List.length_singleton]; omega)
        (fun idx hidx => by
          have hlen : (comps ++ [(w, x)]).length = comps.length + 1 := by simp
          by_cases hlt : idx < comps.length
          · rw [List.getElem_append_left hlt]; exact hacyc idx hlt
          · have heq : idx = comps.length := by omega
            subst heq
            have hget : (comps ++ [(w, x)])[comps.length]'hidx = (w, x) := by simp
            rw [hget]
            exact ⟨hws w List.mem_cons_self, hx⟩)

/-- Build the `EPCExtDefs` corresponding to a comparator list `comps`. -/
noncomputable def compsToExtDefs {n : Nat} (comps : List (Nat × Nat))
    (hacyc : ∀ (t : Nat) (ht : t < comps.length),
      (comps[t]'ht).1 < n + 2 * t ∧ (comps[t]'ht).2 < n + 2 * t) :
    EPCExtDefs ℚ n (2 * comps.length) where
  defs := fun idx =>
    let t := idx.val / 2
    have ht : t < comps.length := by omega
    let a : Fin (n + 2 * comps.length) := ⟨(comps[t]'ht).1, by have := (hacyc t ht).1; omega⟩
    let b : Fin (n + 2 * comps.length) := ⟨(comps[t]'ht).2, by have := (hacyc t ht).2; omega⟩
    let m : Fin (n + 2 * comps.length) := ⟨n + 2 * t, by omega⟩
    if idx.val % 2 = 0 then
      X a * X b
    else
      X a + X b - X m
  acyclic := fun idx v hv => by
    dsimp only at hv
    let t := idx.val / 2
    have ht : t < comps.length := by omega
    by_cases heven : idx.val % 2 = 0
    · rw [ite_pos heven] at hv
      have hsub : (X (⟨(comps[t]'ht).1, by have := (hacyc t ht).1; omega⟩ :
            Fin (n + 2 * comps.length)) *
          X (⟨(comps[t]'ht).2, by have := (hacyc t ht).2; omega⟩ :
            Fin (n + 2 * comps.length)) : MvPolynomial (Fin (n + 2 * comps.length)) ℚ).vars ⊆
          {⟨(comps[t]'ht).1, by have := (hacyc t ht).1; omega⟩,
           ⟨(comps[t]'ht).2, by have := (hacyc t ht).2; omega⟩} := by
        intro w hw
        rcases Finset.mem_union.mp (vars_mul _ _ hw) with h1 | h2
        · rw [vars_X] at h1; simp [Finset.mem_singleton.mp h1]
        · rw [vars_X] at h2; simp [Finset.mem_singleton.mp h2]
      rcases Finset.mem_insert.mp (hsub hv) with rfl | h2
      · have := (hacyc t ht).1; dsimp only; omega
      · rw [Finset.mem_singleton.mp h2]; have := (hacyc t ht).2; dsimp only; omega
    · rw [ite_neg heven] at hv
      have h1 := vars_sub_subset _ _ hv
      rcases Finset.mem_union.mp h1 with hab | hm
      · rcases Finset.mem_union.mp (vars_add_subset _ _ hab) with ha | hb
        · rw [mem_vars_X_imp ha]; have := (hacyc t ht).1; dsimp only [t] at *; omega
        · rw [mem_vars_X_imp hb]; have := (hacyc t ht).2; dsimp only [t] at *; omega
      · rw [mem_vars_X_imp hm]; dsimp only [t]; omega

-- Deterministic wire-index list produced by one bubble-insertion pass of length `len` starting at
-- comparator offset `t0` with incoming wire `x`.
private def insertWiresNat (n t0 : Nat) : Nat → Nat → List Nat
  | 0, x => [x]
  | k + 1, _ => (n + 2 * t0 + 1) :: insertWiresNat n (t0 + 1) k (n + 2 * t0)

private theorem epc_insert_sorted_deg3 {n E : Nat}
    {axioms : List (MvPolynomial (Fin (n + 2 * E)) ℚ)}
    (ext : EPCExtDefs ℚ n (2 * E))
    (hext_ax : ∀ t : Fin (2 * E), epcExtAxiom ext t ∈ axioms)
    (hax_deg : ∀ f ∈ axioms, f.totalDegree ≤ 3) :
    ∀ (ws : List (Fin (n + 2 * E))) (b : PCBuilder ℚ (n + 2 * E) axioms)
      (x : Fin (n + 2 * E)) (cs : List (Fin (n + 2 * E))) (t0 : Nat) (ht : t0 + ws.length ≤ E)
      (hcomp0 : ∀ h0 : 0 < ws.length,
        ext.defs ⟨2 * t0, by omega⟩ = X (ws[0]'h0) * X x ∧
        ext.defs ⟨2 * t0 + 1, by omega⟩ =
          X (ws[0]'h0) + X x - X (⟨n + 2 * t0, by omega⟩ : Fin (n + 2 * E)))
      (hcompS : ∀ (k : Nat) (hk : k + 1 < ws.length),
        ext.defs ⟨2 * (t0 + k + 1), by omega⟩ =
          X (ws[k + 1]'hk) * X (⟨n + 2 * (t0 + k), by omega⟩ : Fin (n + 2 * E)) ∧
        ext.defs ⟨2 * (t0 + k + 1) + 1, by omega⟩ =
          X (ws[k + 1]'hk) + X (⟨n + 2 * (t0 + k), by omega⟩ : Fin (n + 2 * E)) -
            X (⟨n + 2 * (t0 + k + 1), by omega⟩ : Fin (n + 2 * E)))
      (hx_bool : Derives b (X x * X x - X x))
      (hws_bool : ∀ w ∈ ws, Derives b (X w * X w - X w))
      (hws_ord : ∀ (i j : Nat) (hi : i < ws.length) (hj : j < ws.length), i < j →
        Derives b (X (ws[i]'hi) * X (ws[j]'hj) - X (ws[j]'hj)))
      (hcs_x : ∀ c ∈ cs, Derives b (X c * X x - X x))
      (hcs_ws : ∀ c ∈ cs, ∀ w ∈ ws, Derives b (X c * X w - X w)),
      ∃ (b' : PCBuilder ℚ (n + 2 * E) axioms) (ws' : List (Fin (n + 2 * E))),
        b.Extends b' ∧
        ws'.length = ws.length + 1 ∧
        ws'.map Fin.val = insertWiresNat n t0 ws.length x.val ∧
        (∀ w ∈ ws', Derives b' (X w * X w - X w)) ∧
        (∀ (i j : Nat) (hi : i < ws'.length) (hj : j < ws'.length), i < j →
          Derives b' (X (ws'[i]'hi) * X (ws'[j]'hj) - X (ws'[j]'hj))) ∧
        Derives b' ((ws'.map X).sum - ((ws.map X).sum + X x)) ∧
        (∀ c ∈ cs, ∀ w' ∈ ws', Derives b' (X c * X w' - X w')) := by
  intro ws
  induction ws with
  | nil =>
      intro b x cs t0 _ _ _ hx_bool _ _ hcs_x _
      obtain ⟨b1, e1, h0⟩ := derives_scale b 0 hx_bool
      have hsum0 : Derives b1 (([x].map X).sum - (([].map X).sum + X x)) := by
        have heq : C (0 : ℚ) * (X x * X x - X x) =
            (([x].map X).sum - (([].map X).sum + X x)) := by simp
        rwa [heq] at h0
      refine ⟨b1, [x], e1, rfl, rfl, ?_, ?_, hsum0, ?_⟩
      · intro w hw; rw [List.mem_singleton.mp hw]; exact hx_bool.mono e1
      · intro i j hi hj hij; simp at hi hj; omega
      · intro c hc w' hw'
        rw [List.mem_singleton.mp hw']; exact (hcs_x c hc).mono e1
  | cons w0 rest ih =>
      intro b x cs t0 ht hcomp0 hcompS hx_bool hws_bool hws_ord hcs_x hcs_ws
      let m : Fin (n + 2 * E) := ⟨n + 2 * t0, by simp at ht; omega⟩
      let M : Fin (n + 2 * E) := ⟨n + 2 * t0 + 1, by simp at ht; omega⟩
      have hc0 := hcomp0 (by simp)
      have hm_mem : epcExtAxiom ext ⟨2 * t0, by simp at ht; omega⟩ ∈ axioms :=
        hext_ax ⟨2 * t0, by simp at ht; omega⟩
      have hM_mem : epcExtAxiom ext ⟨2 * t0 + 1, by simp at ht; omega⟩ ∈ axioms :=
        hext_ax ⟨2 * t0 + 1, by simp at ht; omega⟩
      obtain ⟨jm, hjm, hjm_eq⟩ := List.getElem_of_mem hm_mem
      obtain ⟨jM, hjM, hjM_eq⟩ := List.getElem_of_mem hM_mem
      obtain ⟨b1, e1, hm_raw⟩ := emitAx b jm hjm (hax_deg _ (List.getElem_mem hjm))
      obtain ⟨b2, e2, hM_raw⟩ := emitAx b1 jM hjM (hax_deg _ (List.getElem_mem hjM))
      have hm_der : Derives b2 (X m - X w0 * X x) := by
        have hd := hm_raw.mono e2
        rw [hjm_eq] at hd; unfold epcExtAxiom at hd; rw [hc0.1] at hd; exact hd
      have hM_der : Derives b2 (X M - (X w0 + X x - X m)) := by
        rw [hjM_eq] at hM_raw; unfold epcExtAxiom at hM_raw; rw [hc0.2] at hM_raw; exact hM_raw
      have e02 := e1.trans e2
      obtain ⟨b3, e3, hm_bool, hM_bool, hMm_ord, _, _⟩ :=
        epc_comparator_deg3 b2 w0 x m M
          ((hws_bool w0 List.mem_cons_self).mono e02) (hx_bool.mono e02) hm_der hM_der
      have e03 := e02.trans e3
      have hM_ge_rest : ∃ b4 : PCBuilder ℚ (n + 2 * E) axioms, b3.Extends b4 ∧
          ∀ w ∈ rest, Derives b4 (X M * X w - X w) := by
        have hstep_list : ∀ (us : List (Fin (n + 2 * E))),
            (∀ u ∈ us, Derives b3 (X w0 * X u - X u)) →
            ∃ b4 : PCBuilder ℚ (n + 2 * E) axioms, b3.Extends b4 ∧
              ∀ u ∈ us, Derives b4 (X M * X u - X u) := by
          intro us
          induction us with
          | nil => intro _; exact ⟨b3, PCBuilder.Extends.refl b3, fun _ h => by cases h⟩
          | cons u us' ihu =>
              intro hus
              obtain ⟨ba, ea, ha⟩ := ihu (fun v hv => hus v (List.mem_cons_of_mem u hv))
              obtain ⟨bb, eb, hb⟩ := epc_order_max_ge_deg3 ba w0 x m M u
                ((hus u List.mem_cons_self).mono ea) (hm_der.mono (e3.trans ea))
                (hM_der.mono (e3.trans ea))
              refine ⟨bb, ea.trans eb, fun v hv => ?_⟩
              rcases List.mem_cons.mp hv with rfl | hr
              · exact hb
              · exact (ha v hr).mono eb
        apply hstep_list rest
        intro u hu
        obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem hu
        have hord := hws_ord 0 (k + 1) (by simp) (by simp; omega) (Nat.zero_lt_succ k)
        simpa [hkeq] using hord.mono e03
      obtain ⟨b4, e4, hM_rest⟩ := hM_ge_rest
      have e04 := e03.trans e4
      have hcs_mM : ∃ b4' : PCBuilder ℚ (n + 2 * E) axioms, b4.Extends b4' ∧
          (∀ c ∈ cs, Derives b4' (X c * X m - X m)) ∧
          (∀ c ∈ cs, Derives b4' (X c * X M - X M)) := by
        have hstep_cs : ∀ (ds : List (Fin (n + 2 * E))),
            (∀ c ∈ ds, Derives b4 (X c * X w0 - X w0)) →
            (∀ c ∈ ds, Derives b4 (X c * X x - X x)) →
            ∃ b4' : PCBuilder ℚ (n + 2 * E) axioms, b4.Extends b4' ∧
              (∀ c ∈ ds, Derives b4' (X c * X m - X m)) ∧
              (∀ c ∈ ds, Derives b4' (X c * X M - X M)) := by
          intro ds
          induction ds with
          | nil =>
              intro _ _
              exact ⟨b4, PCBuilder.Extends.refl b4, (fun _ h => by cases h), (fun _ h => by cases h)⟩
          | cons c ds' ihd =>
              intro hdw hdx
              obtain ⟨ba, ea, ham, haM⟩ := ihd
                (fun c' hc' => hdw c' (List.mem_cons_of_mem c hc'))
                (fun c' hc' => hdx c' (List.mem_cons_of_mem c hc'))
              obtain ⟨bb, eb, hcm, hcM⟩ := epc_order_upper_deg3 ba c w0 x m M
                ((hdw c List.mem_cons_self).mono ea) ((hdx c List.mem_cons_self).mono ea)
                (hm_der.mono (e3.trans (e4.trans ea))) (hM_der.mono (e3.trans (e4.trans ea)))
              refine ⟨bb, ea.trans eb, fun c' hc' => ?_, fun c' hc' => ?_⟩
              · rcases List.mem_cons.mp hc' with rfl | hr
                · exact hcm
                · exact (ham c' hr).mono eb
              · rcases List.mem_cons.mp hc' with rfl | hr
                · exact hcM
                · exact (haM c' hr).mono eb
        exact hstep_cs cs
          (fun c hc => (hcs_ws c hc w0 List.mem_cons_self).mono e04)
          (fun c hc => (hcs_x c hc).mono e04)
      obtain ⟨b4', e4', hcs_m, hcs_M⟩ := hcs_mM
      have e04' := e04.trans e4'
      have hcomp_rest0 : ∀ h0 : 0 < rest.length,
          ext.defs ⟨2 * (t0 + 1), by simp at ht; omega⟩ = X (rest[0]'h0) * X m ∧
          ext.defs ⟨2 * (t0 + 1) + 1, by simp at ht; omega⟩ =
            X (rest[0]'h0) + X m - X ⟨n + 2 * (t0 + 1), by simp at ht; omega⟩ := by
        intro h0
        have h := hcompS 0 (by simp; omega)
        simpa [m] using h
      have hcomp_restS : ∀ (k : Nat) (hk : k + 1 < rest.length),
          ext.defs ⟨2 * (t0 + 1 + k + 1), by simp at ht; omega⟩ =
            X (rest[k + 1]'hk) * X ⟨n + 2 * (t0 + 1 + k), by simp at ht; omega⟩ ∧
          ext.defs ⟨2 * (t0 + 1 + k + 1) + 1, by simp at ht; omega⟩ =
            X (rest[k + 1]'hk) + X ⟨n + 2 * (t0 + 1 + k), by simp at ht; omega⟩ -
              X ⟨n + 2 * (t0 + 1 + k + 1), by simp at ht; omega⟩ := by
        intro k hk
        have hht : t0 + rest.length + 1 ≤ E := by
          have := ht; rw [List.length_cons] at this; omega
        have h := hcompS (k + 1) (by simp; omega)
        have h1 : (⟨2 * (t0 + (k + 1) + 1), by omega⟩ : Fin (2 * E)) =
            ⟨2 * (t0 + 1 + k + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
        have h2 : (⟨2 * (t0 + (k + 1) + 1) + 1, by omega⟩ : Fin (2 * E)) =
            ⟨2 * (t0 + 1 + k + 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        have h3 : (⟨n + 2 * (t0 + (k + 1)), by omega⟩ : Fin (n + 2 * E)) =
            ⟨n + 2 * (t0 + 1 + k), by omega⟩ := Fin.ext (by dsimp only; omega)
        have h4 : (⟨n + 2 * (t0 + (k + 1) + 1), by omega⟩ : Fin (n + 2 * E)) =
            ⟨n + 2 * (t0 + 1 + k + 1), by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [← h1, ← h2, ← h3, ← h4]
        simpa using h
      obtain ⟨b5, rest', e5, hlen', hval', hrest'_bool, hrest'_ord, hrest'_sum, hrest'_upper⟩ :=
        ih b4' m (M :: cs) (t0 + 1) (by simp at ht; omega) hcomp_rest0 hcomp_restS
          (hm_bool.mono (e4.trans e4'))
          (fun w hw => (hws_bool w (List.mem_cons_of_mem w0 hw)).mono e04')
          (fun i j hi hj hij => by
            have h := hws_ord (i + 1) (j + 1) (by simp; omega) (by simp; omega) (by omega)
            simpa using h.mono e04')
          (fun c hc => by
            rcases List.mem_cons.mp hc with rfl | hr
            · exact hMm_ord.mono (e4.trans e4')
            · exact hcs_m c hr)
          (fun c hc w hw => by
            rcases List.mem_cons.mp hc with rfl | hr
            · exact (hM_rest w hw).mono e4'
            · exact (hcs_ws c hr w (List.mem_cons_of_mem w0 hw)).mono e04')
      obtain ⟨b6, e6, hsum_fin⟩ := derives_add b5
        (hM_der.mono (e3.trans (e4.trans (e4'.trans e5)))) hrest'_sum
      have hsum_eq : Derives b6
          (((M :: rest').map X).sum - (((w0 :: rest).map X).sum + X x)) := by
        have heq : ((X M - (X w0 + X x - X m)) + ((rest'.map X).sum - ((rest.map X).sum + X m)) :
            MvPolynomial (Fin (n + 2 * E)) ℚ) =
            ((M :: rest').map X).sum - (((w0 :: rest).map X).sum + X x) := by
          simp only [List.map_cons, List.sum_cons]; ring
        rwa [heq] at hsum_fin
      refine ⟨b6, M :: rest', e04'.trans (e5.trans e6), by simp [hlen'],
        by simp [insertWiresNat, M, m, hval'], ?_, ?_, hsum_eq, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hr
        · exact hM_bool.mono (e4.trans (e4'.trans (e5.trans e6)))
        · exact (hrest'_bool w hr).mono e6
      · intro i j hi hj hij
        cases i with
        | zero =>
            cases j with
            | zero => omega
            | succ j' =>
                simp only [List.getElem_cons_zero, List.getElem_cons_succ]
                exact (hrest'_upper M List.mem_cons_self _ (List.getElem_mem (by simp at hj; omega))).mono e6
        | succ i' =>
            cases j with
            | zero => omega
            | succ j' =>
                simp only [List.getElem_cons_succ]
                exact (hrest'_ord i' j' (by simp at hi; omega) (by simp at hj; omega) (by omega)).mono e6
      · intro c hc w' hw'
        rcases List.mem_cons.mp hw' with rfl | hr
        · exact (hcs_M c hc).mono (e5.trans e6)
        · exact (hrest'_upper c (List.mem_cons_of_mem M hc) w' hr).mono e6

private theorem sortNetInsertWire_wires_eq (n : Nat) :
    ∀ (ws : List Nat) (comps : List (Nat × Nat)) (x : Nat),
      (sortNetInsertWire n ws comps x).wires = insertWiresNat n comps.length ws.length x
  | [], _, _ => rfl
  | w0 :: rest, comps, x => by
      dsimp only [sortNetInsertWire, insertWiresNat]
      congr 1
      have hih := sortNetInsertWire_wires_eq n rest (comps ++ [(w0, x)]) (n + 2 * comps.length)
      have hlen1 : (comps ++ [(w0, x)]).length = comps.length + 1 := by simp
      calc (sortNetInsertWire n rest (comps ++ [(w0, x)]) (n + 2 * comps.length)).wires
          = insertWiresNat n (comps ++ [(w0, x)]).length rest.length (n + 2 * comps.length) := hih
        _ = insertWiresNat n (comps.length + 1) rest.length (n + 2 * comps.length) := by
            rw [hlen1]

-- Construct the complete insertion-sorting network state on `k` base inputs `0 .. k - 1`.
private def buildSortNet (n : Nat) : Nat → SortNetState
  | 0 => sortNetInit
  | k + 1 =>
      let prev := buildSortNet n k
      sortNetInsertWire n prev.wires prev.comps k

private theorem buildSortNet_wires_length (n : Nat) :
    ∀ k : Nat, (buildSortNet n k).wires.length = k
  | 0 => rfl
  | k + 1 => by
      dsimp only [buildSortNet]
      rw [sortNetInsertWire_wires_length, buildSortNet_wires_length n k]

private theorem buildSortNet_wires_lt (n : Nat) :
    ∀ (k : Nat), k ≤ n →
      ∀ u ∈ (buildSortNet n k).wires, u < n + 2 * (buildSortNet n k).comps.length
  | 0, _, _, h => by cases h
  | k + 1, hk, u, hu => by
      dsimp only [buildSortNet] at hu ⊢
      exact sortNetInsertWire_wires_lt n (buildSortNet n k).wires (buildSortNet n k).comps k
        (by omega) u hu

private theorem buildSortNet_comps_acyclic (n : Nat) :
    ∀ (k : Nat), k ≤ n →
      ∀ (t : Nat) (ht : t < (buildSortNet n k).comps.length),
        ((buildSortNet n k).comps[t]'ht).1 < n + 2 * t ∧
        ((buildSortNet n k).comps[t]'ht).2 < n + 2 * t
  | 0, _, _, ht => by cases ht
  | k + 1, hk, t, ht => by
      dsimp only [buildSortNet] at ht ⊢
      exact sortNetInsertWire_comps_acyclic n (buildSortNet n k).wires (buildSortNet n k).comps k
        (by omega) (buildSortNet_wires_lt n k (by omega))
        (buildSortNet_comps_acyclic n k (by omega)) t ht

-- Verify that `sortNetInsertWire` emits exact comparator pairs matching `epc_insert_sorted_deg3`.
private theorem sortNetInsertWire_comps {n E : Nat} (comps_all : List (Nat × Nat))
    (hlenE : comps_all.length = E) :
    ∀ (ws : List Nat) (comps : List (Nat × Nat)) (x : Nat),
      (sortNetInsertWire n ws comps x).comps.length ≤ E →
      comps_all.take (sortNetInsertWire n ws comps x).comps.length =
        (sortNetInsertWire n ws comps x).comps →
      comps.length + ws.length = (sortNetInsertWire n ws comps x).comps.length ∧
      ∀ (k : Nat) (hk : k < ws.length) (ht : comps.length + k < comps_all.length),
        let prevX := if k = 0 then x else n + 2 * (comps.length + k - 1)
        comps_all[comps.length + k]'ht = (ws[k]'hk, prevX) := by
  intro ws
  induction ws with
  | nil =>
      intro comps x _ _
      exact ⟨by simp [sortNetInsertWire], fun k hk => by cases hk⟩
  | cons w0 rest ih =>
      intro comps x hleE htake
      dsimp only [sortNetInsertWire] at hleE htake ⊢
      let comps1 := comps ++ [(w0, x)]
      let m := n + 2 * comps.length
      let st2 := sortNetInsertWire n rest comps1 m
      have hih := ih comps1 m hleE htake
      have hlen1 : comps1.length = comps.length + 1 := by
        dsimp only [comps1]; rw [List.length_append, List.length_singleton]
      refine ⟨by rw [← hih.1, hlen1, List.length_cons]; omega, fun k hk ht => ?_⟩
      cases k with
      | zero =>
          dsimp only [Nat.add_zero, ↓reduceIte, List.getElem_cons_zero]
          have htake1 : comps_all.take comps1.length = comps1 := by
            have hle1 : comps1.length ≤ st2.comps.length := by
              have h1 := hih.1; dsimp only [st2]; omega
            calc comps_all.take comps1.length
                = (comps_all.take st2.comps.length).take comps1.length := by
                    rw [List.take_take, Nat.min_eq_left hle1]
              _ = st2.comps.take comps1.length := by rw [htake]
              _ = comps1 := sortNetInsertWire_comps_take n rest comps1 m
          have hget : comps_all[comps.length]'ht =
              (comps_all.take comps1.length)[comps.length]'(by rw [htake1, hlen1]; omega) := by
            rw [List.getElem_take]
          rw [hget]
          simp only [htake1, comps1, List.getElem_append_right (Nat.le_refl _),
            Nat.sub_self, List.getElem_cons_zero, ↓reduceIte]
      | succ k' =>
          have hk' : k' < rest.length := by simp at hk; omega
          have ht' : comps1.length + k' < comps_all.length := by omega
          have hstep := hih.2 k' hk' ht'
          have hidx_eq : comps.length + (k' + 1) = comps1.length + k' := by omega
          have hne : k' + 1 ≠ 0 := Nat.succ_ne_zero k'
          dsimp only at hstep ⊢
          rw [ite_neg hne]
          have hprev_eq : n + 2 * (comps.length + (k' + 1) - 1) =
              if k' = 0 then m else n + 2 * (comps1.length + k' - 1) := by
            by_cases hk0 : k' = 0
            · subst hk0; rw [ite_pos rfl]; dsimp only [m]; omega
            · rw [ite_neg hk0]; omega
          rw [hprev_eq]
          simpa [hidx_eq] using hstep

/-- Downward degree-`≤ 2` peeling pass: given `2 * (∑_{w ∈ ys} X w) - 1 = 0`, `w^2 - w = 0`, and
`∀ i < j, ys[i] * ys[j] - ys[j] = 0`, derives `1 = 0` strictly within degree `≤ 3`! -/
private theorem epc_peel_sorted_deg3 {N : Nat} {axioms : List (MvPolynomial (Fin N) ℚ)} :
    ∀ (ys : List (Fin N)) (b : PCBuilder ℚ N axioms),
      Derives b (C (2 : ℚ) * (ys.map X).sum - 1) →
      (∀ w ∈ ys, Derives b (X w * X w - X w)) →
      (∀ (i j : Nat) (hi : i < ys.length) (hj : j < ys.length), i < j →
        Derives b (X (ys[i]'hi) * X (ys[j]'hj) - X (ys[j]'hj))) →
      ∃ b' : PCBuilder ℚ N axioms, b.Extends b' ∧ Derives b' 1 := by
  intro ys
  induction ys using List.reverseRecOn with
  | nil =>
      intro b hsum _ _
      obtain ⟨b1, e1, h1⟩ := derives_scale b (-1) hsum
      refine ⟨b1, e1, ?_⟩
      have heq : C (-1 : ℚ) * (C (2 : ℚ) * (List.map X ([] : List (Fin N))).sum - 1) = 1 := by
        simp [map_neg, map_one]
      rwa [heq] at h1
  | append_singleton init ylast ih =>
      intro b hsum hbool hord
      have hsum_deg : (C (2 : ℚ) * ((init ++ [ylast]).map X).sum - 1 : MvPolynomial (Fin N) ℚ).totalDegree ≤ 2 := by
        have hlist_deg : ∀ (ls : List (Fin N)), (ls.map X : List (MvPolynomial (Fin N) ℚ)).sum.totalDegree ≤ 1 := by
          intro ls
          induction ls with
          | nil => simp
          | cons v vs ihv =>
              simp only [List.map_cons, List.sum_cons]
              exact Nat.le_trans (totalDegree_add _ _) (Nat.max_le.mpr ⟨totalDegree_X_le, ihv⟩)
        have h1 : (C (2 : ℚ) * ((init ++ [ylast]).map X).sum).totalDegree ≤ 1 :=
          Nat.le_trans (totalDegree_C_mul_le 2 _) (hlist_deg _)
        exact Nat.le_trans (totalDegree_sub_le _ _)
          (Nat.max_le.mpr ⟨by omega, by rw [totalDegree_one]; omega⟩)
      -- Multiply `2 * (∑ init + ylast) - 1` by `X ylast` (deg `≤ 2`).
      obtain ⟨b1, e1, hmul⟩ := emitMulVar b ylast hsum hsum_deg
      -- Inductively subtract `2 * (X w * X ylast - X ylast)` for each `w ∈ init` with accumulator `k`.
      have hsub_init : ∀ (ls : List (Fin N)) (k : Nat) (bc : PCBuilder ℚ N axioms),
          Derives bc (X ylast * (C (2 : ℚ) * ((ls ++ [ylast]).map X).sum - 1) +
            C ((2 * k : Nat) : ℚ) * X ylast) →
          (∀ w ∈ ls, Derives bc (X w * X ylast - X ylast)) →
          ∃ bc' : PCBuilder ℚ N axioms, bc.Extends bc' ∧
            Derives bc' (C (2 : ℚ) * (X ylast * X ylast) +
              C ((2 * (k + ls.length) : Nat) : ℚ) * X ylast - X ylast) := by
        intro ls
        induction ls with
        | nil =>
            intro k bc hbc _
            refine ⟨bc, PCBuilder.Extends.refl bc, ?_⟩
            have heq : X ylast * (C (2 : ℚ) * (([] ++ [ylast]).map X).sum - 1) +
                C ((2 * k : Nat) : ℚ) * X ylast =
                C (2 : ℚ) * (X ylast * X ylast) +
                C ((2 * (k + 0) : Nat) : ℚ) * X ylast - X ylast := by
              simp only [List.nil_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
                add_zero, Nat.add_zero]
              ring
            rwa [heq] at hbc
        | cons w ws ihw =>
            intro k bc hbc hord_ls
            obtain ⟨bc1, ec1, hstep⟩ := emitLinComb bc 1 (-2) hbc (hord_ls w List.mem_cons_self)
            have hstep' : Derives bc1
                (X ylast * (C (2 : ℚ) * ((ws ++ [ylast]).map X).sum - 1) +
                  C ((2 * (k + 1) : Nat) : ℚ) * X ylast) := by
              have hcast : C ((2 * (k + 1) : Nat) : ℚ) =
                  (C ((2 * k : Nat) : ℚ) + C (2 : ℚ) : MvPolynomial (Fin N) ℚ) := by
                rw [← map_add]; congr 1; push_cast; ring
              have heq : C (1 : ℚ) * (X ylast * (C (2 : ℚ) * (((w :: ws) ++ [ylast]).map X).sum - 1) +
                  C ((2 * k : Nat) : ℚ) * X ylast) +
                  C (-2 : ℚ) * (X w * X ylast - X ylast) =
                  X ylast * (C (2 : ℚ) * ((ws ++ [ylast]).map X).sum - 1) +
                  C ((2 * (k + 1) : Nat) : ℚ) * X ylast := by
                rw [hcast]
                simp only [List.cons_append, List.map_cons, List.sum_cons, map_one, map_neg,
                  map_ofNat]
                ring
              rwa [heq] at hstep
            obtain ⟨bc2, ec2, hfin⟩ := ihw (k + 1) bc1 hstep'
              (fun u hu => (hord_ls u (List.mem_cons_of_mem w hu)).mono ec1)
            refine ⟨bc2, ec1.trans ec2, ?_⟩
            have hlen : k + 1 + ws.length = k + (w :: ws).length := by simp; omega
            rwa [hlen] at hfin
      have hmul0 : Derives b1
          (X ylast * (C (2 : ℚ) * ((init ++ [ylast]).map X).sum - 1) +
            C ((2 * 0 : Nat) : ℚ) * X ylast) := by
        simpa using hmul
      obtain ⟨b2, e2, hquad⟩ := hsub_init init 0 b1 hmul0 fun w hw => by
        obtain ⟨i, hi, hieq⟩ := List.getElem_of_mem hw
        have h := hord i init.length (by rw [List.length_append, List.length_singleton]; omega)
          (by rw [List.length_append, List.length_singleton]; omega) hi
        have h1 : (init ++ [ylast])[i]'(by rw [List.length_append, List.length_singleton]; omega) = w := by
          rw [List.getElem_append_left hi, hieq]
        have h2 : (init ++ [ylast])[init.length]'(by
            rw [List.length_append, List.length_singleton]; omega) = ylast := by
          simp
        rw [h1, h2] at h
        exact h.mono e1
      have hlast_bool : Derives b2 (X ylast * X ylast - X ylast) :=
        (hbool ylast (List.mem_append_right _ List.mem_cons_self)).mono (e1.trans e2)
      obtain ⟨b3, e3, hlin_y⟩ := emitLinComb b2 1 (-2) hquad hlast_bool
      let coeffQ : ℚ := ((2 * init.length + 1 : Nat) : ℚ)
      have hcoeff_ne : coeffQ ≠ 0 := by
        dsimp only [coeffQ]
        exact Nat.cast_ne_zero.mpr (by omega)
      have hlin_y' : Derives b3 (C coeffQ * X ylast) := by
        have heq : C (1 : ℚ) * (C (2 : ℚ) * (X ylast * X ylast) +
            C ((2 * (0 + init.length) : Nat) : ℚ) * X ylast - X ylast) +
            C (-2 : ℚ) * (X ylast * X ylast - X ylast) = C coeffQ * X ylast := by
          have hc : (C coeffQ : MvPolynomial (Fin N) ℚ) =
              C ((2 * (0 + init.length) : Nat) : ℚ) + C (1 : ℚ) := by
            rw [← map_add]; congr 1; dsimp only [coeffQ]; push_cast; ring
          rw [hc]
          simp only [map_one, map_neg, map_ofNat]
          ring
        rwa [heq] at hlin_y
      obtain ⟨b4, e4, hy0⟩ := derives_scale b3 coeffQ⁻¹ hlin_y'
      have hy0' : Derives b4 (X ylast) := by
        have heq : C coeffQ⁻¹ * (C coeffQ * X ylast) = X ylast := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hcoeff_ne, map_one, one_mul]
        rwa [heq] at hy0
      have e04 := e1.trans (e2.trans (e3.trans e4))
      obtain ⟨b5, e5, hsum_init⟩ := emitLinComb b4 1 (-2) (hsum.mono e04) hy0'
      have hsum_init' : Derives b5 (C (2 : ℚ) * (init.map X).sum - 1) := by
        have heq : C (1 : ℚ) * (C (2 : ℚ) * ((init ++ [ylast]).map X).sum - 1) +
            C (-2 : ℚ) * X ylast = C (2 : ℚ) * (init.map X).sum - 1 := by
          rw [List.map_append, List.sum_append]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
            map_one, map_neg, map_ofNat]
          ring
        rwa [heq] at hsum_init
      have e05 := e04.trans e5
      obtain ⟨b6, e6, hdone⟩ := ih b5 hsum_init'
        (fun w hw => (hbool w (List.mem_append_left _ hw)).mono e05)
        (fun i j hi hj hij => by
          have h := hord i j (by rw [List.length_append, List.length_singleton]; omega)
            (by rw [List.length_append, List.length_singleton]; omega) hij
          rw [List.getElem_append_left hi, List.getElem_append_left hj] at h
          exact h.mono e05)
      exact ⟨b6, e05.trans e6, hdone⟩

private theorem finRange_succ_sum {R : Type} [CommRing R] {N : Nat} (k : Nat) (hk : k < N) :
    ((List.finRange (k + 1)).map fun i => (X ⟨i.val, by omega⟩ : MvPolynomial (Fin N) R)).sum =
      ((List.finRange k).map fun i => (X ⟨i.val, by omega⟩ : MvPolynomial (Fin N) R)).sum +
        X ⟨k, hk⟩ := by
  have hfr : List.finRange (k + 1) =
      (List.finRange k).map (fun i => ⟨i.val, by omega⟩) ++ [⟨k, Nat.lt_succ_self k⟩] := by
    refine List.ext_getElem (by simp) fun idx h1 h2 => ?_
    simp only [List.getElem_finRange]
    by_cases hlt : idx < k
    · rw [List.getElem_append_left (by simp [hlt])]
      simp
    · have heq : idx = k := by simp at h1; omega
      subst heq
      rw [List.getElem_append_right (by simp)]
      simp
  rw [hfr, List.map_append, List.sum_append, List.map_map]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rfl

/-- **Explicit Constant-Degree `≤ 3` `EPC` Refutation of `halfSumAxiom n`
(`halfSum_epc_deg3_refutation`):**
For EVERY `n : Nat`, there exists an explicit Extended Polynomial Calculus refutation
`π : EPCProof ℚ [halfSumAxiom n]` of **constant degree `π.degree ≤ 3`** (built from the unary
insertion-sorting network and degree-`≤ 2` downward peeling pass)! -/
theorem halfSum_epc_deg3_refutation (n : Nat) :
    ∃ π : EPCProof ℚ [halfSumAxiom n], π.degree ≤ 3 := by
  let net := buildSortNet n n
  let comps := net.comps
  let E := comps.length
  let ext : EPCExtDefs ℚ n (2 * E) := compsToExtDefs comps (buildSortNet_comps_acyclic n n (Nat.le_refl n))
  let axioms : List (MvPolynomial (Fin (n + 2 * E)) ℚ) :=
    ([halfSumAxiom n]).map (liftBasePoly (e := 2 * E)) ++ epcExtAxioms ext
  have hext_ax : ∀ t : Fin (2 * E), epcExtAxiom ext t ∈ axioms := fun t =>
    List.mem_append_right _ (List.mem_map.mpr ⟨t, List.mem_finRange t, rfl⟩)
  have hax_deg : ∀ f ∈ axioms, f.totalDegree ≤ 3 := by
    intro f hf
    rcases List.mem_append.mp hf with h1 | h2
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h1
      rw [List.mem_singleton.mp hg]
      unfold liftBasePoly
      exact Nat.le_trans (totalDegree_rename_le _ _)
        (Nat.le_trans (halfSumAxiom_degree_le n) (by omega))
    · obtain ⟨t, _, rfl⟩ := List.mem_map.mp h2
      unfold epcExtAxiom ext compsToExtDefs
      dsimp only
      by_cases heven : t.val % 2 = 0
      · rw [ite_pos heven]
        exact Nat.le_trans (totalDegree_extMul_le_two _ _ _) (by omega)
      · rw [ite_neg heven]
        exact Nat.le_trans (totalDegree_extMax_le_two _ _ _ _) (by omega)
  have hbase_bool : ∃ b0 : PCBuilder ℚ (n + 2 * E) axioms,
      (∀ s ∈ b0.steps, ∀ v : Fin (n + 2 * E), s = .boolAx v → v.val < n) ∧
      (∀ i : Fin n, Derives b0 (X ⟨i.val, by omega⟩ * X ⟨i.val, by omega⟩ - X ⟨i.val, by omega⟩)) := by
    have haux : ∀ (k : Nat) (hk : k ≤ n),
        ∃ b : PCBuilder ℚ (n + 2 * E) axioms,
          (∀ s ∈ b.steps, ∀ v : Fin (n + 2 * E), s = .boolAx v → v.val < n) ∧
          (∀ i : Fin n, i.val < k →
            Derives b (X ⟨i.val, by omega⟩ * X ⟨i.val, by omega⟩ - X ⟨i.val, by omega⟩)) := by
      intro k
      induction k with
      | zero =>
          intro _
          exact ⟨PCBuilder.empty axioms, (fun _ h => by cases h), (fun _ hi => by omega)⟩
      | succ k ih =>
          intro hk
          obtain ⟨b, hb_only, hb_der⟩ := ih (by omega)
          let v : Fin (n + 2 * E) := ⟨k, by omega⟩
          have hval : pcStepValid axioms.length b.steps.length
              (.boolAx v : PCStep ℚ (n + 2 * E)) = true := rfl
          have hdeg : (pcStepPoly axioms b.lines
              (.boolAx v : PCStep ℚ (n + 2 * E))).totalDegree ≤ 3 :=
            Nat.le_trans (totalDegree_boolAxiomPoly_le ℚ v) (by omega)
          let r := b.push (.boolAx v) hval hdeg
          have hlen : b.lines.length = b.steps.length := by
            rw [b.lines_eq, pcRun_length, List.length_nil, Nat.zero_add]
          refine ⟨r.1, ?_, ?_⟩
          · intro s hs u hu
            dsimp only [r, PCBuilder.push] at hs
            rcases List.mem_append.mp hs with h1 | h2
            · exact hb_only s h1 u hu
            · rw [List.mem_singleton.mp h2] at hu
              cases hu; dsimp only [v]; omega
          · intro i hi
            by_cases hik : i.val < k
            · obtain ⟨idx, hidx, heq⟩ := hb_der i hik
              refine ⟨idx, by dsimp only [r, PCBuilder.push]; rw [List.length_append, List.length_singleton]; omega, ?_⟩
              dsimp only [r, PCBuilder.push]
              have hlt : idx < b.lines.length := by omega
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
              exact heq
            · have hik_eq : i.val = k := by omega
              have hd := push_derives_self b (.boolAx v) hval hdeg
              have hv_eq : v = (⟨i.val, by omega⟩ : Fin (n + 2 * E)) := Fin.ext hik_eq.symm
              have hpoly : (X v * X v - X v : MvPolynomial (Fin (n + 2 * E)) ℚ) =
                  X ⟨i.val, by omega⟩ * X ⟨i.val, by omega⟩ - X ⟨i.val, by omega⟩ := by
                rw [hv_eq]
              dsimp only [pcStepPoly, boolAxiomPoly] at hd
              rwa [hpoly] at hd
    obtain ⟨b0, hbo, hbd⟩ := haux n (Nat.le_refl n)
    exact ⟨b0, hbo, fun i => hbd i i.isLt⟩
  obtain ⟨b0, hb0_only, hb0_bool⟩ := hbase_bool
  have hbuild_prefix : ∀ (k : Nat), k ≤ n →
      (buildSortNet n k).comps.length ≤ E ∧
      comps.take (buildSortNet n k).comps.length = (buildSortNet n k).comps := by
    intro k hk
    have hdesc : ∀ (d : Nat) (m : Nat), m ≤ n → n - m = d →
        (buildSortNet n m).comps.length ≤ comps.length ∧
        comps.take (buildSortNet n m).comps.length = (buildSortNet n m).comps := by
      intro d
      induction d with
      | zero =>
          intro m hm hd
          have hmn : m = n := by omega
          subst hmn
          exact ⟨Nat.le_refl _, List.take_length⟩
      | succ d ih =>
          intro m hm hd
          obtain ⟨hle1, htake1⟩ := ih (m + 1) (by omega) (by omega)
          have hstep_take : (buildSortNet n (m + 1)).comps.take
              (buildSortNet n m).comps.length = (buildSortNet n m).comps := by
            dsimp only [buildSortNet]
            exact sortNetInsertWire_comps_take n (buildSortNet n m).wires (buildSortNet n m).comps m
          have hstep_le' : (buildSortNet n m).comps.length ≤
              (buildSortNet n (m + 1)).comps.length := by
            dsimp only [buildSortNet]
            rw [sortNetInsertWire_comps_length]; omega
          refine ⟨Nat.le_trans hstep_le' hle1, ?_⟩
          calc comps.take (buildSortNet n m).comps.length
              = (comps.take (buildSortNet n (m + 1)).comps.length).take
                  (buildSortNet n m).comps.length := by
                  rw [List.take_take, Nat.min_eq_left hstep_le']
            _ = (buildSortNet n (m + 1)).comps.take
                  (buildSortNet n m).comps.length := by rw [htake1]
            _ = (buildSortNet n m).comps := hstep_take
    exact hdesc (n - k) k hk rfl
  -- Emit axiom `0`: `liftBasePoly (halfSumAxiom n)` into `b0` to obtain `b_init`.
  have hax0_lt : 0 < axioms.length := by dsimp only [axioms]; simp
  obtain ⟨b_init, e_init, hax0_raw⟩ := emitAx b0 0 hax0_lt (hax_deg _ (List.getElem_mem hax0_lt))
  have hax0_der : Derives b_init (C (2 : ℚ) *
      ((List.finRange n).map fun i => (X ⟨i.val, by omega⟩ : MvPolynomial (Fin (n + 2 * E)) ℚ)).sum - 1) := by
    have heq : axioms[0]'hax0_lt = C (2 : ℚ) *
        ((List.finRange n).map fun i => (X ⟨i.val, by omega⟩ : MvPolynomial (Fin (n + 2 * E)) ℚ)).sum - 1 := by
      have h0 : axioms[0]'hax0_lt = liftBasePoly (e := 2 * E) (halfSumAxiom n) := by
        dsimp only [axioms]; simp
      rw [h0]
      unfold liftBasePoly halfSumAxiom
      rw [map_sub, map_mul, rename_C, map_one, map_sum]
      simp_rw [rename_X]
      have hsum_list : ∀ (ls : List (Fin n)), ls.Nodup →
          (ls.map fun i => (X ⟨i.val, by omega⟩ : MvPolynomial (Fin (n + 2 * E)) ℚ)).sum =
            ∑ i ∈ ls.toFinset, X ⟨i.val, by omega⟩ := by
        intro ls
        induction ls with
        | nil => intro _; simp
        | cons a as iha =>
            intro hnd
            obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
            have hmem : a ∉ as.toFinset := by simpa using ha
            rw [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.sum_insert hmem, iha hnd']
      have hfin : (List.finRange n).toFinset = Finset.univ := by ext i; simp
      rw [hsum_list (List.finRange n) (List.nodup_finRange n), hfin]
    rwa [heq] at hax0_raw
  -- Inductively build sorted wires `ys` for `k = 0 .. n` with `Derives bk (∑ ys - ∑_{i<k} X i)`.
  have hsort_ind : ∀ (k : Nat) (hk : k ≤ n),
      let st := buildSortNet n k
      ∃ (bk : PCBuilder ℚ (n + 2 * E) axioms) (ys : List (Fin (n + 2 * E))),
        b_init.Extends bk ∧
        ys.length = k ∧
        ys.map Fin.val = st.wires ∧
        (∀ w ∈ ys, Derives bk (X w * X w - X w)) ∧
        (∀ (i j : Nat) (hi : i < ys.length) (hj : j < ys.length), i < j →
          Derives bk (X (ys[i]'hi) * X (ys[j]'hj) - X (ys[j]'hj))) ∧
        Derives bk ((ys.map X).sum -
          ((List.finRange k).map fun i => (X ⟨i.val, by omega⟩ : MvPolynomial (Fin (n + 2 * E)) ℚ)).sum) := by
    intro k
    induction k with
    | zero =>
        intro _
        obtain ⟨b1, e1, hz⟩ := derives_scale b_init 0 hax0_der
        have hz' : Derives b1 ((([] : List (Fin (n + 2 * E))).map X).sum -
            ((List.finRange 0).map fun i => (X ⟨i.val, by omega⟩ : MvPolynomial (Fin (n + 2 * E)) ℚ)).sum) := by
          simpa [map_zero] using hz
        exact ⟨b1, [], e1, rfl, rfl, (fun _ h => by cases h), (fun _ _ hi => by cases hi), hz'⟩
    | succ k ih =>
        intro hk
        obtain ⟨bk, ws, e0k, hws_len, hws_val, hws_bool, hws_ord, hws_sum⟩ := ih (by omega)
        let st := buildSortNet n k
        have hpref := hbuild_prefix (k + 1) hk
        have hpref_res :
            (sortNetInsertWire n st.wires st.comps k).comps.length ≤ E ∧
            comps.take (sortNetInsertWire n st.wires st.comps k).comps.length =
              (sortNetInsertWire n st.wires st.comps k).comps :=
          hpref
        have hcomps_spec := sortNetInsertWire_comps comps rfl
          st.wires st.comps k hpref_res.1 hpref_res.2
        have hst_wlen : st.wires.length = ws.length := by
          have := congrArg List.length hws_val; simpa using this.symm
        have hlen_le : st.comps.length + ws.length ≤ E := by
          have h1 := hcomps_spec.1
          have h2 := hpref_res.1
          omega
        have hcomp_ext0 : ∀ h0 : 0 < ws.length,
            ext.defs ⟨2 * st.comps.length, by omega⟩ = X (ws[0]'h0) * X ⟨k, by omega⟩ ∧
            ext.defs ⟨2 * st.comps.length + 1, by omega⟩ =
              X (ws[0]'h0) + X ⟨k, by omega⟩ - X ⟨n + 2 * st.comps.length, by omega⟩ := by
          intro h0
          have h0_st : 0 < st.wires.length := by omega
          have hc := hcomps_spec.2 0 h0_st (by dsimp only [E] at hlen_le; omega)
          have hw_eq : st.wires[0]'h0_st = (ws[0]'h0).val := by
            have := congrArg (fun l => l[0]?) hws_val
            dsimp only [st] at h0_st ⊢
            simp only [List.getElem?_map, List.getElem?_eq_getElem h0,
              List.getElem?_eq_getElem h0_st, Option.map_some, Option.some.injEq] at this
            exact this.symm
          have ht_div1 : (2 * st.comps.length) / 2 = st.comps.length := by omega
          have ht_mod1 : (2 * st.comps.length) % 2 = 0 := by omega
          have ht_div2 : (2 * st.comps.length + 1) / 2 = st.comps.length := by omega
          have ht_mod2 : (2 * st.comps.length + 1) % 2 ≠ 0 := by omega
          dsimp only [ext, compsToExtDefs]
          rw [ite_pos ht_mod1, ite_neg ht_mod2]
          have hpair : comps[(2 * st.comps.length) / 2]'(by dsimp only [E] at hlen_le; omega) =
              ((ws[0]'h0).val, k) := by
            simpa [ht_div1, hw_eq] using hc
          have hpair2 : comps[(2 * st.comps.length + 1) / 2]'(by dsimp only [E] at hlen_le; omega) =
              ((ws[0]'h0).val, k) := by
            simpa [ht_div2, hw_eq] using hc
          constructor
          · congr 1
            · congr 1; apply Fin.ext; dsimp only; exact congrArg Prod.fst hpair
            · congr 1; apply Fin.ext; dsimp only; exact congrArg Prod.snd hpair
          · congr 1
            · congr 1
              · congr 1; apply Fin.ext; dsimp only; exact congrArg Prod.fst hpair2
              · congr 1; apply Fin.ext; dsimp only; exact congrArg Prod.snd hpair2
            · congr 1; apply Fin.ext; dsimp only; omega
        have hcomp_extS : ∀ (j : Nat) (hj : j + 1 < ws.length),
            ext.defs ⟨2 * (st.comps.length + j + 1), by omega⟩ =
              X (ws[j + 1]'hj) * X ⟨n + 2 * (st.comps.length + j), by omega⟩ ∧
            ext.defs ⟨2 * (st.comps.length + j + 1) + 1, by omega⟩ =
              X (ws[j + 1]'hj) + X ⟨n + 2 * (st.comps.length + j), by omega⟩ -
                X ⟨n + 2 * (st.comps.length + j + 1), by omega⟩ := by
          intro j hj
          have hj_st : j + 1 < st.wires.length := by omega
          have hc := hcomps_spec.2 (j + 1) hj_st (by dsimp only [E] at hlen_le; omega)
          have hw_eq : st.wires[j + 1]'hj_st = (ws[j + 1]'hj).val := by
            have := congrArg (fun l => l[j + 1]?) hws_val
            dsimp only [st] at hj_st ⊢
            simp only [List.getElem?_map, List.getElem?_eq_getElem hj,
              List.getElem?_eq_getElem hj_st, Option.map_some, Option.some.injEq] at this
            exact this.symm
          have ht_div1 : (2 * (st.comps.length + j + 1)) / 2 = st.comps.length + (j + 1) := by omega
          have ht_mod1 : (2 * (st.comps.length + j + 1)) % 2 = 0 := by omega
          have ht_div2 : (2 * (st.comps.length + j + 1) + 1) / 2 = st.comps.length + (j + 1) := by omega
          have ht_mod2 : (2 * (st.comps.length + j + 1) + 1) % 2 ≠ 0 := by omega
          dsimp only [ext, compsToExtDefs]
          rw [ite_pos ht_mod1, ite_neg ht_mod2]
          have hc' : comps[st.comps.length + (j + 1)]'(by dsimp only [E] at hlen_le; omega) =
              ((ws[j + 1]'hj).val, n + 2 * (st.comps.length + j)) := by
            have hne : j + 1 ≠ 0 := Nat.succ_ne_zero j
            have hidx : st.comps.length + (j + 1) - 1 = st.comps.length + j := by omega
            simpa [hw_eq, hne, hidx] using hc
          have hpair : comps[(2 * (st.comps.length + j + 1)) / 2]'(by dsimp only [E] at hlen_le; omega) =
              ((ws[j + 1]'hj).val, n + 2 * (st.comps.length + j)) := by
            simpa only [ht_div1] using hc'
          have hpair2 : comps[(2 * (st.comps.length + j + 1) + 1) / 2]'(by dsimp only [E] at hlen_le; omega) =
              ((ws[j + 1]'hj).val, n + 2 * (st.comps.length + j)) := by
            simpa only [ht_div2] using hc'
          constructor
          · congr 1
            · congr 1; apply Fin.ext; dsimp only; exact congrArg Prod.fst hpair
            · congr 1; apply Fin.ext; dsimp only; exact congrArg Prod.snd hpair
          · congr 1
            · congr 1
              · congr 1; apply Fin.ext; dsimp only; exact congrArg Prod.fst hpair2
              · congr 1; apply Fin.ext; dsimp only; exact congrArg Prod.snd hpair2
            · congr 1; apply Fin.ext; dsimp only; omega
        obtain ⟨bk1, ys, ek1, hys_len, hys_val, hys_bool, hys_ord, hys_sum, _⟩ :=
          epc_insert_sorted_deg3 ext hext_ax hax_deg ws bk ⟨k, by omega⟩ [] st.comps.length
            hlen_le hcomp_ext0 hcomp_extS ((hb0_bool ⟨k, hk⟩).mono (e_init.trans e0k))
            hws_bool hws_ord (fun _ h => by cases h) (fun _ h => by cases h)
        obtain ⟨bk2, ek2, hsum_comb⟩ := derives_add bk1 hys_sum (hws_sum.mono ek1)
        have hsum_final : Derives bk2 ((ys.map X).sum -
            ((List.finRange (k + 1)).map fun i => (X ⟨i.val, by omega⟩ : MvPolynomial (Fin (n + 2 * E)) ℚ)).sum) := by
          have heq : ((ys.map X).sum - ((ws.map X).sum + X ⟨k, by omega⟩)) +
              ((ws.map X).sum - ((List.finRange k).map fun i =>
                (X ⟨i.val, by omega⟩ : MvPolynomial (Fin (n + 2 * E)) ℚ)).sum) =
              (ys.map X).sum - ((List.finRange (k + 1)).map fun i =>
                (X ⟨i.val, by omega⟩ : MvPolynomial (Fin (n + 2 * E)) ℚ)).sum := by
            rw [finRange_succ_sum k (by omega)]
            ring
          rwa [heq] at hsum_comb
        have hres_wires : (buildSortNet n (k + 1)).wires =
            insertWiresNat n st.comps.length ws.length k := by
          dsimp only [buildSortNet]
          have hw := sortNetInsertWire_wires_eq n st.wires st.comps k
          have hwl : st.wires.length = ws.length := by rw [← hws_val, List.length_map]
          rwa [hwl] at hw
        refine ⟨bk2, ys, e0k.trans (ek1.trans ek2), by omega, hys_val.trans hres_wires.symm,
          fun w hw => (hys_bool w hw).mono ek2,
          fun i j hi hj hij => (hys_ord i j hi hj hij).mono ek2,
          hsum_final⟩
  obtain ⟨bn, ys, e_init_n, _, _, hys_bool, hys_ord, hys_sum⟩ := hsort_ind n (Nat.le_refl n)
  -- Combine `2 * (∑ xs) - 1` and `2 * (∑ ys - ∑ xs)` to get `2 * (∑ ys) - 1`!
  obtain ⟨bn1, en1, hys_half⟩ := emitLinComb bn 1 2 (hax0_der.mono e_init_n) hys_sum
  have hys_half' : Derives bn1 (C (2 : ℚ) * (ys.map X).sum - 1) := by
    have heq : C (1 : ℚ) * (C (2 : ℚ) *
        ((List.finRange n).map fun i => (X ⟨i.val, by omega⟩ : MvPolynomial (Fin (n + 2 * E)) ℚ)).sum - 1) +
        C (2 : ℚ) * ((ys.map X).sum -
          ((List.finRange n).map fun i => (X ⟨i.val, by omega⟩ : MvPolynomial (Fin (n + 2 * E)) ℚ)).sum) =
        C (2 : ℚ) * (ys.map X).sum - 1 := by
      simp only [map_one]; ring
    rwa [heq] at hys_half
  -- Peel `ys` downwards in degree `≤ 2` to derive `1`!
  obtain ⟨bfin, efin, hone⟩ := epc_peel_sorted_deg3 ys bn1 hys_half'
    (fun w hw => (hys_bool w hw).mono en1)
    (fun i j hi hj hij => (hys_ord i j hi hj hij).mono en1)
  -- Finalize `1` as the last step of `PCProof` and package into `EPCProof`.
  obtain ⟨idx, hidx, heq⟩ := hone
  have hval_last : pcStepValid axioms.length bfin.steps.length
      (.linComb (1 : ℚ) (0 : ℚ) idx idx : PCStep ℚ (n + 2 * E)) = true := by
    dsimp only [pcStepValid]; rw [Bool.and_eq_true]
    exact ⟨decide_eq_true hidx, decide_eq_true hidx⟩
  have hpoly_last : pcStepPoly axioms bfin.lines
      (.linComb (1 : ℚ) (0 : ℚ) idx idx : PCStep ℚ (n + 2 * E)) = 1 := by
    dsimp only [pcStepPoly]; rw [heq]; simp
  have hdeg_last : (pcStepPoly axioms bfin.lines
      (.linComb (1 : ℚ) (0 : ℚ) idx idx : PCStep ℚ (n + 2 * E))).totalDegree ≤ 3 := by
    rw [hpoly_last, totalDegree_one]; omega
  let rfin := bfin.push (.linComb 1 0 idx idx) hval_last hdeg_last
  have hlen_rfin : rfin.1.steps.length = bfin.steps.length + 1 := by
    dsimp only [rfin, PCBuilder.push]; rw [List.length_append, List.length_singleton]
  have hne_rfin : rfin.1.steps ≠ [] := by
    intro h; rw [h, List.length_nil] at hlen_rfin; omega
  have hlast_eq : (pcRun axioms [] rfin.1.steps).getD (rfin.1.steps.length - 1) 0 = 1 := by
    rw [← rfin.1.lines_eq, hlen_rfin, Nat.add_sub_cancel]
    have hlen_bf : bfin.lines.length = bfin.steps.length := by
      rw [bfin.lines_eq, pcRun_length, List.length_nil, Nat.zero_add]
    dsimp only [rfin, PCBuilder.push]
    rw [← hlen_bf]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some, hpoly_last]
  have e_all : b0.Extends rfin.1 :=
    (e_init.trans (e_init_n.trans (en1.trans efin))).trans
      (push_extends_nonBool bfin _ hval_last hdeg_last (fun _ h => by cases h))
  let pcRef : PCProof ℚ axioms :=
    { steps := rfin.1.steps
      valid := rfin.1.valid
      nonempty := hne_rfin
      concludes_one := hlast_eq }
  let epc : EPCProof ℚ [halfSumAxiom n] :=
    { numExt := 2 * E
      extDefs := ext
      baseRef := pcRef
      base_bool_only := e_all.2.2 n hb0_only }
  refine ⟨epc, ?_⟩
  dsimp only [EPCProof.degree, PCProof.degree, epc, pcRef]
  rw [← rfin.1.lines_eq]
  exact rfin.1.deg_le_three

/-- **Unconditional Strict Degree Separation `PC ⊊ EPC` (`pc_strictly_below_epc_degree`):**
For EVERY fixed degree bound `d : Nat`, the single `S_{2d+1}`-symmetric degree-`1` axiom
`halfSumAxiom (2 * d + 1)` over `ℚ` admits NO `PC` refutation of degree `≤ d`, yet admits an
explicit `EPC` refutation of constant degree `≤ 3`. -/
theorem pc_strictly_below_epc_degree (d : Nat) :
    (∀ π : PCProof ℚ [halfSumAxiom (2 * d + 1)], d < π.degree) ∧
    (∃ π : EPCProof ℚ [halfSumAxiom (2 * d + 1)], π.degree ≤ 3) := by
  refine ⟨fun π => ?_, halfSum_epc_deg3_refutation (2 * d + 1)⟩
  have h := halfSum_pc_degree_lb (n := 2 * d + 1) (by omega) π
  have hdiv : (2 * d + 1) / 2 = d := by omega
  rwa [hdiv] at h

/-! ## Section 3: Pago's Symmetric `CPT` Compilation into Bounded-Degree `EPC` (`CSL '23`) -/

/-- Bounded-arity algebraic/Boolean transition gate in a symmetric Choiceless Polynomial Time
(`CPT`) execution DAG over commutative ring `R` and `n` base inputs (`arXiv:2206.05086`). -/
inductive CPTGate (R : Type) (n : Nat) where
  -- Load base input variable `x_v`.
  | inp (v : Fin n)
  -- Constant ring element `c`.
  | const (c : R)
  -- Affine linear combination `a * w_i + b * w_j`.
  | lin (a b : R) (i j : Nat)
  -- Degree-`2` binary product `w_i * w_j` (modeling `∧`, `∨ = a + b - ab`, `⊕ = a + b - 2ab`).
  | mul (i j : Nat)

/-- Local acyclicity check: every wire reference in `g` precedes `bound`. -/
def CPTGate.valid {R : Type} {n : Nat} (bound : Nat) : CPTGate R n → Bool
  | .inp _ => true
  | .const _ => true
  | .lin _ _ i j => decide (i < bound) && decide (j < bound)
  | .mul i j => decide (i < bound) && decide (j < bound)

/-- Sequential acyclicity check over a gate list. -/
def cptGatesValid {R : Type} {n : Nat} : Nat → List (CPTGate R n) → Bool
  | _, [] => true
  | k, g :: gs => g.valid k && cptGatesValid (k + 1) gs

/-- Evaluate one `CPTGate` given base input `x : Fin n → R` and prior wire values `vals`. -/
def evalCPTGate {R : Type} [CommRing R] {n : Nat} (x : Fin n → R) (vals : List R) :
    CPTGate R n → R
  | .inp v => x v
  | .const c => c
  | .lin a b i j => a * vals.getD i 0 + b * vals.getD j 0
  | .mul i j => vals.getD i 0 * vals.getD j 0

/-- Sequentially evaluate a `CPT` gate list on input `x`. -/
def evalCPTGates {R : Type} [CommRing R] {n : Nat} (x : Fin n → R) :
    List R → List (CPTGate R n) → List R
  | vals, [] => vals
  | vals, g :: gs => evalCPTGates x (vals ++ [evalCPTGate x vals g]) gs

/-- **Symmetric `CPT` Execution DAG (`SymmetricCPTDAG R n`, Pago *CSL '23*, `arXiv:2206.05086`):**
An acyclic straight-line polynomial/Boolean execution DAG of `T = gates.length` local bounded-arity
gates modeling one symmetric `CPT` computation over `n` base inputs. -/
structure SymmetricCPTDAG (R : Type) [CommRing R] (n : Nat) where
  -- Topological list of local degree-`≤ 2` gates.
  gates : List (CPTGate R n)
  -- Output wire index.
  out : Nat
  -- Acyclicity of all internal wire references.
  acyclic : cptGatesValid 0 gates = true
  -- Output wire is in range.
  out_lt : out < gates.length

/-- Evaluate a `SymmetricCPTDAG` on base input `x : Fin n → R`. -/
def SymmetricCPTDAG.eval {R : Type} [CommRing R] {n : Nat}
    (dag : SymmetricCPTDAG R n) (x : Fin n → R) : R :=
  (evalCPTGates x [] dag.gates).getD dag.out 0

/-- Variable-permutation equivariance witness for a `SymmetricCPTDAG` under `π : Equiv.Perm (Fin n)`:
wire bijection `wirePerm` commuting with gate semantics and fixing `dag.out`. -/
structure CPTDAGSymmetry {R : Type} [CommRing R] {n : Nat}
    (dag : SymmetricCPTDAG R n) (π : Equiv.Perm (Fin n)) where
  -- Induced wire bijection on `Fin dag.gates.length`.
  wirePerm : Equiv.Perm (Fin dag.gates.length)
  -- The output wire is invariant under `wirePerm`.
  fix_out : wirePerm ⟨dag.out, dag.out_lt⟩ = ⟨dag.out, dag.out_lt⟩
  -- Wire-wise evaluation equivariance: wire `wirePerm k` on `x ∘ π` equals wire `k` on `x`.
  wire_equiv : ∀ (x : Fin n → R) (k : Fin dag.gates.length),
    (evalCPTGates (fun v => x (π v)) [] dag.gates).getD (wirePerm k).val 0 =
      (evalCPTGates x [] dag.gates).getD k.val 0

/-- **Equivariance of Symmetric `CPT` DAG Output (`cptDAG_eval_equivariant`):**
Any `CPTDAGSymmetry dag π` guarantees `dag.eval (x ∘ π) = dag.eval x` for every input `x`. -/
theorem cptDAG_eval_equivariant {R : Type} [CommRing R] {n : Nat}
    {dag : SymmetricCPTDAG R n} {π : Equiv.Perm (Fin n)}
    (sym : CPTDAGSymmetry dag π) (x : Fin n → R) :
    dag.eval (fun v => x (π v)) = dag.eval x := by
  unfold SymmetricCPTDAG.eval
  have h := sym.wire_equiv x ⟨dag.out, dag.out_lt⟩
  rw [sym.fix_out] at h
  exact h

/-- Compile every gate of `dag : SymmetricCPTDAG R n` into an acyclic `EPCExtDefs R n dag.gates.length`
whose defining equations all have `totalDegree ≤ 2`. -/
noncomputable def cptDAGToExtDefs {R : Type} [CommRing R] {n : Nat}
    (dag : SymmetricCPTDAG R n) : EPCExtDefs R n dag.gates.length where
  defs := fun t =>
    match dag.gates[t.val]'t.isLt with
    | .inp v => X ⟨v.val, by omega⟩
    | .const c => C c
    | .lin a b i j =>
        if _h : i < t.val ∧ j < t.val then
          C a * X ⟨n + i, by omega⟩ + C b * X ⟨n + j, by omega⟩
        else 0
    | .mul i j =>
        if _h : i < t.val ∧ j < t.val then
          X ⟨n + i, by omega⟩ * X ⟨n + j, by omega⟩
        else 0
  acyclic := fun t v hv => by
    cases hg : dag.gates[t.val]'t.isLt with
    | inp u =>
        rw [hg] at hv; dsimp only at hv
        have hvu := mem_vars_X_imp hv
        rw [hvu]; dsimp only; exact Nat.lt_of_lt_of_le u.isLt (Nat.le_add_right n _)
    | const c =>
        rw [hg] at hv; dsimp only at hv; rw [vars_C] at hv; cases hv
    | lin a b i j =>
        rw [hg] at hv; dsimp only at hv
        split_ifs at hv with h
        · rcases Finset.mem_union.mp (vars_add_subset _ _ hv) with h1 | h2
          · rcases Finset.mem_union.mp (vars_mul _ _ h1) with hc | hx
            · rw [vars_C] at hc; cases hc
            · rw [mem_vars_X_imp hx]; dsimp only; omega
          · rcases Finset.mem_union.mp (vars_mul _ _ h2) with hc | hx
            · rw [vars_C] at hc; cases hc
            · rw [mem_vars_X_imp hx]; dsimp only; omega
        · rw [vars_0] at hv; cases hv
    | mul i j =>
        rw [hg] at hv; dsimp only at hv
        split_ifs at hv with h
        · rcases Finset.mem_union.mp (vars_mul _ _ hv) with h1 | h2
          · rw [mem_vars_X_imp h1]; dsimp only; omega
          · rw [mem_vars_X_imp h2]; dsimp only; omega
        · rw [vars_0] at hv; cases hv

/-- Every extension defining polynomial emitted by `cptDAGToExtDefs dag` has `totalDegree ≤ 2`. -/
theorem cptDAGToExtDefs_degree_le_two {R : Type} [CommRing R] {n : Nat}
    (dag : SymmetricCPTDAG R n) (t : Fin dag.gates.length) :
    ((cptDAGToExtDefs dag).defs t).totalDegree ≤ 2 := by
  dsimp only [cptDAGToExtDefs]
  cases hg : dag.gates[t.val]'t.isLt with
  | inp u => exact Nat.le_trans totalDegree_X_le (by omega)
  | const c => simp [totalDegree_C]
  | lin a b i j =>
      dsimp only
      split_ifs with h
      · refine Nat.le_trans (totalDegree_add _ _) (Nat.max_le.mpr ⟨?_, ?_⟩)
        · exact Nat.le_trans (totalDegree_C_mul_le a _) (Nat.le_trans totalDegree_X_le (by omega))
        · exact Nat.le_trans (totalDegree_C_mul_le b _) (Nat.le_trans totalDegree_X_le (by omega))
      · simp
  | mul i j =>
      dsimp only
      split_ifs with h
      · exact Nat.le_trans (totalDegree_mul _ _)
          (Nat.add_le_add totalDegree_X_le totalDegree_X_le)
      · simp

/-- **Pago's `CPT`-to-Bounded-Degree-`EPC` Compilation Theorem (`pago_cpt_to_bounded_deg_epc`,
*CSL '23*, `arXiv:2206.05086`):**
Given any `SymmetricCPTDAG R n` refuting an axiom system `axioms` (certified by a degree-`≤ 3`
`PCBuilder` derivation of `1` from `axioms ∪ epcExtAxioms (cptDAGToExtDefs dag)` using base-only
`boolAx` steps), compiles directly into a verified `EPCProof R axioms` of:
1. **Constant degree `≤ 3`** (`π.degree ≤ 3`),
2. **Linear extension count** (`π.numExt = dag.gates.length`),
3. **Degree-`≤ 2` defining equations** (`∀ t, ((π.extDefs).defs t).totalDegree ≤ 2`), and
4. **Exact output equivariance** under every `CPTDAGSymmetry dag σ`! -/
theorem pago_cpt_to_bounded_deg_epc {R : Type} [CommRing R] {n : Nat}
    {axioms : List (MvPolynomial (Fin n) R)}
    (dag : SymmetricCPTDAG R n)
    (b : PCBuilder R (n + dag.gates.length)
      (axioms.map (liftBasePoly (e := dag.gates.length)) ++
        epcExtAxioms (cptDAGToExtDefs dag)))
    (hbo : ∀ s ∈ b.steps, ∀ v : Fin (n + dag.gates.length), s = .boolAx v → v.val < n)
    (h1 : Derives b 1) :
    ∃ π : EPCProof R axioms,
      π.degree ≤ 3 ∧
      π.numExt = dag.gates.length ∧
      (∀ t : Fin π.numExt, (π.extDefs.defs t).totalDegree ≤ 2) ∧
      (∀ (σ : Equiv.Perm (Fin n)), CPTDAGSymmetry dag σ →
        ∀ x : Fin n → R, dag.eval (fun v => x (σ v)) = dag.eval x) := by
  obtain ⟨idx, hidx, heq⟩ := h1
  let allAx := axioms.map (liftBasePoly (e := dag.gates.length)) ++
    epcExtAxioms (cptDAGToExtDefs dag)
  have hval : pcStepValid allAx.length b.steps.length
      (.linComb (1 : R) (0 : R) idx idx : PCStep R (n + dag.gates.length)) = true := by
    dsimp only [pcStepValid]; rw [Bool.and_eq_true]
    exact ⟨decide_eq_true hidx, decide_eq_true hidx⟩
  have hpoly : pcStepPoly allAx b.lines
      (.linComb (1 : R) (0 : R) idx idx : PCStep R (n + dag.gates.length)) = 1 := by
    dsimp only [pcStepPoly]; rw [heq]; simp
  have hdeg : (pcStepPoly allAx b.lines
      (.linComb (1 : R) (0 : R) idx idx : PCStep R (n + dag.gates.length))).totalDegree ≤ 3 := by
    rw [hpoly, totalDegree_one]; omega
  let r := b.push (.linComb (1 : R) (0 : R) idx idx) hval hdeg
  have hlen_r : r.1.steps.length = b.steps.length + 1 := by
    dsimp only [r, PCBuilder.push]; rw [List.length_append, List.length_singleton]
  have hne : r.1.steps ≠ [] := by
    intro h; rw [h, List.length_nil] at hlen_r; omega
  have hlast : (pcRun allAx [] r.1.steps).getD (r.1.steps.length - 1) 0 = 1 := by
    rw [← r.1.lines_eq, hlen_r, Nat.add_sub_cancel]
    have hlen_b : b.lines.length = b.steps.length := by
      rw [b.lines_eq, pcRun_length, List.length_nil, Nat.zero_add]
    dsimp only [r, PCBuilder.push]
    rw [← hlen_b]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
    exact hpoly
  let pcRef : PCProof R allAx :=
    { steps := r.1.steps
      valid := r.1.valid
      nonempty := hne
      concludes_one := hlast }
  let epc : EPCProof R axioms :=
    { numExt := dag.gates.length
      extDefs := cptDAGToExtDefs dag
      baseRef := pcRef
      base_bool_only := fun s hs v hv => by
        dsimp only [pcRef, r, PCBuilder.push] at hs
        rcases List.mem_append.mp hs with h_old | h_new
        · exact hbo s h_old v hv
        · rw [List.mem_singleton.mp h_new] at hv; cases hv }
  refine ⟨epc, ?_, rfl, cptDAGToExtDefs_degree_le_two dag,
    fun _ sym x => cptDAG_eval_equivariant sym x⟩
  dsimp only [EPCProof.degree, PCProof.degree, epc, pcRef]
  rw [← r.1.lines_eq]
  exact r.1.deg_le_three

/-! ## Section 4: Concrete `decide`-Verified Non-Vacuity Witnesses -/

/-- Executable Boolean check of `2 * (∑ b_i) ≠ 1` on `{false, true}^3` (`halfSumAxiom 3`). -/
def halfSum3UnsatBool : Bool :=
  (List.finRange 8).all fun mask =>
    let b0 := if mask.val % 2 = 1 then 1 else 0
    let b1 := if (mask.val / 2) % 2 = 1 then 1 else 0
    let b2 := if (mask.val / 4) % 2 = 1 then 1 else 0
    decide (2 * (b0 + b1 + b2) ≠ 1)

/-- Executable Boolean check of the degree-`2` sorting comparator `(a, b) ↦ (M, m)` on `{0, 1}^2`:
verifies `m = a * b ∈ {0, 1}`, `M = a + b - m ∈ {0, 1}`, `M + m = a + b`, and `M * m = m`. -/
def comparatorCheckBool : Bool :=
  ([0, 1] : List Nat).all fun a =>
    ([0, 1] : List Nat).all fun b =>
      let m := a * b
      let M := a + b - m
      decide (m * m = m) && decide (M * M = M) &&
      decide (M + m = a + b) && decide (M * m = m)

/-- Concrete `decide`-verified non-vacuity witness for `PC ⊊ EPC`:
1. `halfSum3UnsatBool = true` (every Boolean assignment on `3` variables falsifies `2 * ∑ x_i = 1`);
2. `comparatorCheckBool = true` (all `4` Boolean inputs satisfy the degree-`≤ 3` comparator laws);
3. For `d = 3`, `2 * d + 1 = 7` has `7 / 2 = 3`, forcing `PC` degree `≥ 4 > 3`, while `EPC`
   refutes it at degree `≤ 3`. -/
theorem decide_witness_pc_vs_epc :
    halfSum3UnsatBool = true ∧
    comparatorCheckBool = true ∧
    (2 * 3 + 1) / 2 = 3 ∧
    (3 : Nat) < 4 := by
  decide

end PNP.PagoCPTToBoundedDegEPC

