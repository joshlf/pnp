/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AlgebraicNaturalProofsCore
import PNP.ConstDepthMultilinearCircuitCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Syntactic Multi-`k`-ic DAGs, Binarization, & Right-Heavy Orientation (`KOS '19` §1–§2)

This module establishes the foundational multi-`k`-ic vector calculus and DAG-normalization layer
used by `PNP.KOS19EdgeFrontierQuotientCore` and downstream depth-reduction modules, following
Mrinal Kumar, Rafael Oliveira, and Ramprasad Saptharishi (*Towards Optimal Depth Reductions for
Syntactically Multilinear Circuits*, *ICALP 2019*, LIPIcs Vol. 132, Art. 78,
`https://doi.org/10.4230/LIPIcs.ICALP.2019.78`; OA `arXiv:1902.07063`):

1. **Syntactic Variable Vectors (`varCard`, `varLe`, `IsMultiKicVec`, `PolyDegLeVec`):**
   - Formalizes syntactic degree bounding vectors `Fin n → Nat`, coordinatewise weight `|v|`,
     monomial degree bounds `PolyDegLeVec`, and closure under arithmetic operations.
2. **Alternating Constant-Depth Multi-`k`-ic Circuits (`MultiKicAC0Circuit`):**
   - Defines unbounded-fan-in alternating `Σ`/`Π` DAGs tracking `varsVec`, `depth`, and
     `prodDepth`, and proves a zero-overhead embedding from `1`-ic (`IsMultiKic 1`) circuits into
     `PNP.ConstDepthMultilinearCircuitCore.MultilinAC0Circuit`.
3. **General DAG Binarization & Right-Heavy Orientation (`[KOS19-E2]`, `[KOS19-E6]`):**
   - Defines unbounded-fan-in `UnboundedDAG F n` circuits, binarizes them into binary `ArithDAG`s
     in `≤ 2 * C.wireSize` gates while preserving well-formedness, formal polynomial `toMvPoly`,
     syntactic `Var` vectors, and multi-`k`-icity (`binarizeUnboundedDAG_spec`), and orients
     multiplication gates right-heavy (`|Var(l)| ≤ |Var(r)|`, `orientRightHeavy_spec`).
-/

set_option autoImplicit false

namespace PNP.KOS19EdgeFrontierBase

open scoped BigOperators
open PNP.AlgebraicNaturalProofsCore
open PNP.MultilinearFormulaAndLogProdCore
open PNP.ConstDepthMultilinearCircuitCore

/-! ## Section 1: Syntactic Variable Vectors & Polynomial Support Bounds -/

/-- Total syntactic variable weight `|v| = ∑ i : Fin n, v i` of a degree vector `v : Fin n → Nat`. -/
def varCard {n : Nat} (v : Fin n → Nat) : Nat :=
  ∑ i : Fin n, v i

/-- Coordinatewise order `v ≤ w` on syntactic variable vectors `Fin n → Nat`. -/
def varLe {n : Nat} (v w : Fin n → Nat) : Prop :=
  ∀ i : Fin n, v i ≤ w i

/-- Coordinatewise addition `v + w` on syntactic variable vectors `Fin n → Nat`. -/
def varAdd {n : Nat} (v w : Fin n → Nat) : Fin n → Nat :=
  fun i => v i + w i

/-- Coordinatewise maximum `max v w` on syntactic variable vectors `Fin n → Nat`. -/
def varMax {n : Nat} (v w : Fin n → Nat) : Fin n → Nat :=
  fun i => max (v i) (w i)

/-- Unit syntactic variable vector `e_j` assigning `1` to coordinate `j` and `0` elsewhere. -/
def varSingle {n : Nat} (j : Fin n) : Fin n → Nat :=
  fun i => if i = j then 1 else 0

/-- Multi-`k`-ic coordinate bound: every variable has syntactic degree at most `k`. -/
def IsMultiKicVec {n : Nat} (k : Nat) (v : Fin n → Nat) : Prop :=
  ∀ i : Fin n, v i ≤ k

/-- `varCard` of the zero vector is `0`. -/
@[simp] theorem varCard_zero (n : Nat) : varCard (fun _ : Fin n => 0) = 0 := by
  simp [varCard]

/-- `varCard` of a unit vector `varSingle j` is `1`. -/
@[simp] theorem varCard_single {n : Nat} (j : Fin n) : varCard (varSingle j) = 1 := by
  classical
  unfold varCard varSingle
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [hi]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- `varCard` is additive under `varAdd`. -/
theorem varCard_add {n : Nat} (v w : Fin n → Nat) :
    varCard (varAdd v w) = varCard v + varCard w := by
  simp [varCard, varAdd, Finset.sum_add_distrib]

/-- `varCard` is monotone under `varLe`. -/
theorem varCard_le_of_varLe {n : Nat} {v w : Fin n → Nat} (h : varLe v w) :
    varCard v ≤ varCard w :=
  Finset.sum_le_sum fun i _ => h i

/-- `varCard (varMax v w)` is bounded by `varCard v + varCard w`. -/
theorem varCard_max_le_add {n : Nat} (v w : Fin n → Nat) :
    varCard (varMax v w) ≤ varCard v + varCard w := by
  rw [← varCard_add]
  exact varCard_le_of_varLe fun _ => Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩

/-- `varCard (varMax v w)` dominates both `varCard v` and `varCard w`. -/
theorem varCard_le_max {n : Nat} (v w : Fin n → Nat) :
    varCard v ≤ varCard (varMax v w) ∧ varCard w ≤ varCard (varMax v w) :=
  ⟨varCard_le_of_varLe fun _ => le_max_left _ _,
   varCard_le_of_varLe fun _ => le_max_right _ _⟩

/-- Every multi-`k`-ic vector on `n` variables satisfies `varCard v ≤ k * n`. -/
theorem varCard_le_of_isMultiKicVec {n k : Nat} {v : Fin n → Nat} (hk : IsMultiKicVec k v) :
    varCard v ≤ k * n := by
  calc varCard v = ∑ i : Fin n, v i := rfl
    _ ≤ ∑ _i : Fin n, k := Finset.sum_le_sum fun i _ => hk i
    _ = n * k := by simp
    _ = k * n := Nat.mul_comm n k

/-- `varLe` is reflexive. -/
theorem varLe_refl {n : Nat} (v : Fin n → Nat) : varLe v v := fun _ => Nat.le_refl _

/-- `varLe` is transitive. -/
theorem varLe_trans {n : Nat} {u v w : Fin n → Nat} (h1 : varLe u v) (h2 : varLe v w) :
    varLe u w := fun i => (h1 i).trans (h2 i)

/-- Monomial exponent support bound: every monomial in `P.support` has coordinatewise exponent
at most `v`. -/
def PolyDegLeVec {R : Type} [CommSemiring R] {n : Nat}
    (P : MvPolynomial (Fin n) R) (v : Fin n → Nat) : Prop :=
  ∀ μ ∈ P.support, ∀ i : Fin n, μ i ≤ v i

/-- `PolyDegLeVec` is monotone under `varLe`. -/
theorem polyDegLeVec_mono {R : Type} [CommSemiring R] {n : Nat}
    {P : MvPolynomial (Fin n) R} {v w : Fin n → Nat}
    (hvw : varLe v w) (hP : PolyDegLeVec P v) : PolyDegLeVec P w :=
  fun μ hμ i => (hP μ hμ i).trans (hvw i)

/-- Constant polynomials satisfy `PolyDegLeVec` for any `v`. -/
theorem polyDegLeVec_C {R : Type} [CommSemiring R] {n : Nat} (c : R) (v : Fin n → Nat) :
    PolyDegLeVec (MvPolynomial.C c : MvPolynomial (Fin n) R) v := by
  intro μ hμ i
  have hc : (MvPolynomial.C c : MvPolynomial (Fin n) R).coeff μ ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hμ
  rw [MvPolynomial.coeff_C] at hc
  by_cases h0 : μ = 0
  · subst h0; simp
  · exact absurd (by simp [Ne.symm h0]) hc

/-- Variable `X j` satisfies `PolyDegLeVec` for `varSingle j`. -/
theorem polyDegLeVec_X {R : Type} [CommSemiring R] {n : Nat} (j : Fin n) :
    PolyDegLeVec (MvPolynomial.X j : MvPolynomial (Fin n) R) (varSingle j) := by
  intro μ hμ i
  have hc : (MvPolynomial.X j : MvPolynomial (Fin n) R).coeff μ ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hμ
  rw [MvPolynomial.X, MvPolynomial.coeff_monomial] at hc
  have hms : Finsupp.single j 1 = μ := by
    by_contra hne
    exact hc (by simp [hne])
  subst hms
  by_cases hij : i = j
  · subst hij; simp [varSingle]
  · simp [varSingle, hij]

/-- `PolyDegLeVec` is closed under addition with coordinatewise maximum. -/
theorem polyDegLeVec_add {R : Type} [CommSemiring R] {n : Nat}
    {P Q : MvPolynomial (Fin n) R} {v w : Fin n → Nat}
    (hP : PolyDegLeVec P v) (hQ : PolyDegLeVec Q w) :
    PolyDegLeVec (P + Q) (varMax v w) := by
  classical
  intro μ hμ i
  rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with h1 | h2
  · exact (hP μ h1 i).trans (le_max_left _ _)
  · exact (hQ μ h2 i).trans (le_max_right _ _)

/-- `PolyDegLeVec` is closed under multiplication with coordinatewise sum. -/
theorem polyDegLeVec_mul {R : Type} [CommSemiring R] {n : Nat}
    {P Q : MvPolynomial (Fin n) R} {v w : Fin n → Nat}
    (hP : PolyDegLeVec P v) (hQ : PolyDegLeVec Q w) :
    PolyDegLeVec (P * Q) (varAdd v w) := by
  classical
  intro μ hμ i
  have hc : (P * Q).coeff μ ≠ 0 := MvPolynomial.mem_support_iff.mp hμ
  rw [MvPolynomial.coeff_mul] at hc
  obtain ⟨⟨a, b⟩, hab, hprod⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
  have ha : P.coeff a ≠ 0 := fun h0 => hprod (by simp [h0])
  have hb : Q.coeff b ≠ 0 := fun h0 => hprod (by simp [h0])
  have hsum : a + b = μ := Finset.mem_antidiagonal.mp hab
  rw [← hsum, Finsupp.add_apply]
  exact Nat.add_le_add (hP a (MvPolynomial.mem_support_iff.mpr ha) i)
    (hQ b (MvPolynomial.mem_support_iff.mpr hb) i)

/-- `PolyDegLeVec` is closed under scalar multiplication. -/
theorem polyDegLeVec_smul {R : Type} [CommSemiring R] {n : Nat}
    (c : R) {P : MvPolynomial (Fin n) R} {v : Fin n → Nat} (hP : PolyDegLeVec P v) :
    PolyDegLeVec (MvPolynomial.C c * P) v := by
  have h := polyDegLeVec_mul (polyDegLeVec_C c (fun _ => 0)) hP
  refine polyDegLeVec_mono (fun i => by simp [varAdd]) h

/-- `PolyDegLeVec` is closed under list sums. -/
theorem polyDegLeVec_list_sum {R : Type} [CommSemiring R] {n : Nat} {α : Type}
    (f : α → MvPolynomial (Fin n) R) (v : Fin n → Nat)
    (xs : List α) (hxs : ∀ x ∈ xs, PolyDegLeVec (f x) v) :
    PolyDegLeVec (xs.map f).sum v := by
  induction xs with
  | nil => intro μ hμ; simp at hμ
  | cons x tl ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := polyDegLeVec_add (hxs x List.mem_cons_self)
        (ih fun y hy => hxs y (List.mem_cons_of_mem x hy))
      exact polyDegLeVec_mono (fun i => by simp [varMax]) h1

/-- `PolyDegLeVec` is closed under list products with coordinatewise summed degree vectors. -/
theorem polyDegLeVec_list_prod {R : Type} [CommSemiring R] {n : Nat} {α : Type}
    (f : α → MvPolynomial (Fin n) R) (deg : α → (Fin n → Nat)) :
    ∀ (xs : List α), (∀ x ∈ xs, PolyDegLeVec (f x) (deg x)) →
      PolyDegLeVec (xs.map f).prod (fun i => (xs.map fun x => deg x i).sum)
  | [], _ => by simpa using polyDegLeVec_C (R := R) 1 (fun _ => 0)
  | x :: tl, hxs => by
      simp only [List.map_cons, List.prod_cons, List.sum_cons]
      exact polyDegLeVec_mul (hxs x List.mem_cons_self)
        (polyDegLeVec_list_prod f deg tl fun y hy => hxs y (List.mem_cons_of_mem x hy))

/-! ## Section 2: Alternating Multi-`k`-ic Constant-Depth Circuits (`MultiKicAC0Circuit`) -/

/-- **Alternating Constant-Depth Multi-`k`-ic Circuit (`MultiKicAC0Circuit R n`):**
unbounded-fan-in alternating `Σ`/`Π` DAG over commutative semiring `R` on `n` variables,
tracking per-gate syntactic degree vectors `varsVec`, acyclic `depth`, and `prodDepth`. When
`IsMultiKic 1`, it embeds with zero size overhead into `MultilinAC0Circuit R n`. -/
structure MultiKicAC0Circuit (R : Type) [CommSemiring R] (n : Nat) where
  -- Number of gates in the DAG.
  numGates : Nat
  -- Gate specification for each node `g : Fin numGates`.
  gates : Fin numGates → AC0Gate R n numGates
  -- Designated output gate.
  output : Fin numGates
  -- Per-gate syntactic variable degree vector `Var(g) : Fin n → Nat`.
  varsVec : Fin numGates → (Fin n → Nat)
  -- Acyclic depth annotation.
  depth : Fin numGates → Nat
  -- Product-depth annotation (`Π` layers).
  prodDepth : Fin numGates → Nat
  -- Structural, acyclicity, alternation, and syntactic multi-`k`-ic degree invariants.
  valid : ∀ g : Fin numGates, match gates g with
    | .const _ => varsVec g = fun _ => 0
    | .var i => varsVec g = varSingle i
    | .sum ts =>
        (∀ p ∈ ts,
          depth p.2 < depth g ∧
          prodDepth p.2 ≤ prodDepth g ∧
          varLe (varsVec p.2) (varsVec g) ∧
          (gates p.2).isSum = false)
    | .prod _ fs =>
        1 ≤ prodDepth g ∧
        (∀ u ∈ fs, depth u < depth g ∧ prodDepth u + 1 ≤ prodDepth g) ∧
        varLe (fun i => (fs.map fun u => varsVec u i).sum) (varsVec g)

/-- Total wire-plus-gate size `∑ g, (1 + (gates g).fanIn)` of a `MultiKicAC0Circuit`. -/
def MultiKicAC0Circuit.size {R : Type} [CommSemiring R] {n : Nat}
    (C : MultiKicAC0Circuit R n) : Nat :=
  ∑ g : Fin C.numGates, (1 + (C.gates g).fanIn)

/-- Every gate's fan-in is bounded by `C.size`, and `1 ≤ C.size`. -/
theorem MultiKicAC0Circuit.fanIn_le_size {R : Type} [CommSemiring R] {n : Nat}
    (C : MultiKicAC0Circuit R n) (g : Fin C.numGates) :
    (C.gates g).fanIn ≤ C.size ∧ 1 ≤ C.size := by
  have hsingle : 1 + (C.gates g).fanIn ≤ C.size :=
    Finset.single_le_sum (f := fun x : Fin C.numGates => 1 + (C.gates x).fanIn)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ g)
  exact ⟨by omega, by omega⟩

/-- Syntactic multi-`k`-icity predicate on a `MultiKicAC0Circuit`. -/
def MultiKicAC0Circuit.IsMultiKic {R : Type} [CommSemiring R] {n : Nat}
    (C : MultiKicAC0Circuit R n) (k : Nat) : Prop :=
  ∀ g : Fin C.numGates, IsMultiKicVec k (C.varsVec g)

/-- Evaluate gate `g` of `C : MultiKicAC0Circuit R n` recursively on `C.depth g`. -/
noncomputable def MultiKicAC0Circuit.evalGate {R : Type} [CommSemiring R] {n : Nat}
    (C : MultiKicAC0Circuit R n) (g : Fin C.numGates) : MvPolynomial (Fin n) R :=
  match hg : C.gates g with
  | .const c => MvPolynomial.C c
  | .var i => MvPolynomial.X i
  | .sum ts =>
      (ts.attach.map fun ⟨p, hp⟩ =>
        have hlt : C.depth p.2 < C.depth g := by
          have hv := C.valid g; rw [hg] at hv; exact (hv p hp).1
        MvPolynomial.C p.1 * C.evalGate p.2).sum
  | .prod c fs =>
      MvPolynomial.C c *
        (fs.attach.map fun ⟨u, hu⟩ =>
          have hlt : C.depth u < C.depth g := by
            have hv := C.valid g; rw [hg] at hv; exact (hv.2.1 u hu).1
          C.evalGate u).prod
termination_by C.depth g

/-- Output polynomial `C.evalGate C.output` of `C : MultiKicAC0Circuit R n`. -/
noncomputable def MultiKicAC0Circuit.eval {R : Type} [CommSemiring R] {n : Nat}
    (C : MultiKicAC0Circuit R n) : MvPolynomial (Fin n) R :=
  C.evalGate C.output

/-- Unfolding lemma for `MultiKicAC0Circuit.evalGate` on a `.const` gate. -/
theorem MultiKicAC0Circuit.evalGate_const {R : Type} [CommSemiring R] {n : Nat}
    (C : MultiKicAC0Circuit R n) {g : Fin C.numGates} {c : R} (hg : C.gates g = .const c) :
    C.evalGate g = MvPolynomial.C c := by
  rw [MultiKicAC0Circuit.evalGate]
  split
  · rename_i c' hc; rw [hg] at hc; cases hc; rfl
  · rename_i i hi; rw [hg] at hi; cases hi
  · rename_i ts hts; rw [hg] at hts; cases hts
  · rename_i c' fs hfs; rw [hg] at hfs; cases hfs

/-- Unfolding lemma for `MultiKicAC0Circuit.evalGate` on a `.var` gate. -/
theorem MultiKicAC0Circuit.evalGate_var {R : Type} [CommSemiring R] {n : Nat}
    (C : MultiKicAC0Circuit R n) {g : Fin C.numGates} {i : Fin n} (hg : C.gates g = .var i) :
    C.evalGate g = MvPolynomial.X i := by
  rw [MultiKicAC0Circuit.evalGate]
  split
  · rename_i c hc; rw [hg] at hc; cases hc
  · rename_i i' hi; rw [hg] at hi; cases hi; rfl
  · rename_i ts hts; rw [hg] at hts; cases hts
  · rename_i c fs hfs; rw [hg] at hfs; cases hfs

/-- Unfolding lemma for `MultiKicAC0Circuit.evalGate` on a `.sum` gate. -/
theorem MultiKicAC0Circuit.evalGate_sum {R : Type} [CommSemiring R] {n : Nat}
    (C : MultiKicAC0Circuit R n) {g : Fin C.numGates} {ts : List (R × Fin C.numGates)}
    (hg : C.gates g = .sum ts) :
    C.evalGate g = (ts.map fun p => MvPolynomial.C p.1 * C.evalGate p.2).sum := by
  rw [MultiKicAC0Circuit.evalGate]
  split
  · rename_i c hc; rw [hg] at hc; cases hc
  · rename_i i hi; rw [hg] at hi; cases hi
  · rename_i ts' hts; rw [hg] at hts; cases hts
    congr 1; rw [List.map_attach_eq_pmap]; simp [List.pmap_eq_map]
  · rename_i c fs hfs; rw [hg] at hfs; cases hfs

/-- Unfolding lemma for `MultiKicAC0Circuit.evalGate` on a `.prod` gate. -/
theorem MultiKicAC0Circuit.evalGate_prod {R : Type} [CommSemiring R] {n : Nat}
    (C : MultiKicAC0Circuit R n) {g : Fin C.numGates} {c : R} {fs : List (Fin C.numGates)}
    (hg : C.gates g = .prod c fs) :
    C.evalGate g = MvPolynomial.C c * (fs.map C.evalGate).prod := by
  rw [MultiKicAC0Circuit.evalGate]
  split
  · rename_i c' hc; rw [hg] at hc; cases hc
  · rename_i i hi; rw [hg] at hi; cases hi
  · rename_i ts hts; rw [hg] at hts; cases hts
  · rename_i c' fs' hfs; rw [hg] at hfs; cases hfs
    congr 2; rw [List.map_attach_eq_pmap]; simp [List.pmap_eq_map]

/-- Every gate `g` of `MultiKicAC0Circuit` computes a polynomial satisfying `PolyDegLeVec`
against `C.varsVec g`. -/
theorem MultiKicAC0Circuit.evalGate_polyDegLeVec {R : Type} [CommSemiring R] {n : Nat}
    (C : MultiKicAC0Circuit R n) :
    ∀ g : Fin C.numGates, PolyDegLeVec (C.evalGate g) (C.varsVec g) := by
  intro g
  suffices h : ∀ d (u : Fin C.numGates), C.depth u ≤ d → PolyDegLeVec (C.evalGate u) (C.varsVec u) from
    h (C.depth g) g (Nat.le_refl _)
  intro d
  induction d with
  | zero =>
      intro u hdu
      have hv := C.valid u
      cases hg : C.gates u with
      | const c => rw [C.evalGate_const hg]; exact polyDegLeVec_C c _
      | var i =>
          rw [hg] at hv
          dsimp only at hv
          rw [C.evalGate_var hg, hv]; exact polyDegLeVec_X i
      | sum ts =>
          rw [C.evalGate_sum hg]; rw [hg] at hv; dsimp only at hv
          cases ts with
          | nil => simpa using polyDegLeVec_C (R := R) 0 _
          | cons p _ => have := (hv p List.mem_cons_self).1; omega
      | prod c fs =>
          rw [C.evalGate_prod hg]; rw [hg] at hv; dsimp only at hv
          cases fs with
          | nil => simpa using polyDegLeVec_C c _
          | cons w _ => have := (hv.2.1 w List.mem_cons_self).1; omega
  | succ d ih =>
      intro u hdu
      have hv := C.valid u
      cases hg : C.gates u with
      | const c => rw [C.evalGate_const hg]; exact polyDegLeVec_C c _
      | var i =>
          rw [hg] at hv
          dsimp only at hv
          rw [C.evalGate_var hg, hv]; exact polyDegLeVec_X i
      | sum ts =>
          rw [C.evalGate_sum hg]; rw [hg] at hv; dsimp only at hv
          refine polyDegLeVec_list_sum _ _ ts fun p hp => ?_
          have hpv := hv p hp
          exact polyDegLeVec_smul p.1 (polyDegLeVec_mono hpv.2.2.1 (ih p.2 (by omega)))
      | prod c fs =>
          rw [C.evalGate_prod hg]; rw [hg] at hv; dsimp only at hv
          exact polyDegLeVec_smul c (polyDegLeVec_mono hv.2.2
            (polyDegLeVec_list_prod C.evalGate C.varsVec fs fun w hw =>
              ih w (by have := (hv.2.1 w hw).1; omega)))

private theorem list_sum_le_one_pairwise_disjoint {N n : Nat}
    (varsVec : Fin N → (Fin n → Nat)) (supportSet : Fin N → Finset (Fin n))
    (hsupp : ∀ u, supportSet u = Finset.univ.filter fun i : Fin n => varsVec u i ≠ 0) :
    ∀ (fs : List (Fin N)) (bound : Fin n → Nat),
      (∀ i : Fin n, bound i ≤ 1) →
      (∀ i : Fin n, (fs.map fun u => varsVec u i).sum ≤ bound i) →
      (fs.map supportSet).Pairwise Disjoint
  | [], _, _, _ => List.Pairwise.nil
  | u :: tl, bound, hb1, hsum => by
      refine List.pairwise_cons.mpr ⟨?_, ?_⟩
      · intro S hS
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hS
        rw [Finset.disjoint_left]
        intro i hiu hiw
        rw [hsupp] at hiu hiw
        have h1 : 1 ≤ varsVec u i := Nat.pos_of_ne_zero (Finset.mem_filter.mp hiu).2
        have h2 : 1 ≤ varsVec w i := Nat.pos_of_ne_zero (Finset.mem_filter.mp hiw).2
        have hle_tl : varsVec w i ≤ (tl.map fun x => varsVec x i).sum :=
          List.single_le_sum (fun x _ => Nat.zero_le _) (varsVec w i) (List.mem_map.mpr ⟨w, hw, rfl⟩)
        have hbi := hsum i
        simp only [List.map_cons, List.sum_cons] at hbi
        have hbi1 := hb1 i
        omega
      · exact list_sum_le_one_pairwise_disjoint varsVec supportSet hsupp tl bound hb1 fun i =>
          (Nat.le_add_left _ (varsVec u i)).trans (by simpa [List.map_cons, List.sum_cons] using hsum i)

/-- **Zero-Overhead `1`-ic Bridge to `MultilinAC0Circuit` (`MultiKicAC0Circuit.toMultilinAC0Circuit`):**
every syntactically `1`-ic (`IsMultiKic 1`) alternating circuit converts directly into a
`PNP.ConstDepthMultilinearCircuitCore.MultilinAC0Circuit` with identical gates, depth, product
depth, size, and formal polynomial. -/
noncomputable def MultiKicAC0Circuit.toMultilinAC0Circuit {R : Type} [CommSemiring R] {n : Nat}
    (C : MultiKicAC0Circuit R n) (h1 : C.IsMultiKic 1) :
    MultilinAC0Circuit R n where
  numGates := C.numGates
  gates := C.gates
  output := C.output
  vars g := Finset.univ.filter fun i : Fin n => C.varsVec g i ≠ 0
  depth := C.depth
  prodDepth := C.prodDepth
  valid g := by
    have hv := C.valid g
    cases hg : C.gates g with
    | const c => rw [hg] at hv; ext i; simp [hv]
    | var i => rw [hg] at hv; ext j; simp [hv, varSingle]
    | sum ts =>
        rw [hg] at hv; dsimp only at hv
        intro p hp
        have hpv := hv p hp
        refine ⟨hpv.1, hpv.2.1, ?_, hpv.2.2.2⟩
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have := hpv.2.2.1 j; omega
    | prod c fs =>
        rw [hg] at hv; dsimp only at hv
        refine ⟨hv.1, ?_, fun u hu => ?_⟩
        · exact list_sum_le_one_pairwise_disjoint C.varsVec
            (fun u => Finset.univ.filter fun i : Fin n => C.varsVec u i ≠ 0)
            (fun _ => rfl) fs (C.varsVec g) (h1 g) hv.2.2
        · have huv := hv.2.1 u hu
          refine ⟨huv.1, huv.2, fun j hj => ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          have hsum : (fs.map fun x => C.varsVec x j).sum ≤ C.varsVec g j := hv.2.2 j
          have hle : C.varsVec u j ≤ (fs.map fun x => C.varsVec x j).sum :=
            List.single_le_sum (fun _ _ => Nat.zero_le _) (C.varsVec u j)
              (List.mem_map.mpr ⟨u, hu, rfl⟩)
          omega

/-- Exact size and polynomial preservation for `MultiKicAC0Circuit.toMultilinAC0Circuit`. -/
theorem MultiKicAC0Circuit.toMultilinAC0Circuit_spec {R : Type} [CommSemiring R] {n : Nat}
    (C : MultiKicAC0Circuit R n) (h1 : C.IsMultiKic 1) :
    (C.toMultilinAC0Circuit h1).size = C.size ∧
    (C.toMultilinAC0Circuit h1).prodDepth (C.toMultilinAC0Circuit h1).output =
      C.prodDepth C.output ∧
    (C.toMultilinAC0Circuit h1).eval = C.eval := by
  refine ⟨rfl, rfl, ?_⟩
  let M : MultilinAC0Circuit R n := C.toMultilinAC0Circuit h1
  change M.eval = C.eval
  suffices h : ∀ d (g : Fin C.numGates), C.depth g ≤ d → M.evalGate g = C.evalGate g from
    h (C.depth C.output) C.output (Nat.le_refl _)
  intro d
  induction d with
  | zero =>
      intro g hdg
      have hv := C.valid g
      cases hg : C.gates g with
      | const c =>
          have hmg : M.gates g = .const c := hg
          rw [MultilinAC0Circuit.evalGate_const M hmg, MultiKicAC0Circuit.evalGate_const C hg]
      | var i =>
          have hmg : M.gates g = .var i := hg
          rw [MultilinAC0Circuit.evalGate_var M hmg, MultiKicAC0Circuit.evalGate_var C hg]
      | sum ts =>
          rw [hg] at hv; dsimp only at hv
          cases ts with
          | nil =>
              have hmg : M.gates g = .sum [] := hg
              rw [MultilinAC0Circuit.evalGate_sum M hmg, MultiKicAC0Circuit.evalGate_sum C hg]
              simp
          | cons p _ => have := (hv p List.mem_cons_self).1; omega
      | prod c fs =>
          rw [hg] at hv; dsimp only at hv
          cases fs with
          | nil =>
              have hmg : M.gates g = .prod c [] := hg
              rw [MultilinAC0Circuit.evalGate_prod M hmg, MultiKicAC0Circuit.evalGate_prod C hg]
              simp
          | cons w _ => have := (hv.2.1 w List.mem_cons_self).1; omega
  | succ d ih =>
      intro g hdg
      have hv := C.valid g
      cases hg : C.gates g with
      | const c =>
          have hmg : M.gates g = .const c := hg
          rw [MultilinAC0Circuit.evalGate_const M hmg, MultiKicAC0Circuit.evalGate_const C hg]
      | var i =>
          have hmg : M.gates g = .var i := hg
          rw [MultilinAC0Circuit.evalGate_var M hmg, MultiKicAC0Circuit.evalGate_var C hg]
      | sum ts =>
          have hmg : M.gates g = .sum ts := hg
          rw [MultilinAC0Circuit.evalGate_sum M hmg, MultiKicAC0Circuit.evalGate_sum C hg]
          rw [hg] at hv; dsimp only at hv
          congr 1; refine List.map_congr_left fun p hp => ?_
          rw [ih p.2 (by have := (hv p hp).1; omega)]
      | prod c fs =>
          have hmg : M.gates g = .prod c fs := hg
          rw [MultilinAC0Circuit.evalGate_prod M hmg, MultiKicAC0Circuit.evalGate_prod C hg]
          rw [hg] at hv; dsimp only at hv
          congr 2; refine List.map_congr_left fun w hw => ?_
          rw [ih w (by have := (hv.2.1 w hw).1; omega)]

/-! ## Section 3: Unbounded-Fan-In DAGs, Binarization, & Right-Heavy Orientation -/

/-- Gate of an unbounded-fan-in algebraic DAG (`UnboundedDAG F n`). -/
inductive UnboundedGate (F : Type) (n : Nat) where
  | const : F → UnboundedGate F n
  | var   : Fin n → UnboundedGate F n
  | add   : List Nat → UnboundedGate F n
  | mul   : List Nat → UnboundedGate F n

/-- Input fan-in (number of incoming wires) of an `UnboundedGate`. -/
def UnboundedGate.fanIn {F : Type} {n : Nat} : UnboundedGate F n → Nat
  | .const _ => 0
  | .var _   => 0
  | .add us  => us.length
  | .mul us  => us.length

/-- Acyclicity check for an `UnboundedGate` at index `idx`. -/
def UnboundedGate.valid {F : Type} {n : Nat} (idx : Nat) : UnboundedGate F n → Bool
  | .const _ => true
  | .var _   => true
  | .add us  => us.all fun u => decide (u < idx)
  | .mul us  => us.all fun u => decide (u < idx)

/-- Unbounded-fan-in directed acyclic algebraic circuit (`UnboundedDAG F n`). -/
structure UnboundedDAG (F : Type) (n : Nat) where
  gates  : List (UnboundedGate F n)
  output : Nat

/-- Acyclicity validity from index `idx` on a list of `UnboundedGate`s. -/
def UnboundedDAG.gatesValidFrom {F : Type} {n : Nat} : Nat → List (UnboundedGate F n) → Bool
  | _, [] => true
  | idx, g :: gs => g.valid idx && UnboundedDAG.gatesValidFrom (idx + 1) gs

/-- Well-formedness of an `UnboundedDAG F n`. -/
def UnboundedDAG.WellFormed {F : Type} {n : Nat} (C : UnboundedDAG F n) : Prop :=
  UnboundedDAG.gatesValidFrom 0 C.gates = true ∧ C.output < C.gates.length

/-- Effective wire-plus-leaf size `∑ g, max 1 g.fanIn` of an `UnboundedDAG F n`. -/
def UnboundedDAG.wireSize {F : Type} {n : Nat} (C : UnboundedDAG F n) : Nat :=
  (C.gates.map fun g => max 1 g.fanIn).sum

/-- Sequential `Var` vector evaluation of `UnboundedDAG` wires. -/
def UnboundedDAG.varStep {F : Type} {n : Nat}
    (vs : List (Fin n → Nat)) : UnboundedGate F n → (Fin n → Nat)
  | .const _ => fun _ => 0
  | .var i   => varSingle i
  | .add us  => us.foldl (fun acc u => varMax acc (vs.getD u (fun _ => 0))) (fun _ => 0)
  | .mul us  => us.foldl (fun acc u => varAdd acc (vs.getD u (fun _ => 0))) (fun _ => 0)

/-- Sequentially compute `Var(g)` for every gate `g` in `gs`. -/
def UnboundedDAG.varWires {F : Type} {n : Nat}
    (gs : List (UnboundedGate F n)) : List (Fin n → Nat) :=
  gs.foldl (fun vs g => vs ++ [UnboundedDAG.varStep vs g]) []

/-- Sequentially compute formal polynomials for every gate in `gs`. -/
noncomputable def UnboundedDAG.polyStep {F : Type} [CommSemiring F] {n : Nat}
    (ps : List (MvPolynomial (Fin n) F)) : UnboundedGate F n → MvPolynomial (Fin n) F
  | .const c => MvPolynomial.C c
  | .var i   => MvPolynomial.X i
  | .add us  => (us.map fun u => ps.getD u 0).sum
  | .mul us  => (us.map fun u => ps.getD u 0).prod

/-- Sequentially compute formal polynomials of all gates in `gs`. -/
noncomputable def UnboundedDAG.polyWires {F : Type} [CommSemiring F] {n : Nat}
    (gs : List (UnboundedGate F n)) : List (MvPolynomial (Fin n) F) :=
  gs.foldl (fun ps g => ps ++ [UnboundedDAG.polyStep ps g]) []

/-- Output polynomial of an `UnboundedDAG F n`. -/
noncomputable def UnboundedDAG.toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (C : UnboundedDAG F n) : MvPolynomial (Fin n) F :=
  (UnboundedDAG.polyWires C.gates).getD C.output 0

/-- Syntactic multi-`k`-icity predicate on an `UnboundedDAG F n`. -/
def UnboundedDAG.IsMultiKic {F : Type} {n : Nat} (C : UnboundedDAG F n) (k : Nat) : Prop :=
  C.WellFormed ∧ ∀ v ∈ UnboundedDAG.varWires C.gates, IsMultiKicVec k v

/-- Sequential syntactic `Var` step for binary `ArithGate F n`. -/
def arithGateVarStep {F : Type} {n : Nat}
    (vs : List (Fin n → Nat)) : ArithGate F n → (Fin n → Nat)
  | .const _ => fun _ => 0
  | .var i   => varSingle i
  | .add u v => varMax (vs.getD u (fun _ => 0)) (vs.getD v (fun _ => 0))
  | .mul u v => varAdd (vs.getD u (fun _ => 0)) (vs.getD v (fun _ => 0))

/-- Sequentially compute `Var(g)` for all wires of an `ArithDAG F n`. -/
def arithDAGVarWires {F : Type} {n : Nat} (gs : List (ArithGate F n)) : List (Fin n → Nat) :=
  gs.foldl (fun vs g => vs ++ [arithGateVarStep vs g]) []

/-- Syntactic `Var(u)` vector of gate `u` in `C : ArithDAG F n`. -/
def arithDAGVar {F : Type} {n : Nat} (C : ArithDAG F n) (u : Nat) : Fin n → Nat :=
  (arithDAGVarWires C.gates).getD u (fun _ => 0)

/-- Syntactic multi-`k`-icity of a binary `ArithDAG F n`. -/
def ArithDAGIsMultiKic {F : Type} {n : Nat} (C : ArithDAG F n) (k : Nat) : Prop :=
  C.WellFormed ∧ ∀ v ∈ arithDAGVarWires C.gates, IsMultiKicVec k v

/-- Prefix-append decomposition `xs.take (k + 1) = xs.take k ++ [xs[k]]`. -/
theorem list_take_succ_getElem {α : Type} (xs : List α) {k : Nat} (hk : k < xs.length) :
    xs.take (k + 1) = xs.take k ++ [xs[k]] := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
      cases k with
      | zero => simp
      | succ k =>
          rw [List.take_succ_cons, ih (Nat.lt_of_succ_lt_succ hk)]
          rfl

/-- Length invariance for snoc-accumulating `List.foldl`. -/
theorem foldl_snoc_len_gen {α β : Type} (step : List β → α → β) :
    ∀ (gs : List α) (acc : List β),
      (gs.foldl (fun vs g => vs ++ [step vs g]) acc).length = acc.length + gs.length
  | [], acc => by simp
  | g :: gs, acc => by
      simp only [List.foldl_cons, foldl_snoc_len_gen step gs (acc ++ [step acc g]),
        List.length_append, List.length_cons, List.length_nil]
      omega

/-- Prefix extension existence for snoc-accumulating `List.foldl`. -/
theorem foldl_snoc_prefix_gen {α β : Type} (step : List β → α → β) :
    ∀ (gs : List α) (acc : List β),
      ∃ ext : List β, gs.foldl (fun vs g => vs ++ [step vs g]) acc = acc ++ ext
  | [], _ => ⟨[], by simp⟩
  | g :: gs, acc => by
      obtain ⟨ext, hext⟩ := foldl_snoc_prefix_gen step gs (acc ++ [step acc g])
      exact ⟨step acc g :: ext, by simpa [List.append_assoc] using hext⟩

/-- Prefix invariance at earlier indices for snoc-accumulating `List.foldl`. -/
theorem foldl_snoc_getD_prefix_gen {α β : Type} (step : List β → α → β) (d : β)
    (gs : List α) (acc : List β) {i : Nat} (hi : i < acc.length) :
    (gs.foldl (fun vs g => vs ++ [step vs g]) acc).getD i d = acc.getD i d := by
  obtain ⟨ext, hext⟩ := foldl_snoc_prefix_gen step gs acc
  rw [hext, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Length of `arithDAGVarWires gs` equals `gs.length`. -/
theorem arithDAGVarWires_length {F : Type} {n : Nat} (gs : List (ArithGate F n)) :
    (arithDAGVarWires gs).length = gs.length := by
  simpa [arithDAGVarWires] using foldl_snoc_len_gen (arithGateVarStep (F := F) (n := n)) gs []

/-- Extending `gs` preserves earlier entries of `arithDAGVarWires`. -/
theorem arithDAGVarWires_prefix_getD {F : Type} {n : Nat}
    (gs ext : List (ArithGate F n)) {i : Nat} (hi : i < gs.length) :
    (arithDAGVarWires (gs ++ ext)).getD i (fun _ => 0) =
      (arithDAGVarWires gs).getD i (fun _ => 0) := by
  unfold arithDAGVarWires
  rw [List.foldl_append]
  have hlen : (gs.foldl (fun vs g => vs ++ [arithGateVarStep vs g]) []).length = gs.length := by
    simpa [arithDAGVarWires] using arithDAGVarWires_length gs
  exact foldl_snoc_getD_prefix_gen (arithGateVarStep (F := F) (n := n)) (fun _ => 0) ext _ (by omega)

/-- Right-heavy orientation invariant for a binary `ArithDAG F n`: at every `.mul l r` gate,
`|Var(l)| ≤ |Var(r)|`. -/
def IsRightHeavy {F : Type} {n : Nat} (C : ArithDAG F n) : Prop :=
  ∀ w : Nat, (hw : w < C.gates.length) →
    ∀ l r : Nat, C.gates[w] = .mul l r →
      varCard (arithDAGVar C l) ≤ varCard (arithDAGVar C r)

/-- Orient a single `ArithGate` right-heavy given precomputed gate `Var` vectors. -/
def orientGateRightHeavy {F : Type} {n : Nat}
    (vs : List (Fin n → Nat)) : ArithGate F n → ArithGate F n
  | .mul l r =>
      if varCard (vs.getD r (fun _ => 0)) < varCard (vs.getD l (fun _ => 0))
      then .mul r l else .mul l r
  | g => g

/-- Orient every multiplication gate in `C : ArithDAG F n` right-heavy (`|Var(l)| ≤ |Var(r)|`),
preserving gate indices, well-formedness, `Var` vectors, multi-`k`-icity, and polynomial
semantics (`[KOS19-E2]`, `[KOS19-E6]`). -/
def orientRightHeavy {F : Type} {n : Nat} (C : ArithDAG F n) : ArithDAG F n :=
  let vs := arithDAGVarWires C.gates
  ⟨C.gates.map (orientGateRightHeavy vs), C.output⟩

private theorem arithDAG_gatesValidFrom_getElem {F : Type} {n : Nat} :
    ∀ (base : Nat) (gs : List (ArithGate F n)),
      ArithDAG.gatesValidFrom base gs = true →
      ∀ (idx : Nat) (hidx : idx < gs.length), gs[idx].valid (base + idx) = true
  | _, [], _, _, hidx => nomatch hidx
  | base, g :: gs, hval, 0, _ => by
      simp only [ArithDAG.gatesValidFrom, Bool.and_eq_true] at hval
      simpa using hval.1
  | base, g :: gs, hval, idx + 1, hidx => by
      simp only [ArithDAG.gatesValidFrom, Bool.and_eq_true] at hval
      have h := arithDAG_gatesValidFrom_getElem (base + 1) gs hval.2 idx (Nat.lt_of_succ_lt_succ hidx)
      have heq : base + 1 + idx = base + (idx + 1) := by omega
      rw [heq] at h
      simpa using h

/-- Extract single-gate acyclicity `gs[idx].valid idx = true` from `gatesValidFrom 0 gs = true`. -/
theorem arithDAG_gatesValidFrom_zero {F : Type} {n : Nat}
    (gs : List (ArithGate F n)) (hval : ArithDAG.gatesValidFrom 0 gs = true)
    {idx : Nat} (hidx : idx < gs.length) : gs[idx].valid idx = true := by
  simpa using arithDAG_gatesValidFrom_getElem 0 gs hval idx hidx

private theorem arithGate_valid_orient {F : Type} {n : Nat}
    (vs : List (Fin n → Nat)) (idx : Nat) (g : ArithGate F n)
    (hg : g.valid idx = true) : (orientGateRightHeavy vs g).valid idx = true := by
  cases g with
  | const _ | var _ | add _ _ => simpa [orientGateRightHeavy] using hg
  | mul l r =>
      simp only [orientGateRightHeavy]
      split_ifs
      · simp only [ArithGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hg ⊢
        exact ⟨hg.2, hg.1⟩
      · exact hg

private theorem orientRightHeavy_foldl_eq {F : Type} {n : Nat}
    (C : ArithDAG F n) :
    ∀ (k : Nat), k ≤ C.gates.length →
      arithDAGVarWires ((C.gates.take k).map (orientGateRightHeavy (arithDAGVarWires C.gates))) =
        arithDAGVarWires (C.gates.take k) := by
  intro k hk
  induction k with
  | zero => simp [arithDAGVarWires]
  | succ k ih =>
      have hk0 : k < C.gates.length := hk
      have htake : C.gates.take (k + 1) = C.gates.take k ++ [C.gates[k]] :=
        list_take_succ_getElem C.gates hk0
      rw [htake, List.map_append, List.map_singleton]
      unfold arithDAGVarWires
      rw [List.foldl_append, List.foldl_append]
      have ihk := ih (Nat.le_of_lt hk0)
      unfold arithDAGVarWires at ihk
      rw [ihk]
      simp only [List.foldl_cons, List.foldl_nil]
      congr 1; congr 1
      cases hg : C.gates[k] with
      | const _ | var _ | add _ _ => simp [orientGateRightHeavy]
      | mul l r =>
          simp only [orientGateRightHeavy]
          split_ifs
          · funext i; simp [arithGateVarStep, varAdd, Nat.add_comm]
          · rfl

private theorem orientRightHeavy_evalWires_eq {F : Type} [CommSemiring F] {n : Nat}
    (C : ArithDAG F n) :
    ∀ (k : Nat), k ≤ C.gates.length →
      ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
          ((C.gates.take k).map (orientGateRightHeavy (arithDAGVarWires C.gates))) =
        ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X
          (C.gates.take k) := by
  intro k hk
  induction k with
  | zero => simp [ArithDAG.evalWires]
  | succ k ih =>
      have hk0 : k < C.gates.length := hk
      have htake : C.gates.take (k + 1) = C.gates.take k ++ [C.gates[k]] :=
        list_take_succ_getElem C.gates hk0
      rw [htake, List.map_append, List.map_singleton]
      unfold ArithDAG.evalWires
      rw [List.foldl_append, List.foldl_append]
      have ihk := ih (Nat.le_of_lt hk0)
      unfold ArithDAG.evalWires at ihk
      rw [ihk]
      simp only [List.foldl_cons, List.foldl_nil]
      congr 1; congr 1
      cases hg : C.gates[k] with
      | const _ | var _ | add _ _ => simp [orientGateRightHeavy]
      | mul l r =>
          simp only [orientGateRightHeavy]
          split_ifs
          · simp only [ArithGate.evalStep, mul_comm]
          · rfl

/-- Specification of `orientRightHeavy`: preserves well-formedness, gate count, `Var` vectors,
multi-`k`-icity, and formal polynomial `toMvPoly`, while ensuring `IsRightHeavy`. -/
theorem orientRightHeavy_spec {F : Type} [CommSemiring F] {n : Nat}
    (C : ArithDAG F n) (hWF : C.WellFormed) :
    (orientRightHeavy C).WellFormed ∧
    (orientRightHeavy C).size = C.size ∧
    arithDAGVarWires (orientRightHeavy C).gates = arithDAGVarWires C.gates ∧
    (orientRightHeavy C).toMvPoly = C.toMvPoly ∧
    IsRightHeavy (orientRightHeavy C) := by
  have hvar : arithDAGVarWires (orientRightHeavy C).gates = arithDAGVarWires C.gates := by
    have h := orientRightHeavy_foldl_eq C C.gates.length (Nat.le_refl _)
    simpa [orientRightHeavy] using h
  have hev : (orientRightHeavy C).toMvPoly = C.toMvPoly := by
    have h := orientRightHeavy_evalWires_eq C C.gates.length (Nat.le_refl _)
    unfold ArithDAG.toMvPoly ArithDAG.evalRing orientRightHeavy
    dsimp only
    rw [List.take_length] at h
    rw [h]
  have hwf : (orientRightHeavy C).WellFormed := by
    refine ⟨?_, ?_⟩
    · have hbase : ∀ (idx : Nat) (gs : List (ArithGate F n)),
          ArithDAG.gatesValidFrom idx gs = true →
          ArithDAG.gatesValidFrom idx
            (gs.map (orientGateRightHeavy (arithDAGVarWires C.gates))) = true := by
        intro idx gs hgs
        induction gs generalizing idx with
        | nil => rfl
        | cons g tl ih =>
            simp only [ArithDAG.gatesValidFrom, Bool.and_eq_true, List.map_cons] at hgs ⊢
            exact ⟨arithGate_valid_orient _ idx g hgs.1, ih (idx + 1) hgs.2⟩
      exact hbase 0 C.gates hWF.1
    · simpa [orientRightHeavy] using hWF.2
  have hrh : IsRightHeavy (orientRightHeavy C) := by
    intro w hw l r hget
    have hw0 : w < C.gates.length := by simpa [orientRightHeavy] using hw
    simp only [orientRightHeavy, List.getElem_map] at hget
    have harith : arithDAGVar (orientRightHeavy C) = arithDAGVar C := by
      funext u; unfold arithDAGVar; rw [hvar]
    rw [harith]
    unfold arithDAGVar
    cases horig : C.gates[w] with
    | const _ | var _ | add _ _ =>
        rw [horig] at hget; simp [orientGateRightHeavy] at hget
    | mul l0 r0 =>
        rw [horig] at hget
        simp only [orientGateRightHeavy] at hget
        split_ifs at hget with hlt
        · cases hget; exact Nat.le_of_lt hlt
        · cases hget; exact Nat.le_of_not_lt hlt
  exact ⟨hwf, by simp [orientRightHeavy, ArithDAG.size], hvar, hev, hrh⟩

private def binarizeFold {F : Type} {n : Nat} (isMul : Bool)
    (gs : List (ArithGate F n)) : List Nat → Nat → List (ArithGate F n) × Nat
  | [], acc => (gs, acc)
  | u :: us, acc =>
      let idx := gs.length
      let g : ArithGate F n := if isMul then ArithGate.mul acc u else ArithGate.add acc u
      binarizeFold isMul (gs ++ [g]) us idx

private def binarizeGate {F : Type} [Zero F] [One F] {n : Nat}
    (idxMap : List Nat) (gs : List (ArithGate F n)) :
    UnboundedGate F n → List (ArithGate F n) × Nat
  | .const c => (gs ++ [.const c], gs.length)
  | .var i   => (gs ++ [.var i], gs.length)
  | .add us =>
      match us.map (fun u => idxMap.getD u 0) with
      | [] => (gs ++ [.const 0], gs.length)
      | [a] =>
          let z := gs.length
          let gs1 := gs ++ [.const 0]
          (gs1 ++ [.add z a], gs1.length)
      | a :: b :: rest =>
          let ab := gs.length
          binarizeFold false (gs ++ [.add a b]) rest ab
  | .mul us =>
      match us.map (fun u => idxMap.getD u 0) with
      | [] => (gs ++ [.const 1], gs.length)
      | [a] =>
          let o := gs.length
          let gs1 := gs ++ [.const 1]
          (gs1 ++ [.mul o a], gs1.length)
      | a :: b :: rest =>
          let ab := gs.length
          binarizeFold true (gs ++ [.mul a b]) rest ab

private def binarizeLoop {F : Type} [Zero F] [One F] {n : Nat} :
    List Nat → List (ArithGate F n) → List (UnboundedGate F n) → List (ArithGate F n) × List Nat
  | idxMap, gs, [] => (gs, idxMap)
  | idxMap, gs, g :: rest =>
      let (gs', out) := binarizeGate idxMap gs g
      binarizeLoop (idxMap ++ [out]) gs' rest

/-- Binarize an unbounded-fan-in `UnboundedDAG F n` into a binary `ArithDAG F n` (`[KOS19-E2]`). -/
def binarizeUnboundedDAG {F : Type} [Zero F] [One F] {n : Nat}
    (C : UnboundedDAG F n) : ArithDAG F n :=
  let (gs, idxMap) := binarizeLoop [] [] C.gates
  ⟨gs, idxMap.getD C.output 0⟩

private theorem binarizeFold_len {F : Type} {n : Nat} (isMul : Bool) :
    ∀ (gs : List (ArithGate F n)) (us : List Nat) (acc : Nat),
      (binarizeFold isMul gs us acc).1.length = gs.length + us.length
  | gs, [], _ => by simp [binarizeFold]
  | gs, u :: us, acc => by
      simp only [binarizeFold, binarizeFold_len isMul _ us gs.length,
        List.length_append, List.length_cons, List.length_nil]
      omega

private theorem binarizeGate_len_le {F : Type} [Zero F] [One F] {n : Nat}
    (idxMap : List Nat) (gs : List (ArithGate F n)) (g : UnboundedGate F n) :
    (binarizeGate idxMap gs g).1.length ≤ gs.length + 2 * max 1 g.fanIn := by
  cases g with
  | const c => simp [binarizeGate, UnboundedGate.fanIn]
  | var i => simp [binarizeGate, UnboundedGate.fanIn]
  | add us =>
      simp only [binarizeGate, UnboundedGate.fanIn]
      cases hm : us.map (fun u => idxMap.getD u 0) with
      | nil => simp; omega
      | cons a tl =>
          cases tl with
          | nil =>
              have hlen : us.length = 1 := by simpa using congrArg List.length hm
              simp [hlen]
          | cons b rest =>
              have hlen : us.length = rest.length + 2 := by
                have := congrArg List.length hm
                simp only [List.length_map, List.length_cons] at this
                omega
              rw [binarizeFold_len]
              simp only [List.length_append, List.length_singleton]
              omega
  | mul us =>
      simp only [binarizeGate, UnboundedGate.fanIn]
      cases hm : us.map (fun u => idxMap.getD u 0) with
      | nil => simp; omega
      | cons a tl =>
          cases tl with
          | nil =>
              have hlen : us.length = 1 := by simpa using congrArg List.length hm
              simp [hlen]
          | cons b rest =>
              have hlen : us.length = rest.length + 2 := by
                have := congrArg List.length hm
                simp only [List.length_map, List.length_cons] at this
                omega
              rw [binarizeFold_len]
              simp only [List.length_append, List.length_singleton]
              omega

private theorem binarizeLoop_len_le {F : Type} [Zero F] [One F] {n : Nat} :
    ∀ (idxMap : List Nat) (gs : List (ArithGate F n)) (ug : List (UnboundedGate F n)),
      (binarizeLoop idxMap gs ug).1.length ≤
        gs.length + 2 * (ug.map fun g => max 1 g.fanIn).sum
  | _, gs, [] => by simp [binarizeLoop]
  | idxMap, gs, g :: rest => by
      simp only [binarizeLoop, List.map_cons, List.sum_cons]
      have h1 := binarizeGate_len_le idxMap gs g
      have h2 := binarizeLoop_len_le (idxMap ++ [(binarizeGate idxMap gs g).2])
        (binarizeGate idxMap gs g).1 rest
      omega

/-- Size bound for `binarizeUnboundedDAG`: at most `2 * C.wireSize` binary gates (`[KOS19-E2]`). -/
theorem binarizeUnboundedDAG_size_le {F : Type} [Zero F] [One F] {n : Nat}
    (C : UnboundedDAG F n) :
    (binarizeUnboundedDAG C).size ≤ 2 * C.wireSize := by
  unfold binarizeUnboundedDAG ArithDAG.size UnboundedDAG.wireSize
  simpa using binarizeLoop_len_le [] [] C.gates

private theorem evalWires_snoc_self {F R : Type} [CommSemiring R] {n : Nat}
    (φ : F → R) (x : Fin n → R) (gs : List (ArithGate F n)) (g : ArithGate F n) :
    (ArithDAG.evalWires φ x (gs ++ [g])).getD gs.length 0 =
      g.evalStep φ x (ArithDAG.evalWires φ x gs) := by
  unfold ArithDAG.evalWires
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hlen : (gs.foldl (fun vals g => vals ++ [g.evalStep φ x vals]) ([] : List R)).length = gs.length := by
    simpa [ArithDAG.evalWires] using ArithDAG.evalWires_length φ x gs
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  simp

private theorem evalWires_prefix_getD {F R : Type} [CommSemiring R] {n : Nat}
    (φ : F → R) (x : Fin n → R) (gs ext : List (ArithGate F n)) {i : Nat} (hi : i < gs.length) :
    (ArithDAG.evalWires φ x (gs ++ ext)).getD i 0 =
      (ArithDAG.evalWires φ x gs).getD i 0 := by
  unfold ArithDAG.evalWires
  rw [List.foldl_append]
  have hlen : (gs.foldl (fun vals g => vals ++ [g.evalStep φ x vals]) ([] : List R)).length = gs.length := by
    simpa [ArithDAG.evalWires] using ArithDAG.evalWires_length φ x gs
  exact foldl_snoc_getD_prefix_gen (ArithGate.evalStep φ x) 0 ext _ (by omega)

private theorem arithDAGVarWires_snoc_self {F : Type} {n : Nat}
    (gs : List (ArithGate F n)) (g : ArithGate F n) :
    (arithDAGVarWires (gs ++ [g])).getD gs.length (fun _ => 0) =
      arithGateVarStep (arithDAGVarWires gs) g := by
  unfold arithDAGVarWires
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hlen : (gs.foldl (fun vs g => vs ++ [arithGateVarStep vs g]) []).length = gs.length := by
    simpa [arithDAGVarWires] using arithDAGVarWires_length gs
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  simp

private theorem varLe_foldl_max_step {α : Type} {n : Nat} (f : α → (Fin n → Nat)) :
    ∀ (xs : List α) (a : Fin n → Nat),
      varLe a (xs.foldl (fun acc x => varMax acc (f x)) a) ∧
      ∀ y ∈ xs, varLe (f y) (xs.foldl (fun acc x => varMax acc (f x)) a)
  | [], a => ⟨varLe_refl a, fun _ h => by simp at h⟩
  | x :: xs, a => by
      simp only [List.foldl_cons]
      obtain ⟨hacc, hmem⟩ := varLe_foldl_max_step f xs (varMax a (f x))
      refine ⟨varLe_trans (fun i => Nat.le_max_left _ _) hacc, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | htl
      · exact varLe_trans (fun i => Nat.le_max_right _ _) hacc
      · exact hmem y htl

private theorem varLe_foldl_add_step {α : Type} {n : Nat} (f : α → (Fin n → Nat)) :
    ∀ (xs : List α) (a : Fin n → Nat),
      varLe a (xs.foldl (fun acc x => varAdd acc (f x)) a)
  | [], a => varLe_refl a
  | x :: xs, a => by
      simp only [List.foldl_cons]
      exact varLe_trans (fun i => by simp [varAdd]) (varLe_foldl_add_step f xs (varAdd a (f x)))

private def combGate {F : Type} {n : Nat} (isMul : Bool) (a b : Nat) : ArithGate F n :=
  if isMul then .mul a b else .add a b

private def combConst {F : Type} [Zero F] [One F] (isMul : Bool) : F :=
  if isMul then 1 else 0

private def combPoly {R : Type} [CommSemiring R] (isMul : Bool) (a b : R) : R :=
  if isMul then a * b else a + b

private def combListPoly {R : Type} [CommSemiring R] (isMul : Bool) (xs : List R) : R :=
  if isMul then xs.prod else xs.sum

private def combVar {n : Nat} (isMul : Bool) (a b : Fin n → Nat) : Fin n → Nat :=
  if isMul then varAdd a b else varMax a b

private theorem varLe_foldl_combVar_step {α : Type} {n : Nat} (isMul : Bool)
    (f : α → (Fin n → Nat)) (xs : List α) (a : Fin n → Nat) :
    varLe a (xs.foldl (fun acc x => combVar isMul acc (f x)) a) := by
  cases isMul
  · exact (varLe_foldl_max_step f xs a).1
  · exact varLe_foldl_add_step f xs a

private theorem foldl_combVar_congr {n : Nat} (isMul : Bool) (f₁ f₂ : Nat → (Fin n → Nat)) :
    ∀ (us : List Nat) (a : Fin n → Nat), (∀ u ∈ us, f₁ u = f₂ u) →
      us.foldl (fun v u => combVar isMul v (f₁ u)) a =
        us.foldl (fun v u => combVar isMul v (f₂ u)) a
  | [], _, _ => rfl
  | u :: us, a, h => by
      simp only [List.foldl_cons, h u List.mem_cons_self]
      exact foldl_combVar_congr isMul f₁ f₂ us _ fun w hw => h w (List.mem_cons_of_mem u hw)

private theorem arithDAG_gatesValidFrom_append {F : Type} {n : Nat} :
    ∀ (gs₁ gs₂ : List (ArithGate F n)) (idx : Nat),
      ArithDAG.gatesValidFrom idx (gs₁ ++ gs₂) =
        (ArithDAG.gatesValidFrom idx gs₁ && ArithDAG.gatesValidFrom (idx + gs₁.length) gs₂)
  | [], _, _ => by simp [ArithDAG.gatesValidFrom]
  | g :: gs₁, gs₂, idx => by
      simp only [List.cons_append, ArithDAG.gatesValidFrom,
        arithDAG_gatesValidFrom_append gs₁ gs₂ (idx + 1), List.length_cons, Bool.and_assoc]
      rw [show idx + 1 + gs₁.length = idx + (gs₁.length + 1) by omega]

private theorem gatesValidFrom_snoc {F : Type} {n : Nat} (gs : List (ArithGate F n)) (g : ArithGate F n)
    (hval : ArithDAG.gatesValidFrom 0 gs = true) (hg : g.valid gs.length = true) :
    ArithDAG.gatesValidFrom 0 (gs ++ [g]) = true := by
  rw [arithDAG_gatesValidFrom_append]
  simp [hval, hg, ArithDAG.gatesValidFrom]

private theorem binarizeFold_spec {F : Type} [CommSemiring F] {n : Nat} (isMul : Bool) :
    ∀ (us : List Nat) (gs : List (ArithGate F n)) (acc : Nat),
      ArithDAG.gatesValidFrom 0 gs = true →
      acc < gs.length →
      (∀ u ∈ us, u < gs.length) →
      let res := binarizeFold isMul gs us acc
      (∃ ext, res.1 = gs ++ ext) ∧
      ArithDAG.gatesValidFrom 0 res.1 = true ∧
      res.2 < res.1.length ∧
      (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X res.1).getD res.2 0 =
        combPoly isMul
          ((ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X gs).getD acc 0)
          (combListPoly isMul (us.map fun u =>
            (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X gs).getD u 0)) ∧
      (arithDAGVarWires res.1).getD res.2 (fun _ => 0) =
        us.foldl (fun v u => combVar isMul v ((arithDAGVarWires gs).getD u (fun _ => 0)))
          ((arithDAGVarWires gs).getD acc (fun _ => 0)) ∧
      (∀ j, gs.length ≤ j → j < res.1.length →
        varLe ((arithDAGVarWires res.1).getD j (fun _ => 0))
          (us.foldl (fun v u => combVar isMul v ((arithDAGVarWires gs).getD u (fun _ => 0)))
            ((arithDAGVarWires gs).getD acc (fun _ => 0))))
  | [], gs, acc, hval, hacc, _ => by
      refine ⟨⟨[], by simp [binarizeFold]⟩, hval, hacc, ?_, by simp [binarizeFold],
        fun _ _ hj2 => by simp [binarizeFold] at hj2; omega⟩
      cases isMul <;> simp [binarizeFold, combPoly, combListPoly]
  | u :: us, gs, acc, hval, hacc, hus => by
      have hu_lt : u < gs.length := hus u List.mem_cons_self
      let g : ArithGate F n := combGate isMul acc u
      let gs1 := gs ++ [g]
      have hg_val : g.valid gs.length = true := by
        cases isMul <;> simp [g, combGate, ArithGate.valid, hacc, hu_lt]
      have hval1 : ArithDAG.gatesValidFrom 0 gs1 = true := gatesValidFrom_snoc gs g hval hg_val
      have hacc1 : gs.length < gs1.length := by simp [gs1]
      have hus1 : ∀ w ∈ us, w < gs1.length := fun w hw =>
        (hus w (List.mem_cons_of_mem u hw)).trans (by simp [gs1])
      obtain ⟨⟨ext, hext⟩, hvalR, houtR, hevR, hvarR, hjR⟩ :=
        binarizeFold_spec isMul us gs1 gs.length hval1 hacc1 hus1
      have hev_gs1_acc :
          (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X gs1).getD
            gs.length 0 =
            combPoly isMul
              ((ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X gs).getD acc 0)
              ((ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X gs).getD u 0) := by
        rw [evalWires_snoc_self]
        cases isMul <;> simp [g, combGate, combPoly, ArithGate.evalStep]
      have hvar_gs1_acc : (arithDAGVarWires gs1).getD gs.length (fun _ => 0) =
          combVar isMul ((arithDAGVarWires gs).getD acc (fun _ => 0))
            ((arithDAGVarWires gs).getD u (fun _ => 0)) := by
        rw [arithDAGVarWires_snoc_self]
        cases isMul <;> rfl
      have hpre_ev : ∀ w ∈ us,
          (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X gs1).getD w 0 =
            (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X gs).getD w 0 :=
        fun w hw => evalWires_prefix_getD _ _ gs [g] (hus w (List.mem_cons_of_mem u hw))
      have hpre_var : ∀ w ∈ us,
          (arithDAGVarWires gs1).getD w (fun _ => 0) = (arithDAGVarWires gs).getD w (fun _ => 0) :=
        fun w hw => arithDAGVarWires_prefix_getD gs [g] (hus w (List.mem_cons_of_mem u hw))
      have hfold_eq : us.foldl (fun v w => combVar isMul v ((arithDAGVarWires gs1).getD w (fun _ => 0)))
          ((arithDAGVarWires gs1).getD gs.length (fun _ => 0)) =
          (u :: us).foldl (fun v w => combVar isMul v ((arithDAGVarWires gs).getD w (fun _ => 0)))
          ((arithDAGVarWires gs).getD acc (fun _ => 0)) := by
        rw [List.foldl_cons, ← hvar_gs1_acc]
        exact foldl_combVar_congr isMul _ _ us _ hpre_var
      have hbin_eq : binarizeFold isMul gs (u :: us) acc = binarizeFold isMul gs1 us gs.length := by
        cases isMul <;> rfl
      refine ⟨⟨g :: ext, by rw [hbin_eq, hext]; simp [gs1, List.append_assoc]⟩,
        by rw [hbin_eq]; exact hvalR, by rw [hbin_eq]; exact houtR, ?_, ?_, ?_⟩
      · rw [hbin_eq, hevR, hev_gs1_acc]
        have hmap :
            (us.map fun w =>
              (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X gs1).getD w 0) =
              us.map fun w =>
                (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X gs).getD w 0 :=
          List.map_congr_left hpre_ev
        rw [hmap]
        cases isMul <;> simp [combPoly, combListPoly, add_assoc, mul_assoc]
      · rw [hbin_eq, hvarR, hfold_eq]
      · intro j hj1 hj2
        rw [hbin_eq] at hj2 ⊢
        by_cases hjg : j = gs.length
        · subst hjg
          have hpre_j : (arithDAGVarWires (binarizeFold isMul gs1 us gs.length).1).getD gs.length (fun _ => 0) =
              (arithDAGVarWires gs1).getD gs.length (fun _ => 0) := by
            rw [hext]; exact arithDAGVarWires_prefix_getD gs1 ext (by simp [gs1])
          rw [hpre_j, ← hfold_eq]
          exact varLe_foldl_combVar_step isMul _ us _
        · have hj1' : gs1.length ≤ j := by simp [gs1]; omega
          rw [← hfold_eq]; exact hjR j hj1' hj2

private theorem foldl_snoc_getD_self {α β : Type} (step : List β → α → β) (d : β)
    (pref : List α) (g : α) :
    ((pref ++ [g]).foldl (fun xs x => xs ++ [step xs x]) []).getD pref.length d =
      step (pref.foldl (fun xs x => xs ++ [step xs x]) []) g := by
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hlen : (pref.foldl (fun xs x => xs ++ [step xs x]) []).length = pref.length := by
    simpa using foldl_snoc_len_gen step pref []
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen])]
  simp [hlen]

private theorem binarizeGate_comb_spec {F : Type} [CommSemiring F] {n : Nat} (isMul : Bool)
    (pref : List (UnboundedGate F n)) (us : List Nat)
    (hus_lt : ∀ u ∈ us, u < pref.length)
    (idxMap : List Nat) (gs : List (ArithGate F n))
    (hval : ArithDAG.gatesValidFrom 0 gs = true)
    (hmap_lt : ∀ u < pref.length, idxMap.getD u 0 < gs.length)
    (hmap_ev : ∀ u < pref.length,
      (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X gs).getD
        (idxMap.getD u 0) 0 = (UnboundedDAG.polyWires pref).getD u 0)
    (hmap_var : ∀ u < pref.length,
      (arithDAGVarWires gs).getD (idxMap.getD u 0) (fun _ => 0) =
        (UnboundedDAG.varWires pref).getD u (fun _ => 0)) :
    let res := match us.map (fun u => idxMap.getD u 0) with
      | [] => (gs ++ [ArithGate.const (combConst isMul)], gs.length)
      | [a] =>
          let z := gs.length
          let gs1 := gs ++ [ArithGate.const (combConst isMul)]
          (gs1 ++ [combGate isMul z a], gs1.length)
      | a :: b :: rest => binarizeFold isMul (gs ++ [combGate isMul a b]) rest gs.length
    let ug : UnboundedGate F n := if isMul then .mul us else .add us
    (∃ ext, res.1 = gs ++ ext) ∧
    ArithDAG.gatesValidFrom 0 res.1 = true ∧
    res.2 < res.1.length ∧
    (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X res.1).getD res.2 0 =
      UnboundedDAG.polyStep (UnboundedDAG.polyWires pref) ug ∧
    (arithDAGVarWires res.1).getD res.2 (fun _ => 0) =
      UnboundedDAG.varStep (UnboundedDAG.varWires pref) ug ∧
    (∀ j, gs.length ≤ j → j < res.1.length →
      varLe ((arithDAGVarWires res.1).getD j (fun _ => 0))
        (UnboundedDAG.varStep (UnboundedDAG.varWires pref) ug)) := by
  cases us with
  | nil =>
      simp only [List.map_nil]
      refine ⟨⟨[.const (combConst isMul)], rfl⟩, gatesValidFrom_snoc gs (.const _) hval rfl,
        by simp, ?_, ?_, ?_⟩
      · rw [evalWires_snoc_self]
        cases isMul <;> simp [combConst, ArithGate.evalStep, UnboundedDAG.polyStep]
      · rw [arithDAGVarWires_snoc_self]
        cases isMul <;> simp [arithGateVarStep, UnboundedDAG.varStep]
      · intro j hj1 hj2
        have hj : j = gs.length := by simp at hj2; omega
        subst hj; rw [arithDAGVarWires_snoc_self]
        cases isMul <;> simp [arithGateVarStep, UnboundedDAG.varStep, varLe_refl]
  | cons u₀ us_tl =>
      cases us_tl with
      | nil =>
          simp only [List.map_cons, List.map_nil]
          have hu₀ : u₀ < pref.length := hus_lt u₀ List.mem_cons_self
          let a := idxMap.getD u₀ 0
          have ha : a < gs.length := hmap_lt u₀ hu₀
          let gs1 := gs ++ [ArithGate.const (combConst isMul)]
          let gs2 := gs1 ++ [combGate isMul gs.length a]
          have hval1 : ArithDAG.gatesValidFrom 0 gs1 = true :=
            gatesValidFrom_snoc gs (.const _) hval rfl
          have hval2 : ArithDAG.gatesValidFrom 0 gs2 = true :=
            gatesValidFrom_snoc gs1 (combGate isMul gs.length a) hval1
              (by cases isMul <;> simp [combGate, ArithGate.valid, gs1]; all_goals omega)
          have hz_ev : (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X gs1).getD
              gs.length 0 = MvPolynomial.C (combConst isMul) := by
            rw [evalWires_snoc_self]; rfl
          have ha_ev : (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X gs1).getD
              a 0 = (UnboundedDAG.polyWires pref).getD u₀ 0 := by
            rw [evalWires_prefix_getD _ _ gs [.const _] ha]; exact hmap_ev u₀ hu₀
          have hz_v : (arithDAGVarWires gs1).getD gs.length (fun _ => 0) = fun _ => 0 := by
            rw [arithDAGVarWires_snoc_self]; rfl
          have ha_v : (arithDAGVarWires gs1).getD a (fun _ => 0) =
              (UnboundedDAG.varWires pref).getD u₀ (fun _ => 0) := by
            rw [arithDAGVarWires_prefix_getD gs [.const _] ha]; exact hmap_var u₀ hu₀
          have hvar2 : (arithDAGVarWires gs2).getD gs1.length (fun _ => 0) =
              UnboundedDAG.varStep (UnboundedDAG.varWires pref)
                ((if isMul then .mul [u₀] else .add [u₀] : UnboundedGate F n)) := by
            rw [arithDAGVarWires_snoc_self]
            cases isMul
            · simp only [combGate, arithGateVarStep, UnboundedDAG.varStep, Bool.false_eq_true,
                ↓reduceIte, List.foldl_cons, List.foldl_nil]
              rw [hz_v, ha_v]
            · simp only [combGate, arithGateVarStep, UnboundedDAG.varStep,
                ↓reduceIte, List.foldl_cons, List.foldl_nil]
              rw [hz_v, ha_v]
          refine ⟨⟨ArithGate.const (combConst isMul) :: [combGate isMul gs.length a], by
              dsimp only [a, gs2, gs1]; simp [List.append_assoc]⟩,
            hval2, by simp, ?_, hvar2, ?_⟩
          · change (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X gs2).getD
                gs1.length 0 = _
            rw [evalWires_snoc_self]
            cases isMul
            · simp only [combGate, ArithGate.evalStep, UnboundedDAG.polyStep, Bool.false_eq_true, ↓reduceIte]
              rw [hz_ev, ha_ev]; simp [combConst]
            · simp only [combGate, ArithGate.evalStep, UnboundedDAG.polyStep, ↓reduceIte]
              rw [hz_ev, ha_ev]; simp [combConst]
          · intro j hj1 hj2
            have hj_cases : j = gs.length ∨ j = gs.length + 1 := by simp at hj2; omega
            rcases hj_cases with rfl | rfl
            · have hpre : (arithDAGVarWires gs2).getD gs.length (fun _ => 0) = fun _ => 0 := by
                change (arithDAGVarWires (gs1 ++ [combGate isMul gs.length a])).getD gs.length (fun _ => 0) = _
                rw [arithDAGVarWires_prefix_getD gs1 [combGate isMul gs.length a] (by simp [gs1]), hz_v]
              rw [hpre]; intro _; exact Nat.zero_le _
            · have hlen1 : gs1.length = gs.length + 1 := by simp [gs1]
              rw [← hlen1, hvar2]; exact varLe_refl _
      | cons u₁ us_rest =>
          simp only [List.map_cons]
          have hu₀ : u₀ < pref.length := hus_lt u₀ (by simp)
          have hu₁ : u₁ < pref.length := hus_lt u₁ (by simp)
          have hrest_lt : ∀ w ∈ us_rest, w < pref.length := fun w hw => hus_lt w (by simp [hw])
          let a := idxMap.getD u₀ 0
          let b := idxMap.getD u₁ 0
          let rest := us_rest.map fun u => idxMap.getD u 0
          have ha : a < gs.length := hmap_lt u₀ hu₀
          have hb : b < gs.length := hmap_lt u₁ hu₁
          let g1 : ArithGate F n := combGate isMul a b
          let gs1 := gs ++ [g1]
          have hg1_val : g1.valid gs.length = true := by
            cases isMul <;> simp [g1, combGate, ArithGate.valid, ha, hb]
          have hval1 : ArithDAG.gatesValidFrom 0 gs1 = true := gatesValidFrom_snoc gs g1 hval hg1_val
          have hacc1 : gs.length < gs1.length := by simp [gs1]
          have hrest1 : ∀ w ∈ rest, w < gs1.length := by
            intro w hw
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
            exact (hmap_lt u (hrest_lt u hu)).trans (by simp [gs1])
          obtain ⟨⟨ext, hext⟩, hvalR, houtR, hevR, hvarR, hjR⟩ :=
            binarizeFold_spec isMul rest gs1 gs.length hval1 hacc1 hrest1
          have hev_ab : (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X gs1).getD
              gs.length 0 = combPoly isMul ((UnboundedDAG.polyWires pref).getD u₀ 0)
                ((UnboundedDAG.polyWires pref).getD u₁ 0) := by
            rw [evalWires_snoc_self]
            dsimp only [g1, a, b]
            cases isMul
            · simp only [combGate, combPoly, Bool.false_eq_true, ↓reduceIte, ArithGate.evalStep,
                hmap_ev u₀ hu₀, hmap_ev u₁ hu₁]
            · simp only [combGate, combPoly, ↓reduceIte, ArithGate.evalStep,
                hmap_ev u₀ hu₀, hmap_ev u₁ hu₁]
          have hvar_ab : (arithDAGVarWires gs1).getD gs.length (fun _ => 0) =
              combVar isMul ((UnboundedDAG.varWires pref).getD u₀ (fun _ => 0))
                ((UnboundedDAG.varWires pref).getD u₁ (fun _ => 0)) := by
            rw [arithDAGVarWires_snoc_self]
            dsimp only [g1, a, b]
            cases isMul
            · simp only [combGate, combVar, Bool.false_eq_true, ↓reduceIte, arithGateVarStep,
                hmap_var u₀ hu₀, hmap_var u₁ hu₁]
            · simp only [combGate, combVar, ↓reduceIte, arithGateVarStep,
                hmap_var u₀ hu₀, hmap_var u₁ hu₁]
          have hvar_step_eq :
              rest.foldl (fun v w => combVar isMul v ((arithDAGVarWires gs1).getD w (fun _ => 0)))
                ((arithDAGVarWires gs1).getD gs.length (fun _ => 0)) =
                UnboundedDAG.varStep (UnboundedDAG.varWires pref)
                  ((if isMul then .mul (u₀ :: u₁ :: us_rest) else .add (u₀ :: u₁ :: us_rest) :
                    UnboundedGate F n)) := by
            rw [hvar_ab]
            have h01 : combVar isMul (combVar isMul (fun _ => 0) ((UnboundedDAG.varWires pref).getD u₀ (fun _ => 0)))
                ((UnboundedDAG.varWires pref).getD u₁ (fun _ => 0)) =
                combVar isMul ((UnboundedDAG.varWires pref).getD u₀ (fun _ => 0))
                  ((UnboundedDAG.varWires pref).getD u₁ (fun _ => 0)) := by
              cases isMul <;> (funext i; simp [combVar, varAdd, varMax])
            have hfold_rest :
                rest.foldl (fun v w => combVar isMul v ((arithDAGVarWires gs1).getD w (fun _ => 0)))
                  (combVar isMul ((UnboundedDAG.varWires pref).getD u₀ (fun _ => 0))
                    ((UnboundedDAG.varWires pref).getD u₁ (fun _ => 0))) =
                us_rest.foldl (fun v u => combVar isMul v ((UnboundedDAG.varWires pref).getD u (fun _ => 0)))
                  (combVar isMul ((UnboundedDAG.varWires pref).getD u₀ (fun _ => 0))
                    ((UnboundedDAG.varWires pref).getD u₁ (fun _ => 0))) := by
              simp only [rest, List.foldl_map]
              refine foldl_combVar_congr isMul _ _ us_rest _ fun u hu => ?_
              rw [arithDAGVarWires_prefix_getD gs [g1] (hmap_lt u (hrest_lt u hu)),
                hmap_var u (hrest_lt u hu)]
            rw [hfold_rest]
            cases isMul
            · simp only [UnboundedDAG.varStep, Bool.false_eq_true, ↓reduceIte, List.foldl_cons]
              simp only [combVar, Bool.false_eq_true, ↓reduceIte] at h01 ⊢
              rw [← h01]
            · simp only [UnboundedDAG.varStep, ↓reduceIte, List.foldl_cons]
              simp only [combVar, ↓reduceIte] at h01 ⊢
              rw [← h01]
          refine ⟨⟨g1 :: ext, by rw [hext]; simp [gs1, List.append_assoc]⟩,
            hvalR, houtR, ?_, ?_, ?_⟩
          · rw [hevR, hev_ab]
            have hmap_rest :
                (rest.map fun w =>
                  (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X gs1).getD w 0) =
                  us_rest.map fun u => (UnboundedDAG.polyWires pref).getD u 0 := by
              simp only [rest, List.map_map]
              refine List.map_congr_left fun u hu => ?_
              simp only [Function.comp_apply]
              rw [evalWires_prefix_getD _ _ gs [g1] (hmap_lt u (hrest_lt u hu)),
                hmap_ev u (hrest_lt u hu)]
            rw [hmap_rest]
            cases isMul <;>
              simp [combPoly, combListPoly, UnboundedDAG.polyStep, add_assoc, mul_assoc]
          · rw [hvarR, hvar_step_eq]
          · intro j hj1 hj2
            by_cases hjg : j = gs.length
            · subst hjg
              have hpre_j : (arithDAGVarWires (binarizeFold isMul gs1 rest gs.length).1).getD gs.length (fun _ => 0) =
                  (arithDAGVarWires gs1).getD gs.length (fun _ => 0) := by
                rw [hext]; exact arithDAGVarWires_prefix_getD gs1 ext (by simp [gs1])
              rw [hpre_j, ← hvar_step_eq]
              exact varLe_foldl_combVar_step isMul _ rest _
            · have hj1' : gs1.length ≤ j := by simp [gs1]; omega
              rw [← hvar_step_eq]; exact hjR j hj1' hj2

private theorem binarizeGate_spec {F : Type} [CommSemiring F] {n : Nat}
    (pref : List (UnboundedGate F n)) (g : UnboundedGate F n)
    (hg : g.valid pref.length = true)
    (idxMap : List Nat) (gs : List (ArithGate F n))
    (hval : ArithDAG.gatesValidFrom 0 gs = true)
    (hmap_lt : ∀ u < pref.length, idxMap.getD u 0 < gs.length)
    (hmap_ev : ∀ u < pref.length,
      (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X gs).getD
        (idxMap.getD u 0) 0 = (UnboundedDAG.polyWires pref).getD u 0)
    (hmap_var : ∀ u < pref.length,
      (arithDAGVarWires gs).getD (idxMap.getD u 0) (fun _ => 0) =
        (UnboundedDAG.varWires pref).getD u (fun _ => 0)) :
    let res := binarizeGate idxMap gs g
    (∃ ext, res.1 = gs ++ ext) ∧
    ArithDAG.gatesValidFrom 0 res.1 = true ∧
    res.2 < res.1.length ∧
    (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X res.1).getD res.2 0 =
      UnboundedDAG.polyStep (UnboundedDAG.polyWires pref) g ∧
    (arithDAGVarWires res.1).getD res.2 (fun _ => 0) =
      UnboundedDAG.varStep (UnboundedDAG.varWires pref) g ∧
    (∀ j, gs.length ≤ j → j < res.1.length →
      varLe ((arithDAGVarWires res.1).getD j (fun _ => 0))
        (UnboundedDAG.varStep (UnboundedDAG.varWires pref) g)) := by
  cases g with
  | const c =>
      refine ⟨⟨[.const c], rfl⟩, gatesValidFrom_snoc gs (.const c) hval rfl, by simp [binarizeGate],
        ?_, ?_, ?_⟩
      · rw [binarizeGate]; dsimp only; rw [evalWires_snoc_self]; rfl
      · rw [binarizeGate]; dsimp only; rw [arithDAGVarWires_snoc_self]; rfl
      · intro j hj1 hj2
        have hj : j = gs.length := by simp [binarizeGate] at hj2; omega
        subst hj; rw [binarizeGate]; dsimp only
        rw [arithDAGVarWires_snoc_self]; exact varLe_refl _
  | var i =>
      refine ⟨⟨[.var i], rfl⟩, gatesValidFrom_snoc gs (.var i) hval rfl, by simp [binarizeGate],
        ?_, ?_, ?_⟩
      · rw [binarizeGate]; dsimp only; rw [evalWires_snoc_self]; rfl
      · rw [binarizeGate]; dsimp only; rw [arithDAGVarWires_snoc_self]; rfl
      · intro j hj1 hj2
        have hj : j = gs.length := by simp [binarizeGate] at hj2; omega
        subst hj; rw [binarizeGate]; dsimp only
        rw [arithDAGVarWires_snoc_self]; exact varLe_refl _
  | add us =>
      have hus : ∀ u ∈ us, u < pref.length := by
        simpa [UnboundedGate.valid, List.all_eq_true, decide_eq_true_eq] using hg
      simpa [binarizeGate, combConst, combGate] using
        binarizeGate_comb_spec false pref us hus idxMap gs hval hmap_lt hmap_ev hmap_var
  | mul us =>
      have hus : ∀ u ∈ us, u < pref.length := by
        simpa [UnboundedGate.valid, List.all_eq_true, decide_eq_true_eq] using hg
      simpa [binarizeGate, combConst, combGate] using
        binarizeGate_comb_spec true pref us hus idxMap gs hval hmap_lt hmap_ev hmap_var

private theorem binarizeLoop_spec {F : Type} [CommSemiring F] {n : Nat} :
    ∀ (rest pref : List (UnboundedGate F n)) (idxMap : List Nat) (gs : List (ArithGate F n)),
      UnboundedDAG.gatesValidFrom pref.length rest = true →
      ArithDAG.gatesValidFrom 0 gs = true →
      idxMap.length = pref.length →
      (∀ u < pref.length, idxMap.getD u 0 < gs.length) →
      (∀ u < pref.length,
        (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X gs).getD
          (idxMap.getD u 0) 0 = (UnboundedDAG.polyWires pref).getD u 0) →
      (∀ u < pref.length,
        (arithDAGVarWires gs).getD (idxMap.getD u 0) (fun _ => 0) =
          (UnboundedDAG.varWires pref).getD u (fun _ => 0)) →
      (∀ (k : Nat), (∀ v ∈ UnboundedDAG.varWires (pref ++ rest), IsMultiKicVec k v) →
        ∀ j < gs.length, IsMultiKicVec k ((arithDAGVarWires gs).getD j (fun _ => 0))) →
      let res := binarizeLoop idxMap gs rest
      ArithDAG.gatesValidFrom 0 res.1 = true ∧
      res.2.length = (pref ++ rest).length ∧
      (∀ u < (pref ++ rest).length, res.2.getD u 0 < res.1.length) ∧
      (∀ u < (pref ++ rest).length,
        (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X res.1).getD
          (res.2.getD u 0) 0 = (UnboundedDAG.polyWires (pref ++ rest)).getD u 0) ∧
      (∀ u < (pref ++ rest).length,
        (arithDAGVarWires res.1).getD (res.2.getD u 0) (fun _ => 0) =
          (UnboundedDAG.varWires (pref ++ rest)).getD u (fun _ => 0)) ∧
      (∀ (k : Nat), (∀ v ∈ UnboundedDAG.varWires (pref ++ rest), IsMultiKicVec k v) →
        ∀ v ∈ arithDAGVarWires res.1, IsMultiKicVec k v)
  | [], pref, idxMap, gs, _, hval, hlen, hmap_lt, hmap_ev, hmap_var, hk => by
      refine ⟨hval, by simpa [binarizeLoop] using hlen, by simpa [binarizeLoop] using hmap_lt,
        by simpa [binarizeLoop] using hmap_ev, by simpa [binarizeLoop] using hmap_var, ?_⟩
      intro k hmk v hv
      simp only [binarizeLoop] at hv
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
      have hj_lt : j < gs.length := by simpa [arithDAGVarWires_length] using hj
      let vs := arithDAGVarWires gs
      have hget : vs[j]'hj = vs.getD j (fun _ => 0) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
      change IsMultiKicVec k vs[j]
      rw [hget]
      exact hk k (by simpa using hmk) j hj_lt
  | g :: rest, pref, idxMap, gs, hrest_val, hval, hlen, hmap_lt, hmap_ev, hmap_var, hk => by
      simp only [UnboundedDAG.gatesValidFrom, Bool.and_eq_true] at hrest_val
      obtain ⟨⟨ext, hext⟩, hval1, hout1, hev1, hvar1, hj1⟩ :=
        binarizeGate_spec pref g hrest_val.1 idxMap gs hval hmap_lt hmap_ev hmap_var
      let out := (binarizeGate idxMap gs g).2
      let gs1 := (binarizeGate idxMap gs g).1
      have hlen1 : (idxMap ++ [out]).length = (pref ++ [g]).length := by simp [hlen]
      have hlt_gs1 : gs.length ≤ gs1.length := by dsimp only [gs1]; rw [hext]; simp
      have hmap_lt1 : ∀ u < (pref ++ [g]).length, (idxMap ++ [out]).getD u 0 < gs1.length := by
        intro u hu
        simp only [List.length_append, List.length_singleton] at hu
        by_cases hu_eq : u = pref.length
        · subst hu_eq
          have hget_out : (idxMap ++ [out]).getD idxMap.length 0 = out := by simp
          rw [← hlen, hget_out]; exact hout1
        · have hu_lt : u < pref.length := by omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
          exact (hmap_lt u hu_lt).trans_le hlt_gs1
      have hmap_ev1 : ∀ u < (pref ++ [g]).length,
          (ArithDAG.evalWires (R := MvPolynomial (Fin n) F) MvPolynomial.C MvPolynomial.X gs1).getD
            ((idxMap ++ [out]).getD u 0) 0 = (UnboundedDAG.polyWires (pref ++ [g])).getD u 0 := by
        intro u hu
        simp only [List.length_append, List.length_singleton] at hu
        by_cases hu_eq : u = pref.length
        · subst hu_eq
          have h1 : (idxMap ++ [out]).getD pref.length 0 = out := by
            rw [← hlen]; simp
          rw [h1, hev1]
          symm
          simpa [UnboundedDAG.polyWires] using foldl_snoc_getD_self (UnboundedDAG.polyStep (F := F) (n := n)) 0 pref g
        · have hu_lt : u < pref.length := by omega
          have hidx : (idxMap ++ [out]).getD u 0 = idxMap.getD u 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
          rw [hidx, show gs1 = gs ++ ext from hext, evalWires_prefix_getD _ _ gs ext (hmap_lt u hu_lt),
            hmap_ev u hu_lt]
          have hlen_p : (pref.foldl (fun ps x => ps ++ [UnboundedDAG.polyStep ps x]) []).length = pref.length := by
            simpa using foldl_snoc_len_gen (UnboundedDAG.polyStep (F := F) (n := n)) pref []
          symm
          unfold UnboundedDAG.polyWires
          rw [List.foldl_append]
          exact foldl_snoc_getD_prefix_gen (UnboundedDAG.polyStep (F := F) (n := n)) 0 [g] _ (by omega)
      have hmap_var1 : ∀ u < (pref ++ [g]).length,
          (arithDAGVarWires gs1).getD ((idxMap ++ [out]).getD u 0) (fun _ => 0) =
            (UnboundedDAG.varWires (pref ++ [g])).getD u (fun _ => 0) := by
        intro u hu
        simp only [List.length_append, List.length_singleton] at hu
        by_cases hu_eq : u = pref.length
        · subst hu_eq
          have h1 : (idxMap ++ [out]).getD pref.length 0 = out := by rw [← hlen]; simp
          rw [h1, hvar1]; symm
          simpa [UnboundedDAG.varWires] using
            foldl_snoc_getD_self (UnboundedDAG.varStep (F := F) (n := n)) (fun _ => 0) pref g
        · have hu_lt : u < pref.length := by omega
          have hidx : (idxMap ++ [out]).getD u 0 = idxMap.getD u 0 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
          rw [hidx, show gs1 = gs ++ ext from hext, arithDAGVarWires_prefix_getD gs ext (hmap_lt u hu_lt),
            hmap_var u hu_lt]
          have hlen_v : (pref.foldl (fun vs x => vs ++ [UnboundedDAG.varStep vs x]) []).length = pref.length := by
            simpa using foldl_snoc_len_gen (UnboundedDAG.varStep (F := F) (n := n)) pref []
          symm
          unfold UnboundedDAG.varWires
          rw [List.foldl_append]
          exact foldl_snoc_getD_prefix_gen (UnboundedDAG.varStep (F := F) (n := n)) (fun _ => 0) [g] _ (by omega)
      have hk1 : ∀ (k : Nat),
          (∀ v ∈ UnboundedDAG.varWires ((pref ++ [g]) ++ rest), IsMultiKicVec k v) →
          ∀ j < gs1.length, IsMultiKicVec k ((arithDAGVarWires gs1).getD j (fun _ => 0)) := by
        intro k hmk j hj
        have hmk' : ∀ v ∈ UnboundedDAG.varWires (pref ++ (g :: rest)), IsMultiKicVec k v := by
          simpa [List.append_assoc] using hmk
        by_cases hj_old : j < gs.length
        · rw [show gs1 = gs ++ ext from hext, arithDAGVarWires_prefix_getD gs ext hj_old]
          exact hk k hmk' j hj_old
        · have hj_ge : gs.length ≤ j := Nat.le_of_not_lt hj_old
          have hstep_mem : UnboundedDAG.varStep (UnboundedDAG.varWires pref) g ∈
              UnboundedDAG.varWires (pref ++ (g :: rest)) := by
            unfold UnboundedDAG.varWires
            rw [List.foldl_append, List.foldl_cons]
            obtain ⟨ext_v, hext_v⟩ := foldl_snoc_prefix_gen (UnboundedDAG.varStep (F := F) (n := n)) rest
              ((pref.foldl (fun vs x => vs ++ [UnboundedDAG.varStep vs x]) []) ++
                [UnboundedDAG.varStep (pref.foldl (fun vs x => vs ++ [UnboundedDAG.varStep vs x]) []) g])
            rw [hext_v]
            simp
          have hstep_k := hmk' _ hstep_mem
          have hj_le := hj1 j hj_ge hj
          exact fun i => (hj_le i).trans (hstep_k i)
      have hrest_val1 : UnboundedDAG.gatesValidFrom (pref ++ [g]).length rest = true := by
        simpa [List.length_append, List.length_singleton] using hrest_val.2
      have hres := binarizeLoop_spec rest (pref ++ [g]) (idxMap ++ [out]) gs1
        hrest_val1 hval1 hlen1 hmap_lt1 hmap_ev1 hmap_var1 hk1
      simpa [binarizeLoop, List.append_assoc] using hres

/-- **Full Specification of `binarizeUnboundedDAG` (`[KOS19-E2]`):** binarization preserves
well-formedness, formal polynomial `toMvPoly`, output `Var` vector, and syntactic
multi-`k`-icity, while increasing gate count to at most `2 * C.wireSize`. -/
theorem binarizeUnboundedDAG_spec {F : Type} [CommSemiring F] {n : Nat}
    (C : UnboundedDAG F n) (hWF : C.WellFormed) :
    (binarizeUnboundedDAG C).WellFormed ∧
    (binarizeUnboundedDAG C).size ≤ 2 * C.wireSize ∧
    (binarizeUnboundedDAG C).toMvPoly = C.toMvPoly ∧
    arithDAGVar (binarizeUnboundedDAG C) (binarizeUnboundedDAG C).output =
      (UnboundedDAG.varWires C.gates).getD C.output (fun _ => 0) ∧
    (∀ k : Nat, C.IsMultiKic k → ArithDAGIsMultiKic (binarizeUnboundedDAG C) k) := by
  have hloop := binarizeLoop_spec C.gates [] [] [] hWF.1 rfl rfl
    (fun _ h => by simp at h) (fun _ h => by simp at h) (fun _ h => by simp at h)
    (fun _ _ _ h => by simp at h)
  rcases hloop with ⟨hval, _, hlt, hev, hvar, hk⟩
  simp only [List.nil_append] at hlt hev hvar hk
  have hwf : (binarizeUnboundedDAG C).WellFormed := ⟨hval, hlt C.output hWF.2⟩
  refine ⟨hwf, binarizeUnboundedDAG_size_le C, ?_, ?_, ?_⟩
  · simpa [binarizeUnboundedDAG, ArithDAG.toMvPoly, ArithDAG.evalRing, UnboundedDAG.toMvPoly] using
      hev C.output hWF.2
  · simpa [binarizeUnboundedDAG, arithDAGVar] using hvar C.output hWF.2
  · intro k hmk
    exact ⟨hwf, hk k hmk.2⟩

end PNP.KOS19EdgeFrontierBase
