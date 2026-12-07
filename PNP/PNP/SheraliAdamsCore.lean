/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PudlakRealMonotoneCore

/-!
# Sherali–Adams & Lovász–Schrijver Lift-and-Project Proof Systems, LP Duality, & `DAGRes` Simulation

This module formalizes the static Sherali–Adams (`SA`, Sherali & Adams 1990) and dynamic
Lovász–Schrijver (`LS`, Lovász & Schrijver 1991) propositional lift-and-project proof systems,
their unconditional soundness, pseudo-expectation / local-distribution duality obstructions
(Atserias & Dalmau 2008; Dantchev, Martin & Rhodes 2009), and the width- and size-preserving
simulation of general DAG Resolution by Sherali–Adams:

1. **Canonical Multilinear Monomials & Polynomials Modulo `x_i² = x_i` (`Monomial`, `MLPoly`):**
   - Represents multilinear monomials over `Fin n` as strictly increasing variable lists
     (`Monomial n`), so idempotent multiplication `x_v² = x_v` reduces canonically to sorted list
     union (`Monomial.mul`) with zero `Classical.choice` and zero `Quot.sound`.
   - Builds sparse integer multilinear polynomials (`MLPoly n`), decidable coefficient-wise
     equivalence (`MLPoly.Equiv`, `MLPoly.equivBool`), multilinear ring operations, compression,
     syntactic/semantic degree bounds, and `{0, 1}^n` evaluation invariance.

2. **Literal-Conjunction Juntas (`JuntaTerm`) & Static Conical Sherali–Adams (`SAProof`):**
   - Formalizes literal-conjunction juntas `∏_{i ∈ I} x_i · ∏_{j ∈ J} (1 - x_j)` (`JuntaTerm n`),
     proving `{0, 1}` Boolean evaluation (`0 ≤ J(a) ≤ 1`), degree bounds, and multiplicative
     closure.
   - Formalizes both general polynomial-inequality `SAPolyProof` (`sa_sound`) and CNF `SAProof`
     (`sa_cnf_sound`, `sa_sound_unSatWord`) over non-negative integer multipliers clearing positive
     denominators (`denom > 0`), completely `Classical.choice`-free (`[propext, Quot.sound]`), plus
     degree-preserving equivalence with rational-coefficient `SAProofRat`.

3. **Dynamic Lovász–Schrijver (`LSProof`) & `r`-Round Embedding into Degree-`(r + 1)` `SA`:**
   - Formalizes sequential quadratic lift-and-project derivations (`LSStep`, `LSProof`) multiplying
     linear (`deg ≤ 1`) inequalities by `x_i` or `1 - x_i` modulo `x_j² = x_j` and projecting back
     to degree `≤ 1` once quadratic terms cancel.
   - Proves unconditional soundness (`ls_sound`, `ls_sound_unSatWord`) and explicit compilation of
     any `r`-round `LSProof` into a degree-`≤ (r + 1)` `SAProof` (`ls_embeds_in_sa`).

4. **Pseudo-Expectation LP Duality & Consistent Local Distributions (`SAPseudoExpectation`):**
   - Defines degree-`d` Sherali–Adams pseudo-expectations over `ℚ` (`SAPseudoExpectation d cnf`)
     and proves weak LP duality (`sa_pseudoExpectation_blocks_sa_refutation`).
   - Formalizes Atserias–Dalmau (2008) consistent families of local probability distributions
     (`ConsistentLocalDist`, `localDist_gives_sa_pseudoExpectation`) as well as block-partitioned
     consistent local distributions (`BlockConsistentLocalDist`,
     `blockLocalDist_gives_sa_pseudoExpectation`).

5. **Width- & Size-Preserving Simulation of General `DAGRes` (`dagRes_to_sa`):**
   - Compiles any width-`w`, size-`S` `DAGResProof` via backward demand accumulation and subset
     junta telescoping into an explicit `SAProof` with `denom = 1`, `SA`-degree `≤ w + 1`,
     `≤ (4 * n + 3) * S` terms, and `O(n · S²)` total bit-size
     (`sa_simulates_dagRes_size_and_width`), plus unit-weight simulation of `TreeResProof`.

## References

- Hanif D. Sherali and Warren P. Adams (1990), *A hierarchy of relaxations between the continuous
  and convex hull representations for zero-one programming problems*, SIAM J. Discrete Math. 3(3),
  411–430.
- László Lovász and Alexander Schrijver (1991), *Cones of matrices and set-functions and 0–1
  optimization*, SIAM J. Optim. 1(2), 166–190.
- Albert Atserias and Víctor Dalmau (2008), *A combinatorial characterization of resolution width*,
  J. Comput. System Sci. 74(3), 323–334.
- Stefan S. Dantchev, Barnaby Martin, and Mark N. C. Rhodes (2009), *Tight rank lower bounds for
  the Sherali–Adams proof system*, Theor. Comput. Sci. 410(21–23), 2054–2063.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SheraliAdamsCore

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.OptimalProofSystems
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.PudlakRealMonotoneCore
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append intSum_map
  intSum_congr intSum_add intSum_sub intSum_neg intSum_mul_left intSum_mul_right intSum_const
  intSum_comm)

/-! ## Section 1: Canonical Multilinear Monomials & Polynomials Modulo `x_i² = x_i` -/
private theorem intSum_zero_of_all_zero {α : Type} {l : List α} {f : α → Int}
    (h : ∀ x ∈ l, f x = 0) : intSum l f = 0 := by
  have h0 : intSum l (fun _ => (0 : Int)) = 0 := by rw [intSum_const, Int.mul_zero]
  rw [← h0]
  exact intSum_congr h
private theorem intSum_nonneg_all {α : Type} {l : List α} {f : α → Int}
    (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ intSum l f := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons a xs ih =>
      rw [intSum_cons]
      exact Int.add_nonneg (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
private theorem intSum_single_nodup {α : Type} {l : List α} (hnd : l.Nodup)
    {a : α} (ha : a ∈ l) {f : α → Int} (hz : ∀ w ∈ l, w ≠ a → f w = 0) : intSum l f = f a := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
      rw [intSum_cons]
      obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp ha with rfl | hmem
      · have hxs : intSum xs f = 0 :=
          intSum_zero_of_all_zero fun w hw =>
            hz w (List.mem_cons_of_mem _ hw) (fun heq => hx_nin (heq ▸ hw))
        rw [hxs, Int.add_zero]
      · have hfx : f x = 0 := hz x List.mem_cons_self (fun heq => hx_nin (heq ▸ hmem))
        rw [hfx, Int.zero_add, ih hxs_nd hmem (fun w hw hne => hz w (List.mem_cons_of_mem _ hw) hne)]
private theorem intSum_flatMap {α β : Type} (xs : List α) (g : α → List β) (f : β → Int) :
    intSum (xs.flatMap g) f = intSum xs (fun x => intSum (g x) f) := by
  induction xs with
  | nil => rw [List.flatMap_nil, intSum_nil, intSum_nil]
  | cons x xs ih => rw [List.flatMap_cons, intSum_append, intSum_cons, ih]

/-- Check whether a list of variable indices `Fin n` is strictly increasing by `.val`. -/
def IsMonoSorted {n : Nat} : List (Fin n) → Bool
  | [] => true
  | [_] => true
  | u :: v :: rest => decide (u.val < v.val) && IsMonoSorted (v :: rest)
private theorem isMonoSorted_cons_iff {n : Nat} {u : Fin n} {vs : List (Fin n)} : IsMonoSorted (u :: vs) = true ↔
      IsMonoSorted vs = true ∧ (∀ v ∈ vs, u.val < v.val) := by
  induction vs generalizing u with
  | nil =>
      exact ⟨fun _ => ⟨rfl, fun _ h => nomatch h⟩, fun _ => rfl⟩
  | cons v rest ih =>
      dsimp only [IsMonoSorted]
      rw [Bool.and_eq_true, decide_eq_true_eq, ih (u := v)]
      constructor
      · rintro ⟨huv, hrest, hall⟩
        refine ⟨⟨hrest, hall⟩, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hmem
        · exact huv
        · exact Nat.lt_trans huv (hall w hmem)
      · rintro ⟨⟨hrest, hall'⟩, hall⟩
        exact ⟨hall v List.mem_cons_self, hrest, hall'⟩

/-- Every strictly increasing variable list is duplicate-free (`Nodup`). -/
theorem nodup_of_isMonoSorted {n : Nat} {vs : List (Fin n)} (hs : IsMonoSorted vs = true) : vs.Nodup := by
  induction vs with
  | nil => exact List.nodup_nil
  | cons u rest ih =>
      obtain ⟨hrest, hall⟩ := isMonoSorted_cons_iff.mp hs
      refine List.nodup_cons.mpr ⟨fun hmem => Nat.lt_irrefl u.val (hall u hmem), ih hrest⟩

/-- Two strictly increasing variable lists with identical membership are equal. -/
theorem eq_of_isMonoSorted_mem_iff {n : Nat} {xs ys : List (Fin n)}
    (hx : IsMonoSorted xs = true) (hy : IsMonoSorted ys = true)
    (hmem : ∀ v : Fin n, v ∈ xs ↔ v ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons y _ => exact False.elim ((hmem y).mpr List.mem_cons_self |> List.not_mem_nil)
  | cons x xrest ih =>
      cases ys with
      | nil => exact False.elim ((hmem x).mp List.mem_cons_self |> List.not_mem_nil)
      | cons y yrest =>
          obtain ⟨hx_s, hx_lt⟩ := isMonoSorted_cons_iff.mp hx
          obtain ⟨hy_s, hy_lt⟩ := isMonoSorted_cons_iff.mp hy
          have hxy : x = y := by
            rcases List.mem_cons.mp ((hmem x).mp List.mem_cons_self) with heq | hxin
            · exact heq
            · rcases List.mem_cons.mp ((hmem y).mpr List.mem_cons_self) with heq | hyin
              · exact heq.symm
              · exfalso
                exact Nat.lt_irrefl x.val (Nat.lt_trans (hx_lt y hyin) (hy_lt x hxin))
          subst hxy
          congr 1
          refine ih hx_s hy_s fun w => ?_
          constructor
          · intro hw
            rcases List.mem_cons.mp ((hmem w).mp (List.mem_cons_of_mem x hw)) with rfl | hwy
            · exact False.elim (Nat.lt_irrefl w.val (hx_lt w hw))
            · exact hwy
          · intro hw
            rcases List.mem_cons.mp ((hmem w).mpr (List.mem_cons_of_mem x hw)) with rfl | hwx
            · exact False.elim (Nat.lt_irrefl w.val (hy_lt w hw))
            · exact hwx

/-- Insert variable `v` into a sorted variable list while deduplicating (`x_v² = x_v`). -/
def insertMonoVar {n : Nat} (v : Fin n) : List (Fin n) → List (Fin n)
  | [] => [v]
  | u :: rest =>
      if v.val < u.val then v :: u :: rest
      else if v = u then u :: rest
      else u :: insertMonoVar v rest
private theorem mem_insertMonoVar {n : Nat} (v w : Fin n) (vs : List (Fin n)) :
    w ∈ insertMonoVar v vs ↔ w = v ∨ w ∈ vs := by
  induction vs with
  | nil => simp only [insertMonoVar, List.mem_singleton, List.not_mem_nil, or_false]
  | cons u rest ih =>
      dsimp only [insertMonoVar]
      split_ifs with hlt heq
      · simp only [List.mem_cons]
      · subst heq
        simp only [List.mem_cons]
        exact ⟨fun h => h.elim (fun hw => Or.inl hw) (fun hr => Or.inr (Or.inr hr)), fun h => h.elim Or.inl id⟩
      · simp only [List.mem_cons, ih]
        exact ⟨fun h => h.elim (Or.inr ∘ Or.inl) (fun h2 => h2.elim Or.inl (Or.inr ∘ Or.inr)),
          fun h => h.elim (Or.inr ∘ Or.inl) (fun h2 => h2.elim Or.inl (Or.inr ∘ Or.inr))⟩
private theorem isMonoSorted_insertMonoVar {n : Nat} (v : Fin n) {vs : List (Fin n)}
    (hs : IsMonoSorted vs = true) : IsMonoSorted (insertMonoVar v vs) = true := by
  induction vs with
  | nil => rfl
  | cons u rest ih =>
      obtain ⟨hrest, hall⟩ := isMonoSorted_cons_iff.mp hs
      dsimp only [insertMonoVar]
      split_ifs with hlt heq
      · refine isMonoSorted_cons_iff.mpr ⟨hs, fun w hw => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hmem
        · exact hlt
        · exact Nat.lt_trans hlt (hall w hmem)
      · exact hs
      · have huv : u.val < v.val := by
          have hne : v.val ≠ u.val := fun h => heq (Fin.ext h)
          omega
        refine isMonoSorted_cons_iff.mpr ⟨ih hrest, fun w hw => ?_⟩
        rcases (mem_insertMonoVar v w rest).mp hw with rfl | hmem
        · exact huv
        · exact hall w hmem
private theorem length_insertMonoVar_le {n : Nat} (v : Fin n) (vs : List (Fin n)) :
    (insertMonoVar v vs).length ≤ vs.length + 1 := by
  induction vs with
  | nil => exact Nat.le_refl 1
  | cons u rest ih =>
      dsimp only [insertMonoVar]
      split_ifs
      · exact Nat.le_refl _
      · exact Nat.le_succ _
      · simp only [List.length_cons]
        exact Nat.succ_le_succ ih

/-- Canonical multilinear monomial `∏_{v ∈ vars} x_v` over `n` Boolean variables. -/
structure Monomial (n : Nat) where
  vars : List (Fin n)
  sorted : IsMonoSorted vars = true
  deriving DecidableEq, Repr

/-- Extensionality of `Monomial n` by variable membership. -/
theorem Monomial.ext_mem {n : Nat} {m₁ m₂ : Monomial n} (h : ∀ v : Fin n, v ∈ m₁.vars ↔ v ∈ m₂.vars) : m₁ = m₂ := by
  cases m₁ with
  | mk v₁ s₁ =>
      cases m₂ with
      | mk v₂ s₂ =>
          have hv : v₁ = v₂ := eq_of_isMonoSorted_mem_iff s₁ s₂ h
          subst hv
          rfl

/-- Constant-`1` empty multilinear monomial (`∏_{v ∈ ∅} x_v = 1`). -/
def Monomial.one (n : Nat) : Monomial n := ⟨[], rfl⟩

/-- Degree-`1` single-variable multilinear monomial `x_v`. -/
def Monomial.var {n : Nat} (v : Fin n) : Monomial n := ⟨[v], rfl⟩
private def insertMonoVarList {n : Nat} : List (Fin n) → Monomial n → Monomial n
  | [], base => base
  | v :: rest, base =>
      let acc := insertMonoVarList rest base
      ⟨insertMonoVar v acc.vars, isMonoSorted_insertMonoVar v acc.sorted⟩
private theorem mem_insertMonoVarList {n : Nat} (vs : List (Fin n)) (base : Monomial n)
    (w : Fin n) : w ∈ (insertMonoVarList vs base).vars ↔ w ∈ vs ∨ w ∈ base.vars := by
  induction vs with
  | nil => simp only [insertMonoVarList, List.not_mem_nil, false_or]
  | cons v rest ih =>
      dsimp only [insertMonoVarList]
      rw [mem_insertMonoVar, ih, List.mem_cons, or_assoc]
private theorem deg_insertMonoVarList_le {n : Nat} (vs : List (Fin n)) (base : Monomial n) :
    (insertMonoVarList vs base).vars.length ≤ vs.length + base.vars.length := by
  induction vs with
  | nil => simp only [insertMonoVarList, List.length_nil, Nat.zero_add, Nat.le_refl]
  | cons v rest ih =>
      dsimp only [insertMonoVarList, List.length_cons]
      have h1 := length_insertMonoVar_le v (insertMonoVarList rest base).vars
      omega

/-- Canonicalize an arbitrary list of variables into a multilinear `Monomial n`. -/
def Monomial.ofList {n : Nat} (vs : List (Fin n)) : Monomial n :=
  insertMonoVarList vs (Monomial.one n)

/-- Variable membership in `Monomial.ofList vs` agrees with membership in `vs`. -/
@[simp] theorem Monomial.mem_ofList {n : Nat} (vs : List (Fin n)) (w : Fin n) :
    w ∈ (Monomial.ofList vs).vars ↔ w ∈ vs := by
  dsimp only [Monomial.ofList]
  rw [mem_insertMonoVarList]
  simp only [Monomial.one, List.not_mem_nil, or_false]

/-- Multiply two multilinear monomials modulo `x_v² = x_v` (union of variable sets). -/
def Monomial.mul {n : Nat} (m₁ m₂ : Monomial n) : Monomial n :=
  insertMonoVarList m₁.vars m₂

/-- Variable `w` belongs to `m₁.mul m₂` iff `w ∈ m₁.vars ∨ w ∈ m₂.vars`. -/
@[simp] theorem Monomial.mem_mul {n : Nat} (m₁ m₂ : Monomial n) (w : Fin n) :
    w ∈ (m₁.mul m₂).vars ↔ w ∈ m₁.vars ∨ w ∈ m₂.vars :=
  mem_insertMonoVarList m₁.vars m₂ w

/-- Left identity `1 · m = m` for `Monomial.mul`. -/
@[simp] theorem Monomial.one_mul {n : Nat} (m : Monomial n) : (Monomial.one n).mul m = m := rfl

/-- Right identity `m · 1 = m` for `Monomial.mul`. -/
@[simp] theorem Monomial.mul_one {n : Nat} (m : Monomial n) : m.mul (Monomial.one n) = m :=
  Monomial.ext_mem fun v => by simp only [Monomial.mem_mul, Monomial.one, List.not_mem_nil, or_false]

/-- Commutativity of `Monomial.mul`. -/
theorem Monomial.mul_comm {n : Nat} (m₁ m₂ : Monomial n) : m₁.mul m₂ = m₂.mul m₁ :=
  Monomial.ext_mem fun v => by simp only [Monomial.mem_mul, or_comm]

/-- Associativity of `Monomial.mul`. -/
theorem Monomial.mul_assoc {n : Nat} (m₁ m₂ m₃ : Monomial n) : (m₁.mul m₂).mul m₃ = m₁.mul (m₂.mul m₃) :=
  Monomial.ext_mem fun v => by simp only [Monomial.mem_mul, or_assoc]

/-- Boolean idempotence `m · m = m` (`x_v² = x_v`) of `Monomial.mul`. -/
@[simp] theorem Monomial.mul_self {n : Nat} (m : Monomial n) : m.mul m = m :=
  Monomial.ext_mem fun v => by simp only [Monomial.mem_mul, or_self]

/-- Degree (`|vars|`) of a multilinear monomial `m`. -/
def Monomial.deg {n : Nat} (m : Monomial n) : Nat := m.vars.length

/-- Constant monomial `1` has degree `0`. -/
@[simp] theorem Monomial.deg_one (n : Nat) : (Monomial.one n).deg = 0 := rfl

/-- Single-variable monomial `x_v` has degree `1`. -/
@[simp] theorem Monomial.deg_var {n : Nat} (v : Fin n) : (Monomial.var v).deg = 1 := rfl

/-- Subadditivity of multilinear monomial degree under `Monomial.mul`. -/
theorem Monomial.deg_mul_le {n : Nat} (m₁ m₂ : Monomial n) : (m₁.mul m₂).deg ≤ m₁.deg + m₂.deg :=
  deg_insertMonoVarList_le m₁.vars m₂

/-- Every multilinear monomial over `Fin n` has degree at most `n`. -/
theorem Monomial.deg_le_n {n : Nat} (m : Monomial n) : m.deg ≤ n := by
  have hle := nodup_length_le_of_subset m.vars (List.finRange n)
    (nodup_of_isMonoSorted m.sorted) (fun v _ => List.mem_finRange v)
  simpa only [Monomial.deg, List.length_finRange] using hle

/-- Evaluate a multilinear monomial on Boolean assignment `a : Assignment n`. -/
def Monomial.eval {n : Nat} (m : Monomial n) (a : Assignment n) : Bool :=
  m.vars.all (fun v => a v)

/-- Constant monomial `1` evaluates to `true` under every assignment. -/
@[simp] theorem Monomial.eval_one {n : Nat} (a : Assignment n) : (Monomial.one n).eval a = true := rfl

/-- Single-variable monomial `x_v` evaluates to `a v`. -/
@[simp] theorem Monomial.eval_var {n : Nat} (v : Fin n) (a : Assignment n) : (Monomial.var v).eval a = a v := by
  simp only [Monomial.var, Monomial.eval, List.all_cons, List.all_nil, Bool.and_true]

/-- Evaluating `m₁.mul m₂` equals `(m₁.eval a && m₂.eval a)` (`x_v² = x_v` soundness). -/
@[simp] theorem Monomial.eval_mul {n : Nat} (m₁ m₂ : Monomial n) (a : Assignment n) :
    (m₁.mul m₂).eval a = (m₁.eval a && m₂.eval a) := by
  cases h : (m₁.eval a && m₂.eval a) with
  | true =>
      simp only [Bool.and_eq_true, Monomial.eval, List.all_eq_true] at h ⊢
      intro v hv
      rcases (Monomial.mem_mul m₁ m₂ v).mp hv with h1 | h2
      · exact h.1 v h1
      · exact h.2 v h2
  | false =>
      cases hL : (m₁.mul m₂).eval a with
      | false => rfl
      | true =>
          exfalso
          have hall := List.all_eq_true.mp hL
          have h1 : m₁.eval a = true :=
            List.all_eq_true.mpr fun v hv => hall v ((Monomial.mem_mul m₁ m₂ v).mpr (Or.inl hv))
          have h2 : m₂.eval a = true :=
            List.all_eq_true.mpr fun v hv => hall v ((Monomial.mem_mul m₁ m₂ v).mpr (Or.inr hv))
          rw [h1, h2] at h
          cases h

/-- Sparse integer multilinear polynomial over `n` Boolean variables. -/
structure MLPoly (n : Nat) where
  terms : List (Monomial n × Int)
  deriving DecidableEq, Repr

/-- Coefficient of multilinear monomial `m` in `p : MLPoly n`. -/
def MLPoly.coeff {n : Nat} (p : MLPoly n) (m : Monomial n) : Int :=
  intSum p.terms (fun mc => if mc.1 = m then mc.2 else 0)

/-- Coefficient-wise equality of two multilinear polynomials modulo `x_v² = x_v`. -/
def MLPoly.Equiv {n : Nat} (p q : MLPoly n) : Prop :=
  ∀ m : Monomial n, p.coeff m = q.coeff m

/-- Reflexivity of `MLPoly.Equiv`. -/
theorem MLPoly.Equiv.refl {n : Nat} (p : MLPoly n) : p.Equiv p := fun _ => rfl

/-- Symmetry of `MLPoly.Equiv`. -/
theorem MLPoly.Equiv.symm {n : Nat} {p q : MLPoly n} (h : p.Equiv q) : q.Equiv p :=
  fun m => (h m).symm

/-- Transitivity of `MLPoly.Equiv`. -/
theorem MLPoly.Equiv.trans {n : Nat} {p q r : MLPoly n} (hpq : p.Equiv q) (hqr : q.Equiv r) : p.Equiv r :=
  fun m => (hpq m).trans (hqr m)
private theorem coeff_eq_zero_of_not_mem_fst {n : Nat} {p : MLPoly n} {m : Monomial n}
    (h : m ∉ p.terms.map Prod.fst) : p.coeff m = 0 := by
  refine intSum_zero_of_all_zero fun mc hmc => ?_
  have hne : mc.1 ≠ m := fun heq => h (heq ▸ List.mem_map.mpr ⟨mc, hmc, rfl⟩)
  simp only [hne, ↓reduceIte]

/-- Computable Boolean decision procedure for `MLPoly.Equiv p q` checking only active monomials. -/
def MLPoly.equivBool {n : Nat} (p q : MLPoly n) : Bool :=
  (p.terms ++ q.terms).all (fun mc => decide (p.coeff mc.1 = q.coeff mc.1))

/-- `p.equivBool q = true` holds iff `p.Equiv q` (`∀ m, p.coeff m = q.coeff m`). -/
theorem MLPoly.equivBool_eq_true_iff {n : Nat} (p q : MLPoly n) : p.equivBool q = true ↔ p.Equiv q := by
  dsimp only [MLPoly.equivBool]
  rw [List.all_eq_true]
  constructor
  · intro h m
    by_cases hm : m ∈ (p.terms ++ q.terms).map Prod.fst
    · obtain ⟨mc, hmc, rfl⟩ := List.mem_map.mp hm
      exact of_decide_eq_true (h mc hmc)
    · have hmp : m ∉ p.terms.map Prod.fst := fun hp =>
        hm (by rw [List.map_append]; exact List.mem_append_left _ hp)
      have hmq : m ∉ q.terms.map Prod.fst := fun hq =>
        hm (by rw [List.map_append]; exact List.mem_append_right _ hq)
      rw [coeff_eq_zero_of_not_mem_fst hmp, coeff_eq_zero_of_not_mem_fst hmq]
  · intro h mc _
    exact decide_eq_true (h mc.1)

/-- Zero multilinear polynomial `0`. -/
def MLPoly.zero (n : Nat) : MLPoly n := ⟨[]⟩

/-- Constant-`1` multilinear polynomial `1`. -/
def MLPoly.one (n : Nat) : MLPoly n := ⟨[(Monomial.one n, 1)]⟩

/-- Constant integer multilinear polynomial `c`. -/
def MLPoly.const (n : Nat) (c : Int) : MLPoly n :=
  if c = 0 then ⟨[]⟩ else ⟨[(Monomial.one n, c)]⟩

/-- Single-term multilinear polynomial `c · m`. -/
def MLPoly.ofMono {n : Nat} (m : Monomial n) (c : Int) : MLPoly n :=
  if c = 0 then ⟨[]⟩ else ⟨[(m, c)]⟩

/-- Single-variable multilinear polynomial `x_v`. -/
def MLPoly.var {n : Nat} (v : Fin n) : MLPoly n := ⟨[(Monomial.var v, 1)]⟩

/-- Sum of two multilinear polynomials. -/
def MLPoly.add {n : Nat} (p q : MLPoly n) : MLPoly n := ⟨p.terms ++ q.terms⟩

/-- Scalar multiple `c · p` of a multilinear polynomial. -/
def MLPoly.scale {n : Nat} (c : Int) (p : MLPoly n) : MLPoly n :=
  if c = 0 then ⟨[]⟩ else ⟨p.terms.map (fun mc => (mc.1, c * mc.2))⟩

/-- Negation `-p` of a multilinear polynomial. -/
def MLPoly.neg {n : Nat} (p : MLPoly n) : MLPoly n := p.scale (-1)

/-- Difference `p - q` of two multilinear polynomials. -/
def MLPoly.sub {n : Nat} (p q : MLPoly n) : MLPoly n := p.add q.neg

/-- Multilinear product `p · q` reduced modulo `x_v² = x_v`. -/
def MLPoly.mul {n : Nat} (p q : MLPoly n) : MLPoly n :=
  ⟨p.terms.flatMap (fun mc₁ => q.terms.map (fun mc₂ => (mc₁.1.mul mc₂.1, mc₁.2 * mc₂.2)))⟩

/-- Compress a multilinear polynomial by deduplicating active monomials and dropping zeros. -/
def MLPoly.compress {n : Nat} (p : MLPoly n) : MLPoly n :=
  ⟨(dedupLits (p.terms.map Prod.fst)).filterMap fun m =>
    let c := p.coeff m
    if c = 0 then none else some (m, c)⟩

/-- Coefficient of `m` in `MLPoly.zero n` is `0`. -/
@[simp] theorem MLPoly.coeff_zero {n : Nat} (m : Monomial n) : (MLPoly.zero n).coeff m = 0 := rfl

/-- Coefficient of `m` in `MLPoly.one n`. -/
@[simp] theorem MLPoly.coeff_one {n : Nat} (m : Monomial n) :
    (MLPoly.one n).coeff m = if Monomial.one n = m then 1 else 0 := by
  dsimp only [MLPoly.one, MLPoly.coeff]
  rw [intSum_cons, intSum_nil, Int.add_zero]

/-- Coefficient of `m` in `MLPoly.const n c`. -/
@[simp] theorem MLPoly.coeff_const {n : Nat} (c : Int) (m : Monomial n) :
    (MLPoly.const n c).coeff m = if Monomial.one n = m then c else 0 := by
  dsimp only [MLPoly.const, MLPoly.coeff]
  by_cases hc : c = 0
  · subst hc
    simp only [↓reduceIte, intSum_nil]
    split_ifs <;> rfl
  · simp only [hc, ↓reduceIte, intSum_cons, intSum_nil, Int.add_zero]

/-- Coefficient of `m` in `p.add q` is `p.coeff m + q.coeff m`. -/
@[simp] theorem MLPoly.coeff_add {n : Nat} (p q : MLPoly n) (m : Monomial n) :
    (p.add q).coeff m = p.coeff m + q.coeff m :=
  intSum_append p.terms q.terms _

/-- Coefficient of `m` in `p.scale c` is `c * p.coeff m`. -/
@[simp] theorem MLPoly.coeff_scale {n : Nat} (c : Int) (p : MLPoly n) (m : Monomial n) :
    (p.scale c).coeff m = c * p.coeff m := by
  dsimp only [MLPoly.scale, MLPoly.coeff]
  split_ifs with hc
  · subst hc; rw [intSum_nil, Int.zero_mul]
  · rw [intSum_map, intSum_mul_left]
    refine intSum_congr fun mc _ => ?_
    split_ifs <;> simp only [Int.mul_zero]

/-- Coefficient of `m` in `p.neg` is `-p.coeff m`. -/
@[simp] theorem MLPoly.coeff_neg {n : Nat} (p : MLPoly n) (m : Monomial n) : p.neg.coeff m = -p.coeff m := by
  dsimp only [MLPoly.neg]
  rw [MLPoly.coeff_scale]
  omega

/-- Coefficient of `m` in `p.sub q` is `p.coeff m - q.coeff m`. -/
@[simp] theorem MLPoly.coeff_sub {n : Nat} (p q : MLPoly n) (m : Monomial n) :
    (p.sub q).coeff m = p.coeff m - q.coeff m := by
  dsimp only [MLPoly.sub]
  rw [MLPoly.coeff_add, MLPoly.coeff_neg]
  omega

/-- Sparse support summation identity over `Int`: summing `mc.2 * f mc.1` over `p.terms`
equals summing `p.coeff m * f m` over any duplicate-free superset `S` of `p`'s monomials. -/
theorem MLPoly.intSum_terms_eq_on_support {n : Nat} (p : MLPoly n) (S : List (Monomial n))
    (hnd : S.Nodup) (hsub : ∀ mc ∈ p.terms, mc.1 ∈ S) (f : Monomial n → Int) :
    intSum p.terms (fun mc => mc.2 * f mc.1) = intSum S (fun m => p.coeff m * f m) := by
  have hR : intSum S (fun m => p.coeff m * f m) =
      intSum S (fun m => intSum p.terms (fun mc => (if mc.1 = m then mc.2 else 0) * f m)) := by
    refine intSum_congr fun m _ => ?_
    dsimp only [MLPoly.coeff]
    rw [intSum_mul_right]
  rw [hR, intSum_comm]
  refine intSum_congr fun mc hmc => ?_
  have hsingle := intSum_single_nodup hnd (hsub mc hmc)
    (f := fun m => (if mc.1 = m then mc.2 else 0) * f m)
    fun w _ hne => by
      have hne' : mc.1 ≠ w := fun h => hne h.symm
      simp only [hne', ↓reduceIte, Int.zero_mul]
  rw [hsingle]
  simp only [↓reduceIte]

/-- Compressing `p` preserves every monomial coefficient (`p.compress.Equiv p`). -/
theorem MLPoly.compress_equiv {n : Nat} (p : MLPoly n) : p.compress.Equiv p := by
  intro m
  suffices h : ∀ (ms : List (Monomial n)), ms.Nodup →
      intSum (ms.filterMap fun x => let c := p.coeff x; if c = 0 then none else some (x, c))
        (fun mc => if mc.1 = m then mc.2 else 0) =
      if m ∈ ms then p.coeff m else 0 by
    change intSum ((dedupLits (p.terms.map Prod.fst)).filterMap fun x =>
        let c := p.coeff x; if c = 0 then none else some (x, c))
      (fun mc => if mc.1 = m then mc.2 else 0) = p.coeff m
    rw [h (dedupLits (p.terms.map Prod.fst)) (nodup_dedupLits _)]
    split_ifs with hm
    · rfl
    · have hnm : m ∉ p.terms.map Prod.fst := fun hmem => hm (mem_dedupLits.mpr hmem)
      exact (coeff_eq_zero_of_not_mem_fst hnm).symm
  intro ms hnd
  induction ms with
  | nil => simp only [List.filterMap_nil, intSum_nil, List.not_mem_nil, ↓reduceIte]
  | cons x xs ih =>
      obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
      by_cases hc : p.coeff x = 0
      · simp only [List.filterMap_cons, hc, ↓reduceIte]
        rw [ih hxs_nd]
        by_cases hmx : m = x
        · subst hmx
          simp only [List.mem_cons, true_or, ↓reduceIte, hx_nin, hc]
        · simp only [List.mem_cons, hmx, false_or]
      · simp only [List.filterMap_cons, hc, ↓reduceIte]
        rw [intSum_cons, ih hxs_nd]
        by_cases hmx : m = x
        · subst hmx
          simp only [↓reduceIte, List.mem_cons, true_or, hx_nin, Int.add_zero]
        · have hxm : x ≠ m := fun e => hmx e.symm
          simp only [hxm, ↓reduceIte, Int.zero_add, List.mem_cons, hmx, false_or]

/-- Coefficient formula for `p.mul q` expressed over duplicate-free monomial supports. -/
theorem MLPoly.coeff_mul_on_supports {n : Nat} (p q : MLPoly n)
    (Sp Sq : List (Monomial n)) (hndP : Sp.Nodup) (hndQ : Sq.Nodup)
    (hsubP : ∀ mc ∈ p.terms, mc.1 ∈ Sp) (hsubQ : ∀ mc ∈ q.terms, mc.1 ∈ Sq)
    (m : Monomial n) :
    (p.mul q).coeff m =
      intSum Sp (fun m₁ => p.coeff m₁ *
        intSum Sq (fun m₂ => q.coeff m₂ * (if m₁.mul m₂ = m then 1 else 0))) := by
  change intSum (p.terms.flatMap fun mc₁ => q.terms.map fun mc₂ => (mc₁.1.mul mc₂.1, mc₁.2 * mc₂.2))
      (fun mc => if mc.1 = m then mc.2 else 0) = _
  rw [intSum_flatMap]
  have hstep1 : intSum p.terms (fun mc₁ =>
      intSum (q.terms.map fun mc₂ => (mc₁.1.mul mc₂.1, mc₁.2 * mc₂.2))
        (fun mc => if mc.1 = m then mc.2 else 0)) =
      intSum p.terms (fun mc₁ => mc₁.2 *
        intSum q.terms (fun mc₂ => mc₂.2 * (if mc₁.1.mul mc₂.1 = m then 1 else 0))) := by
    refine intSum_congr fun mc₁ _ => ?_
    rw [intSum_map, intSum_mul_left]
    refine intSum_congr fun mc₂ _ => ?_
    split_ifs <;> simp only [Int.mul_one, Int.mul_zero]
  rw [hstep1]
  have hstep2 : intSum p.terms (fun mc₁ => mc₁.2 *
      intSum q.terms (fun mc₂ => mc₂.2 * (if mc₁.1.mul mc₂.1 = m then 1 else 0))) =
      intSum p.terms (fun mc₁ => mc₁.2 *
        intSum Sq (fun m₂ => q.coeff m₂ * (if mc₁.1.mul m₂ = m then 1 else 0))) := by
    refine intSum_congr fun mc₁ _ => ?_
    exact congrArg (mc₁.2 * ·)
      (MLPoly.intSum_terms_eq_on_support q Sq hndQ hsubQ (fun m₂ => if mc₁.1.mul m₂ = m then 1 else 0))
  rw [hstep2]
  exact MLPoly.intSum_terms_eq_on_support p Sp hndP hsubP
    (fun m₁ => intSum Sq (fun m₂ => q.coeff m₂ * (if m₁.mul m₂ = m then 1 else 0)))

/-- Addition of multilinear polynomials respects `MLPoly.Equiv`. -/
theorem MLPoly.equiv_add {n : Nat} {p₁ p₂ q₁ q₂ : MLPoly n}
    (hp : p₁.Equiv p₂) (hq : q₁.Equiv q₂) : (p₁.add q₁).Equiv (p₂.add q₂) :=
  fun m => by rw [MLPoly.coeff_add, MLPoly.coeff_add, hp m, hq m]

/-- Scalar multiplication respects `MLPoly.Equiv`. -/
theorem MLPoly.equiv_scale {n : Nat} (c : Int) {p₁ p₂ : MLPoly n}
    (hp : p₁.Equiv p₂) : (p₁.scale c).Equiv (p₂.scale c) :=
  fun m => by rw [MLPoly.coeff_scale, MLPoly.coeff_scale, hp m]

/-- Multilinear multiplication respects `MLPoly.Equiv` in both arguments. -/
theorem MLPoly.equiv_mul {n : Nat} {p₁ p₂ q₁ q₂ : MLPoly n}
    (hp : p₁.Equiv p₂) (hq : q₁.Equiv q₂) : (p₁.mul q₁).Equiv (p₂.mul q₂) := by
  intro m
  let Sp := dedupLits ((p₁.terms ++ p₂.terms).map Prod.fst)
  let Sq := dedupLits ((q₁.terms ++ q₂.terms).map Prod.fst)
  have hndP : Sp.Nodup := nodup_dedupLits _
  have hndQ : Sq.Nodup := nodup_dedupLits _
  have hsubP1 : ∀ mc ∈ p₁.terms, mc.1 ∈ Sp := fun mc h =>
    mem_dedupLits.mpr (List.mem_map.mpr ⟨mc, List.mem_append_left _ h, rfl⟩)
  have hsubP2 : ∀ mc ∈ p₂.terms, mc.1 ∈ Sp := fun mc h =>
    mem_dedupLits.mpr (List.mem_map.mpr ⟨mc, List.mem_append_right _ h, rfl⟩)
  have hsubQ1 : ∀ mc ∈ q₁.terms, mc.1 ∈ Sq := fun mc h =>
    mem_dedupLits.mpr (List.mem_map.mpr ⟨mc, List.mem_append_left _ h, rfl⟩)
  have hsubQ2 : ∀ mc ∈ q₂.terms, mc.1 ∈ Sq := fun mc h =>
    mem_dedupLits.mpr (List.mem_map.mpr ⟨mc, List.mem_append_right _ h, rfl⟩)
  rw [MLPoly.coeff_mul_on_supports p₁ q₁ Sp Sq hndP hndQ hsubP1 hsubQ1 m,
      MLPoly.coeff_mul_on_supports p₂ q₂ Sp Sq hndP hndQ hsubP2 hsubQ2 m]
  refine intSum_congr fun m₁ _ => ?_
  rw [hp m₁]
  congr 1
  refine intSum_congr fun m₂ _ => ?_
  rw [hq m₂]

/-- Left multiplicative identity `1 · p ≡ p` for `MLPoly.mul`. -/
theorem MLPoly.one_mul_equiv {n : Nat} (p : MLPoly n) : ((MLPoly.one n).mul p).Equiv p := by
  intro m
  dsimp only [MLPoly.one, MLPoly.mul, MLPoly.coeff]
  rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, intSum_map]
  refine intSum_congr fun mc _ => ?_
  rw [Monomial.one_mul, Int.one_mul]

/-- Right multiplicative identity `p · 1 ≡ p` for `MLPoly.mul`. -/
theorem MLPoly.mul_one_equiv {n : Nat} (p : MLPoly n) : (p.mul (MLPoly.one n)).Equiv p := by
  intro m
  dsimp only [MLPoly.one, MLPoly.mul, MLPoly.coeff]
  rw [intSum_flatMap]
  refine intSum_congr fun mc _ => ?_
  rw [List.map_cons, List.map_nil, intSum_cons, intSum_nil, Int.add_zero, Monomial.mul_one, Int.mul_one]

/-- Commutativity `p · q ≡ q · p` of `MLPoly.mul`. -/
theorem MLPoly.mul_comm_equiv {n : Nat} (p q : MLPoly n) : (p.mul q).Equiv (q.mul p) := by
  intro m
  dsimp only [MLPoly.mul, MLPoly.coeff]
  rw [intSum_flatMap, intSum_flatMap]
  have h1 : intSum p.terms (fun mc₁ =>
      intSum (q.terms.map fun mc₂ => (mc₁.1.mul mc₂.1, mc₁.2 * mc₂.2))
        (fun mc => if mc.1 = m then mc.2 else 0)) =
      intSum p.terms (fun mc₁ => intSum q.terms (fun mc₂ =>
        if mc₁.1.mul mc₂.1 = m then mc₁.2 * mc₂.2 else 0)) :=
    intSum_congr fun _ _ => intSum_map _ _ _
  have h2 : intSum q.terms (fun mc₂ =>
      intSum (p.terms.map fun mc₁ => (mc₂.1.mul mc₁.1, mc₂.2 * mc₁.2))
        (fun mc => if mc.1 = m then mc.2 else 0)) =
      intSum q.terms (fun mc₂ => intSum p.terms (fun mc₁ =>
        if mc₂.1.mul mc₁.1 = m then mc₂.2 * mc₁.2 else 0)) :=
    intSum_congr fun _ _ => intSum_map _ _ _
  rw [h1, h2, intSum_comm]
  refine intSum_congr fun mc₂ _ => intSum_congr fun mc₁ _ => ?_
  rw [Monomial.mul_comm mc₁.1 mc₂.1, Int.mul_comm mc₁.2 mc₂.2]

/-- Associativity `(p · q) · r ≡ p · (q · r)` of `MLPoly.mul`. -/
theorem MLPoly.mul_assoc_equiv {n : Nat} (p q r : MLPoly n) : ((p.mul q).mul r).Equiv (p.mul (q.mul r)) := by
  intro m
  dsimp only [MLPoly.mul, MLPoly.coeff]
  have hL : intSum ((p.terms.flatMap fun mc₁ => q.terms.map fun mc₂ => (mc₁.1.mul mc₂.1, mc₁.2 * mc₂.2)).flatMap
      fun x => r.terms.map fun mc₃ => (x.1.mul mc₃.1, x.2 * mc₃.2))
      (fun mc => if mc.1 = m then mc.2 else 0) =
      intSum p.terms (fun mc₁ => intSum q.terms (fun mc₂ => intSum r.terms (fun mc₃ =>
        if (mc₁.1.mul mc₂.1).mul mc₃.1 = m then (mc₁.2 * mc₂.2) * mc₃.2 else 0))) := by
    rw [intSum_flatMap, intSum_flatMap]
    refine intSum_congr fun mc₁ _ => ?_
    rw [intSum_map]
    refine intSum_congr fun mc₂ _ => ?_
    exact intSum_map _ _ _
  have hR : intSum (p.terms.flatMap fun mc₁ =>
      (q.terms.flatMap fun mc₂ => r.terms.map fun mc₃ => (mc₂.1.mul mc₃.1, mc₂.2 * mc₃.2)).map
        fun y => (mc₁.1.mul y.1, mc₁.2 * y.2))
      (fun mc => if mc.1 = m then mc.2 else 0) =
      intSum p.terms (fun mc₁ => intSum q.terms (fun mc₂ => intSum r.terms (fun mc₃ =>
        if mc₁.1.mul (mc₂.1.mul mc₃.1) = m then mc₁.2 * (mc₂.2 * mc₃.2) else 0))) := by
    rw [intSum_flatMap]
    refine intSum_congr fun mc₁ _ => ?_
    rw [intSum_map, intSum_flatMap]
    refine intSum_congr fun mc₂ _ => ?_
    exact intSum_map _ _ _
  rw [hL, hR]
  refine intSum_congr fun mc₁ _ => intSum_congr fun mc₂ _ => intSum_congr fun mc₃ _ => ?_
  rw [Monomial.mul_assoc, Int.mul_assoc]

/-- Left distributivity `p · (q + r) ≡ p · q + p · r` for `MLPoly.mul`. -/
theorem MLPoly.mul_add_equiv {n : Nat} (p q r : MLPoly n) : (p.mul (q.add r)).Equiv ((p.mul q).add (p.mul r)) := by
  intro m
  dsimp only [MLPoly.mul, MLPoly.add, MLPoly.coeff]
  rw [intSum_append, intSum_flatMap, intSum_flatMap, intSum_flatMap, ← intSum_add]
  refine intSum_congr fun mc₁ _ => ?_
  rw [List.map_append, intSum_append]

/-- Right distributivity `(p + q) · r ≡ p · r + q · r` for `MLPoly.mul`. -/
theorem MLPoly.add_mul_equiv {n : Nat} (p q r : MLPoly n) : ((p.add q).mul r).Equiv ((p.mul r).add (q.mul r)) := by
  intro m
  dsimp only [MLPoly.mul, MLPoly.add, MLPoly.coeff]
  rw [List.flatMap_append]

/-- Scalar compatibility `(c · p) · q ≡ c · (p · q)` for `MLPoly.mul`. -/
theorem MLPoly.scale_mul_equiv {n : Nat} (c : Int) (p q : MLPoly n) :
    ((p.scale c).mul q).Equiv ((p.mul q).scale c) := by
  intro m
  rw [MLPoly.coeff_scale]
  dsimp only [MLPoly.scale]
  split_ifs with hc
  · subst hc
    rw [Int.zero_mul]; rfl
  · dsimp only [MLPoly.mul, MLPoly.coeff]
    rw [intSum_flatMap, intSum_map, intSum_flatMap, intSum_mul_left]
    refine intSum_congr fun mc₁ _ => ?_
    rw [intSum_map, intSum_map, intSum_mul_left]
    refine intSum_congr fun mc₂ _ => ?_
    split_ifs with hm
    · exact Int.mul_assoc c mc₁.2 mc₂.2
    · exact (Int.mul_zero c).symm

/-- Syntactic maximum degree over non-zero listed terms of `p : MLPoly n`. -/
def MLPoly.maxDeg {n : Nat} (p : MLPoly n) : Nat :=
  p.terms.foldl (fun d mc => if mc.2 = 0 then d else max d mc.1.deg) 0
private theorem maxDeg_foldl_bound {n : Nat} (ts : List (Monomial n × Int)) (init : Nat) :
    init ≤ ts.foldl (fun d mc => if mc.2 = 0 then d else max d mc.1.deg) init ∧
    (∀ mc ∈ ts, mc.2 ≠ 0 →
      mc.1.deg ≤ ts.foldl (fun d mc => if mc.2 = 0 then d else max d mc.1.deg) init) := by
  induction ts generalizing init with
  | nil => exact ⟨Nat.le_refl init, fun _ h => nomatch h⟩
  | cons mc rest ih =>
      dsimp only [List.foldl_cons]
      split_ifs with hc
      · obtain ⟨h1, h2⟩ := ih init
        refine ⟨h1, fun x hx hnz => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact False.elim (hnz hc)
        · exact h2 x hmem hnz
      · obtain ⟨h1, h2⟩ := ih (max init mc.1.deg)
        refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun x hx hnz => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact Nat.le_trans (Nat.le_max_right _ _) h1
        · exact h2 x hmem hnz
private theorem maxDeg_foldl_le {n : Nat} (ts : List (Monomial n × Int)) (init B : Nat)
    (hinit : init ≤ B) (hall : ∀ mc ∈ ts, mc.2 ≠ 0 → mc.1.deg ≤ B) :
    ts.foldl (fun d mc => if mc.2 = 0 then d else max d mc.1.deg) init ≤ B := by
  induction ts generalizing init with
  | nil => exact hinit
  | cons mc rest ih =>
      dsimp only [List.foldl_cons]
      split_ifs with hc
      · exact ih init hinit (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      · refine ih (max init mc.1.deg)
          (Nat.max_le.mpr ⟨hinit, hall mc List.mem_cons_self hc⟩)
          (fun x hx => hall x (List.mem_cons_of_mem _ hx))

/-- Every non-zero term in `p.terms` has monomial degree at most `p.maxDeg`. -/
theorem MLPoly.deg_le_maxDeg_of_mem {n : Nat} {p : MLPoly n} {mc : Monomial n × Int}
    (hmc : mc ∈ p.terms) (hnz : mc.2 ≠ 0) : mc.1.deg ≤ p.maxDeg :=
  (maxDeg_foldl_bound p.terms 0).2 mc hmc hnz

/-- Upper-bound criterion for `p.maxDeg ≤ B`. -/
theorem MLPoly.maxDeg_le_iff {n : Nat} (p : MLPoly n) (B : Nat) :
    p.maxDeg ≤ B ↔ ∀ mc ∈ p.terms, mc.2 ≠ 0 → mc.1.deg ≤ B :=
  ⟨fun h _mc hmc hnz => Nat.le_trans (p.deg_le_maxDeg_of_mem hmc hnz) h,
   fun hall => maxDeg_foldl_le p.terms 0 B (Nat.zero_le B) hall⟩

/-- Any monomial with non-zero coefficient in `p` has degree at most `p.maxDeg`. -/
theorem MLPoly.deg_le_maxDeg_of_coeff_ne_zero {n : Nat} {p : MLPoly n} {m : Monomial n}
    (h : p.coeff m ≠ 0) : m.deg ≤ p.maxDeg := by
  by_contra hgt
  apply h
  refine intSum_zero_of_all_zero fun mc hmc => ?_
  by_cases h1 : mc.1 = m
  · subst h1
    by_cases h2 : mc.2 = 0
    · simp only [↓reduceIte, h2]
    · exact False.elim (hgt (p.deg_le_maxDeg_of_mem hmc h2))
  · simp only [h1, ↓reduceIte]

/-- Computable semantic degree of `p` (maximum `m.deg` over monomials with `p.coeff m ≠ 0`). -/
def MLPoly.semDeg {n : Nat} (p : MLPoly n) : Nat :=
  p.compress.maxDeg

/-- `p.semDeg ≤ d` holds iff every monomial `m` with `p.coeff m ≠ 0` satisfies `m.deg ≤ d`. -/
theorem MLPoly.semDeg_le_iff {n : Nat} (p : MLPoly n) (d : Nat) :
    p.semDeg ≤ d ↔ ∀ m : Monomial n, p.coeff m ≠ 0 → m.deg ≤ d := by
  dsimp only [MLPoly.semDeg]
  rw [MLPoly.maxDeg_le_iff]
  constructor
  · intro h m hnz
    have hmem_fst : m ∈ dedupLits (p.terms.map Prod.fst) := by
      apply mem_dedupLits.mpr
      by_contra hnot
      exact hnz (coeff_eq_zero_of_not_mem_fst hnot)
    have hmc : (m, p.coeff m) ∈ p.compress.terms := by
      dsimp only [MLPoly.compress]
      refine List.mem_filterMap.mpr ⟨m, hmem_fst, ?_⟩
      simp only [hnz, ↓reduceIte]
    exact h (m, p.coeff m) hmc hnz
  · intro h mc hmc _
    dsimp only [MLPoly.compress] at hmc
    obtain ⟨m, _, hfm⟩ := List.mem_filterMap.mp hmc
    by_cases hz : p.coeff m = 0
    · simp only [hz, ↓reduceIte] at hfm; cases hfm
    · simp only [hz, ↓reduceIte, Option.some.injEq] at hfm
      rw [← hfm]
      exact h m hz

/-- Semantic degree is invariant under `MLPoly.Equiv`. -/
theorem MLPoly.semDeg_eq_of_equiv {n : Nat} {p q : MLPoly n} (h : p.Equiv q) : p.semDeg = q.semDeg := by
  apply Nat.le_antisymm
  · rw [MLPoly.semDeg_le_iff]
    intro m hm
    exact (MLPoly.semDeg_le_iff q q.semDeg).mp (Nat.le_refl _) m (by rwa [← h m])
  · rw [MLPoly.semDeg_le_iff]
    intro m hm
    exact (MLPoly.semDeg_le_iff p p.semDeg).mp (Nat.le_refl _) m (by rwa [h m])

/-- Semantic degree never exceeds syntactic `maxDeg`. -/
theorem MLPoly.semDeg_le_maxDeg {n : Nat} (p : MLPoly n) : p.semDeg ≤ p.maxDeg :=
  (MLPoly.semDeg_le_iff p p.maxDeg).mpr fun _ h => p.deg_le_maxDeg_of_coeff_ne_zero h

/-- `maxDeg` of `p.add q` is at most `max p.maxDeg q.maxDeg`. -/
theorem MLPoly.maxDeg_add_le {n : Nat} (p q : MLPoly n) : (p.add q).maxDeg ≤ max p.maxDeg q.maxDeg := by
  rw [MLPoly.maxDeg_le_iff]
  intro mc hmc hnz
  rcases List.mem_append.mp hmc with hp | hq
  · exact Nat.le_trans (p.deg_le_maxDeg_of_mem hp hnz) (Nat.le_max_left _ _)
  · exact Nat.le_trans (q.deg_le_maxDeg_of_mem hq hnz) (Nat.le_max_right _ _)

/-- `maxDeg` of `p.scale c` is at most `p.maxDeg`. -/
theorem MLPoly.maxDeg_scale_le {n : Nat} (c : Int) (p : MLPoly n) : (p.scale c).maxDeg ≤ p.maxDeg := by
  rw [MLPoly.maxDeg_le_iff]
  dsimp only [MLPoly.scale]
  split_ifs with hc
  · intro _ h; cases h
  · intro mc hmc hnz
    obtain ⟨mc₀, hmc₀, rfl⟩ := List.mem_map.mp hmc
    have hnz₀ : mc₀.2 ≠ 0 := fun h0 => hnz (by dsimp only; rw [h0, Int.mul_zero])
    dsimp only
    exact p.deg_le_maxDeg_of_mem hmc₀ hnz₀

/-- `maxDeg` of `p.mul q` is at most `p.maxDeg + q.maxDeg`. -/
theorem MLPoly.maxDeg_mul_le {n : Nat} (p q : MLPoly n) : (p.mul q).maxDeg ≤ p.maxDeg + q.maxDeg := by
  rw [MLPoly.maxDeg_le_iff]
  intro mc hmc hnz
  dsimp only [MLPoly.mul] at hmc
  obtain ⟨mc₁, hmc₁, hmap⟩ := List.mem_flatMap.mp hmc
  obtain ⟨mc₂, hmc₂, rfl⟩ := List.mem_map.mp hmap
  have h1 : mc₁.2 ≠ 0 := fun h0 => hnz (by dsimp only; rw [h0, Int.zero_mul])
  have h2 : mc₂.2 ≠ 0 := fun h0 => hnz (by dsimp only; rw [h0, Int.mul_zero])
  exact Nat.le_trans (Monomial.deg_mul_le mc₁.1 mc₂.1)
    (Nat.add_le_add (p.deg_le_maxDeg_of_mem hmc₁ h1) (q.deg_le_maxDeg_of_mem hmc₂ h2))

/-- Evaluate `p : MLPoly n` at Boolean assignment `a : Assignment n`. -/
def MLPoly.eval {n : Nat} (p : MLPoly n) (a : Assignment n) : Int :=
  intSum p.terms (fun mc => if mc.1.eval a then mc.2 else 0)

/-- Equivalent multilinear polynomials evaluate identically on every `{0, 1}^n` assignment. -/
theorem MLPoly.eval_eq_of_equiv {n : Nat} {p q : MLPoly n} (h : p.Equiv q) (a : Assignment n) :
    p.eval a = q.eval a := by
  let S := dedupLits ((p.terms ++ q.terms).map Prod.fst)
  have hnd : S.Nodup := nodup_dedupLits _
  have hpS : ∀ mc ∈ p.terms, mc.1 ∈ S := fun mc hm =>
    mem_dedupLits.mpr (List.mem_map.mpr ⟨mc, List.mem_append_left _ hm, rfl⟩)
  have hqS : ∀ mc ∈ q.terms, mc.1 ∈ S := fun mc hm =>
    mem_dedupLits.mpr (List.mem_map.mpr ⟨mc, List.mem_append_right _ hm, rfl⟩)
  have rew : ∀ (r : MLPoly n), (∀ mc ∈ r.terms, mc.1 ∈ S) →
      r.eval a = intSum S (fun m => r.coeff m * (if m.eval a then 1 else 0)) := by
    intro r hrS
    rw [← MLPoly.intSum_terms_eq_on_support r S hnd hrS]
    refine intSum_congr fun mc _ => ?_
    cases mc.1.eval a <;> simp only [↓reduceIte, Bool.false_eq_true, Int.mul_zero, Int.mul_one]
  rw [rew p hpS, rew q hqS]
  exact intSum_congr fun m _ => by rw [h m]

/-- `MLPoly.zero` evaluates to `0`. -/
@[simp] theorem MLPoly.eval_zero {n : Nat} (a : Assignment n) : (MLPoly.zero n).eval a = 0 := rfl

/-- `MLPoly.one` evaluates to `1`. -/
@[simp] theorem MLPoly.eval_one {n : Nat} (a : Assignment n) : (MLPoly.one n).eval a = 1 := by
  dsimp only [MLPoly.one, MLPoly.eval]
  rw [intSum_cons, intSum_nil, Monomial.eval_one, Int.add_zero]
  rfl

/-- `MLPoly.const n c` evaluates to `c`. -/
@[simp] theorem MLPoly.eval_const {n : Nat} (c : Int) (a : Assignment n) : (MLPoly.const n c).eval a = c := by
  dsimp only [MLPoly.const, MLPoly.eval]
  split_ifs with hc
  · exact hc.symm
  · rw [intSum_cons, intSum_nil, Monomial.eval_one, Int.add_zero]; rfl

/-- `(p.add q).eval a = p.eval a + q.eval a`. -/
@[simp] theorem MLPoly.eval_add {n : Nat} (p q : MLPoly n) (a : Assignment n) :
    (p.add q).eval a = p.eval a + q.eval a :=
  intSum_append p.terms q.terms _

/-- `(p.scale c).eval a = c * p.eval a`. -/
@[simp] theorem MLPoly.eval_scale {n : Nat} (c : Int) (p : MLPoly n) (a : Assignment n) :
    (p.scale c).eval a = c * p.eval a := by
  dsimp only [MLPoly.scale, MLPoly.eval]
  split_ifs with hc
  · subst hc; rw [intSum_nil, Int.zero_mul]
  · rw [intSum_map, intSum_mul_left]
    refine intSum_congr fun mc _ => ?_
    cases mc.1.eval a <;> simp only [↓reduceIte, Bool.false_eq_true, Int.mul_zero]

/-- `(p.mul q).eval a = p.eval a * q.eval a` (`x_v² = x_v` soundness on `{0, 1}^n`). -/
@[simp] theorem MLPoly.eval_mul {n : Nat} (p q : MLPoly n) (a : Assignment n) :
    (p.mul q).eval a = p.eval a * q.eval a := by
  dsimp only [MLPoly.mul, MLPoly.eval]
  rw [intSum_flatMap, intSum_mul_right]
  refine intSum_congr fun mc₁ _ => ?_
  rw [intSum_map, intSum_mul_left]
  refine intSum_congr fun mc₂ _ => ?_
  rw [Monomial.eval_mul]
  cases mc₁.1.eval a <;> cases mc₂.1.eval a <;>
    simp only [Bool.and_self, Bool.true_and, Bool.false_and, ↓reduceIte, Bool.false_eq_true,
      Int.zero_mul, Int.mul_zero]

/-! ## Section 2: Literal-Conjunction Juntas (`JuntaTerm`) & Static Sherali–Adams (`SAProof`) -/

/-- Linear multilinear polynomial `litPoly l` encoding literal `l` (`x_v` or `1 - x_v`). -/
def litPoly {n : Nat} (l : Lit n) : MLPoly n :=
  if l.sign then MLPoly.var l.var
  else ⟨[(Monomial.one n, 1), (Monomial.var l.var, -1)]⟩

/-- Evaluating `litPoly l` on `a` returns `1` if `l.eval a = true` and `0` otherwise. -/
@[simp] theorem litPoly_eval {n : Nat} (l : Lit n) (a : Assignment n) :
    (litPoly l).eval a = if l.eval a then 1 else 0 := by
  rcases l with ⟨v, (_ | _)⟩ <;> cases h : a v <;>
    simp only [litPoly, MLPoly.var, MLPoly.eval, Lit.eval, h, Bool.false_eq_true, ↓reduceIte,
      intSum_cons, intSum_nil, Monomial.eval_one, Monomial.eval_var] <;> rfl

/-- Every literal polynomial `litPoly l` has syntactic degree at most `1`. -/
theorem litPoly_maxDeg_le {n : Nat} (l : Lit n) : (litPoly l).maxDeg ≤ 1 := by
  rw [MLPoly.maxDeg_le_iff]
  intro mc hmc _
  rcases l with ⟨v, (_ | _)⟩
  · dsimp only [litPoly] at hmc
    rcases List.mem_cons.mp hmc with rfl | hrest
    · exact Nat.zero_le 1
    · obtain rfl := List.mem_singleton.mp hrest
      exact Nat.le_refl 1
  · dsimp only [litPoly, MLPoly.var] at hmc
    obtain rfl := List.mem_singleton.mp hmc
    exact Nat.le_refl 1

/-- Partition of unity `litPoly l + litPoly (negLit l) ≡ 1`. -/
theorem litPoly_add_negLit_equiv {n : Nat} (l : Lit n) :
    ((litPoly l).add (litPoly (negLit l))).Equiv (MLPoly.one n) := by
  intro m
  rcases l with ⟨v, (_ | _)⟩ <;>
    simp only [negLit, litPoly, MLPoly.var, MLPoly.add, MLPoly.one, MLPoly.coeff,
      Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte,
      List.cons_append, List.nil_append, intSum_cons, intSum_nil, Int.add_zero] <;>
    (split_ifs <;> omega)

/-- Complementary annihilation `litPoly l · litPoly (negLit l) ≡ 0` modulo `x_v² = x_v`. -/
theorem litPoly_mul_negLit_equiv {n : Nat} (l : Lit n) :
    ((litPoly l).mul (litPoly (negLit l))).Equiv (MLPoly.zero n) := by
  intro m
  rcases l with ⟨v, (_ | _)⟩ <;>
    simp only [negLit, litPoly, MLPoly.var, MLPoly.mul, MLPoly.zero, MLPoly.coeff,
      Bool.false_eq_true, Bool.not_false, Bool.not_true, ↓reduceIte,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
      List.append_nil, List.cons_append, List.nil_append, intSum_cons, intSum_nil,
      Monomial.one_mul, Monomial.mul_one, Monomial.mul_self] <;>
    (split_ifs <;> omega)

/-- Boolean idempotence `litPoly l · litPoly l ≡ litPoly l` modulo `x_v² = x_v`. -/
theorem litPoly_mul_self_equiv {n : Nat} (l : Lit n) : ((litPoly l).mul (litPoly l)).Equiv (litPoly l) := by
  intro m
  rcases l with ⟨v, (_ | _)⟩ <;>
    simp only [litPoly, MLPoly.var, MLPoly.mul, MLPoly.coeff, Bool.false_eq_true, ↓reduceIte,
      List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
      List.append_nil, List.cons_append, List.nil_append, intSum_cons, intSum_nil,
      Monomial.one_mul, Monomial.mul_one, Monomial.mul_self] <;>
    (split_ifs <;> omega)

/-- Literal-conjunction junta `∏_{l ∈ lits} litPoly l` (`∏_{i ∈ I} x_i · ∏_{j ∈ J} (1 - x_j)`). -/
structure JuntaTerm (n : Nat) where
  lits : List (Lit n)
  deriving DecidableEq, Repr

/-- Constant-`1` empty junta (`lits = []`). -/
def JuntaTerm.one (n : Nat) : JuntaTerm n := ⟨[]⟩

/-- Single-literal junta (`lits = [l]`). -/
def JuntaTerm.ofLit {n : Nat} (l : Lit n) : JuntaTerm n := ⟨[l]⟩

/-- Construct `∏_{i ∈ pos} x_i · ∏_{j ∈ neg} (1 - x_j)` from positive and negative variable lists. -/
def JuntaTerm.mkPosNeg {n : Nat} (pos neg : List (Fin n)) : JuntaTerm n :=
  ⟨pos.map (fun i => ⟨i, true⟩) ++ neg.map (fun j => ⟨j, false⟩)⟩

/-- Product of two literal-conjunction juntas. -/
def JuntaTerm.mul {n : Nat} (J₁ J₂ : JuntaTerm n) : JuntaTerm n :=
  ⟨J₁.lits ++ J₂.lits⟩

/-- Degree of a junta: number of distinct literals `|dedupLits J.lits|`. -/
def JuntaTerm.deg {n : Nat} (J : JuntaTerm n) : Nat :=
  (dedupLits J.lits).length

/-- Constant-`1` junta has degree `0`. -/
@[simp] theorem JuntaTerm.deg_one (n : Nat) : (JuntaTerm.one n).deg = 0 := rfl

/-- Single-literal junta has degree `1`. -/
@[simp] theorem JuntaTerm.deg_ofLit {n : Nat} (l : Lit n) : (JuntaTerm.ofLit l).deg = 1 := rfl

/-- Subadditivity of junta degree under `JuntaTerm.mul`. -/
theorem JuntaTerm.deg_mul_le {n : Nat} (J₁ J₂ : JuntaTerm n) : (J₁.mul J₂).deg ≤ J₁.deg + J₂.deg :=
  clauseWidth_append_le J₁.lits J₂.lits

/-- Exact degree `|I| + |J|` of `JuntaTerm.mkPosNeg I J` when `I` and `J` are duplicate-free. -/
theorem JuntaTerm.deg_mkPosNeg {n : Nat} {pos neg : List (Fin n)} (hpos : pos.Nodup) (hneg : neg.Nodup) :
    (JuntaTerm.mkPosNeg pos neg).deg = pos.length + neg.length := by
  have hnd : (JuntaTerm.mkPosNeg pos neg).lits.Nodup := by
    dsimp only [JuntaTerm.mkPosNeg]
    refine List.nodup_append.mpr ⟨hpos.map (fun _ _ h => by cases h; rfl),
      hneg.map (fun _ _ h => by cases h; rfl), fun a ha b hb hab => ?_⟩
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hb
    cases hab
  have hlen : ∀ (ls : List (Lit n)), ls.Nodup → (dedupLits ls).length = ls.length := by
    intro ls hls
    induction ls with
    | nil => rfl
    | cons x xs ih =>
        obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hls
        dsimp only [dedupLits]
        have hfalse : DAGResolutionWidthSize.memBool x xs = false := by
          cases hm : DAGResolutionWidthSize.memBool x xs with
          | false => rfl
          | true =>
              exfalso
              have : x ∈ dedupLits (x :: xs) := mem_dedupLits.mpr List.mem_cons_self
              dsimp only [dedupLits] at this
              rw [hm] at this
              simp only [↓reduceIte] at this
              exact hx (mem_dedupLits.mp this)
        rw [hfalse]
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, ih hxs]
  dsimp only [JuntaTerm.deg]
  rw [hlen _ hnd]
  simp only [JuntaTerm.mkPosNeg, List.length_append, List.length_map]

/-- Boolean evaluation of `J : JuntaTerm n` on `a : Assignment n` (`true` iff all literals hold). -/
def JuntaTerm.evalBool {n : Nat} (J : JuntaTerm n) (a : Assignment n) : Bool :=
  J.lits.all (fun l => l.eval a)
private def listLitPoly {n : Nat} : List (Lit n) → MLPoly n
  | [] => MLPoly.one n
  | l :: ls => ((litPoly l).mul (listLitPoly ls)).compress
private theorem listLitPoly_nil {n : Nat} : listLitPoly ([] : List (Lit n)) = MLPoly.one n := rfl
private theorem listLitPoly_cons_equiv {n : Nat} (l : Lit n) (ls : List (Lit n)) :
    (listLitPoly (l :: ls)).Equiv ((litPoly l).mul (listLitPoly ls)) :=
  MLPoly.compress_equiv _

/-- Expand `J : JuntaTerm n` to its canonical compressed multilinear polynomial over `dedupLits J.lits`. -/
def JuntaTerm.toMLPoly {n : Nat} (J : JuntaTerm n) : MLPoly n :=
  listLitPoly (dedupLits J.lits)
private theorem listLitPoly_maxDeg_le {n : Nat} : ∀ (ls : List (Lit n)), (listLitPoly ls).maxDeg ≤ ls.length
  | [] => by
      rw [listLitPoly_nil, MLPoly.maxDeg_le_iff]
      intro mc hmc _
      obtain rfl := List.mem_singleton.mp hmc
      exact Nat.le_refl 0
  | l :: ls => by
      dsimp only [listLitPoly]
      have h1 : (((litPoly l).mul (listLitPoly ls)).compress).maxDeg ≤
          ((litPoly l).mul (listLitPoly ls)).maxDeg :=
        MLPoly.semDeg_le_maxDeg _
      have h2 := MLPoly.maxDeg_mul_le (litPoly l) (listLitPoly ls)
      have h3 := litPoly_maxDeg_le l
      have h4 := listLitPoly_maxDeg_le ls
      simp only [List.length_cons]
      omega

/-- Syntactic degree of `J.toMLPoly` is bounded by `J.deg`. -/
theorem JuntaTerm.toMLPoly_maxDeg_le {n : Nat} (J : JuntaTerm n) : J.toMLPoly.maxDeg ≤ J.deg :=
  listLitPoly_maxDeg_le (dedupLits J.lits)
private theorem listLitPoly_append_equiv {n : Nat} (xs ys : List (Lit n)) :
    (listLitPoly (xs ++ ys)).Equiv ((listLitPoly xs).mul (listLitPoly ys)) := by
  induction xs with
  | nil =>
      rw [List.nil_append, listLitPoly_nil]
      exact (MLPoly.one_mul_equiv (listLitPoly ys)).symm
  | cons l ls ih =>
      rw [List.cons_append]
      refine (listLitPoly_cons_equiv l (ls ++ ys)).trans ?_
      refine (MLPoly.equiv_mul (MLPoly.Equiv.refl _) ih).trans ?_
      refine (MLPoly.mul_assoc_equiv (litPoly l) (listLitPoly ls) (listLitPoly ys)).symm.trans ?_
      exact MLPoly.equiv_mul (listLitPoly_cons_equiv l ls).symm (MLPoly.Equiv.refl _)
private theorem mul_litPoly_absorb_of_mem {n : Nat} {l : Lit n} {ls : List (Lit n)}
    (hmem : l ∈ ls) : ((litPoly l).mul (listLitPoly ls)).Equiv (listLitPoly ls) := by
  induction ls with
  | nil => cases hmem
  | cons x xs ih =>
      rcases List.mem_cons.mp hmem with rfl | hxs
      · refine (MLPoly.equiv_mul (MLPoly.Equiv.refl _) (listLitPoly_cons_equiv l xs)).trans ?_
        refine (MLPoly.mul_assoc_equiv (litPoly l) (litPoly l) (listLitPoly xs)).symm.trans ?_
        refine (MLPoly.equiv_mul (litPoly_mul_self_equiv l) (MLPoly.Equiv.refl _)).trans ?_
        exact (listLitPoly_cons_equiv l xs).symm
      · refine (MLPoly.equiv_mul (MLPoly.Equiv.refl _) (listLitPoly_cons_equiv x xs)).trans ?_
        refine (MLPoly.mul_assoc_equiv (litPoly l) (litPoly x) (listLitPoly xs)).symm.trans ?_
        refine (MLPoly.equiv_mul (MLPoly.mul_comm_equiv (litPoly l) (litPoly x)) (MLPoly.Equiv.refl _)).trans ?_
        refine (MLPoly.mul_assoc_equiv (litPoly x) (litPoly l) (listLitPoly xs)).trans ?_
        refine (MLPoly.equiv_mul (MLPoly.Equiv.refl _) (ih hxs)).trans ?_
        exact (listLitPoly_cons_equiv x xs).symm
private theorem listLitPoly_subset_absorb {n : Nat} {xs ys : List (Lit n)}
    (hsub : ∀ l ∈ xs, l ∈ ys) : ((listLitPoly xs).mul (listLitPoly ys)).Equiv (listLitPoly ys) := by
  induction xs with
  | nil =>
      rw [listLitPoly_nil]
      exact MLPoly.one_mul_equiv (listLitPoly ys)
  | cons l ls ih =>
      refine (MLPoly.equiv_mul (listLitPoly_cons_equiv l ls) (MLPoly.Equiv.refl _)).trans ?_
      refine (MLPoly.mul_assoc_equiv (litPoly l) (listLitPoly ls) (listLitPoly ys)).trans ?_
      refine (MLPoly.equiv_mul (MLPoly.Equiv.refl _)
        (ih fun x hx => hsub x (List.mem_cons_of_mem _ hx))).trans ?_
      exact mul_litPoly_absorb_of_mem (hsub l List.mem_cons_self)
private theorem listLitPoly_equiv_of_mem_iff {n : Nat} {xs ys : List (Lit n)}
    (h : ∀ l : Lit n, l ∈ xs ↔ l ∈ ys) : (listLitPoly xs).Equiv (listLitPoly ys) := by
  have h1 := listLitPoly_subset_absorb (xs := xs) (ys := ys) (fun l hl => (h l).mp hl)
  have h2 := listLitPoly_subset_absorb (xs := ys) (ys := xs) (fun l hl => (h l).mpr hl)
  exact h2.symm.trans ((MLPoly.mul_comm_equiv _ _).trans h1)

/-- Juntas with identical literal sets expand to multilinearly equivalent polynomials. -/
theorem JuntaTerm.toMLPoly_equiv_of_mem_iff {n : Nat} {J₁ J₂ : JuntaTerm n}
    (h : ∀ l : Lit n, l ∈ J₁.lits ↔ l ∈ J₂.lits) : J₁.toMLPoly.Equiv J₂.toMLPoly :=
  listLitPoly_equiv_of_mem_iff fun l => by rw [mem_dedupLits, mem_dedupLits, h l]

/-- `(J₁.mul J₂).toMLPoly` is multilinearly equivalent to `J₁.toMLPoly.mul J₂.toMLPoly`. -/
theorem JuntaTerm.toMLPoly_mul_equiv {n : Nat} (J₁ J₂ : JuntaTerm n) :
    (J₁.mul J₂).toMLPoly.Equiv (J₁.toMLPoly.mul J₂.toMLPoly) := by
  dsimp only [JuntaTerm.toMLPoly, JuntaTerm.mul]
  refine (listLitPoly_equiv_of_mem_iff (ys := dedupLits J₁.lits ++ dedupLits J₂.lits) ?_).trans
    (listLitPoly_append_equiv _ _)
  intro l
  rw [mem_dedupLits, List.mem_append, List.mem_append, mem_dedupLits, mem_dedupLits]

/-- `(JuntaTerm.one n).toMLPoly` equals `MLPoly.one n`. -/
@[simp] theorem JuntaTerm.toMLPoly_one (n : Nat) : (JuntaTerm.one n).toMLPoly = MLPoly.one n := rfl

/-- `(JuntaTerm.ofLit l).toMLPoly` is equivalent to `litPoly l`. -/
theorem JuntaTerm.toMLPoly_ofLit_equiv {n : Nat} (l : Lit n) : (JuntaTerm.ofLit l).toMLPoly.Equiv (litPoly l) := by
  dsimp only [JuntaTerm.ofLit, JuntaTerm.toMLPoly, dedupLits, DAGResolutionWidthSize.memBool,
    List.any_nil]
  exact (listLitPoly_cons_equiv l []).trans (MLPoly.mul_one_equiv (litPoly l))

/-- Multiplying `J.toMLPoly` by `litPoly l` when `negLit l ∈ J.lits` annihilates to `0`. -/
theorem JuntaTerm.mul_litPoly_eq_zero_of_negLit_mem {n : Nat} {J : JuntaTerm n} {l : Lit n}
    (hmem : negLit l ∈ J.lits) : ((litPoly l).mul J.toMLPoly).Equiv (MLPoly.zero n) := by
  have hn : negLit l ∈ dedupLits J.lits := mem_dedupLits.mpr hmem
  have habs := (mul_litPoly_absorb_of_mem hn).symm
  refine (MLPoly.equiv_mul (MLPoly.Equiv.refl _) habs).trans ?_
  refine (MLPoly.mul_assoc_equiv (litPoly l) (litPoly (negLit l)) _).symm.trans ?_
  refine (MLPoly.equiv_mul (litPoly_mul_negLit_equiv l) (MLPoly.Equiv.refl _)).trans ?_
  intro m
  rfl

/-- Evaluating `J.toMLPoly` on `a : Assignment n` gives `1` if `J.evalBool a` and `0` otherwise. -/
theorem JuntaTerm.toMLPoly_eval {n : Nat} (J : JuntaTerm n) (a : Assignment n) :
    J.toMLPoly.eval a = if J.evalBool a then 1 else 0 := by
  have hev_eq : J.evalBool a = (dedupLits J.lits).all (fun l => l.eval a) := by
    dsimp only [JuntaTerm.evalBool]
    cases h : J.lits.all (fun l => l.eval a) with
    | true =>
        exact (List.all_eq_true.mpr fun l hl => List.all_eq_true.mp h l (mem_dedupLits.mp hl)).symm
    | false =>
        cases h2 : (dedupLits J.lits).all (fun l => l.eval a) with
        | false => rfl
        | true =>
            exfalso
            have hall : J.lits.all (fun l => l.eval a) = true :=
              List.all_eq_true.mpr fun l hl => List.all_eq_true.mp h2 l (mem_dedupLits.mpr hl)
            rw [h] at hall; cases hall
  rw [hev_eq]
  dsimp only [JuntaTerm.toMLPoly]
  generalize dedupLits J.lits = ls
  induction ls with
  | nil =>
      rw [listLitPoly_nil, MLPoly.eval_one, List.all_nil]
      rfl
  | cons l rest ih =>
      rw [MLPoly.eval_eq_of_equiv (listLitPoly_cons_equiv l rest), MLPoly.eval_mul, litPoly_eval, ih, List.all_cons]
      cases l.eval a <;> cases rest.all (fun x => x.eval a) <;> rfl

/-- Every junta evaluates to a non-negative integer (`0` or `1`) on every `{0, 1}^n` assignment. -/
theorem JuntaTerm.toMLPoly_eval_nonneg {n : Nat} (J : JuntaTerm n) (a : Assignment n) : 0 ≤ J.toMLPoly.eval a := by
  rw [J.toMLPoly_eval a]
  cases J.evalBool a <;> omega

/-- Linear multilinear polynomial `∑_{l ∈ c} litPoly l - 1` encoding CNF clause `c`. -/
def clausePoly {n : Nat} (c : Clause n) : MLPoly n :=
  ((c.foldr (fun l acc => (litPoly l).add acc) (MLPoly.zero n)).add
    (MLPoly.const n (-1))).compress

/-- Formal axiom degree of clause `c` (`0` for the empty clause `[]`, `1` for non-empty clauses). -/
def clauseAxDeg {n : Nat} (c : Clause n) : Nat :=
  if c.isEmpty then 0 else 1
private theorem foldr_litPoly_eval {n : Nat} (c : Clause n) (a : Assignment n) :
    (c.foldr (fun l acc => (litPoly l).add acc) (MLPoly.zero n)).eval a =
      intSum c (fun l => if l.eval a then 1 else 0) := by
  induction c with
  | nil => rw [List.foldr_nil, MLPoly.eval_zero, intSum_nil]
  | cons l ls ih =>
      rw [List.foldr_cons, MLPoly.eval_add, litPoly_eval, intSum_cons, ih]

/-- Evaluating `clausePoly c` equals `(∑_{l ∈ c} [l.eval a]) - 1`. -/
theorem clausePoly_eval_eq {n : Nat} (c : Clause n) (a : Assignment n) :
    (clausePoly c).eval a = intSum c (fun l => if l.eval a then 1 else 0) - 1 := by
  dsimp only [clausePoly]
  rw [MLPoly.eval_eq_of_equiv (MLPoly.compress_equiv _), MLPoly.eval_add, foldr_litPoly_eval, MLPoly.eval_const]
  omega

/-- Every assignment satisfying clause `c` satisfies `0 ≤ (clausePoly c).eval a`. -/
theorem clausePoly_eval_nonneg {n : Nat} (c : Clause n) (a : Assignment n)
    (hc : c.eval a = true) : 0 ≤ (clausePoly c).eval a := by
  rw [clausePoly_eval_eq]
  obtain ⟨l₀, hl₀, hev₀⟩ := (Clause.eval_eq_true_iff c a).mp hc
  have hge1 : ∀ (xs : Clause n), l₀ ∈ xs → 1 ≤ intSum xs (fun l => if l.eval a then (1 : Int) else 0) := by
    intro xs hmem₀
    induction xs with
    | nil => cases hmem₀
    | cons l ls ih =>
        rw [intSum_cons]
        have hnn : 0 ≤ intSum ls (fun x => if x.eval a then (1 : Int) else 0) :=
          intSum_nonneg_all fun x _ => by cases x.eval a <;> omega
        rcases List.mem_cons.mp hmem₀ with rfl | hmem
        · rw [hev₀]; simp only [↓reduceIte]; omega
        · have hl_nn : (0 : Int) ≤ if l.eval a then 1 else 0 := by cases l.eval a <;> omega
          have hls_ge := ih hmem
          omega
  have := hge1 c hl₀
  omega

/-- Syntactic degree of `clausePoly c` is bounded by `clauseAxDeg c` (`≤ 1`, and `0` on `[]`). -/
theorem clausePoly_maxDeg_le {n : Nat} (c : Clause n) : (clausePoly c).maxDeg ≤ clauseAxDeg c := by
  have hconst0 : (MLPoly.const n (-1)).maxDeg ≤ 0 := by
    rw [MLPoly.maxDeg_le_iff]
    intro mc hmc _
    obtain rfl : mc = (Monomial.one n, -1) := List.mem_singleton.mp hmc
    exact Nat.le_refl 0
  cases c with
  | nil =>
      dsimp only [clausePoly, clauseAxDeg, List.isEmpty]
      simp only [↓reduceIte, List.foldr_nil]
      refine Nat.le_trans (MLPoly.semDeg_le_maxDeg _) ?_
      have h0 : (MLPoly.zero n).maxDeg ≤ 0 := Nat.le_refl 0
      exact Nat.le_trans (MLPoly.maxDeg_add_le _ _) (Nat.max_le.mpr ⟨h0, hconst0⟩)
  | cons l ls =>
      dsimp only [clausePoly, clauseAxDeg, List.isEmpty]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine Nat.le_trans (MLPoly.semDeg_le_maxDeg _) ?_
      have hfold : ∀ (xs : Clause n), (xs.foldr (fun x acc => (litPoly x).add acc) (MLPoly.zero n)).maxDeg ≤ 1 := by
        intro xs
        induction xs with
        | nil => exact Nat.zero_le 1
        | cons x rest ih =>
            exact Nat.le_trans (MLPoly.maxDeg_add_le _ _)
              (Nat.max_le.mpr ⟨litPoly_maxDeg_le x, ih⟩)
      exact Nat.le_trans (MLPoly.maxDeg_add_le _ _)
        (Nat.max_le.mpr ⟨hfold (l :: ls), Nat.le_trans hconst0 (Nat.zero_le 1)⟩)

/-- General polynomial-axiom term `coeff · junta · axioms[axIdx]` for `SAPolyProof`. -/
structure SAPolyAxTerm (n : Nat) where
  coeff : Nat
  junta : JuntaTerm n
  axIdx : Nat
  deriving DecidableEq, Repr

/-- Non-negative junta term `coeff · junta` in a Sherali–Adams conical combination. -/
structure SAJuntaTerm (n : Nat) where
  coeff : Nat
  junta : JuntaTerm n
  deriving DecidableEq, Repr

/-- General static Sherali–Adams conical refutation of polynomial inequalities `f(x) ≥ 0` on `{0, 1}^n`. -/
structure SAPolyProof {n : Nat} (axioms : List (MLPoly n)) where
  denom : Nat
  denom_pos : 0 < denom
  axiomTerms : List (SAPolyAxTerm n)
  juntaTerms : List (SAJuntaTerm n)
  indices_valid : axiomTerms.all (fun t => decide (t.axIdx < axioms.length)) = true
  refutes :
    ((axiomTerms.foldr
        (fun t acc => ((t.junta.toMLPoly.mul (axioms.getD t.axIdx (MLPoly.zero n))).scale t.coeff).add acc)
        (MLPoly.zero n)).add
      (juntaTerms.foldr
        (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc)
        (MLPoly.zero n))).equivBool (MLPoly.const n (-(denom : Int))) = true

/-- **Unconditional Soundness of General Polynomial Sherali–Adams (`[propext, Quot.sound]`):**
If `SAPolyProof axioms` exists, no `{0, 1}^n` assignment `a` simultaneously satisfies `0 ≤ f.eval a`
for every `f ∈ axioms`. -/
theorem sa_sound {n : Nat} {axioms : List (MLPoly n)} (π : SAPolyProof axioms)
    (a : Assignment n) : ∃ f ∈ axioms, f.eval a < 0 := by
  by_contra hno
  have hall : ∀ f ∈ axioms, 0 ≤ f.eval a := fun f hf => by
    rcases Int.lt_trichotomy (f.eval a) 0 with hlt | heq | hgt
    · exact False.elim (hno ⟨f, hf, hlt⟩)
    · omega
    · omega
  have heq := MLPoly.eval_eq_of_equiv ((MLPoly.equivBool_eq_true_iff _ _).mp π.refutes) a
  rw [MLPoly.eval_add, MLPoly.eval_const] at heq
  have hax_nn : 0 ≤ (π.axiomTerms.foldr
      (fun t acc => ((t.junta.toMLPoly.mul (axioms.getD t.axIdx (MLPoly.zero n))).scale t.coeff).add acc)
      (MLPoly.zero n)).eval a := by
    suffices hgen : ∀ (ts : List (SAPolyAxTerm n)),
        (∀ t ∈ ts, decide (t.axIdx < axioms.length) = true) →
        0 ≤ (ts.foldr
          (fun t acc => ((t.junta.toMLPoly.mul (axioms.getD t.axIdx (MLPoly.zero n))).scale t.coeff).add acc)
          (MLPoly.zero n)).eval a from
      hgen π.axiomTerms (List.all_eq_true.mp π.indices_valid)
    intro ts hv
    induction ts with
    | nil => exact Int.le_refl 0
    | cons t rest ih =>
        rw [List.foldr_cons, MLPoly.eval_add, MLPoly.eval_scale, MLPoly.eval_mul]
        have hlt : t.axIdx < axioms.length := of_decide_eq_true (hv t List.mem_cons_self)
        have hmem : axioms.getD t.axIdx (MLPoly.zero n) ∈ axioms := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          exact List.getElem_mem hlt
        have hf_nn : 0 ≤ (axioms.getD t.axIdx (MLPoly.zero n)).eval a := hall _ hmem
        have hj_nn : 0 ≤ t.junta.toMLPoly.eval a := t.junta.toMLPoly_eval_nonneg a
        have hmul_nn : 0 ≤ (t.coeff : Int) * (t.junta.toMLPoly.eval a *
            (axioms.getD t.axIdx (MLPoly.zero n)).eval a) :=
          Int.mul_nonneg (Int.natCast_nonneg _) (Int.mul_nonneg hj_nn hf_nn)
        exact Int.add_nonneg hmul_nn (ih fun x hx => hv x (List.mem_cons_of_mem _ hx))
  have hju_nn : 0 ≤ (π.juntaTerms.foldr
      (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc) (MLPoly.zero n)).eval a := by
    induction π.juntaTerms with
    | nil => exact Int.le_refl 0
    | cons h hs ih =>
        rw [List.foldr_cons, MLPoly.eval_add, MLPoly.eval_scale]
        exact Int.add_nonneg
          (Int.mul_nonneg (Int.natCast_nonneg _) (h.junta.toMLPoly_eval_nonneg a)) ih
  have hd := π.denom_pos
  omega

/-- Clause-axiom junta multiplier term `coeff · junta · clausePoly clause` for CNF `SAProof`. -/
structure SAAxiomTerm (n : Nat) where
  coeff : Nat
  junta : JuntaTerm n
  clause : Clause n
  deriving DecidableEq, Repr

/-- Evaluate the multilinear polynomial of a conical combination `(axiomTerms, juntaTerms)`. -/
def saCombPoly {n : Nat} (axiomTerms : List (SAAxiomTerm n)) (juntaTerms : List (SAJuntaTerm n)) : MLPoly n :=
  (axiomTerms.foldr
      (fun t acc => ((t.junta.toMLPoly.mul (clausePoly t.clause)).scale t.coeff).add acc)
      (MLPoly.zero n)).add
    (juntaTerms.foldr
      (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc)
      (MLPoly.zero n))

/-- Compute `SA`-degree `max (deg(J_k) + deg(f_{a_k}), deg(H_m))` of `(axiomTerms, juntaTerms)`. -/
def saCombDegree {n : Nat} (axiomTerms : List (SAAxiomTerm n)) (juntaTerms : List (SAJuntaTerm n)) : Nat := max
    (axiomTerms.foldl (fun d t => max d (t.junta.deg + clauseAxDeg t.clause)) 0)
    (juntaTerms.foldl (fun d h => max d h.junta.deg) 0)

/-- Unverified Sherali–Adams conical derivation of target multilinear polynomial `target`. -/
structure SADerivation {n : Nat} (cnf : CNF n) where
  target : MLPoly n
  axiomTerms : List (SAAxiomTerm n)
  juntaTerms : List (SAJuntaTerm n)
  clauses_valid : axiomTerms.all (fun t => decide (t.clause ∈ cnf)) = true
  derives_target : (saCombPoly axiomTerms juntaTerms).Equiv target

/-- Degree of an `SADerivation`. -/
def SADerivation.degree {n : Nat} {cnf : CNF n} (D : SADerivation cnf) : Nat :=
  saCombDegree D.axiomTerms D.juntaTerms

/-- Static conical Sherali–Adams (`SA`) refutation of a CNF formula `cnf` (`100%` `Classical.choice`-free). -/
structure SAProof {n : Nat} (cnf : CNF n) where
  denom : Nat
  denom_pos : 0 < denom
  axiomTerms : List (SAAxiomTerm n)
  juntaTerms : List (SAJuntaTerm n)
  clauses_valid : axiomTerms.all (fun t => decide (t.clause ∈ cnf)) = true
  refutes : (saCombPoly axiomTerms juntaTerms).equivBool (MLPoly.const n (-(denom : Int))) = true
  deriving DecidableEq, Repr

/-- Sherali–Adams degree (`saDegree`) of `π : SAProof cnf`. -/
def SAProof.degree {n : Nat} {cnf : CNF n} (π : SAProof cnf) : Nat :=
  saCombDegree π.axiomTerms π.juntaTerms

/-- Alias `saDegree` for `SAProof.degree`. -/
abbrev saDegree {n : Nat} {cnf : CNF n} (π : SAProof cnf) : Nat := π.degree

/-- Total number of conical junta-axiom and pure-junta terms in `π : SAProof cnf`. -/
def SAProof.termCount {n : Nat} {cnf : CNF n} (π : SAProof cnf) : Nat :=
  π.axiomTerms.length + π.juntaTerms.length

/-- Bit and monomial size (`saSize`) of `π : SAProof cnf` accounting for `denom`, coefficients,
and literal/clause lengths. -/
def SAProof.size {n : Nat} {cnf : CNF n} (π : SAProof cnf) : Nat :=
  (Nat.log2 π.denom + 1) +
    π.axiomTerms.foldl (fun s t => s + (Nat.log2 t.coeff + 1) + t.junta.lits.length + t.clause.length + 1) 0 +
    π.juntaTerms.foldl (fun s h => s + (Nat.log2 h.coeff + 1) + h.junta.lits.length + 1) 0

/-- Alias `saSize` for `SAProof.size`. -/
abbrev saSize {n : Nat} {cnf : CNF n} (π : SAProof cnf) : Nat := π.size
private theorem foldl_max_ge_elem {α : Type} (xs : List α) (f : α → Nat) (init : Nat) :
    init ≤ xs.foldl (fun d x => max d (f x)) init ∧
    (∀ x ∈ xs, f x ≤ xs.foldl (fun d y => max d (f y)) init) := by
  induction xs generalizing init with
  | nil => exact ⟨Nat.le_refl init, fun _ h => nomatch h⟩
  | cons a rest ih =>
      obtain ⟨h1, h2⟩ := ih (max init (f a))
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right _ _) h1
      · exact h2 x hmem
private theorem foldl_max_le_bound {α : Type} (xs : List α) (f : α → Nat) (init B : Nat)
    (hinit : init ≤ B) (hall : ∀ x ∈ xs, f x ≤ B) : xs.foldl (fun d x => max d (f x)) init ≤ B := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons a rest ih =>
      exact ih (max init (f a))
        (Nat.max_le.mpr ⟨hinit, hall a List.mem_cons_self⟩)
        (fun x hx => hall x (List.mem_cons_of_mem _ hx))

/-- Every axiom-junta term `t ∈ π.axiomTerms` satisfies `t.junta.deg + clauseAxDeg t.clause ≤ π.degree`. -/
theorem SAProof.axiomTerm_deg_le {n : Nat} {cnf : CNF n} (π : SAProof cnf)
    {t : SAAxiomTerm n} (ht : t ∈ π.axiomTerms) : t.junta.deg + clauseAxDeg t.clause ≤ π.degree :=
  Nat.le_trans
    ((foldl_max_ge_elem π.axiomTerms (fun x => x.junta.deg + clauseAxDeg x.clause) 0).2 t ht)
    (Nat.le_max_left _ _)

/-- Every pure junta term `h ∈ π.juntaTerms` satisfies `h.junta.deg ≤ π.degree`. -/
theorem SAProof.juntaTerm_deg_le {n : Nat} {cnf : CNF n} (π : SAProof cnf)
    {h : SAJuntaTerm n} (hh : h ∈ π.juntaTerms) : h.junta.deg ≤ π.degree :=
  Nat.le_trans
    ((foldl_max_ge_elem π.juntaTerms (fun x => x.junta.deg) 0).2 h hh)
    (Nat.le_max_right _ _)

/-- Upper-bound characterization of `saCombDegree axT juT ≤ B`. -/
theorem saCombDegree_le_iff {n : Nat} (axT : List (SAAxiomTerm n)) (juT : List (SAJuntaTerm n)) (B : Nat) :
    saCombDegree axT juT ≤ B ↔
      (∀ t ∈ axT, t.junta.deg + clauseAxDeg t.clause ≤ B) ∧
      (∀ h ∈ juT, h.junta.deg ≤ B) := by
  dsimp only [saCombDegree]
  rw [Nat.max_le]
  exact ⟨fun ⟨h1, h2⟩ =>
      ⟨fun t ht => Nat.le_trans
        ((foldl_max_ge_elem axT (fun x => x.junta.deg + clauseAxDeg x.clause) 0).2 t ht) h1,
       fun h hh => Nat.le_trans
        ((foldl_max_ge_elem juT (fun x => x.junta.deg) 0).2 h hh) h2⟩,
    fun ⟨h1, h2⟩ =>
      ⟨foldl_max_le_bound axT (fun x => x.junta.deg + clauseAxDeg x.clause) 0 B (Nat.zero_le B) h1,
       foldl_max_le_bound juT (fun x => x.junta.deg) 0 B (Nat.zero_le B) h2⟩⟩

/-- **Unconditional CNF Soundness of Sherali–Adams (`[propext, Quot.sound]`):**
Any CNF admitting an `SAProof` has no `{0, 1}^n` satisfying assignment (`cnf.Unsatisfiable`). -/
theorem sa_cnf_sound {n : Nat} {cnf : CNF n} (π : SAProof cnf) : cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      have heq := MLPoly.eval_eq_of_equiv ((MLPoly.equivBool_eq_true_iff _ _).mp π.refutes) a
      dsimp only [saCombPoly] at heq
      rw [MLPoly.eval_add, MLPoly.eval_const] at heq
      have hax : 0 ≤ (π.axiomTerms.foldr
          (fun t acc => ((t.junta.toMLPoly.mul (clausePoly t.clause)).scale t.coeff).add acc)
          (MLPoly.zero n)).eval a := by
        suffices hgen : ∀ (ts : List (SAAxiomTerm n)),
            (∀ t ∈ ts, decide (t.clause ∈ cnf) = true) →
            0 ≤ (ts.foldr
              (fun t acc => ((t.junta.toMLPoly.mul (clausePoly t.clause)).scale t.coeff).add acc)
              (MLPoly.zero n)).eval a from
          hgen π.axiomTerms (List.all_eq_true.mp π.clauses_valid)
        intro ts hvalid
        induction ts with
        | nil => exact Int.le_refl 0
        | cons t rest ih =>
            rw [List.foldr_cons, MLPoly.eval_add, MLPoly.eval_scale, MLPoly.eval_mul]
            have hc_mem : t.clause ∈ cnf := of_decide_eq_true (hvalid t List.mem_cons_self)
            have hc_sat : t.clause.eval a = true := (CNF.eval_eq_true_iff cnf a).mp ha t.clause hc_mem
            have h1 := t.junta.toMLPoly_eval_nonneg a
            have h2 := clausePoly_eval_nonneg t.clause a hc_sat
            exact Int.add_nonneg
              (Int.mul_nonneg (Int.natCast_nonneg _) (Int.mul_nonneg h1 h2))
              (ih fun x hx => hvalid x (List.mem_cons_of_mem _ hx))
      have hju : 0 ≤ (π.juntaTerms.foldr
          (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc)
          (MLPoly.zero n)).eval a := by
        induction π.juntaTerms with
        | nil => exact Int.le_refl 0
        | cons h hs ih =>
            rw [List.foldr_cons, MLPoly.eval_add, MLPoly.eval_scale]
            exact Int.add_nonneg
              (Int.mul_nonneg (Int.natCast_nonneg _) (h.junta.toMLPoly_eval_nonneg a)) ih
      have hd := π.denom_pos
      omega

/-- Word-level soundness of `SAProof` wired to `OptimalProofSystems.unSatWord`. -/
theorem sa_sound_unSatWord {n : Nat} {cnf : CNF n} (π : SAProof cnf) :
    unSatWord (encodeFormula cnf.toFormula) = true :=
  (CNF.unsat_iff_unSatWord cnf).mp (sa_cnf_sound π)

/-- Concrete `CNFProofSystem` instance for static Sherali–Adams (`SAProof`). -/
def sheraliAdamsSystem : CNFProofSystem where
  Proof := SAProof
  size := SAProof.size
  sound := sa_cnf_sound

/-! ## Section 3: Dynamic Lovász–Schrijver (`LSProof`) & `r`-Round Embedding into `SA` -/

/-- Derived line in a dynamic Lovász–Schrijver derivation: polynomial, degree cap (`1` or `2`),
and cumulative lift-and-project round count. -/
structure LSLine (n : Nat) where
  poly : MLPoly n
  degBound : Nat
  round : Nat
  deriving DecidableEq, Repr

/-- Default zero `LSLine` (`0 ≥ 0`, degree `1`, round `0`). -/
def LSLine.zero (n : Nat) : LSLine n := ⟨MLPoly.zero n, 1, 0⟩

/-- Sequential derivation step in dynamic Lovász–Schrijver (`LS`). -/
inductive LSStep (n : Nat) where
  | axiomClause (c : Clause n)
  | axiomLit (l : Lit n)
  | axiomOne
  | add (i j : Nat)
  | scale (k : Nat) (i : Nat)
  | liftLit (l : Lit n) (i : Nat)
  | projectLinear (i : Nat)
  deriving DecidableEq, Repr

/-- Compute the `LSLine` produced by a single `LSStep` given prior lines `prev`. -/
def LSStep.evalLine {n : Nat} (prev : List (LSLine n)) : LSStep n → LSLine n
  | .axiomClause c => ⟨clausePoly c, 1, 0⟩
  | .axiomLit l => ⟨litPoly l, 1, 0⟩
  | .axiomOne => ⟨MLPoly.one n, 1, 0⟩
  | .add i j =>
      let li := prev.getD i (LSLine.zero n)
      let lj := prev.getD j (LSLine.zero n)
      ⟨(li.poly.add lj.poly).compress, max li.degBound lj.degBound, max li.round lj.round⟩
  | .scale k i =>
      let li := prev.getD i (LSLine.zero n)
      ⟨(li.poly.scale k).compress, li.degBound, li.round⟩
  | .liftLit l i =>
      let li := prev.getD i (LSLine.zero n)
      ⟨((litPoly l).mul li.poly).compress, 2, li.round + 1⟩
  | .projectLinear i =>
      let li := prev.getD i (LSLine.zero n)
      ⟨li.poly.compress, 1, li.round⟩

/-- Check validity of a single `LSStep` (enforcing `degBound ≤ 1` before `liftLit`, and
quadratic cancellation `semDeg ≤ 1` before `projectLinear`). -/
def LSStep.isValid {n : Nat} (cnf : CNF n) (prev : List (LSLine n)) : LSStep n → Bool
  | .axiomClause c => decide (c ∈ cnf)
  | .axiomLit _ => true
  | .axiomOne => true
  | .add i j => decide (i < prev.length) && decide (j < prev.length)
  | .scale _ i => decide (i < prev.length)
  | .liftLit _ i => decide (i < prev.length) && decide ((prev.getD i (LSLine.zero n)).degBound ≤ 1)
  | .projectLinear i => decide (i < prev.length) && decide ((prev.getD i (LSLine.zero n)).poly.semDeg ≤ 1)

/-- Execute a list of `LSStep`s, accumulating all derived `LSLine`s. -/
def lsRun {n : Nat} (prev : List (LSLine n)) : List (LSStep n) → List (LSLine n)
  | [] => prev
  | s :: ss => lsRun (prev ++ [s.evalLine prev]) ss

/-- Sequential validity predicate for a list of `LSStep`s. -/
def lsStepsValid {n : Nat} (cnf : CNF n) (prev : List (LSLine n)) : List (LSStep n) → Bool
  | [] => true
  | s :: ss => s.isValid cnf prev && lsStepsValid cnf (prev ++ [s.evalLine prev]) ss

/-- Length of `lsRun prev ss` equals `prev.length + ss.length`. -/
theorem lsRun_length {n : Nat} (prev : List (LSLine n)) (ss : List (LSStep n)) :
    (lsRun prev ss).length = prev.length + ss.length := by
  induction ss generalizing prev with
  | nil => exact (Nat.add_zero _).symm
  | cons s ss ih =>
      rw [lsRun, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- Dynamic Lovász–Schrijver (`LS`) refutation of `cnf` deriving `-denom` (`denom > 0`). -/
structure LSProof {n : Nat} (cnf : CNF n) where
  denom : Nat
  denom_pos : 0 < denom
  steps : List (LSStep n)
  valid : lsStepsValid cnf [] steps = true
  nonempty : steps ≠ []
  last_refutes :
    ((lsRun [] steps).getD (steps.length - 1) (LSLine.zero n)).poly.equivBool
      (MLPoly.const n (-(denom : Int))) = true
  deriving DecidableEq, Repr

/-- Proof size (`steps.length`) of a Lovász–Schrijver refutation. -/
def LSProof.size {n : Nat} {cnf : CNF n} (π : LSProof cnf) : Nat := π.steps.length

/-- Lift-and-project round complexity (`rank`) of a Lovász–Schrijver refutation. -/
def LSProof.rounds {n : Nat} {cnf : CNF n} (π : LSProof cnf) : Nat :=
  ((lsRun [] π.steps).getD (π.steps.length - 1) (LSLine.zero n)).round
private theorem lsStep_sound {n : Nat} {cnf : CNF n} {prev : List (LSLine n)} {s : LSStep n}
    (hs : s.isValid cnf prev = true) {a : Assignment n} (ha : cnf.eval a = true)
    (hprev : ∀ i < prev.length, 0 ≤ (prev.getD i (LSLine.zero n)).poly.eval a) :
    0 ≤ (s.evalLine prev).poly.eval a := by
  cases s with
  | axiomClause c =>
      have hc : c ∈ cnf := of_decide_eq_true hs
      exact clausePoly_eval_nonneg c a ((CNF.eval_eq_true_iff cnf a).mp ha c hc)
  | axiomLit l =>
      dsimp only [LSStep.evalLine]
      rw [litPoly_eval]
      cases l.eval a <;> omega
  | axiomOne =>
      dsimp only [LSStep.evalLine]
      rw [MLPoly.eval_one]; omega
  | add i j =>
      simp only [LSStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      dsimp only [LSStep.evalLine]
      rw [MLPoly.eval_eq_of_equiv (MLPoly.compress_equiv _), MLPoly.eval_add]
      exact Int.add_nonneg (hprev i hs.1) (hprev j hs.2)
  | scale k i =>
      have hi : i < prev.length := of_decide_eq_true hs
      dsimp only [LSStep.evalLine]
      rw [MLPoly.eval_eq_of_equiv (MLPoly.compress_equiv _), MLPoly.eval_scale]
      exact Int.mul_nonneg (Int.natCast_nonneg k) (hprev i hi)
  | liftLit l i =>
      simp only [LSStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      dsimp only [LSStep.evalLine]
      rw [MLPoly.eval_eq_of_equiv (MLPoly.compress_equiv _), MLPoly.eval_mul, litPoly_eval]
      have hl : (0 : Int) ≤ if l.eval a then 1 else 0 := by cases l.eval a <;> omega
      exact Int.mul_nonneg hl (hprev i hs.1)
  | projectLinear i =>
      simp only [LSStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      dsimp only [LSStep.evalLine]
      rw [MLPoly.eval_eq_of_equiv (MLPoly.compress_equiv _)]
      exact hprev i hs.1
private theorem lsSteps_sound_inv {n : Nat} (cnf : CNF n) (steps : List (LSStep n)) :
    ∀ (prev : List (LSLine n)) (a : Assignment n),
      cnf.eval a = true →
      lsStepsValid cnf prev steps = true →
      (∀ i < prev.length, 0 ≤ (prev.getD i (LSLine.zero n)).poly.eval a) →
      ∀ i < (lsRun prev steps).length,
        0 ≤ ((lsRun prev steps).getD i (LSLine.zero n)).poly.eval a := by
  induction steps with
  | nil => intro prev _ _ _ hprev i hi; exact hprev i hi
  | cons s ss ih =>
      intro prev a ha hv hprev i hi
      simp only [lsStepsValid, Bool.and_eq_true] at hv
      refine ih (prev ++ [s.evalLine prev]) a ha hv.2 (fun k hk => ?_) i hi
      rw [List.length_append, List.length_singleton] at hk
      by_cases hlt : k < prev.length
      · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
        exact hprev k hlt
      · have heq : k = prev.length := by omega
        subst heq
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        exact lsStep_sound hv.1 ha hprev

/-- **Unconditional Soundness of Dynamic Lovász–Schrijver (`[propext, Quot.sound]`):**
Any CNF admitting an `LSProof` is unsatisfiable. -/
theorem ls_sound {n : Nat} {cnf : CNF n} (π : LSProof cnf) : cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exfalso
      have hall := lsSteps_sound_inv cnf π.steps [] a ha π.valid
        (fun _ h => False.elim (Nat.not_lt_zero _ h))
      have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
      have hlt : π.steps.length - 1 < (lsRun [] π.steps).length := by
        rw [lsRun_length, List.length_nil, Nat.zero_add]
        exact Nat.sub_lt hpos Nat.one_pos
      have hnn := hall (π.steps.length - 1) hlt
      have heq := MLPoly.eval_eq_of_equiv ((MLPoly.equivBool_eq_true_iff _ _).mp π.last_refutes) a
      rw [MLPoly.eval_const] at heq
      have hd := π.denom_pos
      omega

/-- Word-level soundness of `LSProof` wired to `OptimalProofSystems.unSatWord`. -/
theorem ls_sound_unSatWord {n : Nat} {cnf : CNF n} (π : LSProof cnf) :
    unSatWord (encodeFormula cnf.toFormula) = true :=
  (CNF.unsat_iff_unSatWord cnf).mp (ls_sound π)

/-! ### Compiling `r`-Round `LSProof` into Degree-`(r + 1)` `SAProof` -/
private theorem saCombPoly_append {n : Nat} (ax₁ ax₂ : List (SAAxiomTerm n)) (ju₁ ju₂ : List (SAJuntaTerm n)) :
    (saCombPoly (ax₁ ++ ax₂) (ju₁ ++ ju₂)).Equiv
      ((saCombPoly ax₁ ju₁).add (saCombPoly ax₂ ju₂)) := by
  intro m
  dsimp only [saCombPoly]
  simp only [MLPoly.coeff_add]
  have hax : ∀ (xs ys : List (SAAxiomTerm n)), ((xs ++ ys).foldr
          (fun t acc => ((t.junta.toMLPoly.mul (clausePoly t.clause)).scale t.coeff).add acc)
          (MLPoly.zero n)).coeff m =
        (xs.foldr
          (fun t acc => ((t.junta.toMLPoly.mul (clausePoly t.clause)).scale t.coeff).add acc)
          (MLPoly.zero n)).coeff m +
        (ys.foldr
          (fun t acc => ((t.junta.toMLPoly.mul (clausePoly t.clause)).scale t.coeff).add acc)
          (MLPoly.zero n)).coeff m := by
    intro xs ys
    induction xs with
    | nil => simp only [List.nil_append, List.foldr_nil, MLPoly.coeff_zero, Int.zero_add]
    | cons t ts ih =>
        simp only [List.cons_append, List.foldr_cons, MLPoly.coeff_add, ih]
        omega
  have hju : ∀ (xs ys : List (SAJuntaTerm n)), ((xs ++ ys).foldr
          (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc)
          (MLPoly.zero n)).coeff m =
        (xs.foldr (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc) (MLPoly.zero n)).coeff m +
        (ys.foldr (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc) (MLPoly.zero n)).coeff m := by
    intro xs ys
    induction xs with
    | nil => simp only [List.nil_append, List.foldr_nil, MLPoly.coeff_zero, Int.zero_add]
    | cons h hs ih =>
        simp only [List.cons_append, List.foldr_cons, MLPoly.coeff_add, ih]
        omega
  rw [hax ax₁ ax₂, hju ju₁ ju₂]
  omega
private def SADerivation.add {n : Nat} {cnf : CNF n} {target : MLPoly n}
    (D₁ D₂ : SADerivation cnf) (ht : (D₁.target.add D₂.target).Equiv target) :
    SADerivation cnf where
  target := target
  axiomTerms := D₁.axiomTerms ++ D₂.axiomTerms
  juntaTerms := D₁.juntaTerms ++ D₂.juntaTerms
  clauses_valid := by rw [List.all_append, D₁.clauses_valid, D₂.clauses_valid]; rfl
  derives_target :=
    (saCombPoly_append _ _ _ _).trans
      ((MLPoly.equiv_add D₁.derives_target D₂.derives_target).trans ht)
private theorem SADerivation.add_deg_le {n : Nat} {cnf : CNF n} {target : MLPoly n}
    (D₁ D₂ : SADerivation cnf) (ht : (D₁.target.add D₂.target).Equiv target) :
    (SADerivation.add D₁ D₂ ht).degree ≤ max D₁.degree D₂.degree := by
  dsimp only [SADerivation.degree, SADerivation.add]
  rw [saCombDegree_le_iff]
  have ⟨h1a, h1j⟩ := (saCombDegree_le_iff D₁.axiomTerms D₁.juntaTerms D₁.degree).mp (Nat.le_refl _)
  have ⟨h2a, h2j⟩ := (saCombDegree_le_iff D₂.axiomTerms D₂.juntaTerms D₂.degree).mp (Nat.le_refl _)
  refine ⟨fun t ht => ?_, fun h hh => ?_⟩
  · rcases List.mem_append.mp ht with hL | hR
    · exact Nat.le_trans (h1a t hL) (Nat.le_max_left _ _)
    · exact Nat.le_trans (h2a t hR) (Nat.le_max_right _ _)
  · rcases List.mem_append.mp hh with hL | hR
    · exact Nat.le_trans (h1j h hL) (Nat.le_max_left _ _)
    · exact Nat.le_trans (h2j h hR) (Nat.le_max_right _ _)
private def SADerivation.scale {n : Nat} {cnf : CNF n} {target : MLPoly n}
    (k : Nat) (D : SADerivation cnf) (ht : (D.target.scale k).Equiv target) :
    SADerivation cnf where
  target := target
  axiomTerms := D.axiomTerms.map (fun t => { t with coeff := k * t.coeff })
  juntaTerms := D.juntaTerms.map (fun h => { h with coeff := k * h.coeff })
  clauses_valid := by
    refine List.all_eq_true.mpr fun t ht => ?_
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    exact List.all_eq_true.mp D.clauses_valid t₀ ht₀
  derives_target := by
    have hcomb : (saCombPoly (D.axiomTerms.map fun t => { t with coeff := k * t.coeff })
        (D.juntaTerms.map fun h => { h with coeff := k * h.coeff })).Equiv
        ((saCombPoly D.axiomTerms D.juntaTerms).scale k) := by
      intro m
      dsimp only [saCombPoly]
      rw [MLPoly.coeff_add, MLPoly.coeff_scale, MLPoly.coeff_add, Int.mul_add]
      congr 1
      · clear ht
        induction D.axiomTerms with
        | nil => simp only [List.map_nil, List.foldr_nil, MLPoly.coeff_zero, Int.mul_zero]
        | cons t ts ih =>
            simp only [List.map_cons, List.foldr_cons, MLPoly.coeff_add, MLPoly.coeff_scale,
              ih, Int.mul_add, Nat.cast_mul, Int.mul_assoc]
      · clear ht
        induction D.juntaTerms with
        | nil => simp only [List.map_nil, List.foldr_nil, MLPoly.coeff_zero, Int.mul_zero]
        | cons h hs ih =>
            simp only [List.map_cons, List.foldr_cons, MLPoly.coeff_add, MLPoly.coeff_scale,
              ih, Int.mul_add, Nat.cast_mul, Int.mul_assoc]
    exact hcomb.trans ((MLPoly.equiv_scale k D.derives_target).trans ht)
private theorem SADerivation.scale_deg_le {n : Nat} {cnf : CNF n} {target : MLPoly n}
    (k : Nat) (D : SADerivation cnf) (ht : (D.target.scale k).Equiv target) :
    (SADerivation.scale k D ht).degree ≤ D.degree := by
  dsimp only [SADerivation.degree, SADerivation.scale]
  rw [saCombDegree_le_iff]
  have ⟨ha, hj⟩ := (saCombDegree_le_iff D.axiomTerms D.juntaTerms D.degree).mp (Nat.le_refl _)
  refine ⟨fun t ht => ?_, fun h hh => ?_⟩
  · obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    exact ha t₀ ht₀
  · obtain ⟨h₀, hh₀, rfl⟩ := List.mem_map.mp hh
    exact hj h₀ hh₀
private def SADerivation.mulLit {n : Nat} {cnf : CNF n} {target : MLPoly n}
    (l : Lit n) (D : SADerivation cnf) (ht : ((litPoly l).mul D.target).Equiv target) :
    SADerivation cnf where
  target := target
  axiomTerms := D.axiomTerms.map (fun t => { t with junta := (JuntaTerm.ofLit l).mul t.junta })
  juntaTerms := D.juntaTerms.map (fun h => { h with junta := (JuntaTerm.ofLit l).mul h.junta })
  clauses_valid := by
    refine List.all_eq_true.mpr fun t ht => ?_
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    exact List.all_eq_true.mp D.clauses_valid t₀ ht₀
  derives_target := by
    have hcomb : (saCombPoly
        (D.axiomTerms.map fun t => { t with junta := (JuntaTerm.ofLit l).mul t.junta })
        (D.juntaTerms.map fun h => { h with junta := (JuntaTerm.ofLit l).mul h.junta })).Equiv
        ((litPoly l).mul (saCombPoly D.axiomTerms D.juntaTerms)) := by
      refine (MLPoly.equiv_add ?_ ?_).trans (MLPoly.mul_add_equiv (litPoly l) _ _).symm
      · induction D.axiomTerms with
        | nil =>
            dsimp only [List.map_nil, List.foldr_nil]
            intro m; dsimp only [MLPoly.mul, MLPoly.zero, MLPoly.coeff]
            rw [intSum_flatMap]; exact (intSum_zero_of_all_zero fun _ _ => intSum_nil _).symm
        | cons t ts ih =>
            dsimp only [List.map_cons, List.foldr_cons]
            refine (MLPoly.equiv_add ?_ ih).trans (MLPoly.mul_add_equiv (litPoly l) _ _).symm
            have hj : (((JuntaTerm.ofLit l).mul t.junta).toMLPoly.mul (clausePoly t.clause)).Equiv
                ((litPoly l).mul (t.junta.toMLPoly.mul (clausePoly t.clause))) := by
              refine (MLPoly.equiv_mul
                ((JuntaTerm.toMLPoly_mul_equiv _ _).trans
                  (MLPoly.equiv_mul (JuntaTerm.toMLPoly_ofLit_equiv l) (MLPoly.Equiv.refl _)))
                (MLPoly.Equiv.refl _)).trans ?_
              exact MLPoly.mul_assoc_equiv (litPoly l) t.junta.toMLPoly (clausePoly t.clause)
            refine (MLPoly.equiv_scale t.coeff hj).trans ?_
            refine (MLPoly.equiv_scale t.coeff (MLPoly.mul_comm_equiv (litPoly l) _)).trans ?_
            exact (MLPoly.scale_mul_equiv t.coeff _ (litPoly l)).symm.trans (MLPoly.mul_comm_equiv _ (litPoly l))
      · induction D.juntaTerms with
        | nil =>
            dsimp only [List.map_nil, List.foldr_nil]
            intro m; dsimp only [MLPoly.mul, MLPoly.zero, MLPoly.coeff]
            rw [intSum_flatMap]; exact (intSum_zero_of_all_zero fun _ _ => intSum_nil _).symm
        | cons h hs ih =>
            dsimp only [List.map_cons, List.foldr_cons]
            refine (MLPoly.equiv_add ?_ ih).trans (MLPoly.mul_add_equiv (litPoly l) _ _).symm
            have hj : ((JuntaTerm.ofLit l).mul h.junta).toMLPoly.Equiv
                ((litPoly l).mul h.junta.toMLPoly) :=
              (JuntaTerm.toMLPoly_mul_equiv _ _).trans
                (MLPoly.equiv_mul (JuntaTerm.toMLPoly_ofLit_equiv l) (MLPoly.Equiv.refl _))
            refine (MLPoly.equiv_scale h.coeff hj).trans ?_
            refine (MLPoly.equiv_scale h.coeff (MLPoly.mul_comm_equiv (litPoly l) _)).trans ?_
            exact (MLPoly.scale_mul_equiv h.coeff _ (litPoly l)).symm.trans (MLPoly.mul_comm_equiv _ (litPoly l))
    exact hcomb.trans ((MLPoly.equiv_mul (MLPoly.Equiv.refl _) D.derives_target).trans ht)
private theorem SADerivation.mulLit_deg_le {n : Nat} {cnf : CNF n} {target : MLPoly n}
    (l : Lit n) (D : SADerivation cnf) (ht : ((litPoly l).mul D.target).Equiv target) :
    (SADerivation.mulLit l D ht).degree ≤ D.degree + 1 := by
  have ⟨ha, hj⟩ := (saCombDegree_le_iff D.axiomTerms D.juntaTerms D.degree).mp (Nat.le_refl _)
  dsimp only [SADerivation.degree, SADerivation.mulLit]
  rw [saCombDegree_le_iff]
  refine ⟨fun t ht => ?_, fun h hh => ?_⟩
  · obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    dsimp only
    have hdeg := JuntaTerm.deg_mul_le (JuntaTerm.ofLit l) t₀.junta
    rw [JuntaTerm.deg_ofLit] at hdeg
    have hbase := ha t₀ ht₀
    dsimp only [SADerivation.degree] at hbase
    omega
  · obtain ⟨h₀, hh₀, rfl⟩ := List.mem_map.mp hh
    dsimp only
    have hdeg := JuntaTerm.deg_mul_le (JuntaTerm.ofLit l) h₀.junta
    rw [JuntaTerm.deg_ofLit] at hdeg
    have hbase := hj h₀ hh₀
    dsimp only [SADerivation.degree] at hbase
    omega
private def lsLineDefaultDeriv {n : Nat} (cnf : CNF n) : SADerivation cnf where
  target := MLPoly.zero n
  axiomTerms := []
  juntaTerms := []
  clauses_valid := rfl
  derives_target := fun _ => rfl
private def compileLSStep {n : Nat} (cnf : CNF n) (prev : List (LSLine n)) (derivs : List (SADerivation cnf))
    (hmatch : ∀ i < prev.length, (derivs.getD i (lsLineDefaultDeriv cnf)).target =
      (prev.getD i (LSLine.zero n)).poly)
    (s : LSStep n) (hs : s.isValid cnf prev = true) : SADerivation cnf :=
  match s, hs with
  | .axiomClause c, hc =>
      { target := clausePoly c
        axiomTerms := [⟨1, JuntaTerm.one n, c⟩]
        juntaTerms := []
        clauses_valid := by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact hc
        derives_target := fun m => by
          dsimp only [saCombPoly, List.foldr_cons, List.foldr_nil]
          rw [MLPoly.coeff_add, MLPoly.coeff_zero, Int.add_zero, MLPoly.coeff_add,
            MLPoly.coeff_zero, Int.add_zero, MLPoly.coeff_scale, Int.ofNat_one, Int.one_mul,
            JuntaTerm.toMLPoly_one]
          exact MLPoly.one_mul_equiv (clausePoly c) m }
  | .axiomLit l, _ =>
      { target := litPoly l
        axiomTerms := []
        juntaTerms := [⟨1, JuntaTerm.ofLit l⟩]
        clauses_valid := rfl
        derives_target := fun m => by
          dsimp only [saCombPoly, List.foldr_cons, List.foldr_nil]
          rw [MLPoly.coeff_add, MLPoly.coeff_zero, Int.zero_add, MLPoly.coeff_add,
            MLPoly.coeff_zero, Int.add_zero, MLPoly.coeff_scale, Int.ofNat_one, Int.one_mul]
          exact JuntaTerm.toMLPoly_ofLit_equiv l m }
  | .axiomOne, _ =>
      { target := MLPoly.one n
        axiomTerms := []
        juntaTerms := [⟨1, JuntaTerm.one n⟩]
        clauses_valid := rfl
        derives_target := fun m => by
          dsimp only [saCombPoly, List.foldr_cons, List.foldr_nil]
          rw [MLPoly.coeff_add, MLPoly.coeff_zero, Int.zero_add, MLPoly.coeff_add,
            MLPoly.coeff_zero, Int.add_zero, MLPoly.coeff_scale, Int.ofNat_one, Int.one_mul,
            JuntaTerm.toMLPoly_one] }
  | .add i j, hij =>
      let Di := derivs.getD i (lsLineDefaultDeriv cnf)
      let Dj := derivs.getD j (lsLineDefaultDeriv cnf)
      SADerivation.add Di Dj (by
        have hij' : i < prev.length ∧ j < prev.length := by
          simpa only [LSStep.isValid, Bool.and_eq_true, decide_eq_true_eq] using hij
        rw [hmatch i hij'.1, hmatch j hij'.2]
        exact (MLPoly.compress_equiv _).symm)
  | .scale k i, hi =>
      let Di := derivs.getD i (lsLineDefaultDeriv cnf)
      SADerivation.scale k Di (by
        have hi' : i < prev.length := of_decide_eq_true hi
        rw [hmatch i hi']
        exact (MLPoly.compress_equiv _).symm)
  | .liftLit l i, hli =>
      let Di := derivs.getD i (lsLineDefaultDeriv cnf)
      SADerivation.mulLit l Di (by
        have hli' : i < prev.length ∧ (prev.getD i (LSLine.zero n)).degBound ≤ 1 := by
          simpa only [LSStep.isValid, Bool.and_eq_true, decide_eq_true_eq] using hli
        rw [hmatch i hli'.1]
        exact (MLPoly.compress_equiv _).symm)
  | .projectLinear i, hpi =>
      let Di := derivs.getD i (lsLineDefaultDeriv cnf)
      { target := (prev.getD i (LSLine.zero n)).poly.compress
        axiomTerms := Di.axiomTerms
        juntaTerms := Di.juntaTerms
        clauses_valid := Di.clauses_valid
        derives_target := by
          have hpi' : i < prev.length ∧ (prev.getD i (LSLine.zero n)).poly.semDeg ≤ 1 := by
            simpa only [LSStep.isValid, Bool.and_eq_true, decide_eq_true_eq] using hpi
          refine Di.derives_target.trans ?_
          rw [hmatch i hpi'.1]
          exact (MLPoly.compress_equiv _).symm }
private theorem compileLSStep_spec {n : Nat} (cnf : CNF n) (prev : List (LSLine n))
    (derivs : List (SADerivation cnf))
    (hmatch : ∀ i < prev.length, (derivs.getD i (lsLineDefaultDeriv cnf)).target =
      (prev.getD i (LSLine.zero n)).poly)
    (hdeg : ∀ i < prev.length, (derivs.getD i (lsLineDefaultDeriv cnf)).degree ≤
      (prev.getD i (LSLine.zero n)).round + 1)
    (s : LSStep n) (hs : s.isValid cnf prev = true) :
    (compileLSStep cnf prev derivs hmatch s hs).target = (s.evalLine prev).poly ∧
    (compileLSStep cnf prev derivs hmatch s hs).degree ≤ (s.evalLine prev).round + 1 := by
  cases s with
  | axiomClause c =>
      dsimp only [compileLSStep, SADerivation.degree, LSStep.evalLine]
      refine ⟨rfl, ?_⟩
      rw [saCombDegree_le_iff]
      refine ⟨fun t ht => ?_, fun _ hh => by cases hh⟩
      obtain rfl := List.mem_singleton.mp ht
      dsimp only [JuntaTerm.deg_one, clauseAxDeg]
      cases c.isEmpty <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  | axiomLit l =>
      dsimp only [compileLSStep, SADerivation.degree, LSStep.evalLine]
      refine ⟨rfl, ?_⟩
      rw [saCombDegree_le_iff]
      refine ⟨(fun _ ht => nomatch ht), fun h hh => ?_⟩
      obtain rfl := List.mem_singleton.mp hh
      exact Nat.le_refl 1
  | axiomOne =>
      dsimp only [compileLSStep, SADerivation.degree, LSStep.evalLine]
      refine ⟨rfl, ?_⟩
      rw [saCombDegree_le_iff]
      refine ⟨(fun _ ht => nomatch ht), fun h hh => ?_⟩
      obtain rfl := List.mem_singleton.mp hh
      exact Nat.zero_le 1
  | add i j =>
      have hij : i < prev.length ∧ j < prev.length := by
        simpa only [LSStep.isValid, Bool.and_eq_true, decide_eq_true_eq] using hs
      have hi := hdeg i hij.1
      have hj := hdeg j hij.2
      dsimp only [SADerivation.degree] at hi hj
      dsimp only [compileLSStep, SADerivation.add, SADerivation.degree, LSStep.evalLine]
      refine ⟨rfl, ?_⟩
      rw [saCombDegree_le_iff]
      have ⟨h1a, h1j⟩ := (saCombDegree_le_iff _ _ _).mp hi
      have ⟨h2a, h2j⟩ := (saCombDegree_le_iff _ _ _).mp hj
      refine ⟨fun t ht => ?_, fun h hh => ?_⟩
      · rcases List.mem_append.mp ht with hL | hR
        · have := h1a t hL; omega
        · have := h2a t hR; omega
      · rcases List.mem_append.mp hh with hL | hR
        · have := h1j h hL; omega
        · have := h2j h hR; omega
  | scale k i =>
      have hi : i < prev.length := of_decide_eq_true hs
      dsimp only [compileLSStep, LSStep.evalLine]
      exact ⟨rfl, Nat.le_trans (SADerivation.scale_deg_le k _ _) (hdeg i hi)⟩
  | liftLit l i =>
      have hli : i < prev.length ∧ (prev.getD i (LSLine.zero n)).degBound ≤ 1 := by
        simpa only [LSStep.isValid, Bool.and_eq_true, decide_eq_true_eq] using hs
      dsimp only [compileLSStep, LSStep.evalLine]
      exact ⟨rfl, Nat.le_trans (SADerivation.mulLit_deg_le l _ _) (Nat.add_le_add_right (hdeg i hli.1) 1)⟩
  | projectLinear i =>
      have hpi : i < prev.length ∧ (prev.getD i (LSLine.zero n)).poly.semDeg ≤ 1 := by
        simpa only [LSStep.isValid, Bool.and_eq_true, decide_eq_true_eq] using hs
      dsimp only [compileLSStep, LSStep.evalLine]
      exact ⟨rfl, hdeg i hpi.1⟩
private def compileLSSteps {n : Nat} (cnf : CNF n) :
    ∀ (steps : List (LSStep n)) (prev : List (LSLine n)) (derivs : List (SADerivation cnf)),
      derivs.length = prev.length →
      (∀ i < prev.length, (derivs.getD i (lsLineDefaultDeriv cnf)).target =
        (prev.getD i (LSLine.zero n)).poly) →
      (∀ i < prev.length, (derivs.getD i (lsLineDefaultDeriv cnf)).degree ≤
        (prev.getD i (LSLine.zero n)).round + 1) →
      lsStepsValid cnf prev steps = true →
      { out : List (SADerivation cnf) //
        out.length = (lsRun prev steps).length ∧
        (∀ i < (lsRun prev steps).length,
          (out.getD i (lsLineDefaultDeriv cnf)).target =
            ((lsRun prev steps).getD i (LSLine.zero n)).poly ∧
          (out.getD i (lsLineDefaultDeriv cnf)).degree ≤
            ((lsRun prev steps).getD i (LSLine.zero n)).round + 1) }
  | [], prev, derivs, hlen, hmatch, hdeg, _ =>
      ⟨derivs, hlen, fun i hi => ⟨hmatch i hi, hdeg i hi⟩⟩
  | s :: ss, prev, derivs, hlen, hmatch, hdeg, hv =>
      have hv1 : s.isValid cnf prev = true := (Bool.and_eq_true _ _).mp hv |>.1
      have hv2 : lsStepsValid cnf (prev ++ [s.evalLine prev]) ss = true := (Bool.and_eq_true _ _).mp hv |>.2
      let Dnew := compileLSStep cnf prev derivs hmatch s hv1
      have hspec := compileLSStep_spec cnf prev derivs hmatch hdeg s hv1
      compileLSSteps cnf ss (prev ++ [s.evalLine prev]) (derivs ++ [Dnew])
        (by rw [List.length_append, List.length_append, List.length_singleton,
          List.length_singleton, hlen])
        (fun i hi => by
          rw [List.length_append, List.length_singleton] at hi
          by_cases hlt : i < prev.length
          · have hlt' : i < derivs.length := hlen ▸ hlt
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, List.getElem?_append_left hlt']
            exact hmatch i hlt
          · have heq : i = prev.length := by omega
            subst heq
            have hgetL : (derivs ++ [Dnew]).getD prev.length (lsLineDefaultDeriv cnf) = Dnew := by
              simp only [List.getD_eq_getElem?_getD]
              rw [← hlen, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                List.getElem?_cons_zero, Option.getD_some]
            have hgetR : (prev ++ [s.evalLine prev]).getD prev.length (LSLine.zero n) =
                s.evalLine prev := by
              simp only [List.getD_eq_getElem?_getD]
              rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                List.getElem?_cons_zero, Option.getD_some]
            rw [hgetL, hgetR]
            exact hspec.1)
        (fun i hi => by
          rw [List.length_append, List.length_singleton] at hi
          by_cases hlt : i < prev.length
          · have hlt' : i < derivs.length := hlen ▸ hlt
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, List.getElem?_append_left hlt']
            exact hdeg i hlt
          · have heq : i = prev.length := by omega
            subst heq
            have hgetL : (derivs ++ [Dnew]).getD prev.length (lsLineDefaultDeriv cnf) = Dnew := by
              simp only [List.getD_eq_getElem?_getD]
              rw [← hlen, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                List.getElem?_cons_zero, Option.getD_some]
            have hgetR : (prev ++ [s.evalLine prev]).getD prev.length (LSLine.zero n) =
                s.evalLine prev := by
              simp only [List.getD_eq_getElem?_getD]
              rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
                List.getElem?_cons_zero, Option.getD_some]
            rw [hgetL, hgetR]
            exact hspec.2)
        hv2

/-- Compile an `r`-round `LSProof cnf` into an explicit static `SAProof cnf` of degree `≤ r + 1`. -/
def lsToSA {n : Nat} {cnf : CNF n} (π : LSProof cnf) : SAProof cnf :=
  let compiled := compileLSSteps cnf π.steps [] [] rfl
    (fun _ h => False.elim (Nat.not_lt_zero _ h))
    (fun _ h => False.elim (Nat.not_lt_zero _ h))
    π.valid
  let lastD := compiled.val.getD (π.steps.length - 1) (lsLineDefaultDeriv cnf)
  { denom := π.denom
    denom_pos := π.denom_pos
    axiomTerms := lastD.axiomTerms
    juntaTerms := lastD.juntaTerms
    clauses_valid := lastD.clauses_valid
    refutes := by
      have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
      have hlt : π.steps.length - 1 < (lsRun [] π.steps).length := by
        rw [lsRun_length, List.length_nil, Nat.zero_add]
        exact Nat.sub_lt hpos Nat.one_pos
      have htarget := (compiled.property.2 (π.steps.length - 1) hlt).1
      have href := (MLPoly.equivBool_eq_true_iff _ _).mp π.last_refutes
      exact (MLPoly.equivBool_eq_true_iff _ _).mpr
        (lastD.derives_target.trans (htarget ▸ href)) }

/-- **Embedding `r`-Round Lovász–Schrijver into Degree-`(r + 1)` Sherali–Adams
(`ls_embeds_in_sa`, `[propext, Quot.sound]`):**
Every `r`-round Lovász–Schrijver refutation `π : LSProof cnf` compiles via `lsToSA π` to an
explicit static Sherali–Adams refutation of `SA`-degree `≤ π.rounds + 1`. -/
theorem ls_embeds_in_sa {n : Nat} {cnf : CNF n} (π : LSProof cnf) : (lsToSA π).degree ≤ π.rounds + 1 ∧
    ∃ σ : SAProof cnf, σ.degree ≤ π.rounds + 1 := by
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlt : π.steps.length - 1 < (lsRun [] π.steps).length := by
    rw [lsRun_length, List.length_nil, Nat.zero_add]
    exact Nat.sub_lt hpos Nat.one_pos
  let compiled := compileLSSteps cnf π.steps [] [] rfl
    (fun _ h => False.elim (Nat.not_lt_zero _ h))
    (fun _ h => False.elim (Nat.not_lt_zero _ h))
    π.valid
  have hdeg := (compiled.property.2 (π.steps.length - 1) hlt).2
  exact ⟨hdeg, lsToSA π, hdeg⟩

/-! ## Section 4: Sherali–Adams Pseudo-Expectations, LP Duality, & Local Distributions -/

/-- Sum a `ℚ`-valued function over a list. -/
def ratSum {α : Type} (l : List α) (f : α → ℚ) : ℚ :=
  match l with
  | [] => 0
  | x :: xs => f x + ratSum xs f

/-- `ratSum` over the empty list is `0`. -/
@[simp] theorem ratSum_nil {α : Type} (f : α → ℚ) : ratSum [] f = 0 := rfl

/-- `ratSum` over `x :: xs` is `f x + ratSum xs f`. -/
@[simp] theorem ratSum_cons {α : Type} (x : α) (xs : List α) (f : α → ℚ) :
    ratSum (x :: xs) f = f x + ratSum xs f := rfl

/-- `ratSum` distributes over list append `xs ++ ys`. -/
theorem ratSum_append {α : Type} (xs ys : List α) (f : α → ℚ) :
    ratSum (xs ++ ys) f = ratSum xs f + ratSum ys f := by
  induction xs with
  | nil => simp only [List.nil_append, ratSum_nil, zero_add]
  | cons x rest ih => simp only [List.cons_append, ratSum_cons, ih, add_assoc]

/-- `ratSum` over `xs.map g` equals `ratSum xs (f ∘ g)`. -/
theorem ratSum_map {α β : Type} (xs : List α) (g : α → β) (f : β → ℚ) :
    ratSum (xs.map g) f = ratSum xs (fun x => f (g x)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [List.map_cons, ratSum_cons, ih]

/-- Pointwise congruence for `ratSum`. -/
theorem ratSum_congr {α : Type} {xs : List α} {f g : α → ℚ}
    (h : ∀ x ∈ xs, f x = g x) : ratSum xs f = ratSum xs g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [ratSum_cons]
      rw [h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

/-- Linearity of `ratSum` over pointwise addition. -/
theorem ratSum_add {α : Type} (xs : List α) (f g : α → ℚ) :
    ratSum xs (fun x => f x + g x) = ratSum xs f + ratSum xs g := by
  induction xs with
  | nil => simp only [ratSum_nil, add_zero]
  | cons x rest ih =>
      simp only [ratSum_cons, ih]
      ac_rfl

/-- Left scalar linearity of `ratSum`. -/
theorem ratSum_mul_left {α : Type} (c : ℚ) (xs : List α) (f : α → ℚ) :
    ratSum xs (fun x => c * f x) = c * ratSum xs f := by
  induction xs with
  | nil => simp only [ratSum_nil, mul_zero]
  | cons x rest ih => simp only [ratSum_cons, ih, mul_add]

/-- Right scalar linearity of `ratSum`. -/
theorem ratSum_mul_right {α : Type} (c : ℚ) (xs : List α) (f : α → ℚ) :
    ratSum xs (fun x => f x * c) = ratSum xs f * c := by
  induction xs with
  | nil => simp only [ratSum_nil, zero_mul]
  | cons x rest ih => simp only [ratSum_cons, ih, add_mul]

/-- Fubini swap of nested finite `ratSum`s. -/
theorem ratSum_comm {α β : Type} (xs : List α) (ys : List β) (f : α → β → ℚ) :
    ratSum xs (fun x => ratSum ys (fun y => f x y)) =
      ratSum ys (fun y => ratSum xs (fun x => f x y)) := by
  induction xs with
  | nil =>
      symm
      induction ys with
      | nil => rfl
      | cons _ rest ih =>
          simp only [ratSum_cons, ratSum_nil] at ih ⊢
          rw [ih, add_zero]
  | cons x rest ih =>
      simp only [ratSum_cons, ih, ← ratSum_add]

/-- Non-negativity of `ratSum` when every summand is non-negative. -/
theorem ratSum_nonneg {α : Type} {xs : List α} {f : α → ℚ} (h : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ ratSum xs f := by
  induction xs with
  | nil => exact le_refl 0
  | cons x rest ih =>
      simp only [ratSum_cons]
      exact add_nonneg (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- Zero `ratSum` when every summand vanishes. -/
theorem ratSum_zero_of_all {α : Type} {xs : List α} {f : α → ℚ} (h : ∀ x ∈ xs, f x = 0) : ratSum xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [ratSum_cons, h x List.mem_cons_self, zero_add]
      exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- Single-element extraction from `ratSum` over a `Nodup` list. -/
theorem ratSum_single_nodup {α : Type} {xs : List α} (hnd : xs.Nodup)
    {a : α} (ha : a ∈ xs) {f : α → ℚ} (hz : ∀ w ∈ xs, w ≠ a → f w = 0) : ratSum xs f = f a := by
  induction xs with
  | nil => cases ha
  | cons x rest ih =>
      obtain ⟨hx_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
      simp only [ratSum_cons]
      rcases List.mem_cons.mp ha with rfl | hmem
      · rw [ratSum_zero_of_all fun w hw =>
          hz w (List.mem_cons_of_mem _ hw) (fun heq => hx_nin (heq ▸ hw)), add_zero]
      · rw [hz x List.mem_cons_self (fun heq => hx_nin (heq ▸ hmem)), zero_add]
        exact ih hrest_nd hmem fun w hw hne => hz w (List.mem_cons_of_mem _ hw) hne

/-- Casting `intSum` to `ℚ` agrees with `ratSum` of integer casts. -/
theorem ratSum_intCast {α : Type} (xs : List α) (f : α → Int) :
    ratSum xs (fun x => (f x : ℚ)) = (intSum xs f : ℚ) := by
  induction xs with
  | nil => rw [ratSum_nil, intSum_nil]; rfl
  | cons x rest ih =>
      rw [ratSum_cons, intSum_cons, Int.cast_add, ih]

/-- Extend a monomial moment function `μ : Monomial n → ℚ` by linearity to `MLPoly n`. -/
def evalLinear {n : Nat} (μ : Monomial n → ℚ) (p : MLPoly n) : ℚ :=
  ratSum p.terms (fun mc => (mc.2 : ℚ) * μ mc.1)

/-- Sparse support summation identity for `evalLinear` over `ℚ`. -/
theorem evalLinear_eq_on_support {n : Nat} (μ : Monomial n → ℚ) (p : MLPoly n)
    (S : List (Monomial n)) (hnd : S.Nodup) (hsub : ∀ mc ∈ p.terms, mc.1 ∈ S) :
    evalLinear μ p = ratSum S (fun m => (p.coeff m : ℚ) * μ m) := by
  have hR : ratSum S (fun m => (p.coeff m : ℚ) * μ m) =
      ratSum S (fun m => ratSum p.terms (fun mc => ((if mc.1 = m then mc.2 else 0 : Int) : ℚ) * μ m)) := by
    refine ratSum_congr fun m _ => ?_
    dsimp only [MLPoly.coeff]
    rw [← ratSum_intCast, ratSum_mul_right]
  rw [hR, ratSum_comm]
  dsimp only [evalLinear]
  refine ratSum_congr fun mc hmc => ?_
  rw [ratSum_single_nodup hnd (hsub mc hmc)]
  · simp only [↓reduceIte]
  · intro w _ hne
    have hne' : mc.1 ≠ w := fun e => hne e.symm
    simp only [hne', ↓reduceIte, Int.cast_zero, zero_mul]

/-- `evalLinear μ` respects multilinear polynomial equivalence `MLPoly.Equiv`. -/
theorem evalLinear_eq_of_equiv {n : Nat} (μ : Monomial n → ℚ) {p q : MLPoly n}
    (h : p.Equiv q) : evalLinear μ p = evalLinear μ q := by
  let S := dedupLits ((p.terms ++ q.terms).map Prod.fst)
  have hnd : S.Nodup := nodup_dedupLits _
  have hpS : ∀ mc ∈ p.terms, mc.1 ∈ S := fun mc hm =>
    mem_dedupLits.mpr (List.mem_map.mpr ⟨mc, List.mem_append_left _ hm, rfl⟩)
  have hqS : ∀ mc ∈ q.terms, mc.1 ∈ S := fun mc hm =>
    mem_dedupLits.mpr (List.mem_map.mpr ⟨mc, List.mem_append_right _ hm, rfl⟩)
  rw [evalLinear_eq_on_support μ p S hnd hpS, evalLinear_eq_on_support μ q S hnd hqS]
  exact ratSum_congr fun m _ => by rw [h m]

/-- `evalLinear μ (MLPoly.zero n) = 0`. -/
@[simp] theorem evalLinear_zero {n : Nat} (μ : Monomial n → ℚ) : evalLinear μ (MLPoly.zero n) = 0 := rfl

/-- `evalLinear μ (MLPoly.one n) = μ (Monomial.one n)`. -/
@[simp] theorem evalLinear_one {n : Nat} (μ : Monomial n → ℚ) :
    evalLinear μ (MLPoly.one n) = μ (Monomial.one n) := by
  dsimp only [evalLinear, MLPoly.one]
  simp only [ratSum_cons, ratSum_nil, Int.cast_one, one_mul, add_zero]

/-- `evalLinear μ (MLPoly.const n c) = c * μ (Monomial.one n)`. -/
@[simp] theorem evalLinear_const {n : Nat} (μ : Monomial n → ℚ) (c : Int) :
    evalLinear μ (MLPoly.const n c) = (c : ℚ) * μ (Monomial.one n) := by
  dsimp only [evalLinear, MLPoly.const]
  split_ifs with hc
  · subst hc; simp only [ratSum_nil, Int.cast_zero, zero_mul]
  · simp only [ratSum_cons, ratSum_nil, add_zero]

/-- Additivity `evalLinear μ (p.add q) = evalLinear μ p + evalLinear μ q`. -/
@[simp] theorem evalLinear_add {n : Nat} (μ : Monomial n → ℚ) (p q : MLPoly n) :
    evalLinear μ (p.add q) = evalLinear μ p + evalLinear μ q :=
  ratSum_append p.terms q.terms _

/-- Scalar homogeneity `evalLinear μ (p.scale c) = c * evalLinear μ p`. -/
@[simp] theorem evalLinear_scale {n : Nat} (μ : Monomial n → ℚ) (c : Int) (p : MLPoly n) :
    evalLinear μ (p.scale c) = (c : ℚ) * evalLinear μ p := by
  dsimp only [evalLinear, MLPoly.scale]
  split_ifs with hc
  · subst hc; simp only [ratSum_nil, Int.cast_zero, zero_mul]
  · rw [ratSum_map, ← ratSum_mul_left]
    refine ratSum_congr fun mc _ => ?_
    rw [Int.cast_mul, mul_assoc]

/-- Point-evaluation moment functional agrees with `(p.eval a : ℚ)`. -/
theorem evalLinear_pointAssign {n : Nat} (a : Assignment n) (p : MLPoly n) :
    evalLinear (fun m => if m.eval a then 1 else 0) p = (p.eval a : ℚ) := by
  dsimp only [evalLinear, MLPoly.eval]
  rw [← ratSum_intCast]
  refine ratSum_congr fun mc _ => ?_
  cases mc.1.eval a <;> simp only [↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, Int.cast_zero]

/-- Degree-`d` Sherali–Adams Pseudo-Expectation (`SAPseudoExpectation d cnf`) over `ℚ`:
a linear functional `Ẽ` on multilinear polynomials satisfying `Ẽ(1) = 1`, junta non-negativity
on juntas of degree `≤ d`, and axiom non-negativity on `J · f_c` of degree `≤ d`. -/
structure SAPseudoExpectation {n : Nat} (d : Nat) (cnf : CNF n) where
  mono : Monomial n → ℚ
  norm_one : evalLinear mono (MLPoly.one n) = 1
  junta_nonneg : ∀ J : JuntaTerm n, J.deg ≤ d → 0 ≤ evalLinear mono J.toMLPoly
  axiom_nonneg : ∀ c ∈ cnf, ∀ J : JuntaTerm n,
    J.deg + clauseAxDeg c ≤ d → 0 ≤ evalLinear mono (J.toMLPoly.mul (clausePoly c))

/-- Evaluate a `SAPseudoExpectation` linear functional on `p : MLPoly n`. -/
def SAPseudoExpectation.eval {n d : Nat} {cnf : CNF n} (E : SAPseudoExpectation d cnf) (p : MLPoly n) : ℚ :=
  evalLinear E.mono p

/-- `E.eval (MLPoly.one n) = 1`. -/
@[simp] theorem SAPseudoExpectation.eval_one {n d : Nat} {cnf : CNF n}
    (E : SAPseudoExpectation d cnf) : E.eval (MLPoly.one n) = 1 :=
  E.norm_one

/-- `E.mono (Monomial.one n) = 1`. -/
theorem SAPseudoExpectation.mono_one {n d : Nat} {cnf : CNF n}
    (E : SAPseudoExpectation d cnf) : E.mono (Monomial.one n) = 1 := by
  have h := E.norm_one
  rwa [evalLinear_one] at h

/-- **Theorem 1A.1 — Weak LP Duality (`sa_pseudoExpectation_blocks_sa_refutation`):**
If a degree-`d` `SAPseudoExpectation` exists for `cnf`, then NO `SAProof cnf` of `SA`-degree
`≤ d` can exist. -/
theorem sa_pseudoExpectation_blocks_sa_refutation {n d : Nat} {cnf : CNF n}
    (E : SAPseudoExpectation d cnf) (π : SAProof cnf) (hdeg : π.degree ≤ d) : False := by
  have href := (MLPoly.equivBool_eq_true_iff _ _).mp π.refutes
  have heval := evalLinear_eq_of_equiv E.mono href
  rw [evalLinear_const, E.mono_one, mul_one] at heval
  dsimp only [saCombPoly] at heval
  rw [evalLinear_add] at heval
  have ⟨hax_deg, hju_deg⟩ := (saCombDegree_le_iff π.axiomTerms π.juntaTerms d).mp hdeg
  have hax_nn : 0 ≤ evalLinear E.mono (π.axiomTerms.foldr
      (fun t acc => ((t.junta.toMLPoly.mul (clausePoly t.clause)).scale t.coeff).add acc)
      (MLPoly.zero n)) := by
    suffices hgen : ∀ (ts : List (SAAxiomTerm n)),
        (∀ t ∈ ts, decide (t.clause ∈ cnf) = true) →
        (∀ t ∈ ts, t.junta.deg + clauseAxDeg t.clause ≤ d) →
        0 ≤ evalLinear E.mono (ts.foldr
          (fun t acc => ((t.junta.toMLPoly.mul (clausePoly t.clause)).scale t.coeff).add acc)
          (MLPoly.zero n)) from
      hgen π.axiomTerms (List.all_eq_true.mp π.clauses_valid) hax_deg
    intro ts hvc hvd
    induction ts with
    | nil => exact le_refl 0
    | cons t rest ih =>
        rw [List.foldr_cons, evalLinear_add, evalLinear_scale]
        have hc : t.clause ∈ cnf := of_decide_eq_true (hvc t List.mem_cons_self)
        have hd_t : t.junta.deg + clauseAxDeg t.clause ≤ d := hvd t List.mem_cons_self
        have hterm := E.axiom_nonneg t.clause hc t.junta hd_t
        have hcoeff : (0 : ℚ) ≤ ((t.coeff : Int) : ℚ) := by exact_mod_cast Int.natCast_nonneg t.coeff
        exact add_nonneg (mul_nonneg hcoeff hterm)
          (ih (fun x hx => hvc x (List.mem_cons_of_mem _ hx))
              (fun x hx => hvd x (List.mem_cons_of_mem _ hx)))
  have hju_nn : 0 ≤ evalLinear E.mono (π.juntaTerms.foldr
      (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc) (MLPoly.zero n)) := by
    suffices hgen : ∀ (hs : List (SAJuntaTerm n)),
        (∀ h ∈ hs, h.junta.deg ≤ d) →
        0 ≤ evalLinear E.mono (hs.foldr
          (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc) (MLPoly.zero n)) from
      hgen π.juntaTerms hju_deg
    intro hs hvd
    induction hs with
    | nil => exact le_refl 0
    | cons h rest ih =>
        rw [List.foldr_cons, evalLinear_add, evalLinear_scale]
        have hterm := E.junta_nonneg h.junta (hvd h List.mem_cons_self)
        have hcoeff : (0 : ℚ) ≤ ((h.coeff : Int) : ℚ) := by exact_mod_cast Int.natCast_nonneg h.coeff
        exact add_nonneg (mul_nonneg hcoeff hterm)
          (ih fun x hx => hvd x (List.mem_cons_of_mem _ hx))
  rw [Int.cast_neg, Int.cast_natCast] at heval
  have hden_pos : (0 : ℚ) < (π.denom : ℚ) := by exact_mod_cast π.denom_pos
  linarith

/-- Rational-coefficient static Sherali–Adams conical refutation deriving `-1` over `ℚ`. -/
structure SAProofRat {n : Nat} (cnf : CNF n) where
  axiomTerms : List (ℚ × JuntaTerm n × Clause n)
  juntaTerms : List (ℚ × JuntaTerm n)
  axiom_coeffs_nonneg : ∀ t ∈ axiomTerms, 0 ≤ t.1
  junta_coeffs_nonneg : ∀ h ∈ juntaTerms, 0 ≤ h.1
  clauses_valid : ∀ t ∈ axiomTerms, t.2.2 ∈ cnf
  refutes : ∀ m : Monomial n,
    ratSum axiomTerms (fun t => t.1 * ((t.2.1.toMLPoly.mul (clausePoly t.2.2)).coeff m : ℚ)) +
    ratSum juntaTerms (fun h => h.1 * (h.2.toMLPoly.coeff m : ℚ)) =
      if m = Monomial.one n then -1 else 0

/-- Degree of a rational `SAProofRat`. -/
def SAProofRat.degree {n : Nat} {cnf : CNF n} (π : SAProofRat cnf) : Nat :=
  max
    (π.axiomTerms.foldl (fun d t => max d (t.2.1.deg + clauseAxDeg t.2.2)) 0)
    (π.juntaTerms.foldl (fun d h => max d h.2.deg) 0)

/-- Embed any integer-cleared `SAProof cnf` into `SAProofRat cnf` with identical degree. -/
def SAProof.toRat {n : Nat} {cnf : CNF n} (π : SAProof cnf) : SAProofRat cnf where
  axiomTerms := π.axiomTerms.map fun t => ((t.coeff : ℚ) / (π.denom : ℚ), t.junta, t.clause)
  juntaTerms := π.juntaTerms.map fun h => ((h.coeff : ℚ) / (π.denom : ℚ), h.junta)
  axiom_coeffs_nonneg := by
    intro t ht
    obtain ⟨t₀, _, rfl⟩ := List.mem_map.mp ht
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  junta_coeffs_nonneg := by
    intro h hh
    obtain ⟨h₀, _, rfl⟩ := List.mem_map.mp hh
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  clauses_valid := by
    intro t ht
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    exact of_decide_eq_true (List.all_eq_true.mp π.clauses_valid t₀ ht₀)
  refutes := by
    intro m
    have href := ((MLPoly.equivBool_eq_true_iff _ _).mp π.refutes) m
    dsimp only [saCombPoly] at href
    rw [MLPoly.coeff_add, MLPoly.coeff_const] at href
    have hax : ∀ (ts : List (SAAxiomTerm n)),
        ratSum (ts.map fun t => ((t.coeff : ℚ) / (π.denom : ℚ), t.junta, t.clause))
          (fun t => t.1 * ((t.2.1.toMLPoly.mul (clausePoly t.2.2)).coeff m : ℚ)) =
          ((ts.foldr
            (fun t acc => ((t.junta.toMLPoly.mul (clausePoly t.clause)).scale t.coeff).add acc)
            (MLPoly.zero n)).coeff m : ℚ) / (π.denom : ℚ) := by
      intro ts
      induction ts with
      | nil => simp only [List.map_nil, ratSum_nil, List.foldr_nil, MLPoly.coeff_zero,
          Int.cast_zero, zero_div]
      | cons t rest ih =>
          simp only [List.map_cons, ratSum_cons, List.foldr_cons, MLPoly.coeff_add,
            MLPoly.coeff_scale, Int.cast_add, Int.cast_mul, Int.cast_natCast, ih]
          ring
    have hju : ∀ (hs : List (SAJuntaTerm n)), ratSum (hs.map fun h => ((h.coeff : ℚ) / (π.denom : ℚ), h.junta))
          (fun h => h.1 * (h.2.toMLPoly.coeff m : ℚ)) =
          ((hs.foldr (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc)
            (MLPoly.zero n)).coeff m : ℚ) / (π.denom : ℚ) := by
      intro hs
      induction hs with
      | nil => simp only [List.map_nil, ratSum_nil, List.foldr_nil, MLPoly.coeff_zero,
          Int.cast_zero, zero_div]
      | cons h rest ih =>
          simp only [List.map_cons, ratSum_cons, List.foldr_cons, MLPoly.coeff_add,
            MLPoly.coeff_scale, Int.cast_add, Int.cast_mul, Int.cast_natCast, ih]
          ring
    rw [hax π.axiomTerms, hju π.juntaTerms, ← add_div]
    have hcast : (((π.axiomTerms.foldr
          (fun t acc => ((t.junta.toMLPoly.mul (clausePoly t.clause)).scale t.coeff).add acc)
          (MLPoly.zero n)).coeff m : ℚ) +
        ((π.juntaTerms.foldr (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc)
          (MLPoly.zero n)).coeff m : ℚ)) =
        ((if Monomial.one n = m then -(π.denom : Int) else 0 : Int) : ℚ) := by
      exact_mod_cast href
    rw [hcast]
    have hne : (π.denom : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt π.denom_pos
    by_cases hm : m = Monomial.one n
    · subst hm
      simp only [↓reduceIte, Int.cast_neg, Int.cast_natCast, neg_div_self hne]
    · have hm' : Monomial.one n ≠ m := fun e => hm e.symm
      simp only [hm, hm', ↓reduceIte, Int.cast_zero, zero_div]

/-- `π.toRat` preserves `SA`-degree identically. -/
@[simp] theorem SAProof.toRat_degree {n : Nat} {cnf : CNF n} (π : SAProof cnf) : π.toRat.degree = π.degree := by
  dsimp only [SAProofRat.degree, SAProof.toRat, SAProof.degree, saCombDegree]
  rw [List.foldl_map, List.foldl_map]

/-! ### Atserias–Dalmau (2008) & Block-Partitioned Consistent Local Distributions -/

/-- Enumerate all `2^{|vs|}` Boolean assignments supported on `vs : List (Fin n)` (`false` outside `vs`). -/
def allAssignsOn {n : Nat} : List (Fin n) → List (Assignment n)
  | [] => [fun _ => false]
  | v :: rest =>
      let prev := allAssignsOn rest
      prev ++ prev.map (fun a u => if u = v then true else a u)

/-- Check that every variable referenced by `p : MLPoly n` satisfies predicate `inDom`. -/
def MLPoly.varsIn {n : Nat} (inDom : Fin n → Prop) (p : MLPoly n) : Prop :=
  ∀ mc ∈ p.terms, ∀ v ∈ mc.1.vars, inDom v

/-- Block-partitioned consistent family of local probability distributions over `n` variables
partitioned into `B` blocks (`blockOf : Fin n → Fin B`, capturing Atserias–Dalmau 2008 at
`B = n, blockOf = id` and Dantchev–Martin–Rhodes 2009 at `blockOf = pigeon`):
for each duplicate-free block list `P` of size `≤ k`, `support P` lists candidate assignments with
non-negative weights `weight P` summing to `1`, marginal moments `mono` agree with `weight P`-expectations
on every monomial whose variables have blocks in `P`, and every clause `c ∈ cnf` whose blocks lie
in `P` is satisfied by every positively weighted assignment in `support P`. -/
structure BlockConsistentLocalDist {n B : Nat} (blockOf : Fin n → Fin B) (k : Nat) (cnf : CNF n) where
  mono : Monomial n → ℚ
  support : List (Fin B) → List (Assignment n)
  weight : List (Fin B) → Assignment n → ℚ
  weight_nonneg : ∀ P : List (Fin B), P.Nodup → P.length ≤ k →
    ∀ a ∈ support P, 0 ≤ weight P a
  weight_sum_one : ∀ P : List (Fin B), P.Nodup → P.length ≤ k →
    ratSum (support P) (weight P) = 1
  marginal_consistent : ∀ (P : List (Fin B)) (m : Monomial n),
    P.Nodup → P.length ≤ k → (∀ v ∈ m.vars, blockOf v ∈ P) →
    mono m = ratSum (support P) (fun a => if m.eval a then weight P a else 0)
  clause_satisfied : ∀ (P : List (Fin B)) (c : Clause n),
    P.Nodup → P.length ≤ k → c ∈ cnf → (∀ l ∈ c, blockOf l.var ∈ P) →
    ∀ a ∈ support P, 0 < weight P a → c.eval a = true

/-- Evaluating `evalLinear L.mono p` on any polynomial `p` whose variables have blocks in `P`
equals the genuine `L.weight P`-expectation of `(p.eval a : ℚ)` over `L.support P`. -/
theorem BlockConsistentLocalDist.evalLinear_eq_expectation {n B k : Nat} {blockOf : Fin n → Fin B} {cnf : CNF n}
    (L : BlockConsistentLocalDist blockOf k cnf)
    {P : List (Fin B)} (hnd : P.Nodup) (hlen : P.length ≤ k)
    {p : MLPoly n} (hvars : p.varsIn (fun v => blockOf v ∈ P)) :
    evalLinear L.mono p =
      ratSum (L.support P) (fun a => L.weight P a * (p.eval a : ℚ)) := by
  dsimp only [evalLinear]
  have h1 : ratSum p.terms (fun mc => (mc.2 : ℚ) * L.mono mc.1) =
      ratSum p.terms (fun mc =>
        ratSum (L.support P) (fun a => L.weight P a * (if mc.1.eval a then (mc.2 : ℚ) else 0))) := by
    refine ratSum_congr fun mc hmc => ?_
    rw [L.marginal_consistent P mc.1 hnd hlen (hvars mc hmc), ← ratSum_mul_left]
    refine ratSum_congr fun a _ => ?_
    cases mc.1.eval a
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero]
    · simp only [↓reduceIte]; ring
  rw [h1, ratSum_comm]
  refine ratSum_congr fun a _ => ?_
  rw [ratSum_mul_left]
  congr 1
  dsimp only [MLPoly.eval]
  rw [← ratSum_intCast]
  refine ratSum_congr fun mc _ => ?_
  cases mc.1.eval a <;> simp only [↓reduceIte, Bool.false_eq_true, Int.cast_zero]
private theorem listLitPoly_vars_sub {n : Nat} : ∀ (ls : List (Lit n)) (mc : Monomial n × Int),
      mc ∈ (listLitPoly ls).terms → ∀ v ∈ mc.1.vars, ∃ l ∈ ls, l.var = v
  | [], mc, hmc, v, hv => by
      obtain rfl := List.mem_singleton.mp hmc
      cases hv
  | l :: ls, mc, hmc, v, hv => by
      dsimp only [listLitPoly, MLPoly.compress] at hmc
      obtain ⟨m, hm_in, hfm⟩ := List.mem_filterMap.mp hmc
      by_cases hz : ((litPoly l).mul (listLitPoly ls)).coeff m = 0
      · simp only [hz, ↓reduceIte] at hfm; cases hfm
      · simp only [hz, ↓reduceIte, Option.some.injEq] at hfm
        rw [← hfm] at hv
        obtain ⟨mc₀, hmc₀, rfl⟩ := List.mem_map.mp (mem_dedupLits.mp hm_in)
        dsimp only [MLPoly.mul] at hmc₀
        obtain ⟨mc₁, hmc₁, hmap⟩ := List.mem_flatMap.mp hmc₀
        obtain ⟨mc₂, hmc₂, rfl⟩ := List.mem_map.mp hmap
        rcases (Monomial.mem_mul mc₁.1 mc₂.1 v).mp hv with hv1 | hv2
        · rcases l with ⟨w, (_ | _)⟩
          · dsimp only [litPoly] at hmc₁
            rcases List.mem_cons.mp hmc₁ with rfl | hr
            · cases hv1
            · obtain rfl := List.mem_singleton.mp hr
              obtain rfl := List.mem_singleton.mp hv1
              exact ⟨⟨v, false⟩, List.mem_cons_self, rfl⟩
          · dsimp only [litPoly, MLPoly.var] at hmc₁
            obtain rfl := List.mem_singleton.mp hmc₁
            obtain rfl := List.mem_singleton.mp hv1
            exact ⟨⟨v, true⟩, List.mem_cons_self, rfl⟩
        · obtain ⟨l', hl', heq⟩ := listLitPoly_vars_sub ls mc₂ hmc₂ v hv2
          exact ⟨l', List.mem_cons_of_mem _ hl', heq⟩
private theorem junta_vars_sub {n : Nat} (J : JuntaTerm n) :
    J.toMLPoly.varsIn (fun v => v ∈ J.lits.map Lit.var) := by
  intro mc hmc v hv
  obtain ⟨l, hl, rfl⟩ := listLitPoly_vars_sub (dedupLits J.lits) mc hmc v hv
  exact List.mem_map.mpr ⟨l, mem_dedupLits.mp hl, rfl⟩
private theorem clausePoly_vars_sub {n : Nat} (c : Clause n) :
    (clausePoly c).varsIn (fun v => v ∈ c.map Lit.var) := by
  intro mc hmc v hv
  let raw := (c.foldr (fun l acc => (litPoly l).add acc) (MLPoly.zero n)).add (MLPoly.const n (-1))
  change mc ∈ raw.compress.terms at hmc
  dsimp only [MLPoly.compress] at hmc
  obtain ⟨m, hm_in, hfm⟩ := List.mem_filterMap.mp hmc
  by_cases hz : raw.coeff m = 0
  · simp only [hz, ↓reduceIte] at hfm; cases hfm
  · simp only [hz, ↓reduceIte, Option.some.injEq] at hfm
    rw [← hfm] at hv
    obtain ⟨mc₀, hmc₀, rfl⟩ := List.mem_map.mp (mem_dedupLits.mp hm_in)
    dsimp only at hv
    dsimp only [raw, MLPoly.add] at hmc₀
    clear hmc hm_in hfm hz raw
    rcases List.mem_append.mp hmc₀ with hfold | hconst
    · clear hmc₀
      induction c with
      | nil => cases hfold
      | cons l ls ih =>
          rcases List.mem_append.mp hfold with hl | hls
          · rcases l with ⟨w, (_ | _)⟩
            · dsimp only [litPoly] at hl
              rcases List.mem_cons.mp hl with rfl | hr
              · cases hv
              · obtain rfl := List.mem_singleton.mp hr
                obtain rfl := List.mem_singleton.mp hv
                exact List.mem_cons_self
            · dsimp only [litPoly, MLPoly.var] at hl
              obtain rfl := List.mem_singleton.mp hl
              obtain rfl := List.mem_singleton.mp hv
              exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ih hls)
    · have hc1 : MLPoly.const n (-1) = ⟨[(Monomial.one n, -1)]⟩ := rfl
      rw [hc1] at hconst
      obtain rfl := List.mem_singleton.mp hconst
      cases hv

/-- **Block-Partitioned Consistent Local Distributions Give `SAPseudoExpectation`:**
Whenever `d ≤ k` and every clause `c ∈ cnf` touches at most `b_c` blocks with
`(d - clauseAxDeg c) + b_c ≤ k` (and `[] ∉ cnf` if `0 ≤ k`), `L` canonically defines a valid
`SAPseudoExpectation d cnf`. -/
def blockLocalDist_gives_sa_pseudoExpectation {n B k d : Nat} {blockOf : Fin n → Fin B} {cnf : CNF n}
    (L : BlockConsistentLocalDist blockOf k cnf)
    (hdk : d ≤ k)
    (hcl_blocks : ∀ c ∈ cnf, ∀ J : JuntaTerm n, J.deg + clauseAxDeg c ≤ d →
      (dedupLits ((J.lits ++ c).map (fun l => blockOf l.var))).length ≤ k) :
    SAPseudoExpectation d cnf where
  mono := L.mono
  norm_one := by
    rw [L.evalLinear_eq_expectation (P := []) List.nodup_nil (Nat.zero_le k)
      (fun mc hmc v hv => by obtain rfl := List.mem_singleton.mp hmc; cases hv)]
    have h1 : ratSum (L.support []) (fun a => L.weight [] a * ((MLPoly.one n).eval a : ℚ)) =
        ratSum (L.support []) (L.weight []) :=
      ratSum_congr fun a _ => by rw [MLPoly.eval_one, Int.cast_one, mul_one]
    rw [h1]
    exact L.weight_sum_one [] List.nodup_nil (Nat.zero_le k)
  junta_nonneg := by
    intro J hJ
    let P := dedupLits ((dedupLits J.lits).map (fun l => blockOf l.var))
    have hnd : P.Nodup := nodup_dedupLits _
    have hlen : P.length ≤ k := by
      have h1 := length_dedupLits_le ((dedupLits J.lits).map (fun l => blockOf l.var))
      rw [List.length_map] at h1
      exact Nat.le_trans h1 (Nat.le_trans hJ hdk)
    have hvars : J.toMLPoly.varsIn (fun v => blockOf v ∈ P) := by
      intro mc hmc v hv
      have hsub := junta_vars_sub J mc hmc v hv
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hsub
      exact mem_dedupLits.mpr (List.mem_map.mpr ⟨l, mem_dedupLits.mpr hl, rfl⟩)
    rw [L.evalLinear_eq_expectation hnd hlen hvars]
    refine ratSum_nonneg fun a ha => ?_
    have hw := L.weight_nonneg P hnd hlen a ha
    have hj : (0 : ℚ) ≤ (J.toMLPoly.eval a : ℚ) := by
      exact_mod_cast J.toMLPoly_eval_nonneg a
    exact mul_nonneg hw hj
  axiom_nonneg := by
    intro c hc J hdeg
    let P := dedupLits ((J.lits ++ c).map (fun l => blockOf l.var))
    have hnd : P.Nodup := nodup_dedupLits _
    have hlen : P.length ≤ k := hcl_blocks c hc J hdeg
    have hvars : (J.toMLPoly.mul (clausePoly c)).varsIn (fun v => blockOf v ∈ P) := by
      intro mc hmc v hv
      dsimp only [MLPoly.mul] at hmc
      obtain ⟨mc₁, hmc₁, hmap⟩ := List.mem_flatMap.mp hmc
      obtain ⟨mc₂, hmc₂, rfl⟩ := List.mem_map.mp hmap
      rcases (Monomial.mem_mul mc₁.1 mc₂.1 v).mp hv with hv1 | hv2
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (junta_vars_sub J mc₁ hmc₁ v hv1)
        exact mem_dedupLits.mpr (List.mem_map.mpr ⟨l, List.mem_append_left _ hl, rfl⟩)
      · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (clausePoly_vars_sub c mc₂ hmc₂ v hv2)
        exact mem_dedupLits.mpr (List.mem_map.mpr ⟨l, List.mem_append_right _ hl, rfl⟩)
    rw [L.evalLinear_eq_expectation hnd hlen hvars]
    refine ratSum_nonneg fun a ha => ?_
    have hw := L.weight_nonneg P hnd hlen a ha
    rcases lt_or_eq_of_le hw with hw_pos | hw_zero
    · have hc_in_P : ∀ l ∈ c, blockOf l.var ∈ P := fun l hl =>
        mem_dedupLits.mpr (List.mem_map.mpr ⟨l, List.mem_append_right _ hl, rfl⟩)
      have hsat := L.clause_satisfied P c hnd hlen hc hc_in_P a ha hw_pos
      rw [MLPoly.eval_mul, Int.cast_mul]
      have hj_nn : (0 : ℚ) ≤ (J.toMLPoly.eval a : ℚ) := by
        exact_mod_cast J.toMLPoly_eval_nonneg a
      have hc_nn : (0 : ℚ) ≤ ((clausePoly c).eval a : ℚ) := by
        exact_mod_cast clausePoly_eval_nonneg c a hsat
      exact mul_nonneg (le_of_lt hw_pos) (mul_nonneg hj_nn hc_nn)
    · rw [← hw_zero, zero_mul]

/-- Standard Atserias–Dalmau (2008) consistent family of local probability distributions over
individual variable subsets `S` (`|S| ≤ k`), specializing `BlockConsistentLocalDist id k cnf`. -/
abbrev ConsistentLocalDist {n : Nat} (k : Nat) (cnf : CNF n) :=
  BlockConsistentLocalDist (id : Fin n → Fin n) k cnf

/-- **Theorem 1A.2 — Atserias–Dalmau (2008) Local Distributions Give `SAPseudoExpectation`
(`localDist_gives_sa_pseudoExpectation`):**
Any `ConsistentLocalDist k cnf` over variable subsets of size `≤ k` canonically induces a valid
`SAPseudoExpectation d cnf` whenever `d ≤ k` and `d + cnfWidth cnf ≤ k + 1` (with `[] ∉ cnf`). -/
def localDist_gives_sa_pseudoExpectation {n k d : Nat} {cnf : CNF n} (L : ConsistentLocalDist k cnf)
    (hdk : d ≤ k) (hno_nil : ([] : Clause n) ∉ cnf)
    (hwidth : d + cnfWidth cnf ≤ k + 1) : SAPseudoExpectation d cnf :=
  blockLocalDist_gives_sa_pseudoExpectation L hdk fun c hc J hdeg => by
    cases c with
    | nil => exact False.elim (hno_nil hc)
    | cons l ls =>
        have hax1 : clauseAxDeg (l :: ls) = 1 := rfl
        rw [hax1] at hdeg
        have hw : clauseWidth (l :: ls) ≤ cnfWidth cnf := clauseWidth_le_cnfWidth hc
        have hsub : ∀ v ∈ dedupLits (((J.lits ++ (l :: ls)).map fun x => x.var)),
            v ∈ (dedupLits J.lits).map Lit.var ++ (dedupLits (l :: ls)).map Lit.var := by
          intro v hv
          obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp (mem_dedupLits.mp hv)
          rcases List.mem_append.mp hlt with hJ | hc'
          · exact List.mem_append_left _ (List.mem_map.mpr ⟨lt, mem_dedupLits.mpr hJ, rfl⟩)
          · exact List.mem_append_right _ (List.mem_map.mpr ⟨lt, mem_dedupLits.mpr hc', rfl⟩)
        have hlen := nodup_length_le_of_subset _ _ (nodup_dedupLits _) hsub
        simp only [List.length_append, List.length_map] at hlen
        dsimp only [JuntaTerm.deg, clauseWidth] at hdeg hw
        dsimp only [id]
        omega

/-! ## Section 5: Width- & Size-Preserving Simulation of `DAGRes` by `SA` (`dagRes_to_sa`) -/

/-- Falsifying literal-conjunction junta `∏_{l ∈ dedupLits c} (1 - l)` of clause `c`. -/
def falsifyingJunta {n : Nat} (c : Clause n) : JuntaTerm n :=
  ⟨(dedupLits c).map negLit⟩

/-- Falsifying junta of the empty clause `[]` is `JuntaTerm.one n`. -/
@[simp] theorem falsifyingJunta_nil (n : Nat) : falsifyingJunta ([] : Clause n) = JuntaTerm.one n := rfl

/-- Literal count of `falsifyingJunta c` equals `clauseWidth c`. -/
@[simp] theorem falsifyingJunta_lits_length {n : Nat} (c : Clause n) :
    (falsifyingJunta c).lits.length = clauseWidth c :=
  List.length_map _

/-- Degree of `falsifyingJunta c` is at most `clauseWidth c`. -/
theorem falsifyingJunta_deg_le {n : Nat} (c : Clause n) : (falsifyingJunta c).deg ≤ clauseWidth c := by
  have h := length_dedupLits_le ((dedupLits c).map negLit)
  rw [List.length_map] at h
  exact h

/-- Key annihilation identity: `(falsifyingJunta c) · (clausePoly c) ≡ -(falsifyingJunta c)`. -/
theorem falsifyingJunta_mul_clausePoly_equiv {n : Nat} (c : Clause n) :
    ((falsifyingJunta c).toMLPoly.mul (clausePoly c)).Equiv
      (falsifyingJunta c).toMLPoly.neg := by
  have hkill_sum : ∀ (xs : Clause n), (∀ l ∈ xs, l ∈ c) →
      ((falsifyingJunta c).toMLPoly.mul
        (xs.foldr (fun l acc => (litPoly l).add acc) (MLPoly.zero n))).Equiv (MLPoly.zero n) := by
    intro xs hsub
    induction xs with
    | nil =>
        intro m
        dsimp only [List.foldr_nil, MLPoly.mul, MLPoly.zero, MLPoly.coeff]
        rw [intSum_flatMap]
        exact intSum_zero_of_all_zero fun _ _ => intSum_nil _
    | cons l ls ih =>
        rw [List.foldr_cons]
        refine (MLPoly.mul_add_equiv _ _ _).trans ?_
        have hmem_neg : negLit l ∈ (falsifyingJunta c).lits :=
          List.mem_map.mpr ⟨l, mem_dedupLits.mpr (hsub l List.mem_cons_self), rfl⟩
        have hl0 : ((falsifyingJunta c).toMLPoly.mul (litPoly l)).Equiv (MLPoly.zero n) :=
          (MLPoly.mul_comm_equiv _ _).trans (JuntaTerm.mul_litPoly_eq_zero_of_negLit_mem hmem_neg)
        have hls0 := ih fun x hx => hsub x (List.mem_cons_of_mem _ hx)
        refine (MLPoly.equiv_add hl0 hls0).trans ?_
        intro m; rfl
  have hneg1 : ((falsifyingJunta c).toMLPoly.mul (MLPoly.const n (-1))).Equiv
      (falsifyingJunta c).toMLPoly.neg := by
    intro m
    dsimp only [MLPoly.neg]
    rw [MLPoly.coeff_scale]
    have hconst : MLPoly.const n (-1) = ⟨[(Monomial.one n, -1)]⟩ := rfl
    rw [hconst]
    dsimp only [MLPoly.mul, MLPoly.coeff]
    rw [intSum_flatMap]
    have h1 : intSum (falsifyingJunta c).toMLPoly.terms
        (fun mc₁ => intSum (List.map (fun mc₂ => (mc₁.1.mul mc₂.1, mc₁.2 * mc₂.2)) [(Monomial.one n, -1)])
          (fun mc => if mc.1 = m then mc.2 else 0)) =
        intSum (falsifyingJunta c).toMLPoly.terms
          (fun mc₁ => -1 * (if mc₁.1 = m then mc₁.2 else 0)) := by
      refine intSum_congr fun mc₁ _ => ?_
      rw [List.map_cons, List.map_nil, intSum_cons, intSum_nil, Int.add_zero, Monomial.mul_one]
      split_ifs <;> omega
    rw [h1, intSum_mul_left]
  dsimp only [clausePoly]
  refine (MLPoly.equiv_mul (MLPoly.Equiv.refl _) (MLPoly.compress_equiv _)).trans ?_
  refine (MLPoly.mul_add_equiv _ _ _).trans ?_
  refine (MLPoly.equiv_add (hkill_sum c (fun _ h => h)) hneg1).trans ?_
  intro m
  rw [MLPoly.coeff_add, MLPoly.coeff_zero, Int.zero_add]

/-- Telescoping junta list expressing `(⟨base⟩ : JuntaTerm n) - (⟨base ++ extra⟩ : JuntaTerm n)`. -/
def telescopeJuntas {n : Nat} (base : List (Lit n)) : List (Lit n) → List (JuntaTerm n)
  | [] => []
  | l :: ls => ⟨dedupLits (base ++ [negLit l])⟩ :: telescopeJuntas (base ++ [l]) ls
private theorem telescopeJuntas_length {n : Nat} (base extra : List (Lit n)) :
    (telescopeJuntas base extra).length = extra.length := by
  induction extra generalizing base with
  | nil => rfl
  | cons l ls ih => simp only [telescopeJuntas, List.length_cons, ih]
private theorem telescopeJuntas_equiv {n : Nat} (base extra : List (Lit n)) : (JuntaTerm.mk base).toMLPoly.Equiv
      (((JuntaTerm.mk (base ++ extra)).toMLPoly).add
        ((telescopeJuntas base extra).foldr (fun H acc => H.toMLPoly.add acc) (MLPoly.zero n))) := by
  induction extra generalizing base with
  | nil =>
      simp only [List.append_nil, telescopeJuntas, List.foldr_nil]
      intro m
      rw [MLPoly.coeff_add, MLPoly.coeff_zero, Int.add_zero]
  | cons l ls ih =>
      dsimp only [telescopeJuntas, List.foldr_cons]
      have hsplit : (JuntaTerm.mk base).toMLPoly.Equiv
          (((JuntaTerm.mk (base ++ [l])).toMLPoly).add
            (JuntaTerm.mk (dedupLits (base ++ [negLit l]))).toMLPoly) := by
        have h1 : (JuntaTerm.mk (base ++ [l])).toMLPoly.Equiv
            ((JuntaTerm.mk base).toMLPoly.mul (litPoly l)) :=
          (JuntaTerm.toMLPoly_mul_equiv ⟨base⟩ (JuntaTerm.ofLit l)).trans
            (MLPoly.equiv_mul (MLPoly.Equiv.refl _) (JuntaTerm.toMLPoly_ofLit_equiv l))
        have h2 : (JuntaTerm.mk (dedupLits (base ++ [negLit l]))).toMLPoly.Equiv
            ((JuntaTerm.mk base).toMLPoly.mul (litPoly (negLit l))) := by
          have hd : (JuntaTerm.mk (dedupLits (base ++ [negLit l]))).toMLPoly.Equiv
              (JuntaTerm.mk (base ++ [negLit l])).toMLPoly :=
            JuntaTerm.toMLPoly_equiv_of_mem_iff fun x => mem_dedupLits
          exact hd.trans ((JuntaTerm.toMLPoly_mul_equiv ⟨base⟩ (JuntaTerm.ofLit (negLit l))).trans
              (MLPoly.equiv_mul (MLPoly.Equiv.refl _) (JuntaTerm.toMLPoly_ofLit_equiv (negLit l))))
        refine (MLPoly.mul_one_equiv (JuntaTerm.mk base).toMLPoly).symm.trans ?_
        refine (MLPoly.equiv_mul (MLPoly.Equiv.refl _) (litPoly_add_negLit_equiv l).symm).trans ?_
        exact (MLPoly.mul_add_equiv _ _ _).trans (MLPoly.equiv_add h1.symm h2.symm)
      refine hsplit.trans ?_
      have hrec := ih (base ++ [l])
      have hassoc : (base ++ [l]) ++ ls = base ++ l :: ls := by simp only [List.append_assoc, List.singleton_append]
      rw [hassoc] at hrec
      refine (MLPoly.equiv_add hrec (MLPoly.Equiv.refl _)).trans ?_
      intro m
      simp only [MLPoly.coeff_add]
      omega
private theorem telescopeJuntas_bounds {n : Nat} {target : List (Lit n)} (base extra : List (Lit n))
    (hbase : ∀ x ∈ base, x ∈ target)
    (hextra : ∀ x ∈ extra, x ∈ target)
    (hdisj : ∀ x ∈ extra, x ∉ base)
    (hnd : extra.Nodup) :
    ∀ H ∈ telescopeJuntas base extra,
      H.deg ≤ (dedupLits target).length ∧ H.lits.length ≤ (dedupLits target).length := by
  induction extra generalizing base with
  | nil => intro _ h; cases h
  | cons l ls ih =>
      obtain ⟨hl_nls, hls_nd⟩ := List.nodup_cons.mp hnd
      intro H hH
      rcases List.mem_cons.mp hH with rfl | hrest
      · have hl_tar : l ∈ dedupLits target := mem_dedupLits.mpr (hextra l List.mem_cons_self)
        have hl_nbase : l ∉ base := hdisj l List.mem_cons_self
        have hpos : 0 < (dedupLits target).length := List.length_pos_of_mem hl_tar
        have hbase_len : (dedupLits base).length + 1 ≤ (dedupLits target).length := by
          have hfilt : clauseWidth ((dedupLits target).filter (fun x => decide (x ≠ l))) + 1 ≤
              clauseWidth (dedupLits target) :=
            clauseWidth_filter_lt_of_mem hl_tar (decide_eq_false (fun h => h rfl))
          have hsub : ∀ x ∈ base, x ∈ (dedupLits target).filter (fun x => decide (x ≠ l)) :=
            fun x hx => List.mem_filter.mpr ⟨mem_dedupLits.mpr (hbase x hx),
              decide_eq_true (fun heq => hl_nbase (heq ▸ hx))⟩
          have hle := clauseWidth_subset_le hsub
          have hcw_t : clauseWidth (dedupLits target) ≤ (dedupLits target).length := length_dedupLits_le _
          dsimp only [clauseWidth] at hle hfilt hcw_t
          omega
        have hHlen : (dedupLits (base ++ [negLit l])).length ≤ (dedupLits target).length := by
          have h1 := clauseWidth_append_le base [negLit l]
          dsimp only [clauseWidth] at h1
          rw [show (dedupLits [negLit l]).length = 1 from rfl] at h1
          omega
        exact ⟨Nat.le_trans (length_dedupLits_le _) hHlen, hHlen⟩
      · refine ih (base ++ [l])
          (fun x hx => (List.mem_append.mp hx).elim (hbase x)
            (fun hxl => List.mem_singleton.mp hxl ▸ hextra l List.mem_cons_self))
          (fun x hx => hextra x (List.mem_cons_of_mem _ hx))
          (fun x hx hmem => ?_) hls_nd H hrest
        rcases List.mem_append.mp hmem with hb | hxl
        · exact hdisj x (List.mem_cons_of_mem _ hx) hb
        · exact hl_nls (List.mem_singleton.mp hxl ▸ hx)

/-- Subset difference juntas expressing `J₀.toMLPoly - J₁.toMLPoly` when `J₀.lits ⊆ J₁.lits`. -/
def subsetDiffJuntas {n : Nat} (J₀ J₁ : JuntaTerm n) : List (JuntaTerm n) :=
  let extra := (dedupLits J₁.lits).filter (fun l => decide (l ∉ J₀.lits))
  telescopeJuntas J₀.lits extra
private theorem subsetDiffJuntas_spec {n : Nat} {J₀ J₁ : JuntaTerm n} (hsub : ∀ l ∈ J₀.lits, l ∈ J₁.lits) :
    J₀.toMLPoly.Equiv
      (J₁.toMLPoly.add
        ((subsetDiffJuntas J₀ J₁).foldr (fun H acc => H.toMLPoly.add acc) (MLPoly.zero n))) ∧
    (subsetDiffJuntas J₀ J₁).length ≤ J₁.deg ∧
    (∀ H ∈ subsetDiffJuntas J₀ J₁, H.deg ≤ J₁.deg ∧ H.lits.length ≤ J₁.deg) := by
  let extra := (dedupLits J₁.lits).filter (fun l => decide (l ∉ J₀.lits))
  have hextra_nd : extra.Nodup := (nodup_dedupLits J₁.lits).filter _
  have hextra_sub : ∀ x ∈ extra, x ∈ J₁.lits := fun x hx => mem_dedupLits.mp (List.mem_filter.mp hx).1
  have hextra_disj : ∀ x ∈ extra, x ∉ J₀.lits := fun x hx => of_decide_eq_true (List.mem_filter.mp hx).2
  have hmem_eq : ∀ l : Lit n, l ∈ J₀.lits ++ extra ↔ l ∈ J₁.lits := by
    intro l
    rw [List.mem_append]
    constructor
    · rintro (h0 | hex)
      · exact hsub l h0
      · exact hextra_sub l hex
    · intro h1
      by_cases h0 : l ∈ J₀.lits
      · exact Or.inl h0
      · exact Or.inr (List.mem_filter.mpr ⟨mem_dedupLits.mpr h1, decide_eq_true h0⟩)
  have heq : J₀.toMLPoly.Equiv
      (J₁.toMLPoly.add
        ((telescopeJuntas J₀.lits extra).foldr (fun H acc => H.toMLPoly.add acc) (MLPoly.zero n))) :=
    (telescopeJuntas_equiv J₀.lits extra).trans
      (MLPoly.equiv_add (JuntaTerm.toMLPoly_equiv_of_mem_iff hmem_eq) (MLPoly.Equiv.refl _))
  have hlen : (telescopeJuntas J₀.lits extra).length ≤ J₁.deg := by
    rw [telescopeJuntas_length]
    exact List.length_filter_le _ _
  have hbds := telescopeJuntas_bounds J₀.lits extra hsub hextra_sub hextra_disj hextra_nd
  exact ⟨heq, hlen, hbds⟩

/-- Resolution difference juntas expressing `(J_L + J_R) - J_c` across resolution pivot `v`. -/
def resDiffJuntas {n : Nat} (v : Fin n) (cL cR c : Clause n) : List (JuntaTerm n) :=
  let Jc := falsifyingJunta c
  subsetDiffJuntas (falsifyingJunta cL) ⟨Jc.lits ++ [⟨v, false⟩]⟩ ++
    subsetDiffJuntas (falsifyingJunta cR) ⟨Jc.lits ++ [⟨v, true⟩]⟩
private theorem resDiffJuntas_spec {n : Nat} (v : Fin n) {cL cR c : Clause n}
    (hsubL : ∀ lt ∈ cL, lt = ⟨v, true⟩ ∨ lt ∈ c)
    (hsubR : ∀ lt ∈ cR, lt = ⟨v, false⟩ ∨ lt ∈ c) :
    (((falsifyingJunta cL).toMLPoly).add ((falsifyingJunta cR).toMLPoly)).Equiv
      (((falsifyingJunta c).toMLPoly).add
        ((resDiffJuntas v cL cR c).foldr (fun H acc => H.toMLPoly.add acc) (MLPoly.zero n))) ∧
    (resDiffJuntas v cL cR c).length ≤ 2 * (clauseWidth c + 1) ∧
    (∀ H ∈ resDiffJuntas v cL cR c,
      H.deg ≤ clauseWidth c + 1 ∧ H.lits.length ≤ clauseWidth c + 1) := by
  let Jc := falsifyingJunta c
  let JL1 : JuntaTerm n := ⟨Jc.lits ++ [⟨v, false⟩]⟩
  let JR1 : JuntaTerm n := ⟨Jc.lits ++ [⟨v, true⟩]⟩
  have hL_in : ∀ x ∈ (falsifyingJunta cL).lits, x ∈ JL1.lits := by
    intro x hx
    obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hx
    rcases hsubL lt (mem_dedupLits.mp hlt) with rfl | hinc
    · exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨lt, mem_dedupLits.mpr hinc, rfl⟩)
  have hR_in : ∀ x ∈ (falsifyingJunta cR).lits, x ∈ JR1.lits := by
    intro x hx
    obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hx
    rcases hsubR lt (mem_dedupLits.mp hlt) with rfl | hinc
    · exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨lt, mem_dedupLits.mpr hinc, rfl⟩)
  have ⟨heqL, hlenL, hbdL⟩ := subsetDiffJuntas_spec hL_in
  have ⟨heqR, hlenR, hbdR⟩ := subsetDiffJuntas_spec hR_in
  have hJL1_deg : JL1.deg ≤ clauseWidth c + 1 := by
    have h1 := clauseWidth_append_le Jc.lits [⟨v, false⟩]
    have h2 := falsifyingJunta_deg_le c
    rw [clauseWidth_singleton] at h1
    dsimp only [clauseWidth, JuntaTerm.deg, JL1, Jc] at h1 h2 ⊢
    omega
  have hJR1_deg : JR1.deg ≤ clauseWidth c + 1 := by
    have h1 := clauseWidth_append_le Jc.lits [⟨v, true⟩]
    have h2 := falsifyingJunta_deg_le c
    rw [clauseWidth_singleton] at h1
    dsimp only [clauseWidth, JuntaTerm.deg, JR1, Jc] at h1 h2 ⊢
    omega
  have hsum_Jc : (JL1.toMLPoly.add JR1.toMLPoly).Equiv Jc.toMLPoly := by
    have hm0 : JL1.toMLPoly.Equiv (Jc.toMLPoly.mul (litPoly ⟨v, false⟩)) :=
      (JuntaTerm.toMLPoly_mul_equiv Jc (JuntaTerm.ofLit ⟨v, false⟩)).trans
        (MLPoly.equiv_mul (MLPoly.Equiv.refl _) (JuntaTerm.toMLPoly_ofLit_equiv ⟨v, false⟩))
    have hm1 : JR1.toMLPoly.Equiv (Jc.toMLPoly.mul (litPoly ⟨v, true⟩)) :=
      (JuntaTerm.toMLPoly_mul_equiv Jc (JuntaTerm.ofLit ⟨v, true⟩)).trans
        (MLPoly.equiv_mul (MLPoly.Equiv.refl _) (JuntaTerm.toMLPoly_ofLit_equiv ⟨v, true⟩))
    refine (MLPoly.equiv_add hm0 hm1).trans ?_
    refine (MLPoly.mul_add_equiv Jc.toMLPoly _ _).symm.trans ?_
    have hpart := litPoly_add_negLit_equiv (⟨v, false⟩ : Lit n)
    dsimp only [negLit, Bool.not_false] at hpart
    exact (MLPoly.equiv_mul (MLPoly.Equiv.refl _) hpart).trans (MLPoly.mul_one_equiv Jc.toMLPoly)
  have hfold_app : ∀ (xs ys : List (JuntaTerm n)) (m : Monomial n),
      ((xs ++ ys).foldr (fun H acc => H.toMLPoly.add acc) (MLPoly.zero n)).coeff m =
        (xs.foldr (fun H acc => H.toMLPoly.add acc) (MLPoly.zero n)).coeff m +
        (ys.foldr (fun H acc => H.toMLPoly.add acc) (MLPoly.zero n)).coeff m := by
    intro xs ys m
    induction xs with
    | nil => simp only [List.nil_append, List.foldr_nil, MLPoly.coeff_zero, Int.zero_add]
    | cons x rest ih => simp only [List.cons_append, List.foldr_cons, MLPoly.coeff_add, ih]; omega
  refine ⟨?_, ?_, ?_⟩
  · intro m
    have hLm := heqL m
    have hRm := heqR m
    have hJm := hsum_Jc m
    dsimp only [resDiffJuntas, JL1, JR1, Jc] at hLm hRm hJm ⊢
    simp only [MLPoly.coeff_add] at hLm hRm hJm ⊢
    rw [hfold_app]
    omega
  · dsimp only [resDiffJuntas, JL1, JR1, Jc] at hlenL hlenR hJL1_deg hJR1_deg ⊢
    rw [List.length_append]
    omega
  · intro H hH
    rcases List.mem_append.mp hH with hL | hR
    · have ⟨h1, h2⟩ := hbdL H hL; exact ⟨Nat.le_trans h1 hJL1_deg, Nat.le_trans h2 hJL1_deg⟩
    · have ⟨h1, h2⟩ := hbdR H hR; exact ⟨Nat.le_trans h1 hJR1_deg, Nat.le_trans h2 hJR1_deg⟩
private theorem dagStepsValid_step_at {n : Nat} {cnf : CNF n} :
    ∀ (steps : List (DAGResStep n)) (prev : List (Clause n)) (k : Nat) (hk : k < steps.length),
      dagStepsValid cnf prev steps = true →
      steps[k].isValid cnf (prev ++ (steps.take k).map DAGResStep.clause) = true
  | [], _, _, hk, _ => False.elim (Nat.not_lt_zero _ hk)
  | s :: ss, prev, 0, _, hv => by
      simp only [List.take_zero, List.map_nil, List.append_nil, List.getElem_cons_zero]
      exact (Bool.and_eq_true _ _).mp hv |>.1
  | s :: ss, prev, k + 1, hk, hv => by
      have hk' : k < ss.length := Nat.lt_of_succ_lt_succ hk
      have hv2 := (Bool.and_eq_true _ _).mp hv |>.2
      have ih := dagStepsValid_step_at ss (prev ++ [s.clause]) k hk' hv2
      simpa only [List.take_succ_cons, List.map_cons, List.append_assoc,
        List.singleton_append, List.getElem_cons_succ] using ih
private def compileDAGFirstK {n : Nat} (steps : List (DAGResStep n)) :
    Nat → (Nat → Nat) → List (SAAxiomTerm n) × List (SAJuntaTerm n)
  | 0, _ => ([], [])
  | k + 1, w =>
      let wk := w k
      if wk = 0 then
        compileDAGFirstK steps k w
      else
        match steps[k]? with
        | none => compileDAGFirstK steps k w
        | some (.axiomClause c) =>
            let prev := compileDAGFirstK steps k w
            (⟨wk, falsifyingJunta c, c⟩ :: prev.1, prev.2)
        | some (.weaken idx c) =>
            let c₀ := (steps[idx]?.map DAGResStep.clause).getD []
            let hs := subsetDiffJuntas (falsifyingJunta c₀) (falsifyingJunta c)
            let w' := fun i => if i = idx then w i + wk else w i
            let prev := compileDAGFirstK steps k w'
            (prev.1, hs.map (fun H => ⟨wk, H⟩) ++ prev.2)
        | some (.resolve v iL iR c) =>
            let cL := (steps[iL]?.map DAGResStep.clause).getD []
            let cR := (steps[iR]?.map DAGResStep.clause).getD []
            let hs := resDiffJuntas v cL cR c
            let w' := fun i => w i + (if i = iL then wk else 0) + (if i = iR then wk else 0)
            let prev := compileDAGFirstK steps k w'
            (prev.1, hs.map (fun H => ⟨wk, H⟩) ++ prev.2)
private def dagTargetPoly {n : Nat} (steps : List (DAGResStep n)) (k : Nat) (w : Nat → Nat) : MLPoly n :=
  (List.range k).foldr
    (fun i acc =>
      let c := (steps[i]?.map DAGResStep.clause).getD []
      ((falsifyingJunta c).toMLPoly.scale (-(w i : Int))).add acc)
    (MLPoly.zero n)
private theorem dagTargetPoly_succ {n : Nat} (steps : List (DAGResStep n)) (k : Nat) (w : Nat → Nat) :
    (dagTargetPoly steps (k + 1) w).Equiv
      ((dagTargetPoly steps k w).add
        ((falsifyingJunta ((steps[k]?.map DAGResStep.clause).getD [])).toMLPoly.scale (-(w k : Int)))) := by
  intro m
  dsimp only [dagTargetPoly]
  rw [List.range_succ, MLPoly.coeff_add]
  have hfold : ∀ (xs ys : List Nat), ((xs ++ ys).foldr
        (fun i acc => ((falsifyingJunta ((steps[i]?.map DAGResStep.clause).getD [])).toMLPoly.scale
          (-(w i : Int))).add acc) (MLPoly.zero n)).coeff m =
      (xs.foldr
        (fun i acc => ((falsifyingJunta ((steps[i]?.map DAGResStep.clause).getD [])).toMLPoly.scale
          (-(w i : Int))).add acc) (MLPoly.zero n)).coeff m +
      (ys.foldr
        (fun i acc => ((falsifyingJunta ((steps[i]?.map DAGResStep.clause).getD [])).toMLPoly.scale
          (-(w i : Int))).add acc) (MLPoly.zero n)).coeff m := by
    intro xs ys
    induction xs with
    | nil => simp only [List.nil_append, List.foldr_nil, MLPoly.coeff_zero, Int.zero_add]
    | cons x rest ih => simp only [List.cons_append, List.foldr_cons, MLPoly.coeff_add, ih]; omega
  rw [hfold (List.range k) [k]]
  simp only [List.foldr_cons, List.foldr_nil, MLPoly.coeff_add, MLPoly.coeff_zero, Int.add_zero]
private theorem dagTargetPoly_congr_lt {n : Nat} (steps : List (DAGResStep n))
    (k : Nat) {w₁ w₂ : Nat → Nat} (h : ∀ i < k, w₁ i = w₂ i) :
    dagTargetPoly steps k w₁ = dagTargetPoly steps k w₂ := by
  dsimp only [dagTargetPoly]
  suffices hgen : ∀ (xs : List Nat), (∀ i ∈ xs, i < k) →
      xs.foldr (fun i acc => ((falsifyingJunta ((steps[i]?.map DAGResStep.clause).getD [])).toMLPoly.scale
        (-(w₁ i : Int))).add acc) (MLPoly.zero n) =
      xs.foldr (fun i acc => ((falsifyingJunta ((steps[i]?.map DAGResStep.clause).getD [])).toMLPoly.scale
        (-(w₂ i : Int))).add acc) (MLPoly.zero n) from
    hgen (List.range k) (fun _ hi => List.mem_range.mp hi)
  intro xs hxs
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      simp only [List.foldr_cons]
      rw [h x (hxs x List.mem_cons_self), ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)]
private theorem dagTargetPoly_add_weights {n : Nat} (steps : List (DAGResStep n)) (k : Nat) (w₁ w₂ : Nat → Nat) :
    (dagTargetPoly steps k (fun i => w₁ i + w₂ i)).Equiv
      ((dagTargetPoly steps k w₁).add (dagTargetPoly steps k w₂)) := by
  intro m
  dsimp only [dagTargetPoly]
  rw [MLPoly.coeff_add]
  induction (List.range k) with
  | nil => simp only [List.foldr_nil, MLPoly.coeff_zero, Int.add_zero]
  | cons i rest ih =>
      rw [List.foldr_cons, List.foldr_cons, List.foldr_cons, MLPoly.coeff_add, MLPoly.coeff_add,
        MLPoly.coeff_add, MLPoly.coeff_scale, MLPoly.coeff_scale, MLPoly.coeff_scale, ih,
        Nat.cast_add]
      ring
private theorem dagTargetPoly_single_lt {n : Nat} (steps : List (DAGResStep n))
    {k idx : Nat} (hidx : idx < k) (val : Nat) :
    (dagTargetPoly steps k (fun i => if i = idx then val else 0)).Equiv
      ((falsifyingJunta ((steps[idx]?.map DAGResStep.clause).getD [])).toMLPoly.scale (-(val : Int))) := by
  intro m
  dsimp only [dagTargetPoly]
  rw [MLPoly.coeff_scale]
  have hmem : idx ∈ List.range k := List.mem_range.mpr hidx
  have hnd : (List.range k).Nodup := List.nodup_range
  suffices hgen : ∀ (xs : List Nat), xs.Nodup → idx ∈ xs →
      (xs.foldr (fun i acc => ((falsifyingJunta ((steps[i]?.map DAGResStep.clause).getD [])).toMLPoly.scale
        (-((if i = idx then val else 0 : Nat) : Int))).add acc) (MLPoly.zero n)).coeff m =
      -(val : Int) * ((falsifyingJunta ((steps[idx]?.map DAGResStep.clause).getD [])).toMLPoly).coeff m from
    hgen (List.range k) hnd hmem
  intro xs hxs h_in
  induction xs with
  | nil => cases h_in
  | cons x rest ih =>
      obtain ⟨hx_nin, hrest_nd⟩ := List.nodup_cons.mp hxs
      simp only [List.foldr_cons, MLPoly.coeff_add, MLPoly.coeff_scale]
      rcases List.mem_cons.mp h_in with rfl | hmem'
      · simp only [↓reduceIte]
        have hz : ∀ (ys : List Nat), idx ∉ ys →
            (ys.foldr (fun i acc => ((falsifyingJunta ((steps[i]?.map DAGResStep.clause).getD [])).toMLPoly.scale
              (-((if i = idx then val else 0 : Nat) : Int))).add acc) (MLPoly.zero n)).coeff m = 0 := by
          intro ys hny
          induction ys with
          | nil => rfl
          | cons y ys' ih' =>
              have hne : y ≠ idx := fun e => hny (e ▸ List.mem_cons_self)
              simp only [List.foldr_cons, MLPoly.coeff_add, MLPoly.coeff_scale, hne, ↓reduceIte,
                Int.ofNat_zero, Int.neg_zero, Int.zero_mul, Int.zero_add]
              exact ih' fun hi => hny (List.mem_cons_of_mem _ hi)
        rw [hz rest hx_nin, Int.add_zero]
      · have hne : x ≠ idx := fun e => hx_nin (e ▸ hmem')
        simp only [hne, ↓reduceIte, Int.ofNat_zero, Int.neg_zero, Int.zero_mul, Int.zero_add]
        exact ih hrest_nd hmem'
private theorem foldr_junta_scale_append {n : Nat} (wk : Nat)
    (hs : List (JuntaTerm n)) (rest : List (SAJuntaTerm n)) (m : Monomial n) :
    ((hs.map (fun H => (⟨wk, H⟩ : SAJuntaTerm n)) ++ rest).foldr
      (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc) (MLPoly.zero n)).coeff m =
    (wk : Int) * (hs.foldr (fun H acc => H.toMLPoly.add acc) (MLPoly.zero n)).coeff m +
    (rest.foldr (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc) (MLPoly.zero n)).coeff m := by
  induction hs with
  | nil => simp only [List.map_nil, List.nil_append, List.foldr_nil,
      MLPoly.coeff_zero, Int.mul_zero, Int.zero_add]
  | cons H hrest ih =>
      simp only [List.map_cons, List.cons_append, List.foldr_cons,
        MLPoly.coeff_add, MLPoly.coeff_scale, ih, Int.mul_add]
      omega
private theorem compileDAGFirstK_spec {n : Nat} {cnf : CNF n} {steps : List (DAGResStep n)}
    (hvalid : dagStepsValid cnf [] steps = true) :
    ∀ (k : Nat), k ≤ steps.length → ∀ (w : Nat → Nat) (M : Nat),
      (∀ i < k, w i ≤ M) →
      let out := compileDAGFirstK steps k w
      (saCombPoly out.1 out.2).Equiv (dagTargetPoly steps k w) ∧
      (∀ t ∈ out.1, t.clause ∈ cnf ∧
        t.junta.deg + clauseAxDeg t.clause ≤ dagStepsWidth steps + 1 ∧
        t.junta.lits.length ≤ 2 * n ∧
        t.coeff ≤ 3 ^ k * M) ∧
      (∀ h ∈ out.2, h.junta.deg ≤ dagStepsWidth steps + 1 ∧
        h.junta.lits.length ≤ 2 * n + 1 ∧
        h.coeff ≤ 3 ^ k * M) ∧
      out.1.length ≤ k ∧
      out.2.length ≤ (4 * n + 2) * k := by
  intro k
  induction k with
  | zero =>
      intro _ w M _
      refine ⟨fun _ => rfl, (fun _ h => nomatch h), (fun _ h => nomatch h), Nat.le_refl 0, Nat.le_refl 0⟩
  | succ k ih =>
      intro hk_le w M hwM
      have hk_lt : k < steps.length := hk_le
      have hstep_val := dagStepsValid_step_at steps [] k hk_lt hvalid
      rw [List.nil_append] at hstep_val
      have hs_mem : steps[k] ∈ steps := List.getElem_mem hk_lt
      have hcw_k : clauseWidth steps[k].clause ≤ dagStepsWidth steps := clauseWidth_le_dagStepsWidth hs_mem
      have hcw_2n : clauseWidth steps[k].clause ≤ 2 * n := clauseWidth_le_two_mul steps[k].clause
      have hwk_M : w k ≤ M := hwM k (Nat.lt_succ_self k)
      have hpow_le : 3 ^ k * M ≤ 3 ^ (k + 1) * M := by
        rw [Nat.pow_succ]
        exact Nat.mul_le_mul_right M (Nat.le_mul_of_pos_right _ (by decide))
      have hM_pow : M ≤ 3 ^ (k + 1) * M := by
        have h1 : 1 ≤ 3 ^ (k + 1) := Nat.pow_pos (by decide)
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right M h1
      dsimp only [compileDAGFirstK]
      by_cases hwk0 : w k = 0
      · simp only [hwk0, ↓reduceIte]
        obtain ⟨heq, hax, hju, hlen1, hlen2⟩ :=
          ih (Nat.le_of_lt hk_lt) w M (fun i hi => hwM i (Nat.lt_succ_of_lt hi))
        refine ⟨heq.trans ?_, ?_, ?_, Nat.le_succ_of_le hlen1, ?_⟩
        · refine (MLPoly.Equiv.trans ?_ (dagTargetPoly_succ steps k w).symm)
          intro m
          rw [MLPoly.coeff_add, hwk0]
          simp only [Int.ofNat_zero, Int.neg_zero, MLPoly.coeff_scale, Int.zero_mul, Int.add_zero]
        · intro t ht
          obtain ⟨h1, h2, h3, h4⟩ := hax t ht
          exact ⟨h1, h2, h3, Nat.le_trans h4 hpow_le⟩
        · intro h hh
          obtain ⟨h1, h2, h3⟩ := hju h hh
          exact ⟨h1, h2, Nat.le_trans h3 hpow_le⟩
        · rw [Nat.mul_succ]; omega
      · simp only [hwk0, ↓reduceIte, List.getElem?_eq_getElem hk_lt]
        let prevClauses := (steps.take k).map DAGResStep.clause
        rcases hs_eq : steps[k] with c | ⟨idx, c⟩ | ⟨v, iL, iR, c⟩
        · rw [hs_eq] at hstep_val hcw_k hcw_2n
          dsimp only [DAGResStep.clause] at hcw_k hcw_2n
          have hc_mem : c ∈ cnf := of_decide_eq_true hstep_val
          obtain ⟨heq, hax, hju, hlen1, hlen2⟩ :=
            ih (Nat.le_of_lt hk_lt) w M (fun i hi => hwM i (Nat.lt_succ_of_lt hi))
          dsimp only
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro m
            have hprev := heq m
            have hsucc := dagTargetPoly_succ steps k w m
            simp only [List.getElem?_eq_getElem hk_lt, Option.map_some, Option.getD_some,
              hs_eq, DAGResStep.clause] at hsucc
            have hterm := falsifyingJunta_mul_clausePoly_equiv c m
            dsimp only [saCombPoly] at hprev ⊢
            simp only [List.foldr_cons, MLPoly.coeff_add, MLPoly.coeff_scale, MLPoly.coeff_neg] at hprev hsucc hterm ⊢
            rw [hterm, hsucc, ← hprev]
            ring
          · intro t ht
            rcases List.mem_cons.mp ht with rfl | hrest
            · have hdeg : (falsifyingJunta c).deg + clauseAxDeg c ≤ dagStepsWidth steps + 1 := by
                have h1 := falsifyingJunta_deg_le c
                have h2 : clauseAxDeg c ≤ 1 := by dsimp only [clauseAxDeg]; split_ifs <;> omega
                omega
              exact ⟨hc_mem, hdeg, by rw [falsifyingJunta_lits_length]; exact hcw_2n, Nat.le_trans hwk_M hM_pow⟩
            · obtain ⟨h1, h2, h3, h4⟩ := hax t hrest
              exact ⟨h1, h2, h3, Nat.le_trans h4 hpow_le⟩
          · intro h hh
            obtain ⟨h1, h2, h3⟩ := hju h hh
            exact ⟨h1, h2, Nat.le_trans h3 hpow_le⟩
          · simp only [List.length_cons]; exact Nat.succ_le_succ hlen1
          · rw [Nat.mul_succ]; omega
        · rw [hs_eq] at hstep_val hcw_k hcw_2n
          dsimp only [DAGResStep.clause] at hcw_k hcw_2n
          dsimp only [DAGResStep.isValid] at hstep_val
          change (match prevClauses[idx]? with
            | none => false | some c₀ => c₀.all fun lt => decide (lt ∈ c)) = true at hstep_val
          rcases hget : prevClauses[idx]? with _ | c₀
          · rw [hget] at hstep_val; cases hstep_val
          · rw [hget] at hstep_val
            have hidx_take : idx < k := by
              have h := (List.getElem?_eq_some_iff.mp hget).1
              dsimp only [prevClauses] at h
              rwa [List.length_map, List.length_take_of_le (Nat.le_of_lt hk_lt)] at h
            have hidx_steps : idx < steps.length := Nat.lt_trans hidx_take hk_lt
            have hc₀_eq : (steps[idx]?.map DAGResStep.clause).getD [] = c₀ := by
              dsimp only [prevClauses] at hget
              rw [List.getElem?_map, List.getElem?_take_of_lt hidx_take,
                List.getElem?_eq_getElem hidx_steps] at hget
              cases Option.some.inj hget
              simp only [List.getElem?_eq_getElem hidx_steps, Option.map_some, Option.getD_some]
            have hsub : ∀ lt ∈ c₀, lt ∈ c :=
              fun lt hlt0 => of_decide_eq_true (List.all_eq_true.mp hstep_val lt hlt0)
            have hsub_junta : ∀ x ∈ (falsifyingJunta c₀).lits, x ∈ (falsifyingJunta c).lits := by
              intro x hx
              obtain ⟨lt, hlt0, rfl⟩ := List.mem_map.mp hx
              exact List.mem_map.mpr ⟨lt, mem_dedupLits.mpr (hsub lt (mem_dedupLits.mp hlt0)), rfl⟩
            let w' := fun i => if i = idx then w i + w k else w i
            have hw'_M : ∀ i < k, w' i ≤ 3 * M := by
              intro i hi; dsimp only [w']; have := hwM i (Nat.lt_succ_of_lt hi); split_ifs <;> omega
            obtain ⟨heq, hax, hju, hlen1, hlen2⟩ := ih (Nat.le_of_lt hk_lt) w' (3 * M) hw'_M
            have h3pow : 3 ^ k * (3 * M) = 3 ^ (k + 1) * M := by rw [Nat.pow_succ]; ring
            obtain ⟨hdiff_eq, hdiff_len, hdiff_bd⟩ := subsetDiffJuntas_spec hsub_junta
            dsimp only [w'] at heq hax hju hlen1 hlen2
            dsimp only
            rw [hc₀_eq]
            refine ⟨?_, ?_, ?_, Nat.le_succ_of_le hlen1, ?_⟩
            · intro m
              have hprev := heq m
              have hsucc := dagTargetPoly_succ steps k w m
              simp only [List.getElem?_eq_getElem hk_lt, Option.map_some, Option.getD_some,
                hs_eq, DAGResStep.clause] at hsucc
              have hw'_eq : ∀ i < k, w' i = w i + (if i = idx then w k else 0) := by
                intro i _; dsimp only [w']; split_ifs <;> omega
              have htar_w' : (dagTargetPoly steps k w').coeff m =
                  (dagTargetPoly steps k w).coeff m +
                  (((falsifyingJunta c₀).toMLPoly.scale (-(w k : Int)))).coeff m := by
                rw [dagTargetPoly_congr_lt steps k hw'_eq,
                  dagTargetPoly_add_weights steps k w _ m, MLPoly.coeff_add,
                  dagTargetPoly_single_lt steps hidx_take (w k) m, hc₀_eq]
              have hd_m := hdiff_eq m
              rw [MLPoly.coeff_add] at hd_m
              dsimp only [saCombPoly] at hprev ⊢
              rw [MLPoly.coeff_add] at hprev ⊢
              rw [foldr_junta_scale_append]
              rw [MLPoly.coeff_scale] at htar_w'
              rw [MLPoly.coeff_add, MLPoly.coeff_scale] at hsucc
              dsimp only [w'] at htar_w'
              rw [htar_w', hd_m, Int.mul_add, Int.neg_mul, Int.neg_mul] at hprev
              rw [hsucc, Int.neg_mul]
              linarith
            · intro t ht
              obtain ⟨h1, h2, h3, h4⟩ := hax t ht
              exact ⟨h1, h2, h3, h3pow ▸ h4⟩
            · intro h hh
              rcases List.mem_append.mp hh with hnew | hold
              · obtain ⟨H, hH, rfl⟩ := List.mem_map.mp hnew
                dsimp only
                obtain ⟨hd1, hd2⟩ := hdiff_bd H hH
                have hfc := falsifyingJunta_deg_le c
                exact ⟨by omega, by omega, Nat.le_trans hwk_M hM_pow⟩
              · obtain ⟨h1, h2, h3⟩ := hju h hold
                exact ⟨h1, h2, h3pow ▸ h3⟩
            · rw [List.length_append, List.length_map, Nat.mul_succ]
              have hfc := falsifyingJunta_deg_le c
              omega
        · rw [hs_eq] at hstep_val hcw_k hcw_2n
          dsimp only [DAGResStep.clause] at hcw_k hcw_2n
          dsimp only [DAGResStep.isValid] at hstep_val
          change (match prevClauses[iL]?, prevClauses[iR]? with
            | some cL, some cR => _ | _, _ => false) = true at hstep_val
          rcases hL : prevClauses[iL]? with _ | cL
          · rw [hL] at hstep_val; cases hstep_val
          · rcases hR : prevClauses[iR]? with _ | cR
            · rw [hL, hR] at hstep_val; cases hstep_val
            · rw [hL, hR] at hstep_val
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hstep_val
              obtain ⟨⟨_, hsubL⟩, hsubR⟩ := hstep_val
              have hiL_take : iL < k := by
                have h := (List.getElem?_eq_some_iff.mp hL).1
                dsimp only [prevClauses] at h
                rwa [List.length_map, List.length_take_of_le (Nat.le_of_lt hk_lt)] at h
              have hiR_take : iR < k := by
                have h := (List.getElem?_eq_some_iff.mp hR).1
                dsimp only [prevClauses] at h
                rwa [List.length_map, List.length_take_of_le (Nat.le_of_lt hk_lt)] at h
              have hiL_steps : iL < steps.length := Nat.lt_trans hiL_take hk_lt
              have hiR_steps : iR < steps.length := Nat.lt_trans hiR_take hk_lt
              have hcL_eq : (steps[iL]?.map DAGResStep.clause).getD [] = cL := by
                dsimp only [prevClauses] at hL
                rw [List.getElem?_map, List.getElem?_take_of_lt hiL_take, List.getElem?_eq_getElem hiL_steps] at hL
                cases Option.some.inj hL
                simp only [List.getElem?_eq_getElem hiL_steps, Option.map_some, Option.getD_some]
              have hcR_eq : (steps[iR]?.map DAGResStep.clause).getD [] = cR := by
                dsimp only [prevClauses] at hR
                rw [List.getElem?_map, List.getElem?_take_of_lt hiR_take, List.getElem?_eq_getElem hiR_steps] at hR
                cases Option.some.inj hR
                simp only [List.getElem?_eq_getElem hiR_steps, Option.map_some, Option.getD_some]
              let w' := fun i => w i + (if i = iL then w k else 0) + (if i = iR then w k else 0)
              have hw'_M : ∀ i < k, w' i ≤ 3 * M := by
                intro i hi; dsimp only [w']; have := hwM i (Nat.lt_succ_of_lt hi); split_ifs <;> omega
              obtain ⟨heq, hax, hju, hlen1, hlen2⟩ := ih (Nat.le_of_lt hk_lt) w' (3 * M) hw'_M
              have h3pow : 3 ^ k * (3 * M) = 3 ^ (k + 1) * M := by rw [Nat.pow_succ]; ring
              obtain ⟨hres_eq, hres_len, hres_bd⟩ := resDiffJuntas_spec v hsubL hsubR
              dsimp only [w'] at heq hax hju hlen1 hlen2
              dsimp only
              rw [hcL_eq, hcR_eq]
              refine ⟨?_, ?_, ?_, Nat.le_succ_of_le hlen1, ?_⟩
              · intro m
                have hprev := heq m
                have hsucc := dagTargetPoly_succ steps k w m
                simp only [List.getElem?_eq_getElem hk_lt, Option.map_some, Option.getD_some,
                  hs_eq, DAGResStep.clause] at hsucc
                have htar_w' : (dagTargetPoly steps k w').coeff m =
                    (dagTargetPoly steps k w).coeff m +
                    (((falsifyingJunta cL).toMLPoly.scale (-(w k : Int)))).coeff m +
                    (((falsifyingJunta cR).toMLPoly.scale (-(w k : Int)))).coeff m := by
                  have h1 := dagTargetPoly_add_weights steps k
                    (fun i => w i + if i = iL then w k else 0)
                    (fun i => if i = iR then w k else 0) m
                  have h2 := dagTargetPoly_add_weights steps k w
                    (fun i => if i = iL then w k else 0) m
                  have hsL := dagTargetPoly_single_lt steps hiL_take (w k) m
                  have hsR := dagTargetPoly_single_lt steps hiR_take (w k) m
                  rw [hcL_eq] at hsL; rw [hcR_eq] at hsR
                  dsimp only [w']
                  rw [h1, MLPoly.coeff_add, h2, MLPoly.coeff_add, hsL, hsR]
                have hr_m := hres_eq m
                simp only [MLPoly.coeff_add] at hr_m
                have hr_w := congrArg ((w k : Int) * ·) hr_m
                rw [Int.mul_add, Int.mul_add] at hr_w
                dsimp only [saCombPoly] at hprev ⊢
                rw [MLPoly.coeff_add] at hprev ⊢
                rw [foldr_junta_scale_append]
                rw [MLPoly.coeff_scale, MLPoly.coeff_scale, Int.neg_mul, Int.neg_mul] at htar_w'
                rw [MLPoly.coeff_add, MLPoly.coeff_scale, Int.neg_mul] at hsucc
                dsimp only [w'] at htar_w'
                rw [htar_w'] at hprev
                rw [hsucc]
                linarith
              · intro t ht
                obtain ⟨h1, h2, h3, h4⟩ := hax t ht
                exact ⟨h1, h2, h3, h3pow ▸ h4⟩
              · intro h hh
                rcases List.mem_append.mp hh with hnew | hold
                · obtain ⟨H, hH, rfl⟩ := List.mem_map.mp hnew
                  dsimp only
                  obtain ⟨hd1, hd2⟩ := hres_bd H hH
                  exact ⟨by omega, by omega, Nat.le_trans hwk_M hM_pow⟩
                · obtain ⟨h1, h2, h3⟩ := hju h hold
                  exact ⟨h1, h2, h3pow ▸ h3⟩
              · rw [List.length_append, List.length_map, Nat.mul_succ]
                omega
private theorem log2_le_two_mul_of_le_pow3 {c S : Nat} (hc : c ≤ 3 ^ S) : Nat.log2 c ≤ 2 * S := by
  by_cases hc0 : c = 0
  · subst hc0; exact Nat.zero_le _
  · have h3_le_4 : 3 ^ S ≤ 2 ^ (2 * S) := by
      calc
        3 ^ S ≤ 4 ^ S := Nat.pow_le_pow_left (by decide) S
        _ = (2 ^ 2) ^ S := rfl
        _ = 2 ^ (2 * S) := (Nat.pow_mul 2 2 S).symm
    have hle : c ≤ 2 ^ (2 * S) := Nat.le_trans hc h3_le_4
    by_cases hlt : c < 2 ^ (2 * S + 1)
    · have hlog := (Nat.log2_lt hc0).mpr hlt
      omega
    · exfalso
      have hpow : 2 ^ (2 * S) < 2 ^ (2 * S + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)
      omega

/-- Maximum raw literal list length across clauses of `cnf`. -/
def maxRawClauseLen {n : Nat} (cnf : CNF n) : Nat :=
  cnf.foldl (fun m c => max m c.length) 0
private theorem clause_length_le_maxRawClauseLen {n : Nat} {cnf : CNF n} {c : Clause n}
    (hc : c ∈ cnf) : c.length ≤ maxRawClauseLen cnf :=
  (foldl_max_ge_elem cnf List.length 0).2 c hc

/-- Compile any `DAGResProof cnf` into an explicit static `SAProof cnf` with `denom = 1`. -/
def dagResToSA {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) : SAProof cnf :=
  let S := π.steps.length
  let out := compileDAGFirstK π.steps S (fun i => if i = S - 1 then 1 else 0)
  { denom := 1
    denom_pos := Nat.zero_lt_one
    axiomTerms := out.1
    juntaTerms := out.2
    clauses_valid := by
      have hspec := compileDAGFirstK_spec π.valid S (Nat.le_refl S)
        (fun i => if i = S - 1 then 1 else 0) 1 (fun i _ => by split_ifs <;> omega)
      exact List.all_eq_true.mpr fun t ht => decide_eq_true (hspec.2.1 t ht).1
    refutes := by
      have hpos : 0 < S := List.length_pos_of_ne_nil π.nonempty
      have hlast_lt : S - 1 < S := Nat.sub_lt hpos Nat.one_pos
      have hspec := compileDAGFirstK_spec π.valid S (Nat.le_refl S)
        (fun i => if i = S - 1 then 1 else 0) 1 (fun i _ => by split_ifs <;> omega)
      have hsingle := dagTargetPoly_single_lt π.steps hlast_lt 1
      have hlast_cl : (π.steps[S - 1]?.map DAGResStep.clause).getD [] = [] := by
        simp only [List.getElem?_eq_getElem hlast_lt, Option.map_some, Option.getD_some]
        rw [← List.getLast_eq_getElem π.nonempty]
        exact π.last_nil
      rw [hlast_cl, falsifyingJunta_nil, JuntaTerm.toMLPoly_one] at hsingle
      refine (MLPoly.equivBool_eq_true_iff _ _).mpr (hspec.1.trans (hsingle.trans ?_))
      intro m
      rw [MLPoly.coeff_scale, MLPoly.coeff_one, MLPoly.coeff_const]
      split_ifs <;> omega }

/-- **Theorem 1B — Sherali–Adams Simulates General `DAGRes` Width & Size
(`dagRes_to_sa`, `sa_simulates_dagRes_size_and_width`, `[propext, Quot.sound]`):**
Every width-`w`, size-`S` `DAGResProof cnf` compiles via `dagResToSA π` into an explicit static
`SAProof cnf` with:
1. `denom = 1` (writing `-1` directly with non-negative integer multipliers),
2. `(dagResToSA π).degree ≤ π.width + 1`,
3. `(dagResToSA π).termCount ≤ (4 * n + 3) * π.size`, and
4. `(dagResToSA π).size ≤ 1 + (4 * n + 3) * π.size * (2 * π.size + 2 * n + maxRawClauseLen cnf + 3)`
   (explicit quadratic polynomial `O(n · S²)` bit-size, proving `DAGRes ≤_p SA`). -/
theorem sa_simulates_dagRes_size_and_width {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) :
    (dagResToSA π).denom = 1 ∧
    (dagResToSA π).degree ≤ π.width + 1 ∧
    (dagResToSA π).termCount ≤ (4 * n + 3) * π.size ∧
    (dagResToSA π).size ≤
      1 + (4 * n + 3) * π.size * (2 * π.size + 2 * n + maxRawClauseLen cnf + 3) := by
  let S := π.steps.length
  have hspec := compileDAGFirstK_spec π.valid S (Nat.le_refl S)
    (fun i => if i = S - 1 then 1 else 0) 1 (fun i _ => by split_ifs <;> omega)
  obtain ⟨_, hax, hju, hlen1, hlen2⟩ := hspec
  refine ⟨rfl, ?_, ?_, ?_⟩
  · dsimp only [SAProof.degree, dagResToSA, DAGResProof.width]
    rw [saCombDegree_le_iff]
    exact ⟨fun t ht => (hax t ht).2.1, fun h hh => (hju h hh).1⟩
  · dsimp only [SAProof.termCount, dagResToSA, DAGResProof.size, S] at hlen1 hlen2 ⊢
    have hmul : (4 * n + 3) * π.steps.length = π.steps.length + (4 * n + 2) * π.steps.length := by ring
    omega
  · dsimp only [SAProof.size, dagResToSA, DAGResProof.size]
    have hlog1 : Nat.log2 1 = 0 := rfl
    rw [hlog1]
    let B := 2 * S + 2 * n + maxRawClauseLen cnf + 3
    have hax_sz : ∀ (ts : List (SAAxiomTerm n)) (init : Nat),
        (∀ t ∈ ts, t.clause ∈ cnf ∧ t.junta.lits.length ≤ 2 * n ∧ t.coeff ≤ 3 ^ S) →
        ts.foldl (fun s t => s + (Nat.log2 t.coeff + 1) + t.junta.lits.length + t.clause.length + 1) init ≤
          init + ts.length * B := by
      intro ts
      induction ts with
      | nil => intro init _; simp only [List.foldl_nil, List.length_nil, Nat.zero_mul, Nat.add_zero, Nat.le_refl]
      | cons t rest ih =>
          intro init hall
          obtain ⟨hc, hjl, hco⟩ := hall t List.mem_cons_self
          have hlog := log2_le_two_mul_of_le_pow3 hco
          have hcl := clause_length_le_maxRawClauseLen hc
          have hrec := ih (init + (Nat.log2 t.coeff + 1) + t.junta.lits.length + t.clause.length + 1)
            (fun x hx => hall x (List.mem_cons_of_mem _ hx))
          dsimp only [List.foldl_cons]
          rw [List.length_cons, Nat.succ_mul]
          dsimp only [B] at hrec ⊢
          omega
    have hju_sz : ∀ (hs : List (SAJuntaTerm n)) (init : Nat),
        (∀ h ∈ hs, h.junta.lits.length ≤ 2 * n + 1 ∧ h.coeff ≤ 3 ^ S) →
        hs.foldl (fun s h => s + (Nat.log2 h.coeff + 1) + h.junta.lits.length + 1) init ≤
          init + hs.length * B := by
      intro hs
      induction hs with
      | nil => intro init _; simp only [List.foldl_nil, List.length_nil, Nat.zero_mul, Nat.add_zero, Nat.le_refl]
      | cons h rest ih =>
          intro init hall
          obtain ⟨hjl, hco⟩ := hall h List.mem_cons_self
          have hlog := log2_le_two_mul_of_le_pow3 hco
          have hrec := ih (init + (Nat.log2 h.coeff + 1) + h.junta.lits.length + 1)
            (fun x hx => hall x (List.mem_cons_of_mem _ hx))
          dsimp only [List.foldl_cons]
          rw [List.length_cons, Nat.succ_mul]
          dsimp only [B] at hrec ⊢
          omega
    have h1 := hax_sz _ 0 fun t ht => by
      obtain ⟨hc, _, hjl, hco⟩ := hax t ht; rw [Nat.mul_one] at hco; exact ⟨hc, hjl, hco⟩
    have h2 := hju_sz _ 0 fun h hh => by
      obtain ⟨_, hjl, hco⟩ := hju h hh; rw [Nat.mul_one] at hco; exact ⟨hjl, hco⟩
    have hsum_len : (compileDAGFirstK π.steps S fun i => if i = S - 1 then 1 else 0).1.length +
        (compileDAGFirstK π.steps S fun i => if i = S - 1 then 1 else 0).2.length ≤
        (4 * n + 3) * S := by
      have hsplit : (4 * n + 3) * S = S + (4 * n + 2) * S := by ring
      omega
    have htot : ((compileDAGFirstK π.steps S fun i => if i = S - 1 then 1 else 0).1.length +
        (compileDAGFirstK π.steps S fun i => if i = S - 1 then 1 else 0).2.length) * B ≤
        ((4 * n + 3) * S) * B :=
      Nat.mul_le_mul_right B hsum_len
    rw [Nat.zero_add] at h1 h2
    rw [Nat.add_mul] at htot
    dsimp only [B, S] at h1 h2 htot ⊢
    omega

/-- Alias `dagRes_to_sa` for existential width-and-size simulation of `DAGResProof` by `SAProof`. -/
theorem dagRes_to_sa {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) : ∃ σ : SAProof cnf,
      σ.degree ≤ π.width + 1 ∧
      σ.termCount ≤ (4 * n + 3) * π.size ∧
      σ.size ≤ 1 + (4 * n + 3) * π.size * (2 * π.size + 2 * n + maxRawClauseLen cnf + 3) :=
  ⟨dagResToSA π, (sa_simulates_dagRes_size_and_width π).2⟩

end PNP.SheraliAdamsCore
