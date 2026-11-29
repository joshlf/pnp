import PNP.BoundedDepthFregeAndInterpolation
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas

/-!
# Chvátal–Gomory Cutting-Planes Closure, Exact `CP`-Depth Equivalence, & `[0, 1]^n` Completeness

Formalizes the core algebraic and proof-theoretic theory of the Chvátal–Gomory (`CG`)
cutting-planes closure operator over `[0, 1]^n`, wired directly to the Cutting Planes
(`CPLineq`, `CPStep`, `CPProof`) system of `PNP.BoundedDepthFregeAndInterpolation`:

1. **Polyhedral Systems & Rational / Integral Solutions over `[0, 1]^n`:**
   - `PolySystem n` (finite list of integer linear inequalities `∑ c_i x_i ≥ rhs`),
     rational evaluation `ratSum` / `cpLhsQ` / `cpHoldsQ`, unit hypercube
     `InUnitCube`, fractional relaxation `FracSol P`, integral solutions `IntSol P`,
     and exact CNF translation `cnfToPolySystem` (`cnfToPolySystem_intSol_iff`).
2. **Conic Cone, One-Round Elementary `CG` Step, & Iterated Closure (`CGClosure r P`):**
   - `ConicClosure F` (non-negative integer linear combinations of `F` together with the
     box axioms `x_v ≥ 0` and `-x_v ≥ -1`), one-round Gomory–Chvátal cut operator
     `CGStep F`, iterated closure `CGClosure r P`, `r`-th Chvátal–Gomory polytope
     `CGPolytope r P`, refutability `HasCGRefutation r P`, and rank lower-bound predicate
     `CGRankAtLeast k P`.
   - Proves unconditional integer soundness (`cgClosure_preserves_intSol`,
     `hasCGRefutation_implies_no_intSol`), base polytope identity (`cgPolytope_zero_iff_fracSol`),
     monotonicity, and fractional-survival obstruction (`cgPolytope_nonempty_not_refutable`).
3. **Exact Syntactic Equivalence Between `CPProof` Division-Depth & `CG`-Rank:**
   - Defines `cpStepDepths` and `cpDivisionDepth π` (maximum nesting depth of `.div` steps
     along any DAG path in `CPProof`, with addition/scaling adding `0` and division adding `+1`).
   - Proves the exact bidirectional equivalence `cpProof_divisionDepth_le_iff_hasCGRefutation`:
     an unsatisfiable CNF `cnf` admits a `CPProof` of division-depth `≤ r` **if and only if**
     `HasCGRefutation r (cnfToPolySystem cnf)` holds.
4. **Chvátal (1973) / Bockmayr–Eisenbrand–Hartmann–Schulz (1999) `[0, 1]^n` Completeness:**
   - Proves `unsat_polySystem_hasCGRefutation`: every `[0, 1]^n` integer linear system `P`
     with empty integer hull (`∀ a, ¬ IntSol P a`) is refuted in at most `n` Chvátal–Gomory
     rounds (`0` rounds for `n = 0`, `1` round to isolate every hypercube vertex via
     `vertexCut`, and `n - 1` rounds of pairwise variable elimination).
   - Specializes to `unsat_cnf_hasCGRefutation`, `unsat_cnf_has_cpProof_depth_le`, and the
     tighter `unsat_nodup_cnf_hasCGRefutation` (`≤ n - 1` rounds for variable-distinct CNFs
     with `n ≥ 1`).

## Literature & Prior-Art Attribution

- Vašek Chvátal (1973), *Edmonds polytopes and a hierarchy of combinatorial problems*,
  Discrete Mathematics 4(4), 305–337.
- William Cook, Collette R. Coullard, and György Turán (1987), *On the complexity of
  cutting-plane proofs*, Discrete Applied Mathematics 18(1), 25–38.
- Alexander Bockmayr, Friedrich Eisenbrand, Mark Hartmann, and Andreas S. Schulz (1999),
  *On the Chvátal rank of polytopes in the 0/1 cube*, Discrete Applied Mathematics 98(1–2),
  21–27.
- Friedrich Eisenbrand and Andreas S. Schulz (2003), *Bounds on the Chvátal rank of
  polytopes in the 0/1-cube*, Combinatorica 23(2), 245–261.
- Related Lean cutting-planes formalizations: `bernborgess/lean-cutting-planes`,
  `cslib-frontier` (`CuttingPlanes/`), and `open-goat/pequalnp-proofs` (`L107`), which
  formalize basic Cutting Planes syntax/soundness rather than Chvátal–Gomory closure and
  rank theory.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ChvatalGomoryRankCore

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.OptimalProofSystems
open PNP.BoundedDepthFregeAndInterpolation
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append intSum_map
  intSum_congr intSum_add intSum_sub intSum_neg intSum_mul_left intSum_mul_right intSum_const
  intSum_comm)

/-! ## Section 1: Rational Summation, `[0, 1]^n` Polyhedral Systems, `FracSol`, & `IntSol` -/

/-- Extensionality for `CPLineq n`: equal coefficient vectors and right-hand sides yield equality. -/
theorem CPLineq.ext {n : Nat} {l₁ l₂ : CPLineq n}
    (hc : ∀ v : Fin n, l₁.coeffs v = l₂.coeffs v) (hr : l₁.rhs = l₂.rhs) :
    l₁ = l₂ := by
  cases l₁; cases l₂
  dsimp only at hc hr
  subst hr
  congr 1
  funext v
  exact hc v

/-- Finite sum of rational values `f x` over a list `l : List α`. -/
def ratSum {α : Type*} (l : List α) (f : α → ℚ) : ℚ :=
  l.foldr (fun x acc => f x + acc) 0

/-- `ratSum` over the empty list is `0`. -/
@[simp] theorem ratSum_nil {α : Type*} (f : α → ℚ) : ratSum [] f = 0 := rfl

/-- `ratSum` over `x :: xs` equals `f x + ratSum xs f`. -/
@[simp] theorem ratSum_cons {α : Type*} (x : α) (xs : List α) (f : α → ℚ) :
    ratSum (x :: xs) f = f x + ratSum xs f := rfl

/-- `ratSum` distributes over list append. -/
theorem ratSum_append {α : Type*} (l₁ l₂ : List α) (f : α → ℚ) :
    ratSum (l₁ ++ l₂) f = ratSum l₁ f + ratSum l₂ f := by
  induction l₁ with
  | nil => simp [ratSum]
  | cons x xs ih =>
      simp only [List.cons_append, ratSum_cons, ih, add_assoc]

/-- `ratSum` over a mapped list equals `ratSum` of the composition. -/
theorem ratSum_map {α β : Type*} (l : List α) (g : α → β) (f : β → ℚ) :
    ratSum (l.map g) f = ratSum l (fun x => f (g x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, ratSum_cons, ih]

/-- Congruence for `ratSum`: pointwise equal functions on `l` have equal sums. -/
theorem ratSum_congr {α : Type*} {l : List α} {f g : α → ℚ}
    (h : ∀ x ∈ l, f x = g x) : ratSum l f = ratSum l g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [ratSum_cons]
      rw [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- Linearity of `ratSum` under addition. -/
theorem ratSum_add {α : Type*} (l : List α) (f g : α → ℚ) :
    ratSum l (fun x => f x + g x) = ratSum l f + ratSum l g := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [ratSum_cons, ih]
      exact (add_add_add_comm (f x) (g x) (ratSum xs f) (ratSum xs g))

/-- Linearity of `ratSum` under left scalar multiplication. -/
theorem ratSum_mul_left {α : Type*} (l : List α) (c : ℚ) (f : α → ℚ) :
    ratSum l (fun x => c * f x) = c * ratSum l f := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [ratSum_cons, ih, mul_add]

/-- Linearity of `ratSum` under right scalar multiplication. -/
theorem ratSum_mul_right {α : Type*} (l : List α) (f : α → ℚ) (c : ℚ) :
    ratSum l (fun x => f x * c) = ratSum l f * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [ratSum_cons, ih, add_mul]

/-- `ratSum` of a constant function equals `l.length * c`. -/
theorem ratSum_const {α : Type*} (l : List α) (c : ℚ) :
    ratSum l (fun _ => c) = (l.length : ℚ) * c := by
  induction l with
  | nil => simp
  | cons _ xs ih =>
      simp only [ratSum_cons, List.length_cons, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        add_comm]

/-- `ratSum` of the zero function is `0`. -/
theorem ratSum_zero {α : Type*} (l : List α) : ratSum l (fun _ => (0 : ℚ)) = 0 := by
  rw [ratSum_const, mul_zero]

/-- Monotonicity of `ratSum`: pointwise `f x ≤ g x` on `l` implies `ratSum l f ≤ ratSum l g`. -/
theorem ratSum_le_of_forall {α : Type*} {l : List α} {f g : α → ℚ}
    (h : ∀ x ∈ l, f x ≤ g x) : ratSum l f ≤ ratSum l g := by
  induction l with
  | nil => exact le_refl 0
  | cons x xs ih =>
      simp only [ratSum_cons]
      exact add_le_add (h x List.mem_cons_self)
        (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

/-- Non-negativity of `ratSum` for non-negative summands. -/
theorem ratSum_nonneg_of_forall {α : Type*} {l : List α} {f : α → ℚ}
    (h : ∀ x ∈ l, (0 : ℚ) ≤ f x) : (0 : ℚ) ≤ ratSum l f := by
  rw [← ratSum_zero l]
  exact ratSum_le_of_forall h

/-- `ratSum` commutes across two finite lists. -/
theorem ratSum_comm {α β : Type*} (l₁ : List α) (l₂ : List β) (f : α → β → ℚ) :
    ratSum l₁ (fun a => ratSum l₂ (fun b => f a b)) =
      ratSum l₂ (fun b => ratSum l₁ (fun a => f a b)) := by
  induction l₁ with
  | nil =>
      simp only [ratSum_nil]
      exact (ratSum_zero l₂).symm
  | cons x xs ih =>
      simp only [ratSum_cons, ih, ratSum_add]

/-- Single-element extraction from `ratSum` over a duplicate-free list. -/
theorem ratSum_single_of_nodup {α : Type*} {l : List α} (hnd : l.Nodup)
    {a : α} (ha : a ∈ l) {f : α → ℚ} (hz : ∀ w ∈ l, w ≠ a → f w = 0) :
    ratSum l f = f a := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
      simp only [ratSum_cons]
      have hnd' := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp ha with rfl | hmem
      · have hxs : ratSum xs f = 0 := by
          rw [← ratSum_zero xs]
          exact ratSum_congr fun w hw => hz w (List.mem_cons_of_mem _ hw) (fun h => hnd'.1 (h ▸ hw))
        rw [hxs, add_zero]
      · have hfx : f x = 0 := hz x List.mem_cons_self (fun h => hnd'.1 (h ▸ hmem))
        rw [hfx, zero_add]
        exact ih hnd'.2 hmem (fun w hw hne => hz w (List.mem_cons_of_mem _ hw) hne)

/-- Casting an integer list sum `intSum` to `ℚ` equals `ratSum` of the cast summands. -/
theorem intSum_cast_rat {α : Type} (l : List α) (f : α → Int) :
    ((intSum l f : Int) : ℚ) = ratSum l (fun x => (f x : ℚ)) := by
  induction l with
  | nil => simp [intSum_nil]
  | cons x xs ih =>
      rw [intSum_cons, Int.cast_add, ih, ratSum_cons]

/-- A finite system of integer linear inequalities over `[0, 1]^n`. -/
abbrev PolySystem (n : Nat) := List (CPLineq n)

/-- Translate a propositional `CNF n` into its standard `0/1` polyhedral system. -/
def cnfToPolySystem {n : Nat} (cnf : CNF n) : PolySystem n :=
  cnf.map clauseToCPLineq

/-- Rational evaluation `∑_i c_i · x_i` of the left-hand side of `l : CPLineq n`. -/
def cpLhsQ {n : Nat} (l : CPLineq n) (x : Fin n → ℚ) : ℚ :=
  ratSum (List.finRange n) (fun i => (l.coeffs i : ℚ) * x i)

/-- Rational satisfaction of `l : CPLineq n` at point `x : Fin n → ℚ`: `rhs ≤ ∑ c_i x_i`. -/
def cpHoldsQ {n : Nat} (l : CPLineq n) (x : Fin n → ℚ) : Prop :=
  (l.rhs : ℚ) ≤ cpLhsQ l x

/-- Membership in the rational unit hypercube `[0, 1]^n`. -/
def InUnitCube {n : Nat} (x : Fin n → ℚ) : Prop :=
  ∀ i : Fin n, (0 : ℚ) ≤ x i ∧ x i ≤ 1

/-- Embed a Boolean assignment `a : Assignment n` as a `{0, 1}^n` vertex in `Fin n → ℚ`. -/
def assignToRat {n : Nat} (a : Assignment n) : Fin n → ℚ :=
  fun i => if a i then 1 else 0

/-- Every embedded Boolean assignment `assignToRat a` lies in `InUnitCube`. -/
theorem assignToRat_inUnitCube {n : Nat} (a : Assignment n) :
    InUnitCube (assignToRat a) := by
  intro i
  dsimp only [assignToRat]
  cases a i <;> simp

/-- `cpLhsQ l (assignToRat a)` equals the rational cast of `l.lhs a`. -/
theorem cpLhsQ_assignToRat {n : Nat} (l : CPLineq n) (a : Assignment n) :
    cpLhsQ l (assignToRat a) = (l.lhs a : ℚ) := by
  dsimp only [cpLhsQ, CPLineq.lhs, assignToRat]
  rw [intSum_cast_rat]
  refine ratSum_congr fun i _ => ?_
  cases a i <;> simp

/-- `cpHoldsQ l (assignToRat a)` holds iff `l.eval a = true`. -/
theorem cpHoldsQ_assignToRat_iff {n : Nat} (l : CPLineq n) (a : Assignment n) :
    cpHoldsQ l (assignToRat a) ↔ l.eval a = true := by
  rw [cpHoldsQ, cpLhsQ_assignToRat, CPLineq.eval_eq_true_iff]
  exact Int.cast_le

/-- Rational satisfaction of every inequality in a `PolySystem n`. -/
def PolySystem.holdsQ {n : Nat} (P : PolySystem n) (x : Fin n → ℚ) : Prop :=
  ∀ l ∈ P, cpHoldsQ l x

/-- Boolean satisfaction of every inequality in a `PolySystem n`. -/
def PolySystem.holdsBool {n : Nat} (P : PolySystem n) (a : Assignment n) : Prop :=
  ∀ l ∈ P, l.eval a = true

/-- Fractional LP relaxation `FracSol P` of `P` inside `[0, 1]^n`. -/
def FracSol {n : Nat} (P : PolySystem n) (x : Fin n → ℚ) : Prop :=
  InUnitCube x ∧ P.holdsQ x

/-- Integral `{0, 1}^n` solution set `IntSol P` of `P`. -/
def IntSol {n : Nat} (P : PolySystem n) (a : Assignment n) : Prop :=
  P.holdsBool a

/-- Every integral solution embeds into the fractional relaxation `FracSol P`. -/
theorem intSol_subset_fracSol {n : Nat} {P : PolySystem n} {a : Assignment n}
    (ha : IntSol P a) : FracSol P (assignToRat a) :=
  ⟨assignToRat_inUnitCube a, fun l hl => (cpHoldsQ_assignToRat_iff l a).mpr (ha l hl)⟩

private theorem intSum_nonneg_of_forall_cg {α : Type} {l : List α} {f : α → Int}
    (h : ∀ a ∈ l, 0 ≤ f a) : 0 ≤ intSum l f := by
  induction l with
  | nil => simp [intSum_nil]
  | cons x xs ih =>
      rw [intSum_cons]
      have hx := h x List.mem_cons_self
      have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      omega

private theorem intSum_zero_of_forall_cg {α : Type} {l : List α} {f : α → Int}
    (h : ∀ a ∈ l, f a = 0) : intSum l f = 0 := by
  have hz : intSum l (fun _ => (0 : Int)) = 0 := by rw [intSum_const, Int.mul_zero]
  rw [← hz]
  exact intSum_congr h

private theorem intSum_single_of_nodup_cg {α : Type} {l : List α} (hnd : l.Nodup)
    {a : α} (ha : a ∈ l) {f : α → Int} (hz : ∀ w ∈ l, w ≠ a → f w = 0) :
    intSum l f = f a := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
      rw [intSum_cons]
      have hnd' := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp ha with rfl | hmem
      · rw [intSum_zero_of_forall_cg (fun w hw => hz w (List.mem_cons_of_mem _ hw) (fun h => hnd'.1 (h ▸ hw))),
          Int.add_zero]
      · rw [hz x List.mem_cons_self (fun h => hnd'.1 (h ▸ hmem)), Int.zero_add]
        exact ih hnd'.2 hmem (fun w hw hne => hz w (List.mem_cons_of_mem _ hw) hne)

private theorem clauseToCPLineq_lhs_add_negs {n : Nat} (c : Clause n) (a : Assignment n) :
    (clauseToCPLineq c).lhs a + intSum c (fun l => if l.sign then 0 else 1) =
      intSum c (fun l => if l.eval a then 1 else 0) := by
  have heq : (clauseToCPLineq c).lhs a =
      intSum c (fun l => if a l.var then (if l.sign then 1 else -1) else 0) := by
    dsimp only [CPLineq.lhs, clauseToCPLineq]
    have hsplit : intSum (List.finRange n)
        (fun i => if a i then intSum c (fun l => if l.var == i then (if l.sign then 1 else -1) else 0) else 0) =
        intSum (List.finRange n) (fun i =>
          intSum c (fun l => if a i then (if l.var == i then (if l.sign then 1 else -1) else 0) else 0)) := by
      refine intSum_congr fun i _ => ?_
      cases a i
      · exact (intSum_zero_of_forall_cg fun _ _ => rfl).symm
      · rfl
    rw [hsplit, intSum_comm]
    refine intSum_congr fun l _ => ?_
    have hsingle := intSum_single_of_nodup_cg (List.nodup_finRange n) (List.mem_finRange l.var)
      (f := fun i => if a i then (if l.var == i then (if l.sign then (1 : Int) else -1) else 0) else 0)
      fun w _ hne => by
        have hbf : (l.var == w) = false := decide_eq_false (fun h => hne h.symm)
        cases a w <;> simp only [hbf, ↓reduceIte, Bool.false_eq_true]
    rw [hsingle]
    have hbself : (l.var == l.var) = true := decide_eq_true rfl
    simp only [hbself, ↓reduceIte]
  rw [heq, ← intSum_add]
  refine intSum_congr fun l _ => ?_
  cases hv : a l.var <;> cases hs : l.sign <;>
    simp only [Lit.eval, hv, hs, ↓reduceIte, Bool.false_eq_true] <;> rfl

/-- Exact Boolean equivalence for `clauseToCPLineq c`: satisfied iff clause `c` evaluates to `true`. -/
theorem clauseToCPLineq_eval_iff {n : Nat} (c : Clause n) (a : Assignment n) :
    (clauseToCPLineq c).eval a = true ↔ c.eval a = true := by
  constructor
  · intro hev
    rw [CPLineq.eval_eq_true_iff] at hev
    have hsum := clauseToCPLineq_lhs_add_negs c a
    have hrhs : (clauseToCPLineq c).rhs = 1 - intSum c (fun l => if l.sign then 0 else 1) := rfl
    have hpos : 1 ≤ intSum c (fun l => if l.eval a then 1 else 0) := by omega
    cases hc : c.eval a with
    | true => rfl
    | false =>
        exfalso
        have hzero : intSum c (fun l => if l.eval a then 1 else 0) = 0 := by
          refine intSum_zero_of_forall_cg fun l hl => ?_
          have hlf : l.eval a = false := by
            cases hle : l.eval a with
            | false => rfl
            | true =>
                have hct : c.eval a = true := (Clause.eval_eq_true_iff c a).mpr ⟨l, hl, hle⟩
                rw [hc] at hct
                cases hct
          simp [hlf]
        omega
  · exact clauseToCPLineq_sound c a

/-- Exact correspondence between `IntSol (cnfToPolySystem cnf)` and Boolean satisfaction of `cnf`. -/
theorem cnfToPolySystem_intSol_iff {n : Nat} (cnf : CNF n) (a : Assignment n) :
    IntSol (cnfToPolySystem cnf) a ↔ cnf.eval a = true := by
  simp only [IntSol, PolySystem.holdsBool, cnfToPolySystem, List.mem_map, CNF.eval_eq_true_iff]
  constructor
  · intro h c hc
    exact (clauseToCPLineq_eval_iff c a).mp (h (clauseToCPLineq c) ⟨c, hc, rfl⟩)
  · intro h l ⟨c, hc, heq⟩
    subst heq
    exact (clauseToCPLineq_eval_iff c a).mpr (h c hc)

/-- A `CNF n` is unsatisfiable iff its polyhedral system `cnfToPolySystem cnf` has empty `IntSol`. -/
theorem cnf_unsat_iff_no_intSol {n : Nat} (cnf : CNF n) :
    cnf.Unsatisfiable ↔ ∀ a : Assignment n, ¬ IntSol (cnfToPolySystem cnf) a := by
  constructor
  · intro hunsat a hint
    have ht := (cnfToPolySystem_intSol_iff cnf a).mp hint
    rw [hunsat a] at ht
    cases ht
  · intro hno a
    cases ha : cnf.eval a with
    | false => rfl
    | true => exact False.elim (hno a ((cnfToPolySystem_intSol_iff cnf a).mpr ha))

/-! ## Section 2: Conic Cone, Elementary `CG` Step, & Iterated Closure `CGClosure` -/

/-- Rational evaluation of `CPLineq.add`. -/
theorem cpLhsQ_add {n : Nat} (l₁ l₂ : CPLineq n) (x : Fin n → ℚ) :
    cpLhsQ (l₁.add l₂) x = cpLhsQ l₁ x + cpLhsQ l₂ x := by
  dsimp only [cpLhsQ, CPLineq.add]
  rw [← ratSum_add]
  refine ratSum_congr fun i _ => ?_
  rw [Int.cast_add, add_mul]

/-- Rational evaluation of `CPLineq.scale`. -/
theorem cpLhsQ_scale {n : Nat} (k : Nat) (l : CPLineq n) (x : Fin n → ℚ) :
    cpLhsQ (l.scale k) x = (k : ℚ) * cpLhsQ l x := by
  dsimp only [cpLhsQ, CPLineq.scale]
  rw [← ratSum_mul_left]
  refine ratSum_congr fun i _ => ?_
  rw [Int.cast_mul, Int.cast_natCast, mul_assoc]

/-- Rational evaluation of `CPLineq.div` when `d` divides every coefficient. -/
theorem cpLhsQ_eq_mul_div {n : Nat} {d : Nat} {l : CPLineq n}
    (hdiv : ∀ v : Fin n, l.coeffs v % (d : Int) = 0) (x : Fin n → ℚ) :
    cpLhsQ l x = (d : ℚ) * cpLhsQ (l.div d) x := by
  dsimp only [cpLhsQ, CPLineq.div]
  rw [← ratSum_mul_left]
  refine ratSum_congr fun i _ => ?_
  have hed := Int.mul_ediv_add_emod (l.coeffs i) (d : Int)
  rw [hdiv i, Int.add_zero] at hed
  have hcast : (l.coeffs i : ℚ) = (d : ℚ) * ((l.coeffs i / (d : Int) : Int) : ℚ) := by
    have h1 : (l.coeffs i : ℚ) = (((d : Int) * (l.coeffs i / (d : Int)) : Int) : ℚ) := by
      rw [hed]
    rw [h1, Int.cast_mul, Int.cast_natCast]
  rw [hcast, mul_assoc]

/-- Rational soundness of `CPLineq.add`. -/
theorem cpHoldsQ_add {n : Nat} {l₁ l₂ : CPLineq n} {x : Fin n → ℚ}
    (h₁ : cpHoldsQ l₁ x) (h₂ : cpHoldsQ l₂ x) : cpHoldsQ (l₁.add l₂) x := by
  dsimp only [cpHoldsQ] at h₁ h₂ ⊢
  rw [cpLhsQ_add]
  dsimp only [CPLineq.add]
  rw [Int.cast_add]
  exact add_le_add h₁ h₂

/-- Rational soundness of non-negative scaling `CPLineq.scale`. -/
theorem cpHoldsQ_scale {n : Nat} (k : Nat) {l : CPLineq n} {x : Fin n → ℚ}
    (h : cpHoldsQ l x) : cpHoldsQ (l.scale k) x := by
  dsimp only [cpHoldsQ] at h ⊢
  rw [cpLhsQ_scale]
  dsimp only [CPLineq.scale]
  rw [Int.cast_mul, Int.cast_natCast]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg k)

/-- Box axiom `x_v ≥ 0` as a `CPLineq n`. -/
def boxNonneg {n : Nat} (v : Fin n) : CPLineq n :=
  ⟨fun w => if w == v then 1 else 0, 0⟩

/-- Box axiom `-x_v ≥ -1` (i.e., `x_v ≤ 1`) as a `CPLineq n`. -/
def boxUpper {n : Nat} (v : Fin n) : CPLineq n :=
  ⟨fun w => if w == v then -1 else 0, -1⟩

/-- Every point `x ∈ [0, 1]^n` satisfies `boxNonneg v`. -/
theorem boxNonneg_holdsQ {n : Nat} (v : Fin n) {x : Fin n → ℚ} (hx : InUnitCube x) :
    cpHoldsQ (boxNonneg v) x := by
  dsimp only [cpHoldsQ, cpLhsQ, boxNonneg]
  rw [Int.cast_zero]
  have hsingle := ratSum_single_of_nodup (List.nodup_finRange n) (List.mem_finRange v)
    (f := fun i => ((if i == v then (1 : Int) else 0 : Int) : ℚ) * x i)
    fun w _ hne => by
      have hbf : (w == v) = false := decide_eq_false hne
      simp [hbf]
  rw [hsingle]
  have hbself : (v == v) = true := decide_eq_true rfl
  simp only [hbself, ↓reduceIte, Int.cast_one, one_mul]
  exact (hx v).1

/-- Every point `x ∈ [0, 1]^n` satisfies `boxUpper v`. -/
theorem boxUpper_holdsQ {n : Nat} (v : Fin n) {x : Fin n → ℚ} (hx : InUnitCube x) :
    cpHoldsQ (boxUpper v) x := by
  dsimp only [cpHoldsQ, cpLhsQ, boxUpper]
  have hsingle := ratSum_single_of_nodup (List.nodup_finRange n) (List.mem_finRange v)
    (f := fun i => ((if i == v then (-1 : Int) else 0 : Int) : ℚ) * x i)
    fun w _ hne => by
      have hbf : (w == v) = false := decide_eq_false hne
      simp [hbf]
  rw [hsingle]
  have hbself : (v == v) = true := decide_eq_true rfl
  simp only [hbself, ↓reduceIte, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
  exact neg_le_neg (hx v).2

/-- Non-negative integer linear cone (`0`-division closure) generated by a family `F` of
linear inequalities together with the `[0, 1]^n` box axioms `x_v ≥ 0` and `-x_v ≥ -1`. -/
inductive ConicClosure {n : Nat} (F : CPLineq n → Prop) : CPLineq n → Prop where
  | axiomNonneg (v : Fin n) : ConicClosure F (boxNonneg v)
  | axiomUpper (v : Fin n) : ConicClosure F (boxUpper v)
  | mem {l : CPLineq n} : F l → ConicClosure F l
  | add {l₁ l₂ : CPLineq n} : ConicClosure F l₁ → ConicClosure F l₂ → ConicClosure F (l₁.add l₂)
  | scale (k : Nat) {l : CPLineq n} : ConicClosure F l → ConicClosure F (l.scale k)

/-- Monotonicity of `ConicClosure` under family inclusion. -/
theorem ConicClosure.mono {n : Nat} {F G : CPLineq n → Prop} (hsub : ∀ l, F l → G l)
    {l : CPLineq n} (h : ConicClosure F l) : ConicClosure G l := by
  induction h with
  | axiomNonneg v => exact .axiomNonneg v
  | axiomUpper v => exact .axiomUpper v
  | mem hl => exact .mem (hsub _ hl)
  | add _ _ ih₁ ih₂ => exact .add ih₁ ih₂
  | scale k _ ih => exact .scale k ih

/-- Idempotence of `ConicClosure`: `ConicClosure (ConicClosure F) l → ConicClosure F l`. -/
theorem ConicClosure.idem {n : Nat} {F : CPLineq n → Prop} {l : CPLineq n}
    (h : ConicClosure (ConicClosure F) l) : ConicClosure F l := by
  induction h with
  | axiomNonneg v => exact .axiomNonneg v
  | axiomUpper v => exact .axiomUpper v
  | mem hl => exact hl
  | add _ _ ih₁ ih₂ => exact .add ih₁ ih₂
  | scale k _ ih => exact .scale k ih

/-- Rational soundness of `ConicClosure`: every `x ∈ [0, 1]^n` satisfying `F` satisfies `ConicClosure F`. -/
theorem ConicClosure.holdsQ {n : Nat} {F : CPLineq n → Prop} {x : Fin n → ℚ}
    (hx : InUnitCube x) (hF : ∀ l, F l → cpHoldsQ l x)
    {l : CPLineq n} (hl : ConicClosure F l) : cpHoldsQ l x := by
  induction hl with
  | axiomNonneg v => exact boxNonneg_holdsQ v hx
  | axiomUpper v => exact boxUpper_holdsQ v hx
  | mem h => exact hF _ h
  | add _ _ ih₁ ih₂ => exact cpHoldsQ_add ih₁ ih₂
  | scale k _ ih => exact cpHoldsQ_scale k ih

/-- Integer soundness of `ConicClosure`: every Boolean assignment satisfying `F` satisfies `ConicClosure F`. -/
theorem ConicClosure.eval_sound {n : Nat} {F : CPLineq n → Prop} {a : Assignment n}
    (hF : ∀ l, F l → l.eval a = true) {l : CPLineq n} (hl : ConicClosure F l) :
    l.eval a = true := by
  have hQ := ConicClosure.holdsQ (assignToRat_inUnitCube a)
    (fun l' hl' => (cpHoldsQ_assignToRat_iff l' a).mpr (hF l' hl')) hl
  exact (cpHoldsQ_assignToRat_iff l a).mp hQ

/-- One-round elementary Chvátal–Gomory cut step from a family `F`: either an inequality already
in `F`, or a Gomory–Chvátal ceiling division `l.div d` (`d > 0`, `d ∣ l.coeffs v` for all `v`). -/
inductive CGStep {n : Nat} (F : CPLineq n → Prop) : CPLineq n → Prop where
  | of_mem {l : CPLineq n} : F l → CGStep F l
  | div {l : CPLineq n} (d : Nat) (hd : 0 < d)
      (hdiv : ∀ v : Fin n, l.coeffs v % (d : Int) = 0) :
      F l → CGStep F (l.div d)

/-- Monotonicity of `CGStep` under family inclusion. -/
theorem CGStep.mono {n : Nat} {F G : CPLineq n → Prop} (hsub : ∀ l, F l → G l)
    {l : CPLineq n} (h : CGStep F l) : CGStep G l := by
  cases h with
  | of_mem hl => exact .of_mem (hsub _ hl)
  | div d hd hdiv hl => exact .div d hd hdiv (hsub _ hl)

/-- Iterated `r`-round Chvátal–Gomory closure `CGClosure r P`:
- `r = 0`: the `0`-division conic closure of `P` plus box axioms.
- `r + 1`: the conic closure of all `1`-round Gomory–Chvátal cuts applied to `CGClosure r P`. -/
def CGClosure {n : Nat} : Nat → PolySystem n → CPLineq n → Prop
  | 0, P => ConicClosure (fun l => l ∈ P)
  | r + 1, P => ConicClosure (CGStep (CGClosure r P))

/-- Every `CGClosure r P` is closed under `ConicClosure`. -/
theorem cgClosure_conic {n : Nat} (r : Nat) (P : PolySystem n) {l : CPLineq n}
    (h : ConicClosure (CGClosure r P) l) : CGClosure r P l := by
  cases r with
  | zero => exact ConicClosure.idem h
  | succ r' => exact ConicClosure.idem h

/-- `CGClosure r P` is closed under `axiomNonneg`. -/
theorem cgClosure_axiomNonneg {n : Nat} (r : Nat) (P : PolySystem n) (v : Fin n) :
    CGClosure r P (boxNonneg v) :=
  cgClosure_conic r P (.axiomNonneg v)

/-- `CGClosure r P` is closed under `axiomUpper`. -/
theorem cgClosure_axiomUpper {n : Nat} (r : Nat) (P : PolySystem n) (v : Fin n) :
    CGClosure r P (boxUpper v) :=
  cgClosure_conic r P (.axiomUpper v)

/-- `CGClosure r P` is closed under addition. -/
theorem cgClosure_add {n : Nat} {r : Nat} {P : PolySystem n} {l₁ l₂ : CPLineq n}
    (h₁ : CGClosure r P l₁) (h₂ : CGClosure r P l₂) : CGClosure r P (l₁.add l₂) :=
  cgClosure_conic r P (.add (.mem h₁) (.mem h₂))

/-- `CGClosure r P` is closed under non-negative integer scaling. -/
theorem cgClosure_scale {n : Nat} {r : Nat} {P : PolySystem n} (k : Nat) {l : CPLineq n}
    (h : CGClosure r P l) : CGClosure r P (l.scale k) :=
  cgClosure_conic r P (.scale k (.mem h))

/-- A single Gomory–Chvátal division moves from `CGClosure r P` to `CGClosure (r + 1) P`. -/
theorem cgClosure_div {n : Nat} {r : Nat} {P : PolySystem n} {l : CPLineq n}
    (d : Nat) (hd : 0 < d) (hdiv : ∀ v : Fin n, l.coeffs v % (d : Int) = 0)
    (hl : CGClosure r P l) : CGClosure (r + 1) P (l.div d) :=
  ConicClosure.mem (CGStep.div d hd hdiv hl)

/-- `CGClosure r P` embeds into `CGClosure (r + 1) P`. -/
theorem cgClosure_succ {n : Nat} {r : Nat} {P : PolySystem n} {l : CPLineq n}
    (hl : CGClosure r P l) : CGClosure (r + 1) P l :=
  ConicClosure.mem (CGStep.of_mem hl)

/-- Monotonicity of `CGClosure` in the round index `r`. -/
theorem cgClosure_mono_rounds {n : Nat} {r₁ r₂ : Nat} (hle : r₁ ≤ r₂) {P : PolySystem n}
    {l : CPLineq n} (hl : CGClosure r₁ P l) : CGClosure r₂ P l := by
  induction hle with
  | refl => exact hl
  | step _ ih => exact cgClosure_succ ih

/-- Monotonicity of `CGClosure` under inclusion of initial inequality systems `P₁ ⊆ P₂`. -/
theorem cgClosure_mono_system {n : Nat} {r : Nat} {P₁ P₂ : PolySystem n}
    (hsub : ∀ l ∈ P₁, l ∈ P₂) {l : CPLineq n} (hl : CGClosure r P₁ l) : CGClosure r P₂ l := by
  induction r generalizing l with
  | zero => exact ConicClosure.mono hsub hl
  | succ r' ih =>
      exact ConicClosure.mono (fun _ hs => CGStep.mono (fun _ h => ih h) hs) hl

/-- Every inequality of `P` belongs to `CGClosure r P` for all `r`. -/
theorem cgClosure_mem_init {n : Nat} (r : Nat) {P : PolySystem n} {l : CPLineq n} (hl : l ∈ P) :
    CGClosure r P l :=
  cgClosure_mono_rounds (Nat.zero_le r) (ConicClosure.mem hl)

/-- **Unconditional Soundness of Iterated Chvátal–Gomory Closure:**
Every integer solution `a ∈ IntSol P` satisfies every inequality in `CGClosure r P`. -/
theorem cgClosure_preserves_intSol {n : Nat} {r : Nat} {P : PolySystem n} {a : Assignment n}
    (ha : IntSol P a) {l : CPLineq n} (hl : CGClosure r P l) : l.eval a = true := by
  induction r generalizing l with
  | zero => exact ConicClosure.eval_sound (fun l' hl' => ha l' hl') hl
  | succ r' ih =>
      refine ConicClosure.eval_sound ?_ hl
      intro l' hl'
      cases hl' with
      | of_mem h => exact ih h
      | div d hd hdiv h =>
          exact CPLineq.div_sound hd (fun v _ => hdiv v) (ih h)

/-- The `r`-th Chvátal–Gomory polytope `CGPolytope r P ⊆ [0, 1]^n`: points in `[0, 1]^n`
satisfying every inequality in `CGClosure r P`. -/
def CGPolytope {n : Nat} (r : Nat) (P : PolySystem n) (x : Fin n → ℚ) : Prop :=
  InUnitCube x ∧ ∀ l : CPLineq n, CGClosure r P l → cpHoldsQ l x

/-- `CGPolytope 0 P` coincides identically with the fractional LP relaxation `FracSol P`. -/
theorem cgPolytope_zero_iff_fracSol {n : Nat} (P : PolySystem n) (x : Fin n → ℚ) :
    CGPolytope 0 P x ↔ FracSol P x := by
  constructor
  · intro ⟨hcube, hall⟩
    exact ⟨hcube, fun l hl => hall l (ConicClosure.mem hl)⟩
  · intro ⟨hcube, hP⟩
    exact ⟨hcube, fun l hl => ConicClosure.holdsQ hcube hP hl⟩

/-- Anti-monotonicity of `CGPolytope r P` in the round index `r`: `CGPolytope r₂ P ⊆ CGPolytope r₁ P`. -/
theorem cgPolytope_anti {n : Nat} {r₁ r₂ : Nat} (hle : r₁ ≤ r₂) {P : PolySystem n}
    {x : Fin n → ℚ} (hx : CGPolytope r₂ P x) : CGPolytope r₁ P x :=
  ⟨hx.1, fun l hl => hx.2 l (cgClosure_mono_rounds hle hl)⟩

/-- Every integral solution `a ∈ IntSol P` survives all `r` rounds of Chvátal–Gomory closure. -/
theorem intSol_subset_cgPolytope {n : Nat} (r : Nat) {P : PolySystem n} {a : Assignment n}
    (ha : IntSol P a) : CGPolytope r P (assignToRat a) :=
  ⟨assignToRat_inUnitCube a, fun l hl =>
    (cpHoldsQ_assignToRat_iff l a).mpr (cgClosure_preserves_intSol ha hl)⟩

/-- Refutability of `P` in `r` Chvátal–Gomory rounds: `CGClosure r P` contains a syntactic
contradiction `0 ≥ rhs` with `rhs ≥ 1`. -/
def HasCGRefutation {n : Nat} (r : Nat) (P : PolySystem n) : Prop :=
  ∃ l : CPLineq n, CGClosure r P l ∧ l.isContradiction = true

/-- Lower bound predicate: `P` has Chvátal–Gomory rank at least `k` (`¬ HasCGRefutation r P`
for every `r < k`). -/
def CGRankAtLeast {n : Nat} (k : Nat) (P : PolySystem n) : Prop :=
  ∀ r : Nat, r < k → ¬ HasCGRefutation r P

/-- Monotonicity of `HasCGRefutation` in the round budget `r`. -/
theorem hasCGRefutation_mono {n : Nat} {r₁ r₂ : Nat} (hle : r₁ ≤ r₂) {P : PolySystem n}
    (h : HasCGRefutation r₁ P) : HasCGRefutation r₂ P := by
  obtain ⟨l, hl, hc⟩ := h
  exact ⟨l, cgClosure_mono_rounds hle hl, hc⟩

/-- Soundness of Chvátal–Gomory refutations: `HasCGRefutation r P` implies `IntSol P = ∅`. -/
theorem hasCGRefutation_implies_no_intSol {n : Nat} {r : Nat} {P : PolySystem n}
    (href : HasCGRefutation r P) : ∀ a : Assignment n, ¬ IntSol P a := by
  obtain ⟨l, hl, hc⟩ := href
  intro a ha
  have ht := cgClosure_preserves_intSol ha hl
  have hf := CPLineq.isContradiction_unsat hc a
  rw [ht] at hf
  cases hf

/-- No point in `Fin n → ℚ` satisfies a syntactic contradiction `l.isContradiction = true`. -/
theorem not_cpHoldsQ_of_isContradiction {n : Nat} {l : CPLineq n}
    (hc : l.isContradiction = true) (x : Fin n → ℚ) : ¬ cpHoldsQ l x := by
  dsimp only [CPLineq.isContradiction] at hc
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  intro hholds
  dsimp only [cpHoldsQ, cpLhsQ] at hholds
  have hlhs0 : ratSum (List.finRange n) (fun i => (l.coeffs i : ℚ) * x i) = 0 := by
    rw [← ratSum_zero (List.finRange n)]
    refine ratSum_congr fun i hi => ?_
    rw [hc.1 i hi, Int.cast_zero, zero_mul]
  rw [hlhs0] at hholds
  have h1 : (1 : ℚ) ≤ (l.rhs : ℚ) := by
    have := Int.cast_le (R := ℚ).mpr hc.2
    simpa using this
  have hle : (1 : ℚ) ≤ 0 := le_trans h1 hholds
  exact absurd hle (by decide)

/-- **Fractional Survival Obstructs `r`-Round `CG` Refutation:**
If `CGPolytope r P` is nonempty, then `¬ HasCGRefutation r P` (and hence `CGRankAtLeast (r + 1) P`). -/
theorem cgPolytope_nonempty_not_refutable {n : Nat} {r : Nat} {P : PolySystem n}
    (hne : ∃ x : Fin n → ℚ, CGPolytope r P x) : ¬ HasCGRefutation r P := by
  obtain ⟨x, hx⟩ := hne
  intro ⟨l, hl, hc⟩
  exact not_cpHoldsQ_of_isContradiction hc x (hx.2 l hl)

/-- Nonemptiness of `CGPolytope r P` yields `CGRankAtLeast (r + 1) P`. -/
theorem cgPolytope_nonempty_cgRankAtLeast {n : Nat} {r : Nat} {P : PolySystem n}
    (hne : ∃ x : Fin n → ℚ, CGPolytope r P x) : CGRankAtLeast (r + 1) P := by
  intro r' hr'
  obtain ⟨x, hx⟩ := hne
  exact cgPolytope_nonempty_not_refutable ⟨x, cgPolytope_anti (Nat.le_of_lt_succ hr') hx⟩

/-! ## Section 3: Exact Syntactic Equivalence Between `CPProof` Division-Depth & `CG`-Rank -/

/-- Division-depth increment of a single `CPStep` given the depths of all previously derived lines. -/
def cpStepDepth {n : Nat} (prevDepths : List Nat) : CPStep n → Nat
  | .axiomNonneg _ => 0
  | .axiomUpper _ => 0
  | .axiomClause _ => 0
  | .add i j => max (prevDepths.getD i 0) (prevDepths.getD j 0)
  | .scale _ i => prevDepths.getD i 0
  | .div _ i => prevDepths.getD i 0 + 1

/-- Compute the list of division-depths for every line produced by a sequence of `CPStep`s. -/
def cpStepDepths {n : Nat} (prevDepths : List Nat) : List (CPStep n) → List Nat
  | [] => prevDepths
  | s :: ss => cpStepDepths (prevDepths ++ [cpStepDepth prevDepths s]) ss

/-- Length of `cpStepDepths prevDepths ss` equals `prevDepths.length + ss.length`. -/
theorem cpStepDepths_length {n : Nat} (prevDepths : List Nat) (ss : List (CPStep n)) :
    (cpStepDepths prevDepths ss).length = prevDepths.length + ss.length := by
  induction ss generalizing prevDepths with
  | nil => exact (Nat.add_zero _).symm
  | cons s ss ih =>
      rw [cpStepDepths, ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- `cpStepDepths` distributes over step-list append. -/
theorem cpStepDepths_append {n : Nat} (prevDepths : List Nat) (s₁ s₂ : List (CPStep n)) :
    cpStepDepths prevDepths (s₁ ++ s₂) = cpStepDepths (cpStepDepths prevDepths s₁) s₂ := by
  induction s₁ generalizing prevDepths with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, cpStepDepths, ih]

/-- Earlier line depths (`i < prevDepths.length`) are preserved unchanged by `cpStepDepths`. -/
theorem cpStepDepths_prefix_getD {n : Nat} (prevDepths : List Nat) (ss : List (CPStep n))
    {i : Nat} (hi : i < prevDepths.length) :
    (cpStepDepths prevDepths ss).getD i 0 = prevDepths.getD i 0 := by
  induction ss generalizing prevDepths with
  | nil => rfl
  | cons s ss ih =>
      have hi' : i < (prevDepths ++ [cpStepDepth prevDepths s]).length := by
        rw [List.length_append, List.length_singleton]; omega
      simp only [cpStepDepths, ih _ hi']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- Division-depth of the final contradiction line of a Cutting Planes refutation `π : CPProof cnf`. -/
def cpDivisionDepth {n : Nat} {cnf : CNF n} (π : CPProof cnf) : Nat :=
  (cpStepDepths [] π.steps).getD (π.steps.length - 1) 0

private theorem list_getD_append_self {α : Type*} (xs : List α) (x d : α) :
    (xs ++ [x]).getD xs.length d = x := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem cpSteps_in_cgClosure_inv {n : Nat} (cnf : CNF n) (steps : List (CPStep n)) :
    ∀ (prev : List (CPLineq n)) (prevD : List Nat),
      prev.length = prevD.length →
      cpStepsValid cnf prev steps = true →
      (∀ i < prev.length,
        CGClosure (prevD.getD i 0) (cnfToPolySystem cnf) (prev.getD i (.zero n))) →
      ∀ i < (cpRun prev steps).length,
        CGClosure ((cpStepDepths prevD steps).getD i 0) (cnfToPolySystem cnf)
          ((cpRun prev steps).getD i (.zero n)) := by
  induction steps with
  | nil =>
      intro prev prevD _ _ hprev i hi
      exact hprev i hi
  | cons s ss ih =>
      intro prev prevD hlen hval hprev i hi
      simp only [cpStepsValid, Bool.and_eq_true] at hval
      apply ih (prev ++ [s.ineq prev]) (prevD ++ [cpStepDepth prevD s])
      · simp only [List.length_append, List.length_singleton, hlen]
      · exact hval.2
      · intro k hk
        rw [List.length_append, List.length_singleton] at hk
        by_cases hlt : k < prev.length
        · have hltD : k < prevD.length := hlen ▸ hlt
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
            List.getElem?_append_left hltD]
          exact hprev k hlt
        · have heq : k = prev.length := by omega
          subst heq
          rw [list_getD_append_self, hlen, list_getD_append_self]
          have hvs := hval.1
          cases s with
          | axiomNonneg v =>
              exact cgClosure_axiomNonneg 0 (cnfToPolySystem cnf) v
          | axiomUpper v =>
              exact cgClosure_axiomUpper 0 (cnfToPolySystem cnf) v
          | axiomClause c =>
              have hcm : c ∈ cnf := of_decide_eq_true hvs
              exact ConicClosure.mem (List.mem_map.mpr ⟨c, hcm, rfl⟩)
          | add a b =>
              simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hvs
              dsimp only [CPStep.ineq, cpStepDepth]
              have ha := cgClosure_mono_rounds (Nat.le_max_left (prevD.getD a 0) (prevD.getD b 0))
                (hprev a hvs.1)
              have hb := cgClosure_mono_rounds (Nat.le_max_right (prevD.getD a 0) (prevD.getD b 0))
                (hprev b hvs.2)
              exact cgClosure_add ha hb
          | scale c a =>
              have ha : a < prev.length := of_decide_eq_true hvs
              dsimp only [CPStep.ineq, cpStepDepth]
              exact cgClosure_scale c (hprev a ha)
          | div d a =>
              simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                beq_iff_eq] at hvs
              dsimp only [CPStep.ineq, cpStepDepth]
              exact cgClosure_div d hvs.1.2 (fun v => hvs.2 v (List.mem_finRange v)) (hprev a hvs.1.1)
      · exact hi

/-- **Forward Direction (`CPProof` Depth `⇒` `CGClosure`):**
Every Cutting Planes refutation `π : CPProof cnf` yields a `CG` refutation in `cpDivisionDepth π` rounds. -/
theorem cpProof_implies_hasCGRefutation {n : Nat} {cnf : CNF n} (π : CPProof cnf) :
    HasCGRefutation (cpDivisionDepth π) (cnfToPolySystem cnf) := by
  have hall := cpSteps_in_cgClosure_inv cnf π.steps [] [] rfl π.valid
    (fun _ h => False.elim (Nat.not_lt_zero _ h))
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  have hlt : π.steps.length - 1 < (cpRun [] π.steps).length := by
    rw [cpRun_length, List.length_nil, Nat.zero_add]
    exact Nat.sub_lt hpos Nat.one_pos
  exact ⟨(cpRun [] π.steps).getD (π.steps.length - 1) (.zero n), hall _ hlt, π.last_contra⟩

/-- Shift all line-reference indices inside a `CPStep` upward by `off`. -/
def cpStepShift {n : Nat} (off : Nat) : CPStep n → CPStep n
  | .axiomNonneg v => .axiomNonneg v
  | .axiomUpper v => .axiomUpper v
  | .axiomClause c => .axiomClause c
  | .add i j => .add (i + off) (j + off)
  | .scale k i => .scale k (i + off)
  | .div d i => .div d (i + off)

private theorem cpRun_shift_aux {n : Nat} (cnf : CNF n) (pref : List (CPLineq n))
    (prefD : List Nat) (hplen : pref.length = prefD.length) (steps : List (CPStep n)) :
    ∀ (acc : List (CPLineq n)) (accD : List Nat),
      acc.length = accD.length →
      cpStepsValid cnf acc steps = true →
      cpStepsValid cnf (pref ++ acc) (steps.map (cpStepShift pref.length)) = true ∧
      cpRun (pref ++ acc) (steps.map (cpStepShift pref.length)) = pref ++ cpRun acc steps ∧
      cpStepDepths (prefD ++ accD) (steps.map (cpStepShift pref.length)) =
        prefD ++ cpStepDepths accD steps := by
  induction steps with
  | nil =>
      intro acc accD _ _
      exact ⟨rfl, rfl, rfl⟩
  | cons s ss ih =>
      intro acc accD hal hval
      simp only [cpStepsValid, Bool.and_eq_true] at hval
      have hget : ∀ i < acc.length,
          (pref ++ acc).getD (i + pref.length) (.zero n) = acc.getD i (.zero n) := by
        intro i _
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_left pref.length i),
          Nat.add_sub_cancel]
      have hgetD : ∀ i < accD.length,
          (prefD ++ accD).getD (i + pref.length) 0 = accD.getD i 0 := by
        intro i _
        rw [hplen]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_left prefD.length i),
          Nat.add_sub_cancel]
      have hs_val : (cpStepShift pref.length s).isValid cnf (pref ++ acc) = true := by
        have hvs := hval.1
        cases s with
        | axiomNonneg _ => exact rfl
        | axiomUpper _ => exact rfl
        | axiomClause _ => exact hvs
        | add i j =>
            simp only [cpStepShift, CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hvs ⊢
            rw [List.length_append]
            exact ⟨by omega, by omega⟩
        | scale k i =>
            simp only [cpStepShift, CPStep.isValid, decide_eq_true_eq] at hvs ⊢
            rw [List.length_append]; omega
        | div d i =>
            simp only [cpStepShift, CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
              List.all_eq_true, beq_iff_eq] at hvs ⊢
            rw [List.length_append]
            refine ⟨⟨by omega, hvs.1.2⟩, fun v hv => ?_⟩
            rw [hget i hvs.1.1]
            exact hvs.2 v hv
      have hs_ineq : (cpStepShift pref.length s).ineq (pref ++ acc) = s.ineq acc := by
        have hvs := hval.1
        cases s with
        | axiomNonneg _ => rfl
        | axiomUpper _ => rfl
        | axiomClause _ => rfl
        | add i j =>
            simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hvs
            dsimp only [cpStepShift, CPStep.ineq]
            rw [hget i hvs.1, hget j hvs.2]
        | scale k i =>
            have hi : i < acc.length := of_decide_eq_true hvs
            dsimp only [cpStepShift, CPStep.ineq]
            rw [hget i hi]
        | div d i =>
            simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hvs
            dsimp only [cpStepShift, CPStep.ineq]
            rw [hget i hvs.1.1]
      have hs_depth : cpStepDepth (prefD ++ accD) (cpStepShift pref.length s) = cpStepDepth accD s := by
        have hvs := hval.1
        cases s with
        | axiomNonneg _ => rfl
        | axiomUpper _ => rfl
        | axiomClause _ => rfl
        | add i j =>
            simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hvs
            dsimp only [cpStepShift, cpStepDepth]
            rw [hgetD i (hal ▸ hvs.1), hgetD j (hal ▸ hvs.2)]
        | scale k i =>
            have hi : i < acc.length := of_decide_eq_true hvs
            dsimp only [cpStepShift, cpStepDepth]
            rw [hgetD i (hal ▸ hi)]
        | div d i =>
            simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hvs
            dsimp only [cpStepShift, cpStepDepth]
            rw [hgetD i (hal ▸ hvs.1.1)]
      have hrec := ih (acc ++ [s.ineq acc]) (accD ++ [cpStepDepth accD s])
        (by simp only [List.length_append, List.length_singleton, hal]) hval.2
      simp only [List.map_cons, cpStepsValid, cpRun, cpStepDepths, hs_val, hs_ineq, hs_depth,
        Bool.true_and, List.append_assoc]
      exact hrec

/-- A standalone valid Cutting Planes derivation of target inequality `l` with division-depth `≤ r`. -/
structure CPDeriv {n : Nat} (cnf : CNF n) (l : CPLineq n) (r : Nat) where
  steps : List (CPStep n)
  valid : cpStepsValid cnf [] steps = true
  nonempty : steps ≠ []
  last_eq : (cpRun [] steps).getD (steps.length - 1) (.zero n) = l
  depth_le : (cpStepDepths [] steps).getD (steps.length - 1) 0 ≤ r

private def cpDeriv_single {n : Nat} (cnf : CNF n) (s : CPStep n)
    (hval : s.isValid cnf [] = true) (hd : cpStepDepth [] s = 0) (r : Nat) :
    CPDeriv cnf (s.ineq []) r :=
  { steps := [s]
    valid := by simp only [cpStepsValid, hval, Bool.and_self]
    nonempty := List.cons_ne_nil _ _
    last_eq := rfl
    depth_le := by simp only [cpStepDepths, List.nil_append, List.length_singleton, Nat.sub_self,
      List.getD_cons_zero, hd, Nat.zero_le] }

private def cpDeriv_mono {n : Nat} {cnf : CNF n} {l : CPLineq n} {r₁ r₂ : Nat}
    (hle : r₁ ≤ r₂) (d : CPDeriv cnf l r₁) : CPDeriv cnf l r₂ :=
  { d with depth_le := Nat.le_trans d.depth_le hle }

private def cpDeriv_add {n : Nat} {cnf : CNF n} {l₁ l₂ : CPLineq n} {r : Nat}
    (d₁ : CPDeriv cnf l₁ r) (d₂ : CPDeriv cnf l₂ r) :
    CPDeriv cnf (l₁.add l₂) r := by
  let p₁ := cpRun [] d₁.steps
  let pd₁ := cpStepDepths [] d₁.steps
  have hp1_len : p₁.length = d₁.steps.length := by
    simp only [p₁, cpRun_length, List.length_nil, Nat.zero_add]
  have hpd1_len : pd₁.length = d₁.steps.length := by
    simp only [pd₁, cpStepDepths_length, List.length_nil, Nat.zero_add]
  have hsh := cpRun_shift_aux cnf p₁ pd₁ (hp1_len.trans hpd1_len.symm) d₂.steps [] [] rfl d₂.valid
  rw [List.append_nil, List.append_nil] at hsh
  let s₂' := d₂.steps.map (cpStepShift p₁.length)
  let baseSteps := d₁.steps ++ s₂'
  have hbase_val : cpStepsValid cnf [] baseSteps = true := by
    rw [cpStepsValid_append, d₁.valid, Bool.true_and]
    exact hsh.1
  have hbase_run : cpRun [] baseSteps = p₁ ++ cpRun [] d₂.steps := by
    rw [cpRun_append]
    exact hsh.2.1
  have hbase_dep : cpStepDepths [] baseSteps = pd₁ ++ cpStepDepths [] d₂.steps := by
    rw [cpStepDepths_append]
    exact hsh.2.2
  have hpos1 : 0 < d₁.steps.length := List.length_pos_of_ne_nil d₁.nonempty
  have hpos2 : 0 < d₂.steps.length := List.length_pos_of_ne_nil d₂.nonempty
  let idx₁ := d₁.steps.length - 1
  let idx₂ := d₁.steps.length + d₂.steps.length - 1
  have hbase_len : (cpRun [] baseSteps).length = d₁.steps.length + d₂.steps.length := by
    rw [hbase_run, List.length_append, hp1_len, cpRun_length, List.length_nil, Nat.zero_add]
  have hbase_dlen : (cpStepDepths [] baseSteps).length = d₁.steps.length + d₂.steps.length := by
    rw [hbase_dep, List.length_append, hpd1_len, cpStepDepths_length, List.length_nil, Nat.zero_add]
  have hidx1_lt : idx₁ < (cpRun [] baseSteps).length := by rw [hbase_len]; omega
  have hidx2_lt : idx₂ < (cpRun [] baseSteps).length := by rw [hbase_len]; omega
  let addStep : CPStep n := .add idx₁ idx₂
  have hadd_val : addStep.isValid cnf (cpRun [] baseSteps) = true := by
    simp only [addStep, CPStep.isValid, decide_eq_true hidx1_lt, decide_eq_true hidx2_lt,
      Bool.and_self]
  let allSteps := baseSteps ++ [addStep]
  have hall_len : allSteps.length = baseSteps.length + 1 := by
    simp only [allSteps, List.length_append, List.length_singleton]
  have hbase_slen : baseSteps.length = d₁.steps.length + d₂.steps.length := by
    simp only [baseSteps, s₂', List.length_append, List.length_map]
  have hget1 : (cpRun [] baseSteps).getD idx₁ (.zero n) = l₁ := by
    rw [hbase_run]
    have hlt : idx₁ < p₁.length := by rw [hp1_len]; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    exact d₁.last_eq
  have hget2 : (cpRun [] baseSteps).getD idx₂ (.zero n) = l₂ := by
    rw [hbase_run]
    have hle : p₁.length ≤ idx₂ := by rw [hp1_len]; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hle]
    have hsub : idx₂ - p₁.length = d₂.steps.length - 1 := by rw [hp1_len]; omega
    rw [hsub]
    exact d₂.last_eq
  have hdep1 : (cpStepDepths [] baseSteps).getD idx₁ 0 ≤ r := by
    rw [hbase_dep]
    have hlt : idx₁ < pd₁.length := by rw [hpd1_len]; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    exact d₁.depth_le
  have hdep2 : (cpStepDepths [] baseSteps).getD idx₂ 0 ≤ r := by
    rw [hbase_dep]
    have hle : pd₁.length ≤ idx₂ := by rw [hpd1_len]; omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hle]
    have hsub : idx₂ - pd₁.length = d₂.steps.length - 1 := by rw [hpd1_len]; omega
    rw [hsub]
    exact d₂.depth_le
  refine {
    steps := allSteps
    valid := by
      rw [cpStepsValid_append, hbase_val, Bool.true_and]
      simp only [cpStepsValid, hadd_val, Bool.and_self]
    nonempty := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    last_eq := by
      rw [hall_len, Nat.add_sub_cancel, cpRun_append, cpRun, cpRun]
      have hlen_eq : baseSteps.length = (cpRun [] baseSteps).length := by
        rw [hbase_len, hbase_slen]
      rw [hlen_eq, list_getD_append_self]
      dsimp only [addStep, CPStep.ineq]
      rw [hget1, hget2]
    depth_le := by
      rw [hall_len, Nat.add_sub_cancel, cpStepDepths_append, cpStepDepths, cpStepDepths]
      have hlen_eq : baseSteps.length = (cpStepDepths [] baseSteps).length := by
        rw [hbase_dlen, hbase_slen]
      rw [hlen_eq, list_getD_append_self]
      dsimp only [addStep, cpStepDepth]
      exact Nat.max_le.mpr ⟨hdep1, hdep2⟩
  }

private def cpDeriv_scale {n : Nat} {cnf : CNF n} {l : CPLineq n} {r : Nat}
    (k : Nat) (d : CPDeriv cnf l r) : CPDeriv cnf (l.scale k) r := by
  have hpos : 0 < d.steps.length := List.length_pos_of_ne_nil d.nonempty
  let idx := d.steps.length - 1
  have hlen : (cpRun [] d.steps).length = d.steps.length := by
    rw [cpRun_length, List.length_nil, Nat.zero_add]
  have hdlen : (cpStepDepths [] d.steps).length = d.steps.length := by
    rw [cpStepDepths_length, List.length_nil, Nat.zero_add]
  have hlt : idx < (cpRun [] d.steps).length := by rw [hlen]; omega
  let scStep : CPStep n := .scale k idx
  have hsc_val : scStep.isValid cnf (cpRun [] d.steps) = true := decide_eq_true hlt
  refine {
    steps := d.steps ++ [scStep]
    valid := by
      rw [cpStepsValid_append, d.valid, Bool.true_and]
      simp only [cpStepsValid, hsc_val, Bool.and_self]
    nonempty := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    last_eq := by
      rw [List.length_append, List.length_singleton, Nat.add_sub_cancel, cpRun_append, cpRun, cpRun,
        ← hlen, list_getD_append_self]
      dsimp only [scStep, CPStep.ineq]
      rw [d.last_eq]
    depth_le := by
      rw [List.length_append, List.length_singleton, Nat.add_sub_cancel, cpStepDepths_append,
        cpStepDepths, cpStepDepths, ← hdlen, list_getD_append_self]
      exact d.depth_le
  }

private def cpDeriv_div {n : Nat} {cnf : CNF n} {l : CPLineq n} {r : Nat}
    (div : Nat) (hd : 0 < div) (hdiv : ∀ v : Fin n, l.coeffs v % (div : Int) = 0)
    (d : CPDeriv cnf l r) : CPDeriv cnf (l.div div) (r + 1) := by
  have hpos : 0 < d.steps.length := List.length_pos_of_ne_nil d.nonempty
  let idx := d.steps.length - 1
  have hlen : (cpRun [] d.steps).length = d.steps.length := by
    rw [cpRun_length, List.length_nil, Nat.zero_add]
  have hdlen : (cpStepDepths [] d.steps).length = d.steps.length := by
    rw [cpStepDepths_length, List.length_nil, Nat.zero_add]
  have hlt : idx < (cpRun [] d.steps).length := by rw [hlen]; omega
  let divStep : CPStep n := .div div idx
  have hdiv_val : divStep.isValid cnf (cpRun [] d.steps) = true := by
    simp only [divStep, CPStep.isValid, decide_eq_true hlt, decide_eq_true hd, Bool.true_and,
      List.all_eq_true, beq_iff_eq]
    intro v _
    rw [d.last_eq]
    exact hdiv v
  refine {
    steps := d.steps ++ [divStep]
    valid := by
      rw [cpStepsValid_append, d.valid, Bool.true_and]
      simp only [cpStepsValid, hdiv_val, Bool.and_self]
    nonempty := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    last_eq := by
      rw [List.length_append, List.length_singleton, Nat.add_sub_cancel, cpRun_append, cpRun, cpRun,
        ← hlen, list_getD_append_self]
      dsimp only [divStep, CPStep.ineq]
      rw [d.last_eq]
    depth_le := by
      rw [List.length_append, List.length_singleton, Nat.add_sub_cancel, cpStepDepths_append,
        cpStepDepths, cpStepDepths, ← hdlen, list_getD_append_self]
      dsimp only [divStep, cpStepDepth]
      exact Nat.succ_le_succ d.depth_le
  }

private theorem conicClosure_to_cpDeriv {n : Nat} {cnf : CNF n} {F : CPLineq n → Prop} {r : Nat}
    (hF : ∀ l, F l → Nonempty (CPDeriv cnf l r)) {l : CPLineq n}
    (h : ConicClosure F l) : Nonempty (CPDeriv cnf l r) := by
  induction h with
  | axiomNonneg v => exact ⟨cpDeriv_single cnf (.axiomNonneg v) rfl rfl r⟩
  | axiomUpper v => exact ⟨cpDeriv_single cnf (.axiomUpper v) rfl rfl r⟩
  | mem hl => exact hF _ hl
  | add _ _ ih₁ ih₂ =>
      obtain ⟨d₁⟩ := ih₁
      obtain ⟨d₂⟩ := ih₂
      exact ⟨cpDeriv_add d₁ d₂⟩
  | scale k _ ih =>
      obtain ⟨d⟩ := ih
      exact ⟨cpDeriv_scale k d⟩

/-- Every inequality in `CGClosure r (cnfToPolySystem cnf)` admits an explicit Cutting Planes
derivation of division-depth `≤ r`. -/
theorem cgClosure_to_cpDeriv {n : Nat} (cnf : CNF n) (r : Nat) {l : CPLineq n}
    (hl : CGClosure r (cnfToPolySystem cnf) l) : Nonempty (CPDeriv cnf l r) := by
  induction r generalizing l with
  | zero =>
      refine conicClosure_to_cpDeriv ?_ hl
      intro l' hl'
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl'
      exact ⟨cpDeriv_single cnf (.axiomClause c) (decide_eq_true hc) rfl 0⟩
  | succ r' ih =>
      refine conicClosure_to_cpDeriv ?_ hl
      intro l' hl'
      cases hl' with
      | of_mem h =>
          obtain ⟨d⟩ := ih h
          exact ⟨cpDeriv_mono (Nat.le_succ r') d⟩
      | div div hd hdiv h =>
          obtain ⟨d⟩ := ih h
          exact ⟨cpDeriv_div div hd hdiv d⟩

/-- **Exact Syntactic Equivalence Between `CPProof` Division-Depth & Chvátal–Gomory Rank:**
A propositional `CNF n` has a Cutting Planes refutation `π : CPProof cnf` with
`cpDivisionDepth π ≤ r` **if and only if** `HasCGRefutation r (cnfToPolySystem cnf)`. -/
theorem cpProof_divisionDepth_le_iff_hasCGRefutation {n : Nat} (cnf : CNF n) (r : Nat) :
    (∃ π : CPProof cnf, cpDivisionDepth π ≤ r) ↔
      HasCGRefutation r (cnfToPolySystem cnf) := by
  constructor
  · intro ⟨π, hle⟩
    exact hasCGRefutation_mono hle (cpProof_implies_hasCGRefutation π)
  · intro ⟨l, hl, hcontra⟩
    obtain ⟨d⟩ := cgClosure_to_cpDeriv cnf r hl
    exact ⟨{
      steps := d.steps
      valid := d.valid
      nonempty := d.nonempty
      last_contra := by rw [d.last_eq]; exact hcontra
    }, d.depth_le⟩

/-- **Fractional Survival Forces `CPProof` Division-Depth Lower Bound:**
If `CGPolytope r (cnfToPolySystem cnf)` is nonempty, then every Cutting Planes refutation
`π : CPProof cnf` has `cpDivisionDepth π ≥ r + 1`. -/
theorem cgPolytope_nonempty_cpDivisionDepth_gt {n : Nat} {cnf : CNF n} {r : Nat}
    (hne : ∃ x : Fin n → ℚ, CGPolytope r (cnfToPolySystem cnf) x)
    (π : CPProof cnf) : r < cpDivisionDepth π := by
  by_contra hnot
  have hle : cpDivisionDepth π ≤ r := Nat.le_of_not_lt hnot
  exact cgPolytope_nonempty_not_refutable hne
    ((cpProof_divisionDepth_le_iff_hasCGRefutation cnf r).mp ⟨π, hle⟩)

/-! ## Section 4: Chvátal (1973) / BEHS (1999) `[0, 1]^n` Completeness Bound (`≤ n` Rounds) -/

/-- Canonical hypercube vertex-exclusion inequality for `a : Assignment n`:
`∑_{a v = false} x_v + ∑_{a v = true} (1 - x_v) ≥ 1`. -/
def vertexCut {n : Nat} (a : Assignment n) : CPLineq n :=
  { coeffs := fun v => if a v then -1 else 1
    rhs := 1 - intSum (List.finRange n) (fun v => if a v then 1 else 0) }

/-- Prefix vertex-exclusion inequality over the first `m ≤ n` variables:
`∑_{v < m, a v = false} x_v + ∑_{v < m, a v = true} (1 - x_v) ≥ 1`. -/
def prefixCut {n : Nat} (m : Nat) (a : Assignment n) : CPLineq n :=
  { coeffs := fun v => if v.val < m then (if a v then -1 else 1) else 0
    rhs := 1 - intSum (List.finRange n) (fun v => if v.val < m then (if a v then 1 else 0) else 0) }

/-- `prefixCut n a` equals `vertexCut a`. -/
theorem prefixCut_n_eq_vertexCut {n : Nat} (a : Assignment n) :
    prefixCut n a = vertexCut a := by
  apply CPLineq.ext
  · intro v
    simp only [prefixCut, vertexCut, v.isLt, ↓reduceIte]
  · dsimp only [prefixCut, vertexCut]
    congr 1
    exact intSum_congr fun v _ => by simp only [v.isLt, ↓reduceIte]

/-- Monotonicity of `ceilDiv` in its numerator for any `d > 0`. -/
theorem ceilDiv_mono {a b : Int} {d : Nat} (hd : 0 < d) (hab : a ≤ b) :
    ceilDiv a d ≤ ceilDiv b d := by
  dsimp only [ceilDiv]
  have hd0 : (0 : Int) < (d : Int) := Int.ofNat_lt.mpr hd
  have hle : (-b) ≤ (-a) := by omega
  have hdiv : (-b) / (d : Int) ≤ (-a) / (d : Int) := Int.ediv_le_ediv (by omega) hle
  omega

/-- Exact identity `ceilDiv (1 - d * k) d = 1 - k` for any `d > 0` and integer `k`. -/
theorem ceilDiv_one_sub_mul {d : Nat} (hd : 0 < d) (k : Int) :
    ceilDiv (1 - (d : Int) * k) d = 1 - k := by
  dsimp only [ceilDiv]
  have hne : (d : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hd)
  have hnum : -(1 - (d : Int) * k) = ((d : Int) - 1) + (d : Int) * (k - 1) := by
    rw [Int.mul_sub, Int.mul_one]; omega
  have h0 : (0 : Int) ≤ (d : Int) - 1 := by omega
  have hlt : (d : Int) - 1 < (d : Int) := by omega
  rw [hnum, Int.add_mul_ediv_left ((d : Int) - 1) (k - 1) hne, Int.ediv_eq_zero_of_lt h0 hlt]
  omega

/-- Adding a list of inequalities from `CGClosure r P` stays in `CGClosure r P`. -/
def sumCPLineqs {n : Nat} : List (CPLineq n) → CPLineq n
  | [] => .zero n
  | l :: ls => l.add (sumCPLineqs ls)

/-- Coefficients of `sumCPLineqs ls` equal the `intSum` of the component coefficients. -/
theorem sumCPLineqs_coeffs {n : Nat} (ls : List (CPLineq n)) (v : Fin n) :
    (sumCPLineqs ls).coeffs v = intSum ls (fun l => l.coeffs v) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
      dsimp only [sumCPLineqs, CPLineq.add]
      rw [ih, intSum_cons]

/-- Right-hand side of `sumCPLineqs ls` equals the `intSum` of the component right-hand sides. -/
theorem sumCPLineqs_rhs {n : Nat} (ls : List (CPLineq n)) :
    (sumCPLineqs ls).rhs = intSum ls CPLineq.rhs := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
      dsimp only [sumCPLineqs, CPLineq.add]
      rw [ih, intSum_cons]

/-- If `n ≥ 1`, `CPLineq.zero n` belongs to `CGClosure r P`. -/
theorem cgClosure_zero_of_pos {n : Nat} (hn : 0 < n) (r : Nat) (P : PolySystem n) :
    CGClosure r P (.zero n) := by
  let v₀ : Fin n := ⟨0, hn⟩
  have hsc : (boxNonneg v₀).scale 0 = .zero n := by
    apply CPLineq.ext
    · intro v; simp [CPLineq.scale, CPLineq.zero]
    · simp [CPLineq.scale, CPLineq.zero, boxNonneg]
  rw [← hsc]
  exact cgClosure_scale 0 (cgClosure_axiomNonneg r P v₀)

/-- If `n ≥ 1`, `sumCPLineqs ls` belongs to `CGClosure r P` whenever every member of `ls` does. -/
theorem cgClosure_sumCPLineqs {n : Nat} (hn : 0 < n) {r : Nat} {P : PolySystem n}
    (ls : List (CPLineq n)) (hmem : ∀ l ∈ ls, CGClosure r P l) :
    CGClosure r P (sumCPLineqs ls) := by
  induction ls with
  | nil => exact cgClosure_zero_of_pos hn r P
  | cons l ls ih =>
      exact cgClosure_add (hmem l List.mem_cons_self)
        (ih (fun l' hl' => hmem l' (List.mem_cons_of_mem _ hl')))

/-- Right-hand side weakening in `CGClosure r P` when `n ≥ 1`: if `l.rhs' ≤ l.rhs`, deriving
`⟨l.coeffs, rhs'⟩` costs `0` extra `CG` rounds (adding `0 ≥ -(l.rhs - rhs')`). -/
theorem cgClosure_weaken_rhs {n : Nat} (hn : 0 < n) {r : Nat} {P : PolySystem n}
    {l : CPLineq n} (hl : CGClosure r P l) {rhs' : Int} (hle : rhs' ≤ l.rhs) :
    CGClosure r P ⟨l.coeffs, rhs'⟩ := by
  let v₀ : Fin n := ⟨0, hn⟩
  have hneg1 : CGClosure r P ⟨fun _ => 0, -1⟩ := by
    have heq : (boxNonneg v₀).add (boxUpper v₀) = ⟨fun _ => 0, -1⟩ := by
      apply CPLineq.ext
      · intro v
        dsimp only [CPLineq.add, boxNonneg, boxUpper]
        cases (v == v₀) <;> rfl
      · rfl
    rw [← heq]
    exact cgClosure_add (cgClosure_axiomNonneg r P v₀) (cgClosure_axiomUpper r P v₀)
  let diff : Nat := (l.rhs - rhs').toNat
  have hdiff : (diff : Int) = l.rhs - rhs' := Int.toNat_of_nonneg (by omega)
  have hcomb : l.add ((⟨fun _ => 0, -1⟩ : CPLineq n).scale diff) = ⟨l.coeffs, rhs'⟩ := by
    apply CPLineq.ext
    · intro v
      dsimp only [CPLineq.add, CPLineq.scale]
      rw [Int.mul_zero, Int.add_zero]
    · dsimp only [CPLineq.add, CPLineq.scale]
      omega
  rw [← hcomb]
  exact cgClosure_add hl (cgClosure_scale diff hneg1)

/-- **One-Round Vertex Isolation Lemma:**
For `n ≥ 1`, if some `l ∈ P` is falsified by `a : Assignment n` (`l.eval a = false`), then the
canonical vertex-exclusion cut `vertexCut a` belongs to `CGClosure 1 P`. -/
theorem vertexCut_in_cgClosure_one {n : Nat} (hn : 0 < n) {P : PolySystem n} {a : Assignment n}
    {l : CPLineq n} (hl : l ∈ P) (hf : l.eval a = false) :
    CGClosure 1 P (vertexCut a) := by
  have hlt : l.lhs a < l.rhs := by
    by_contra hge
    have hle : l.rhs ≤ l.lhs a := by omega
    have ht := (CPLineq.eval_eq_true_iff l a).mpr hle
    rw [hf] at ht
    cases ht
  let M : Nat := 1 + (intSum (List.finRange n) (fun v => (l.coeffs v).natAbs)).toNat
  have hM_pos : 0 < M := by dsimp only [M]; omega
  have habs_nn : 0 ≤ intSum (List.finRange n) (fun v => ((l.coeffs v).natAbs : Int)) :=
    intSum_nonneg_of_forall_cg fun v _ => Int.natCast_nonneg _
  have hM_ge_abs : ∀ v : Fin n, ((l.coeffs v).natAbs : Int) ≤ (M : Int) := by
    intro v
    have hle_sum : ((l.coeffs v).natAbs : Int) ≤
        intSum (List.finRange n) (fun w => ((l.coeffs w).natAbs : Int)) := by
      have hsingle := intSum_single_of_nodup_cg (List.nodup_finRange n) (List.mem_finRange v)
        (f := fun w => if w = v then ((l.coeffs w).natAbs : Int) else 0)
        (fun w _ hne => by simp [hne])
      simp only [↓reduceIte] at hsingle
      rw [← hsingle]
      have hdiff : 0 ≤ intSum (List.finRange n)
          (fun w => ((l.coeffs w).natAbs : Int) - (if w = v then ((l.coeffs w).natAbs : Int) else 0)) := by
        refine intSum_nonneg_of_forall_cg fun w _ => ?_
        by_cases hw : w = v
        · simp [hw]
        · simp only [hw, ↓reduceIte, Int.sub_zero]; exact Int.natCast_nonneg _
      rw [intSum_sub] at hdiff
      omega
    have htoNat : ((intSum (List.finRange n) (fun w => ((l.coeffs w).natAbs : Int))).toNat : Int) =
        intSum (List.finRange n) (fun w => ((l.coeffs w).natAbs : Int)) :=
      Int.toNat_of_nonneg habs_nn
    dsimp only [M]
    omega
  let boxTerm (v : Fin n) : CPLineq n :=
    if a v then (boxUpper v).scale ((M : Int) + l.coeffs v).toNat
    else (boxNonneg v).scale ((M : Int) - l.coeffs v).toNat
  have hbox_mem : ∀ v : Fin n, CGClosure 0 P (boxTerm v) := by
    intro v
    dsimp only [boxTerm]
    cases a v
    · exact cgClosure_scale _ (cgClosure_axiomNonneg 0 P v)
    · exact cgClosure_scale _ (cgClosure_axiomUpper 0 P v)
  let adj := sumCPLineqs ((List.finRange n).map boxTerm)
  have hadj_mem : CGClosure 0 P adj := by
    refine cgClosure_sumCPLineqs hn _ ?_
    intro l' hl'
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hl'
    exact hbox_mem v
  let combined := l.add adj
  have hcomb_mem : CGClosure 0 P combined :=
    cgClosure_add (cgClosure_mem_init 0 hl) hadj_mem
  have hcoeff_eq : ∀ v : Fin n,
      combined.coeffs v = if a v then -(M : Int) else (M : Int) := by
    intro v
    dsimp only [combined, CPLineq.add, adj]
    rw [sumCPLineqs_coeffs, intSum_map]
    have hsingle := intSum_single_of_nodup_cg (List.nodup_finRange n) (List.mem_finRange v)
      (f := fun w => (boxTerm w).coeffs v)
      fun w _ hne => by
        have hbf : (v == w) = false := decide_eq_false (fun h => hne h.symm)
        dsimp only [boxTerm]
        cases a w <;> simp only [Bool.false_eq_true, ↓reduceIte, CPLineq.scale, boxUpper, boxNonneg,
          hbf, Int.mul_zero]
    rw [hsingle]
    have hbself : (v == v) = true := decide_eq_true rfl
    have habs := hM_ge_abs v
    have hcv_lo : -(M : Int) ≤ l.coeffs v := by omega
    have hcv_hi : l.coeffs v ≤ (M : Int) := by omega
    dsimp only [boxTerm]
    cases hav : a v
    · simp only [Bool.false_eq_true, ↓reduceIte, CPLineq.scale, boxNonneg, hbself, Int.mul_one]
      have hnn : (((M : Int) - l.coeffs v).toNat : Int) = (M : Int) - l.coeffs v :=
        Int.toNat_of_nonneg (by omega)
      rw [hnn]; omega
    · simp only [↓reduceIte, CPLineq.scale, boxUpper, hbself, Int.mul_neg, Int.mul_one]
      have hnn : (((M : Int) + l.coeffs v).toNat : Int) = (M : Int) + l.coeffs v :=
        Int.toNat_of_nonneg (by omega)
      rw [hnn]; omega
  let K : Int := intSum (List.finRange n) (fun v => if a v then 1 else 0)
  have hrhs_eq : combined.rhs = (l.rhs - l.lhs a) - (M : Int) * K := by
    dsimp only [combined, CPLineq.add, adj, CPLineq.lhs, K]
    rw [sumCPLineqs_rhs, intSum_map, intSum_mul_left]
    have hsum_adj : intSum (List.finRange n) (fun v => (boxTerm v).rhs) =
        -intSum (List.finRange n) (fun v => if a v then (M : Int) + l.coeffs v else 0) := by
      rw [← intSum_neg]
      refine intSum_congr fun v _ => ?_
      have habs := hM_ge_abs v
      have hcv_lo : -(M : Int) ≤ l.coeffs v := by omega
      dsimp only [boxTerm]
      cases hav : a v
      · simp [CPLineq.scale, boxNonneg]
      · simp only [↓reduceIte, CPLineq.scale, boxUpper, Int.mul_neg, Int.mul_one]
        have hnn : (((M : Int) + l.coeffs v).toNat : Int) = (M : Int) + l.coeffs v :=
          Int.toNat_of_nonneg (by omega)
        rw [hnn]
    rw [hsum_adj]
    have hsplit : intSum (List.finRange n) (fun v => if a v then (M : Int) + l.coeffs v else 0) =
        intSum (List.finRange n) (fun v => (M : Int) * (if a v then 1 else 0)) +
        intSum (List.finRange n) (fun v => if a v then l.coeffs v else 0) := by
      rw [← intSum_add]
      refine intSum_congr fun v _ => ?_
      cases a v <;> simp
    rw [hsplit]
    omega
  have hdiv : ∀ v : Fin n, combined.coeffs v % (M : Int) = 0 := by
    intro v
    rw [hcoeff_eq v]
    cases a v
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.emod_self]
    · simp only [↓reduceIte, Int.neg_emod_self]
  have hcut1 : CGClosure 1 P (combined.div M) := cgClosure_div M hM_pos hdiv hcomb_mem
  have hdiv_coeffs : ∀ v : Fin n, (combined.div M).coeffs v = (vertexCut a).coeffs v := by
    intro v
    dsimp only [CPLineq.div, vertexCut]
    rw [hcoeff_eq v]
    have hMne : (M : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hM_pos)
    cases a v
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.ediv_self hMne]
    · simp only [↓reduceIte, Int.neg_ediv_of_dvd (Int.dvd_refl _), Int.ediv_self hMne]
  have hrhs_ge : (vertexCut a).rhs ≤ (combined.div M).rhs := by
    dsimp only [CPLineq.div, vertexCut]
    rw [hrhs_eq]
    have h1 : 1 - (M : Int) * K ≤ (l.rhs - l.lhs a) - (M : Int) * K := by omega
    have h2 := ceilDiv_mono hM_pos h1
    rw [ceilDiv_one_sub_mul hM_pos K] at h2
    exact h2
  have hweak := cgClosure_weaken_rhs hn hcut1 hrhs_ge
  have heq : (⟨(combined.div M).coeffs, (vertexCut a).rhs⟩ : CPLineq n) = vertexCut a :=
    CPLineq.ext hdiv_coeffs rfl
  rw [heq] at hweak
  exact hweak

/-- **One-Round Variable-Elimination Lemma (Resolution Step in `1` CG Round):**
If `prefixCut (m + 1) a` holds in `CGClosure r P` for all `a : Assignment n`, then
`prefixCut m a` holds in `CGClosure (r + 1) P` for all `a : Assignment n`. -/
theorem prefixCut_elim_step {n : Nat} {r m : Nat} (hm : m < n) {P : PolySystem n}
    (hall : ∀ a : Assignment n, CGClosure r P (prefixCut (m + 1) a)) :
    ∀ a : Assignment n, CGClosure (r + 1) P (prefixCut m a) := by
  intro a
  let vm : Fin n := ⟨m, hm⟩
  let a₀ : Assignment n := fun v => if v = vm then false else a v
  let a₁ : Assignment n := fun v => if v = vm then true else a v
  let sumIneq := (prefixCut (m + 1) a₀).add (prefixCut (m + 1) a₁)
  have hsum_mem : CGClosure r P sumIneq := cgClosure_add (hall a₀) (hall a₁)
  have hsum_coeffs : ∀ v : Fin n,
      sumIneq.coeffs v = 2 * (prefixCut m a).coeffs v := by
    intro v
    dsimp only [sumIneq, CPLineq.add, prefixCut, a₀, a₁]
    by_cases hlt : v.val < m
    · have hlt1 : v.val < m + 1 := Nat.lt_succ_of_lt hlt
      have hne : v ≠ vm := fun h => by
        have := congrArg Fin.val h; dsimp only [vm] at this; omega
      simp only [hlt, hlt1, hne, ↓reduceIte]
      cases a v <;> omega
    · by_cases heq : v = vm
      · subst heq
        have hlt1 : vm.val < m + 1 := Nat.lt_succ_self m
        simp only [hlt, hlt1, ↓reduceIte, Bool.false_eq_true]
        omega
      · have hvne : v.val ≠ m := fun h => heq (Fin.ext h)
        have hn1 : ¬ (v.val < m + 1) := by omega
        simp only [hlt, hn1, ↓reduceIte]
        rfl
  let Km : Int := intSum (List.finRange n) (fun v => if v.val < m then (if a v then 1 else 0) else 0)
  have hK0 : intSum (List.finRange n) (fun v => if v.val < m + 1 then (if a₀ v then 1 else 0) else 0) = Km := by
    refine intSum_congr fun v _ => ?_
    dsimp only [a₀]
    by_cases hlt : v.val < m
    · have hlt1 : v.val < m + 1 := Nat.lt_succ_of_lt hlt
      have hne : v ≠ vm := fun h => by
        have := congrArg Fin.val h; dsimp only [vm] at this; omega
      simp only [hlt, hlt1, hne, ↓reduceIte]
    · by_cases heq : v = vm
      · subst heq
        have hlt1 : vm.val < m + 1 := Nat.lt_succ_self m
        simp only [hlt, hlt1, ↓reduceIte, Bool.false_eq_true]
      · have hvne : v.val ≠ m := fun h => heq (Fin.ext h)
        have hn1 : ¬ (v.val < m + 1) := by omega
        simp only [hlt, hn1, ↓reduceIte]
  have hK1 : intSum (List.finRange n) (fun v => if v.val < m + 1 then (if a₁ v then 1 else 0) else 0) = Km + 1 := by
    have hdiff : intSum (List.finRange n)
        (fun v => (if v.val < m + 1 then (if a₁ v then (1 : Int) else 0) else 0) -
                  (if v.val < m then (if a v then 1 else 0) else 0)) = 1 := by
      have hsingle := intSum_single_of_nodup_cg (List.nodup_finRange n) (List.mem_finRange vm)
        (f := fun v => (if v.val < m + 1 then (if a₁ v then (1 : Int) else 0) else 0) -
                       (if v.val < m then (if a v then 1 else 0) else 0))
        fun w _ hne => by
          dsimp only [a₁]
          by_cases hlt : w.val < m
          · have hlt1 : w.val < m + 1 := Nat.lt_succ_of_lt hlt
            simp only [hlt, hlt1, hne, ↓reduceIte, Int.sub_self]
          · have hvne : w.val ≠ m := fun h => hne (Fin.ext h)
            have hn1 : ¬ (w.val < m + 1) := by omega
            simp only [hlt, hn1, ↓reduceIte, Int.sub_self]
      rw [hsingle]
      dsimp only [a₁, vm]
      have hlt1 : m < m + 1 := Nat.lt_succ_self m
      have hn : ¬ (m < m) := Nat.lt_irrefl m
      simp only [hlt1, hn, ↓reduceIte]
      rfl
    rw [intSum_sub] at hdiff
    dsimp only [Km]
    omega
  have hsum_rhs : sumIneq.rhs = 1 - 2 * Km := by
    dsimp only [sumIneq, CPLineq.add, prefixCut]
    rw [hK0, hK1]
    omega
  have hdiv2 : ∀ v : Fin n, sumIneq.coeffs v % (2 : Int) = 0 := by
    intro v
    rw [hsum_coeffs v]
    exact Int.mul_emod_right 2 _
  have hstep := cgClosure_div 2 (by decide : 0 < 2) hdiv2 hsum_mem
  have heq : sumIneq.div 2 = prefixCut m a := by
    apply CPLineq.ext
    · intro v
      dsimp only [CPLineq.div]
      have h2 : ((2 : Nat) : Int) = 2 := rfl
      rw [h2, hsum_coeffs v, Int.mul_ediv_cancel_left _ (by decide)]
    · dsimp only [CPLineq.div, prefixCut]
      rw [hsum_rhs]
      exact ceilDiv_one_sub_mul (by decide : 0 < 2) Km
  rw [heq] at hstep
  exact hstep

/-- Iterated elimination from `prefixCut n` down to `prefixCut 1` takes `n - 1` rounds, and a single
addition of `prefixCut 1 false` and `prefixCut 1 true` yields contradiction `0 ≥ 1` with `0` extra rounds. -/
theorem refutation_from_all_vertexCuts {n : Nat} (hn : 0 < n) {r : Nat} {P : PolySystem n}
    (hall : ∀ a : Assignment n, CGClosure r P (vertexCut a)) :
    HasCGRefutation (r + (n - 1)) P := by
  have hstep : ∀ k : Nat, k ≤ n - 1 →
      ∀ a : Assignment n, CGClosure (r + k) P (prefixCut (n - k) a) := by
    intro k
    induction k with
    | zero =>
        intro _ a
        rw [Nat.add_zero, Nat.sub_zero, prefixCut_n_eq_vertexCut]
        exact hall a
    | succ k' ih =>
        intro hle a
        have hm_lt : n - (k' + 1) < n := by omega
        have heq : n - (k' + 1) + 1 = n - k' := by omega
        have hprev := ih (Nat.le_of_succ_le hle)
        rw [← heq] at hprev
        exact prefixCut_elim_step hm_lt hprev a
  have h1 := hstep (n - 1) (Nat.le_refl _)
  have hsub : n - (n - 1) = 1 := by omega
  rw [hsub] at h1
  let c0 : CPLineq n := prefixCut 1 (fun _ : Fin n => false)
  let c1 : CPLineq n := prefixCut 1 (fun _ : Fin n => true)
  refine ⟨c0.add c1, cgClosure_add (h1 (fun _ => false)) (h1 (fun _ => true)), ?_⟩
  have hcoeffs : ∀ v : Fin n, (c0.add c1).coeffs v = 0 := by
    intro v
    dsimp only [c0, c1, CPLineq.add, prefixCut]
    by_cases hv : v.val < 1
    · simp only [hv, ↓reduceIte, Bool.false_eq_true]; omega
    · simp only [hv, ↓reduceIte]; rfl
  have hrhs0 : c0.rhs = 1 := by
    dsimp only [c0, prefixCut]
    rw [intSum_zero_of_forall_cg (fun v _ => by by_cases hv : v.val < 1 <;> simp [hv])]
    rfl
  have hrhs1 : c1.rhs = 0 := by
    dsimp only [c1, prefixCut]
    let v₀ : Fin n := ⟨0, hn⟩
    have hsingle := intSum_single_of_nodup_cg (List.nodup_finRange n) (List.mem_finRange v₀)
      (f := fun v : Fin n => if v.val < 1 then (1 : Int) else 0)
      fun w _ hne => by
        have hw : ¬ (w.val < 1) := by
          intro hlt; exact hne (Fin.ext (by dsimp only [v₀]; omega))
        simp [hw]
    have hlt0 : v₀.val < 1 := Nat.zero_lt_one
    simp only [hlt0, ↓reduceIte] at hsingle
    have hcongr : intSum (List.finRange n) (fun v => if v.val < 1 then (if true then (1 : Int) else 0) else 0) =
        intSum (List.finRange n) (fun v => if v.val < 1 then (1 : Int) else 0) := by
      refine intSum_congr fun v _ => by simp
    rw [hcongr, hsingle]
    rfl
  dsimp only [CPLineq.isContradiction]
  rw [Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr fun v _ => by rw [hcoeffs v]; rfl, ?_⟩
  exact decide_eq_true (by dsimp only [CPLineq.add]; omega)

private theorem exists_falsified_in_polySystem {n : Nat} (P : PolySystem n) (a : Assignment n)
    (hnot : ¬ IntSol P a) : ∃ l ∈ P, l.eval a = false := by
  induction P with
  | nil =>
      exfalso
      exact hnot (fun _ h => nomatch h)
  | cons l ls ih =>
      cases hl : l.eval a with
      | false => exact ⟨l, List.mem_cons_self, hl⟩
      | true =>
          have hnot' : ¬ IntSol ls a := fun hls => hnot fun l' hl' => by
            rcases List.mem_cons.mp hl' with rfl | hmem
            · exact hl
            · exact hls l' hmem
          obtain ⟨l', hl', hf⟩ := ih hnot'
          exact ⟨l', List.mem_cons_of_mem _ hl', hf⟩

/-- **Chvátal (1973) / BEHS (1999) Completeness on `[0, 1]^n` (`≤ n` Rounds):**
Every finite integer linear system `P : PolySystem n` with empty integer hull (`IntSol P = ∅`)
admits a Chvátal–Gomory refutation in at most `n` rounds (`0` rounds for `n = 0`, and `1 + (n - 1) = n`
rounds for `n ≥ 1`), independent of coefficient magnitude. -/
theorem unsat_polySystem_hasCGRefutation {n : Nat} (P : PolySystem n)
    (hunsat : ∀ a : Assignment n, ¬ IntSol P a) :
    HasCGRefutation n P := by
  cases n with
  | zero =>
      obtain ⟨l, hl, hf⟩ := exists_falsified_in_polySystem P (fun i => Fin.elim0 i) (hunsat _)
      have hlt : l.lhs (fun i => Fin.elim0 i) < l.rhs := by
        by_contra hge
        have ht := (CPLineq.eval_eq_true_iff l (fun i => Fin.elim0 i)).mpr (by omega)
        rw [hf] at ht; cases ht
      have hlhs0 : l.lhs (fun i => Fin.elim0 i) = 0 := rfl
      refine ⟨l, cgClosure_mem_init 0 hl, ?_⟩
      dsimp only [CPLineq.isContradiction]
      rw [Bool.and_eq_true]
      refine ⟨List.all_eq_true.mpr (fun v _ => Fin.elim0 v), decide_eq_true (by omega)⟩
  | succ m =>
      have hn : 0 < m + 1 := Nat.succ_pos m
      have hvc : ∀ a : Assignment (m + 1), CGClosure 1 P (vertexCut a) := by
        intro a
        obtain ⟨l, hl, hf⟩ := exists_falsified_in_polySystem P a (hunsat a)
        exact vertexCut_in_cgClosure_one hn hl hf
      have href := refutation_from_all_vertexCuts hn hvc
      have heq : 1 + (m + 1 - 1) = m + 1 := by omega
      rw [heq] at href
      exact href

/-- Every unsatisfiable `cnf : CNF n` admits a Chvátal–Gomory refutation in `≤ n` rounds. -/
theorem unsat_cnf_hasCGRefutation {n : Nat} (cnf : CNF n) (hunsat : cnf.Unsatisfiable) :
    HasCGRefutation n (cnfToPolySystem cnf) :=
  unsat_polySystem_hasCGRefutation (cnfToPolySystem cnf) ((cnf_unsat_iff_no_intSol cnf).mp hunsat)

/-- Every unsatisfiable `cnf : CNF n` admits a `CPProof` of division-depth `≤ n`. -/
theorem unsat_cnf_has_cpProof_depth_le {n : Nat} (cnf : CNF n) (hunsat : cnf.Unsatisfiable) :
    ∃ π : CPProof cnf, cpDivisionDepth π ≤ n :=
  (cpProof_divisionDepth_le_iff_hasCGRefutation cnf n).mpr (unsat_cnf_hasCGRefutation cnf hunsat)

/-- For a variable-distinct clause `c` (`(c.map Lit.var).Nodup`) falsified by `a : Assignment n`,
`vertexCut a` is already derivable in `0` CG rounds (`CGClosure 0`) from `clauseToCPLineq c`. -/
theorem vertexCut_in_cgClosure_zero_of_nodup_clause {n : Nat} (hn : 0 < n)
    {cnf : CNF n} {c : Clause n} (hc : c ∈ cnf) (hnd : (c.map Lit.var).Nodup)
    {a : Assignment n} (hf : c.eval a = false) :
    CGClosure 0 (cnfToPolySystem cnf) (vertexCut a) := by
  have hall_f : ∀ l ∈ c, l.sign = !a l.var := by
    intro l hl
    have hlf : l.eval a = false := by
      cases hle : l.eval a with
      | false => rfl
      | true =>
          have ht := (Clause.eval_eq_true_iff c a).mpr ⟨l, hl, hle⟩
          rw [hf] at ht; cases ht
    dsimp only [Lit.eval] at hlf
    cases ha : a l.var <;> cases hs : l.sign <;> simp [ha, hs] at hlf ⊢
  have hcoeff_c : ∀ v : Fin n,
      (clauseToCPLineq c).coeffs v =
        if memBool v (c.map Lit.var) then (if a v then -1 else 1) else 0 := by
    intro v
    dsimp only [clauseToCPLineq]
    by_cases hmem : v ∈ c.map Lit.var
    · have hmb : memBool v (c.map Lit.var) = true := by
        dsimp only [memBool]
        rw [List.any_eq_true]
        exact ⟨v, hmem, decide_eq_true rfl⟩
      rw [hmb]
      simp only [↓reduceIte]
      obtain ⟨l₀, hl₀_mem, hl₀_var⟩ := List.mem_map.mp hmem
      have huniq : ∀ l ∈ c, l.var = v → l = l₀ := by
        intro l hl hv
        have hidx : ∀ (cs : Clause n), (cs.map Lit.var).Nodup →
            ∀ x ∈ cs, ∀ y ∈ cs, x.var = y.var → x = y := by
          intro cs hnd'
          induction cs with
          | nil => intro _ hx; cases hx
          | cons u us ih =>
              rw [List.map_cons, List.nodup_cons] at hnd'
              intro x hx y hy hxy
              rcases List.mem_cons.mp hx with rfl | hxu <;>
                rcases List.mem_cons.mp hy with rfl | hyu
              · rfl
              · exact False.elim (hnd'.1 (List.mem_map.mpr ⟨y, hyu, hxy.symm⟩))
              · exact False.elim (hnd'.1 (List.mem_map.mpr ⟨x, hxu, hxy⟩))
              · exact ih hnd'.2 x hxu y hyu hxy
        exact hidx c hnd l hl l₀ hl₀_mem (hv.trans hl₀_var.symm)
      have hc_nd : c.Nodup := List.Nodup.of_map Lit.var hnd
      have hsingle := intSum_single_of_nodup_cg hc_nd hl₀_mem
        (f := fun l => if l.var == v then (if l.sign then (1 : Int) else -1) else 0)
        fun w hw hne => by
          have hvne : w.var ≠ v := fun h => hne (huniq w hw h)
          have hbf : (w.var == v) = false := decide_eq_false hvne
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      rw [hsingle]
      have hbeq : (l₀.var == v) = true := decide_eq_true hl₀_var
      have hsign := hall_f l₀ hl₀_mem
      rw [hl₀_var] at hsign
      simp only [hbeq, ↓reduceIte, hsign]
      cases a v <;> rfl
    · have hmb : memBool v (c.map Lit.var) = false := by
        cases hm : memBool v (c.map Lit.var) with
        | false => rfl
        | true =>
            dsimp only [memBool] at hm
            obtain ⟨w, hw, heq⟩ := List.any_eq_true.mp hm
            exact False.elim (hmem ((of_decide_eq_true heq) ▸ hw))
      rw [hmb]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine intSum_zero_of_forall_cg fun l hl => ?_
      have hvne : l.var ≠ v := fun h => hmem (List.mem_map.mpr ⟨l, hl, h⟩)
      have hbf : (l.var == v) = false := decide_eq_false hvne
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
  let missingTerm (v : Fin n) : CPLineq n :=
    if memBool v (c.map Lit.var) then .zero n
    else if a v then boxUpper v else boxNonneg v
  have hmiss_mem : ∀ v : Fin n, CGClosure 0 (cnfToPolySystem cnf) (missingTerm v) := by
    intro v
    dsimp only [missingTerm]
    split_ifs
    · exact cgClosure_zero_of_pos hn 0 _
    · exact cgClosure_axiomUpper 0 _ v
    · exact cgClosure_axiomNonneg 0 _ v
  let adj := sumCPLineqs ((List.finRange n).map missingTerm)
  have hadj_mem : CGClosure 0 (cnfToPolySystem cnf) adj := by
    refine cgClosure_sumCPLineqs hn _ ?_
    intro l' hl'
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hl'
    exact hmiss_mem v
  let comb := (clauseToCPLineq c).add adj
  have hcomb_mem : CGClosure 0 (cnfToPolySystem cnf) comb :=
    cgClosure_add (cgClosure_mem_init 0 (List.mem_map.mpr ⟨c, hc, rfl⟩)) hadj_mem
  have heq : comb = vertexCut a := by
    apply CPLineq.ext
    · intro v
      dsimp only [comb, CPLineq.add, adj, vertexCut]
      rw [hcoeff_c v, sumCPLineqs_coeffs, intSum_map]
      have hsingle := intSum_single_of_nodup_cg (List.nodup_finRange n) (List.mem_finRange v)
        (f := fun w => (missingTerm w).coeffs v)
        fun w _ hne => by
          have hbf : (v == w) = false := decide_eq_false (fun h => hne h.symm)
          dsimp only [missingTerm]
          split_ifs <;> simp only [CPLineq.zero, boxUpper, boxNonneg, hbf, Bool.false_eq_true, ↓reduceIte]
      rw [hsingle]
      have hbself : (v == v) = true := decide_eq_true rfl
      dsimp only [missingTerm]
      cases memBool v (c.map Lit.var)
      · cases a v <;> simp [boxUpper, boxNonneg, hbself]
      · cases a v <;> simp [CPLineq.zero]
    · dsimp only [comb, CPLineq.add, adj, vertexCut, clauseToCPLineq]
      rw [sumCPLineqs_rhs, intSum_map]
      have hneg_c : intSum c (fun l => if l.sign then (0 : Int) else 1) =
          intSum (List.finRange n) (fun v => if memBool v (c.map Lit.var) then (if a v then 1 else 0) else 0) := by
        have h1 : intSum c (fun l => if l.sign then (0 : Int) else 1) =
            intSum (c.map Lit.var) (fun v => if a v then 1 else 0) := by
          rw [intSum_map]
          refine intSum_congr fun l hl => ?_
          rw [hall_f l hl]
          cases a l.var <;> rfl
        rw [h1]
        have hperm : ∀ (vs : List (Fin n)), vs.Nodup →
            intSum vs (fun v => if a v then (1 : Int) else 0) =
              intSum (List.finRange n) (fun v => if memBool v vs then (if a v then 1 else 0) else 0) := by
          intro vs hvs
          induction vs with
          | nil =>
              simp only [intSum_nil]
              exact (intSum_zero_of_forall_cg fun v _ => by simp [memBool]).symm
          | cons u us ih =>
              obtain ⟨hu_nin, hus_nd⟩ := List.nodup_cons.mp hvs
              rw [intSum_cons, ih hus_nd]
              have hstep : intSum (List.finRange n)
                  (fun v => (if memBool v (u :: us) then (if a v then (1 : Int) else 0) else 0) -
                            (if memBool v us then (if a v then 1 else 0) else 0)) =
                  if a u then 1 else 0 := by
                have hsingle := intSum_single_of_nodup_cg (List.nodup_finRange n) (List.mem_finRange u)
                  (f := fun v => (if memBool v (u :: us) then (if a v then (1 : Int) else 0) else 0) -
                                 (if memBool v us then (if a v then 1 else 0) else 0))
                  fun w _ hne => by
                    have hmb : memBool w (u :: us) = memBool w us := by
                      dsimp only [memBool, List.any_cons]
                      rw [decide_eq_false hne, Bool.false_or]
                    rw [hmb, Int.sub_self]
                rw [hsingle]
                have hm1 : memBool u (u :: us) = true := by
                  dsimp only [memBool, List.any_cons]; rw [decide_eq_true rfl, Bool.true_or]
                have hm2 : memBool u us = false := by
                  cases hm : memBool u us with
                  | false => rfl
                  | true =>
                      dsimp only [memBool] at hm
                      obtain ⟨w, hw, heq⟩ := List.any_eq_true.mp hm
                      exact False.elim (hu_nin ((of_decide_eq_true heq) ▸ hw))
                simp [hm1, hm2]
              rw [intSum_sub] at hstep
              omega
        exact hperm (c.map Lit.var) hnd
      have hmiss_rhs : intSum (List.finRange n) (fun v => (missingTerm v).rhs) =
          -intSum (List.finRange n) (fun v => if memBool v (c.map Lit.var) then 0 else (if a v then 1 else 0)) := by
        rw [← intSum_neg]
        refine intSum_congr fun v _ => ?_
        dsimp only [missingTerm]
        cases memBool v (c.map Lit.var) <;> cases a v <;> rfl
      have hpart :
          intSum (List.finRange n)
            (fun v => if memBool v (c.map Lit.var) then (if a v then (1 : Int) else 0) else 0) +
          intSum (List.finRange n)
            (fun v => if memBool v (c.map Lit.var) then 0 else (if a v then 1 else 0)) =
          intSum (List.finRange n) (fun v => if a v then 1 else 0) := by
        rw [← intSum_add]
        refine intSum_congr fun v _ => ?_
        cases memBool v (c.map Lit.var) <;> simp
      rw [hneg_c, hmiss_rhs]
      omega
  rw [heq] at hcomb_mem
  exact hcomb_mem

/-- **Tight `≤ n - 1` Completeness Bound for Variable-Distinct Unsatisfiable CNFs (`n ≥ 1`):**
Every unsatisfiable `cnf : CNF n` (`n ≥ 1`) whose clauses have distinct variables admits a
Chvátal–Gomory refutation in at most `n - 1` rounds (matching the exact `n - 1` lower bound). -/
theorem unsat_nodup_cnf_hasCGRefutation {n : Nat} (hn : 0 < n) (cnf : CNF n)
    (hnd : ∀ c ∈ cnf, (c.map Lit.var).Nodup) (hunsat : cnf.Unsatisfiable) :
    HasCGRefutation (n - 1) (cnfToPolySystem cnf) := by
  have hvc : ∀ a : Assignment n, CGClosure 0 (cnfToPolySystem cnf) (vertexCut a) := by
    intro a
    have hfa := hunsat a
    have hex : ∃ c ∈ cnf, c.eval a = false := by
      have hnot := (cnf_unsat_iff_no_intSol cnf).mp hunsat a
      obtain ⟨l, hl, hlf⟩ := exists_falsified_in_polySystem (cnfToPolySystem cnf) a hnot
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
      have hcf : c.eval a = false := by
        cases hce : c.eval a with
        | false => rfl
        | true =>
            have ht := (clauseToCPLineq_eval_iff c a).mpr hce
            rw [hlf] at ht; cases ht
      exact ⟨c, hc, hcf⟩
    obtain ⟨c, hc, hcf⟩ := hex
    exact vertexCut_in_cgClosure_zero_of_nodup_clause hn hc (hnd c hc) hcf
  have href := refutation_from_all_vertexCuts hn hvc
  rw [Nat.zero_add] at href
  exact href

/-- Variable-distinct unsatisfiable `cnf : CNF n` (`n ≥ 1`) admits a `CPProof` of depth `≤ n - 1`. -/
theorem unsat_nodup_cnf_has_cpProof_depth_le {n : Nat} (hn : 0 < n) (cnf : CNF n)
    (hnd : ∀ c ∈ cnf, (c.map Lit.var).Nodup) (hunsat : cnf.Unsatisfiable) :
    ∃ π : CPProof cnf, cpDivisionDepth π ≤ n - 1 :=
  (cpProof_divisionDepth_le_iff_hasCGRefutation cnf (n - 1)).mpr
    (unsat_nodup_cnf_hasCGRefutation hn cnf hnd hunsat)

end PNP.ChvatalGomoryRankCore
