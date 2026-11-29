/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PudlakRealMonotoneCore
import PNP.TC0FregeSimulations

/-!
# Stabbing Planes (`SP`) Proof Complexity: Core Calculus, `DAG-CP`, `Tree-R(CP)`, & `TC⁰`-Frege

Formalizes the **Stabbing Planes (`SP`)** geometric propositional proof system introduced by
Beame, Fleming, Impagliazzo, Kolokolova, Pankratov, Pitassi, and Robere (*ITCS 2018* / *JACM 2022*),
together with Krajíček's disjunctive Cutting Planes calculus **Tree-Like `R(CP)`** (*1998*), and
establishes the core structural simulations and equivalences:

1. **Stabbing Planes (`StabbingPlanesProof`) & Unconditional Integer Soundness (`sp_sound`):**
   - A Stabbing Planes refutation of `cnf : CNF n` is a finite binary decision tree whose internal
     nodes query an integer hyperplane `q : CPLineq n` (`a · x ≥ b`), branching left on `a · x ≥ b`
     and right on its integer complement `negSlab q` (`-a · x ≥ 1 - b`, i.e. `a · x ≤ b - 1`) while
     discarding the integer-free open slab `b - 1 < a · x < b`.
   - Every leaf carries a non-negative integer Farkas certificate (`FarkasCert n`) combining
     clauses of `cnf`, `[0, 1]^n` box axioms, and accumulated root-to-leaf path inequalities into a
     syntactic contradiction `0 ≥ rhs` (`rhs ≥ 1`), certifying fractional LP infeasibility.
   - Tracks exact tree node count (`spSize`), leaf count (`spLeaves`), total proof size including
     Farkas terms (`spProofSize`), tree depth (`spDepth`), maximum coefficient/weight magnitude
     (`spMaxCoeff`), bit-length (`spBitSize`), and unary weight (`spUnarySize`).
   - Proves unconditional soundness (`sp_sound`) without `Classical.choice` (`[propext, Quot.sound]`).

2. **`SP` `p`-Simulates General `DAG-CP` & `DAGRes` (`sp_p_simulates_dagCP`, `sp_p_simulates_dagRes`):**
   - Compiles any `S`-line DAG Cutting Planes refutation (`CPProof cnf`) into a tree-like
     Stabbing Planes refutation of at most `2 * S + 1` nodes, depth at most `S`, and total proof
     size at most `5 * S + 2`, branching line by line on `L_i` vs `L_i.negSlab` and closing each
     falsified branch immediately with a `≤ 3`-term Farkas certificate (using `1 · L_i + d · ¬(L_i/d)`
     for Gomory–Chvátal division).
   - Composes with `cp_p_simulates_dagRes` to obtain `PSimulates spSystem dagResSystem`.

3. **Exact Bidirectional `p`-Equivalence `SP ≡_p Tree-Like R(CP)` (`sp_equiv_treeRCP`):**
   - Formalizes Tree-Like `R(CP)` (`TreeRCPTree`, `TreeRCPProof`, `treeRCP_sound`, `treeRCPSystem`),
     operating on disjunctions of integer linear inequalities (`CPClause n`) with box/clause/splitting
     axioms, weakening, contradiction elimination, addition, scaling, division, and resolution cut.
   - Proves constructive linear-size bidirectional simulations `spToTreeRCP` (`size ≤ 6 * S + 4`)
     and `treeRCPToSP` (`spProofSize ≤ 10 * S`), yielding `sp_equiv_treeRCP`.

4. **`TC⁰`-Frege `p`-Simulates Unary-Weight `SP` (`tc0Frege_p_simulates_unarySP`):**
   - Compiles every bounded-coefficient (unary-weight) Stabbing Planes refutation into a constant-
     depth (`d ≥ 1`) `TC⁰`-Frege (`PKT`) refutation of polynomial symbol size by compiling linear
     inequalities via `lineqToPKT`, proving the depth-`1` slab dichotomy sequent
     `⊢ lineqToPKT q, lineqToPKT negSlab q`, and discharging every leaf Farkas certificate via
     depth-`1` threshold addition and scaling.

## References

- Paul Beame, Noah Fleming, Russell Impagliazzo, Antonina Kolokolova, Denis Pankratov,
  Toniann Pitassi, and Robert Robere (2018 / 2022), *Stabbing Planes*, ITCS 2018 / J. ACM 69(5).
- Jan Krajíček (1998), *Discretely ordered modules as a first-order extension of the cutting planes
  proof system*, Journal of Symbolic Logic 63(4), 1582–1596.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.StabbingPlanes

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.PudlakRealMonotoneCore
open PNP.TC0Frege
open PNP.BussFregePHP
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append intSum_map
  intSum_congr intSum_add intSum_sub intSum_neg intSum_mul_left intSum_mul_right intSum_const
  intSum_comm)

/-! ## Section 1: Integer Slabs, Farkas Leaf Certificates, & Stabbing Planes -/

/-- Decidable syntactic equality test on `CPLineq n`. -/
def cplineqBeq {n : Nat} (l₁ l₂ : CPLineq n) : Bool :=
  (List.finRange n).all (fun v => l₁.coeffs v == l₂.coeffs v) && (l₁.rhs == l₂.rhs)

/-- Soundness of `cplineqBeq`: `true` implies propositional equality. -/
theorem cplineqBeq_eq {n : Nat} {l₁ l₂ : CPLineq n} (h : cplineqBeq l₁ l₂ = true) :
    l₁ = l₂ := by
  dsimp only [cplineqBeq] at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  cases l₁ with
  | mk c₁ r₁ =>
      cases l₂ with
      | mk c₂ r₂ =>
          dsimp only at h
          have hr : r₁ = r₂ := h.2
          subst hr
          congr 1
          funext v
          exact h.1 v (List.mem_finRange v)

/-- Reflexivity of `cplineqBeq`. -/
theorem cplineqBeq_refl {n : Nat} (l : CPLineq n) : cplineqBeq l l = true := by
  dsimp only [cplineqBeq]
  simp only [Bool.and_eq_true, List.all_eq_true, beq_self_eq_true, implies_true, and_self]

/-- `cplineqBeq l₁ l₂ = true` holds iff `l₁ = l₂`. -/
theorem cplineqBeq_iff {n : Nat} (l₁ l₂ : CPLineq n) :
    cplineqBeq l₁ l₂ = true ↔ l₁ = l₂ :=
  ⟨cplineqBeq_eq, fun h => h ▸ cplineqBeq_refl l₁⟩

/-- Extensionality for `CPLineq n`. -/
theorem cplineq_ext {n : Nat} {l₁ l₂ : CPLineq n}
    (hc : ∀ v : Fin n, l₁.coeffs v = l₂.coeffs v) (hr : l₁.rhs = l₂.rhs) :
    l₁ = l₂ := by
  cases l₁; cases l₂
  dsimp only at hc hr
  subst hr
  congr 1
  funext v
  exact hc v

/-- Integer slab complement of `q : CPLineq n` (`a · x ≥ b`): represents `a · x ≤ b - 1`
in `≥`-normal form as `-a · x ≥ 1 - b`. -/
def negSlab {n : Nat} (q : CPLineq n) : CPLineq n :=
  ⟨fun v => -q.coeffs v, 1 - q.rhs⟩

/-- Slab negation is an involution: `negSlab (negSlab q) = q`. -/
theorem negSlab_negSlab {n : Nat} (q : CPLineq n) :
    negSlab (negSlab q) = q := by
  apply cplineq_ext
  · intro v
    dsimp only [negSlab]
    exact Int.neg_neg _
  · dsimp only [negSlab]
    omega

/-- Left-hand side evaluation of `negSlab q` equals `-(q.lhs a)`. -/
theorem lhs_negSlab {n : Nat} (q : CPLineq n) (a : Assignment n) :
    (negSlab q).lhs a = -(q.lhs a) := by
  dsimp only [CPLineq.lhs, negSlab]
  rw [← intSum_neg]
  refine intSum_congr fun v _ => ?_
  cases a v
  · rfl
  · rfl

/-- Left-hand side evaluation of `l₁.add l₂` equals `l₁.lhs a + l₂.lhs a`. -/
theorem cplineq_lhs_add {n : Nat} (l₁ l₂ : CPLineq n) (a : Assignment n) :
    (l₁.add l₂).lhs a = l₁.lhs a + l₂.lhs a := by
  dsimp only [CPLineq.lhs, CPLineq.add]
  rw [← intSum_add]
  refine intSum_congr fun v _ => ?_
  cases a v <;> simp only [↓reduceIte, Bool.false_eq_true, Int.add_zero]

/-- Left-hand side evaluation of `l.scale k` equals `(k : Int) * l.lhs a`. -/
theorem cplineq_lhs_scale {n : Nat} (k : Nat) (l : CPLineq n) (a : Assignment n) :
    (l.scale k).lhs a = (k : Int) * l.lhs a := by
  dsimp only [CPLineq.lhs, CPLineq.scale]
  rw [intSum_mul_left]
  refine intSum_congr fun v _ => ?_
  cases a v <;> simp only [↓reduceIte, Bool.false_eq_true, Int.mul_zero]

/-- Every Boolean assignment satisfies either `q` (`a · x ≥ b`) or `negSlab q` (`a · x ≤ b - 1`). -/
theorem eval_or_negSlab {n : Nat} (q : CPLineq n) (a : Assignment n) :
    q.eval a = true ∨ (negSlab q).eval a = true := by
  rw [CPLineq.eval_eq_true_iff, CPLineq.eval_eq_true_iff, lhs_negSlab]
  dsimp only [negSlab]
  omega

/-- Adding `q` and `negSlab q` produces the canonical syntactic contradiction `0 ≥ 1`. -/
theorem add_negSlab_isContradiction {n : Nat} (q : CPLineq n) :
    (q.add (negSlab q)).isContradiction = true := by
  dsimp only [CPLineq.isContradiction, CPLineq.add, negSlab]
  rw [Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr fun v _ => ?_, decide_eq_true (by omega)⟩
  exact beq_iff_eq.mpr (by omega)

/-- Adding `negSlab q` and `q` also produces `0 ≥ 1`. -/
theorem negSlab_add_isContradiction {n : Nat} (q : CPLineq n) :
    ((negSlab q).add q).isContradiction = true := by
  dsimp only [CPLineq.isContradiction, CPLineq.add, negSlab]
  rw [Bool.and_eq_true]
  refine ⟨List.all_eq_true.mpr fun v _ => ?_, decide_eq_true (by omega)⟩
  exact beq_iff_eq.mpr (by omega)

/-- Box lower bound `x_v ≥ 0` as a `CPLineq n`. -/
def spBoxNonneg {n : Nat} (v : Fin n) : CPLineq n :=
  ⟨fun w => if w == v then 1 else 0, 0⟩

/-- Box upper bound `-x_v ≥ -1` (i.e. `x_v ≤ 1`) as a `CPLineq n`. -/
def spBoxUpper {n : Nat} (v : Fin n) : CPLineq n :=
  ⟨fun w => if w == v then -1 else 0, -1⟩

private theorem intSum_zero_sp {α : Type} {l : List α} {f : α → Int}
    (h : ∀ x ∈ l, f x = 0) : intSum l f = 0 := by
  have hz : intSum l (fun _ => (0 : Int)) = 0 := by rw [intSum_const, Int.mul_zero]
  rw [← hz]
  exact intSum_congr h

private theorem intSum_single_sp {α : Type} {l : List α} (hnd : l.Nodup)
    {a : α} (ha : a ∈ l) {f : α → Int} (hz : ∀ w ∈ l, w ≠ a → f w = 0) :
    intSum l f = f a := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
      rw [intSum_cons]
      have hnd' := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp ha with rfl | hmem
      · rw [intSum_zero_sp (fun w hw => hz w (List.mem_cons_of_mem _ hw) (fun h => hnd'.1 (h ▸ hw))),
          Int.add_zero]
      · rw [hz x List.mem_cons_self (fun h => hnd'.1 (h ▸ hmem)), Int.zero_add]
        exact ih hnd'.2 hmem (fun w hw hne => hz w (List.mem_cons_of_mem _ hw) hne)

/-- Every Boolean assignment satisfies `spBoxNonneg v`. -/
theorem spBoxNonneg_eval {n : Nat} (v : Fin n) (a : Assignment n) :
    (spBoxNonneg v).eval a = true := by
  rw [CPLineq.eval_eq_true_iff]
  dsimp only [CPLineq.lhs, spBoxNonneg]
  rw [intSum_single_sp (List.nodup_finRange n) (List.mem_finRange v) (fun w _ hne => by
    have hbf : (w == v) = false := decide_eq_false hne
    cases a w <;> simp only [hbf, ↓reduceIte, Bool.false_eq_true])]
  have hbself : (v == v) = true := decide_eq_true rfl
  cases a v <;> simp only [hbself, ↓reduceIte, Bool.false_eq_true] <;> omega

/-- Every Boolean assignment satisfies `spBoxUpper v`. -/
theorem spBoxUpper_eval {n : Nat} (v : Fin n) (a : Assignment n) :
    (spBoxUpper v).eval a = true := by
  rw [CPLineq.eval_eq_true_iff]
  dsimp only [CPLineq.lhs, spBoxUpper]
  rw [intSum_single_sp (List.nodup_finRange n) (List.mem_finRange v) (fun w _ hne => by
    have hbf : (w == v) = false := decide_eq_false hne
    cases a w <;> simp only [hbf, ↓reduceIte, Bool.false_eq_true])]
  have hbself : (v == v) = true := decide_eq_true rfl
  cases a v <;> simp only [hbself, ↓reduceIte, Bool.false_eq_true] <;> omega

/-- Every Boolean assignment satisfies `CPLineq.zero n`. -/
theorem cplineq_zero_eval {n : Nat} (a : Assignment n) :
    (CPLineq.zero n).eval a = true := by
  rw [CPLineq.eval_eq_true_iff]
  dsimp only [CPLineq.lhs, CPLineq.zero]
  rw [intSum_zero_sp (fun v _ => by cases a v <;> rfl)]

/-- Bit-length of a natural number (`1` for `0`, `⌊log₂ k⌋ + 1` for `k ≥ 1`). -/
def natBitLen (k : Nat) : Nat :=
  if k = 0 then 1 else Nat.log 2 k + 1

/-- Maximum magnitude of coefficients and right-hand side of `l : CPLineq n`. -/
def lineqMaxCoeff {n : Nat} (l : CPLineq n) : Nat :=
  (List.finRange n).foldl (fun acc v => max acc (l.coeffs v).natAbs) l.rhs.natAbs

/-- Binary encoding length of `l : CPLineq n`. -/
def lineqBitSize {n : Nat} (l : CPLineq n) : Nat :=
  (List.finRange n).foldl (fun acc v => acc + natBitLen (l.coeffs v).natAbs) (natBitLen l.rhs.natAbs)

/-- Unary encoding weight of `l : CPLineq n`, upper-bounding `(lineqLits l).length`,
`lineqShift l`, `lineqThresh l`, and `l.rhs.natAbs`. -/
def lineqUnaryWeight {n : Nat} (l : CPLineq n) : Nat :=
  (lineqLits l).length + lineqShift l + l.rhs.natAbs + 1

/-- Source inequality reference inside a Stabbing Planes leaf Farkas certificate. -/
inductive SPBaseSource (n : Nat) where
  | boxNonneg (v : Fin n)
  | boxUpper (v : Fin n)
  | clause (c : Clause n)
  | path (idx : Nat)
  deriving DecidableEq, Repr

/-- Resolve an `SPBaseSource` against the current root-to-leaf path context `ctx`. -/
def SPBaseSource.ineq {n : Nat} (ctx : List (CPLineq n)) : SPBaseSource n → CPLineq n
  | .boxNonneg v => spBoxNonneg v
  | .boxUpper v => spBoxUpper v
  | .clause c => clauseToCPLineq c
  | .path idx => ctx.getD idx (.zero n)

/-- Check validity of an `SPBaseSource` against `cnf` and path context `ctx`. -/
def SPBaseSource.isValid {n : Nat} (cnf : CNF n) (ctx : List (CPLineq n)) : SPBaseSource n → Bool
  | .boxNonneg _ => true
  | .boxUpper _ => true
  | .clause c => decide (c ∈ cnf)
  | .path idx => decide (idx < ctx.length)

/-- Every valid `SPBaseSource` evaluates to `true` under any assignment satisfying `cnf` and `ctx`. -/
theorem SPBaseSource.sound {n : Nat} {cnf : CNF n} {ctx : List (CPLineq n)} {src : SPBaseSource n}
    (hv : src.isValid cnf ctx = true) {a : Assignment n}
    (hcnf : cnf.eval a = true) (hctx : ∀ l ∈ ctx, l.eval a = true) :
    (src.ineq ctx).eval a = true := by
  cases src with
  | boxNonneg v => exact spBoxNonneg_eval v a
  | boxUpper v => exact spBoxUpper_eval v a
  | clause c =>
      have hc : c ∈ cnf := of_decide_eq_true hv
      have hce : c.eval a = true := (CNF.eval_eq_true_iff cnf a).mp hcnf c hc
      exact clauseToCPLineq_sound c a hce
  | path idx =>
      have hlt : idx < ctx.length := of_decide_eq_true hv
      dsimp only [SPBaseSource.ineq]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact hctx _ (List.getElem_mem hlt)

/-- Non-negative integer Farkas certificate witnessing infeasibility at a Stabbing Planes leaf:
a list of `(weight, source)` pairs whose conic integer combination is `0 ≥ rhs` (`rhs ≥ 1`). -/
structure FarkasCert (n : Nat) where
  terms : List (Nat × SPBaseSource n)
  deriving DecidableEq, Repr

/-- Compute the non-negative integer combination `∑ (w, src) ∈ cert.terms, w · src.ineq ctx`. -/
def FarkasCert.combine {n : Nat} (ctx : List (CPLineq n)) (cert : FarkasCert n) : CPLineq n :=
  cert.terms.foldr (fun p acc => ((p.2.ineq ctx).scale p.1).add acc) (.zero n)

/-- Check whether `cert` is a valid Farkas refutation of `(cnf, ctx)`. -/
def FarkasCert.isValid {n : Nat} (cnf : CNF n) (ctx : List (CPLineq n))
    (cert : FarkasCert n) : Bool :=
  cert.terms.all (fun p => p.2.isValid cnf ctx) && (cert.combine ctx).isContradiction

/-- Soundness of `FarkasCert.combine`: if all sources are valid and satisfied by `a`,
the combined inequality evaluates to `true` under `a`. -/
theorem FarkasCert.combine_sound {n : Nat} {cnf : CNF n} {ctx : List (CPLineq n)}
    (terms : List (Nat × SPBaseSource n))
    (hvalid : terms.all (fun p => p.2.isValid cnf ctx) = true)
    {a : Assignment n} (hcnf : cnf.eval a = true) (hctx : ∀ l ∈ ctx, l.eval a = true) :
    (FarkasCert.combine ctx ⟨terms⟩).eval a = true := by
  induction terms with
  | nil => exact cplineq_zero_eval a
  | cons p ps ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hvalid
      dsimp only [FarkasCert.combine, List.foldr_cons]
      exact CPLineq.add_sound
        (CPLineq.scale_sound p.1 (SPBaseSource.sound hvalid.1 hcnf hctx))
        (ih hvalid.2)

/-- Unconditional integer soundness of a valid `FarkasCert`: no assignment satisfies `cnf` and `ctx`. -/
theorem FarkasCert.sound {n : Nat} {cnf : CNF n} {ctx : List (CPLineq n)} {cert : FarkasCert n}
    (hv : cert.isValid cnf ctx = true) {a : Assignment n}
    (hcnf : cnf.eval a = true) (hctx : ∀ l ∈ ctx, l.eval a = true) : False := by
  dsimp only [FarkasCert.isValid] at hv
  simp only [Bool.and_eq_true] at hv
  have ht := FarkasCert.combine_sound cert.terms hv.1 hcnf hctx
  have hf := CPLineq.isContradiction_unsat hv.2 a
  rw [ht] at hf
  cases hf

/-- Maximum multiplier weight occurring in a `FarkasCert`. -/
def FarkasCert.maxWeight {n : Nat} (cert : FarkasCert n) : Nat :=
  cert.terms.foldl (fun acc p => max acc p.1) 0

/-- Bit-size of a `FarkasCert`. -/
def FarkasCert.bitSize {n : Nat} (cert : FarkasCert n) : Nat :=
  cert.terms.foldl (fun acc p => acc + natBitLen p.1 + 1) 1

/-- Unary weight of a `FarkasCert` against context `ctx`, bounding every partial sum's unary size. -/
def FarkasCert.unaryWeight {n : Nat} (ctx : List (CPLineq n)) (cert : FarkasCert n) : Nat :=
  cert.terms.foldr
    (fun p acc => acc + (p.1 + 1) * (lineqUnaryWeight (p.2.ineq ctx) + 1) + 1) 1

/-- Binary decision tree underlying a Stabbing Planes (`SP`) refutation. -/
inductive StabbingPlanesTree (n : Nat) where
  | leaf (cert : FarkasCert n)
  | branch (query : CPLineq n) (left right : StabbingPlanesTree n)

/-- Structural validity of a `StabbingPlanesTree` against `cnf` and path context `ctx`.
Left branch appends `query` (`a · x ≥ b`); right branch appends `query.negSlab` (`a · x ≤ b - 1`). -/
def StabbingPlanesTree.isValid {n : Nat} (cnf : CNF n) (ctx : List (CPLineq n)) :
    StabbingPlanesTree n → Bool
  | .leaf cert => cert.isValid cnf ctx
  | .branch q l r => l.isValid cnf (ctx ++ [q]) && r.isValid cnf (ctx ++ [negSlab q])

/-- Total node count (internal nodes + leaves) of a `StabbingPlanesTree`. -/
def StabbingPlanesTree.nodeCount {n : Nat} : StabbingPlanesTree n → Nat
  | .leaf _ => 1
  | .branch _ l r => 1 + l.nodeCount + r.nodeCount

/-- Number of leaves of a `StabbingPlanesTree`. -/
def StabbingPlanesTree.leaves {n : Nat} : StabbingPlanesTree n → Nat
  | .leaf _ => 1
  | .branch _ l r => l.leaves + r.leaves

/-- Number of internal query nodes of a `StabbingPlanesTree`. -/
def StabbingPlanesTree.internalNodes {n : Nat} : StabbingPlanesTree n → Nat
  | .leaf _ => 0
  | .branch _ l r => 1 + l.internalNodes + r.internalNodes

/-- Maximum root-to-leaf query depth (tree height) of a `StabbingPlanesTree`. -/
def StabbingPlanesTree.depth {n : Nat} : StabbingPlanesTree n → Nat
  | .leaf _ => 0
  | .branch _ l r => 1 + max l.depth r.depth

/-- Total number of Farkas certificate terms summed across all leaves of a `StabbingPlanesTree`. -/
def StabbingPlanesTree.totalFarkasTerms {n : Nat} : StabbingPlanesTree n → Nat
  | .leaf cert => cert.terms.length
  | .branch _ l r => l.totalFarkasTerms + r.totalFarkasTerms

/-- Total proof size (tree nodes + total Farkas leaf terms) of a `StabbingPlanesTree`. -/
def StabbingPlanesTree.proofSize {n : Nat} (t : StabbingPlanesTree n) : Nat :=
  t.nodeCount + t.totalFarkasTerms

/-- Maximum coefficient or Farkas weight magnitude appearing anywhere in a `StabbingPlanesTree`. -/
def StabbingPlanesTree.maxCoeff {n : Nat} : StabbingPlanesTree n → Nat
  | .leaf cert => cert.maxWeight
  | .branch q l r => max (lineqMaxCoeff q) (max l.maxCoeff r.maxCoeff)

/-- Total bit-size of all query hyperplanes and leaf Farkas weights in a `StabbingPlanesTree`. -/
def StabbingPlanesTree.bitSize {n : Nat} : StabbingPlanesTree n → Nat
  | .leaf cert => cert.bitSize
  | .branch q l r => lineqBitSize q + l.bitSize + r.bitSize + 1

/-- Total unary weight of a `StabbingPlanesTree` starting from context `ctx`. -/
def StabbingPlanesTree.unarySize {n : Nat} (ctx : List (CPLineq n)) : StabbingPlanesTree n → Nat
  | .leaf cert => cert.unaryWeight ctx + 1
  | .branch q l r =>
      lineqUnaryWeight q + lineqUnaryWeight (negSlab q) +
        l.unarySize (ctx ++ [q]) + r.unarySize (ctx ++ [negSlab q]) + 1

/-- Every `StabbingPlanesTree` satisfies `nodeCount = 2 * leaves - 1` and `1 ≤ leaves`. -/
theorem StabbingPlanesTree.nodeCount_eq_two_leaves_sub_one {n : Nat} (t : StabbingPlanesTree n) :
    1 ≤ t.leaves ∧ t.nodeCount + 1 = 2 * t.leaves ∧ t.internalNodes + 1 = t.leaves := by
  induction t with
  | leaf _ => exact ⟨Nat.le_refl 1, rfl, rfl⟩
  | branch _ l r ihl ihr =>
      dsimp only [StabbingPlanesTree.leaves, StabbingPlanesTree.nodeCount,
        StabbingPlanesTree.internalNodes]
      omega

/-- Every `StabbingPlanesTree` has at most `2 ^ t.depth` leaves. -/
theorem StabbingPlanesTree.leaves_le_two_pow_depth {n : Nat} (t : StabbingPlanesTree n) :
    t.leaves ≤ 2 ^ t.depth := by
  induction t with
  | leaf _ => exact Nat.le_refl 1
  | branch _ l r ihl ihr =>
      dsimp only [StabbingPlanesTree.leaves, StabbingPlanesTree.depth]
      have hl : l.leaves ≤ 2 ^ max l.depth r.depth :=
        Nat.le_trans ihl (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_max_left _ _))
      have hr : r.leaves ≤ 2 ^ max l.depth r.depth :=
        Nat.le_trans ihr (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_max_right _ _))
      rw [Nat.add_comm 1 _, Nat.pow_succ, Nat.mul_two]
      exact Nat.add_le_add hl hr

/-- A complete **Stabbing Planes (`SP`)** refutation of `cnf : CNF n`. -/
structure StabbingPlanesProof {n : Nat} (cnf : CNF n) where
  tree : StabbingPlanesTree n
  valid : tree.isValid cnf [] = true

/-- Node count of a `StabbingPlanesProof`. -/
def spSize {n : Nat} {cnf : CNF n} (π : StabbingPlanesProof cnf) : Nat :=
  π.tree.nodeCount

/-- Total proof size (nodes + leaf Farkas terms) of a `StabbingPlanesProof`. -/
def spProofSize {n : Nat} {cnf : CNF n} (π : StabbingPlanesProof cnf) : Nat :=
  π.tree.proofSize

/-- Number of leaves of a `StabbingPlanesProof`. -/
def spLeaves {n : Nat} {cnf : CNF n} (π : StabbingPlanesProof cnf) : Nat :=
  π.tree.leaves

/-- Number of internal query nodes of a `StabbingPlanesProof`. -/
def spInternalNodes {n : Nat} {cnf : CNF n} (π : StabbingPlanesProof cnf) : Nat :=
  π.tree.internalNodes

/-- Query depth (height) of a `StabbingPlanesProof`. -/
def spDepth {n : Nat} {cnf : CNF n} (π : StabbingPlanesProof cnf) : Nat :=
  π.tree.depth

/-- Maximum coefficient or Farkas multiplier magnitude of a `StabbingPlanesProof`. -/
def spMaxCoeff {n : Nat} {cnf : CNF n} (π : StabbingPlanesProof cnf) : Nat :=
  π.tree.maxCoeff

/-- Binary bit-size of a `StabbingPlanesProof`. -/
def spBitSize {n : Nat} {cnf : CNF n} (π : StabbingPlanesProof cnf) : Nat :=
  π.tree.bitSize

/-- Unary weight size of a `StabbingPlanesProof`. -/
def spUnarySize {n : Nat} {cnf : CNF n} (π : StabbingPlanesProof cnf) : Nat :=
  π.tree.unarySize []

/-- Tree-level soundness helper: no assignment satisfies `cnf` and `ctx` if `t` is valid at `ctx`. -/
theorem StabbingPlanesTree.sound {n : Nat} {cnf : CNF n} :
    ∀ (t : StabbingPlanesTree n) (ctx : List (CPLineq n)),
      t.isValid cnf ctx = true →
      ∀ a : Assignment n, cnf.eval a = true → (∀ l ∈ ctx, l.eval a = true) → False
  | .leaf cert, ctx, hv, a, hcnf, hctx =>
      FarkasCert.sound hv hcnf hctx
  | .branch q l r, ctx, hv, a, hcnf, hctx => by
      simp only [StabbingPlanesTree.isValid, Bool.and_eq_true] at hv
      rcases eval_or_negSlab q a with hq | hnq
      · refine l.sound (ctx ++ [q]) hv.1 a hcnf fun x hx => ?_
        rcases List.mem_append.mp hx with hx' | hx'
        · exact hctx x hx'
        · rw [List.mem_singleton.mp hx']; exact hq
      · refine r.sound (ctx ++ [negSlab q]) hv.2 a hcnf fun x hx => ?_
        rcases List.mem_append.mp hx with hx' | hx'
        · exact hctx x hx'
        · rw [List.mem_singleton.mp hx']; exact hnq

/-- **Unconditional Integer Soundness of Stabbing Planes (`sp_sound`):**
If `cnf : CNF n` admits a `StabbingPlanesProof`, then no Boolean assignment satisfies `cnf`
(`100%` choice-free `[propext, Quot.sound]`). -/
theorem sp_sound {n : Nat} {cnf : CNF n} (π : StabbingPlanesProof cnf) :
    cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      exact False.elim (π.tree.sound [] π.valid a ha (fun _ h => by cases h))

/-- Arbitrary-weight Stabbing Planes (`SP`) packaged as a `CNFProofSystem` (measured by `spProofSize`). -/
def spSystem : CNFProofSystem where
  Proof := fun cnf => StabbingPlanesProof cnf
  size := fun π => spProofSize π
  sound := fun π => sp_sound π

/-- Unary-weight (polynomial-coefficient) Stabbing Planes (`Unary-SP`) packaged as a `CNFProofSystem`. -/
def unarySPSystem : CNFProofSystem where
  Proof := fun cnf => StabbingPlanesProof cnf
  size := fun π => spUnarySize π
  sound := fun π => sp_sound π

/-! ## Section 2: `SP` `p`-Simulates General `DAG-CP` & `DAGRes` -/

/-- Pure integer ceiling-division slack inequality: `1 ≤ b + d * (1 - ceilDiv b d)` for `d > 0`. -/
theorem ceilDiv_negSlab_slack (b : Int) {d : Nat} (hd : 0 < d) :
    (1 : Int) ≤ b + (d : Int) * (1 - ceilDiv b d) := by
  dsimp only [ceilDiv]
  have hd_pos : (0 : Int) < (d : Int) := Int.natCast_pos.mpr hd
  have hmod_lt := Int.emod_lt_of_pos (-b) hd_pos
  have hdm := Int.mul_ediv_add_emod (-b) (d : Int)
  have hmul : (d : Int) * (1 - -((-b) / (d : Int))) =
      (d : Int) + (d : Int) * ((-b) / (d : Int)) := by
    rw [Int.sub_neg, Int.mul_add, Int.mul_one]
  omega

/-- Construct a `≤ 3`-term `FarkasCert` closing the right (`negSlab`) branch of a valid `CPStep`
when `prev` holds at indices `0 .. prev.length - 1` and `negSlab (s.ineq prev)` sits at `prev.length`. -/
def cpStepCloseCert {n : Nat} (prev : List (CPLineq n)) (s : CPStep n) : FarkasCert n :=
  match s with
  | .axiomNonneg v => ⟨[(1, .boxNonneg v), (1, .path prev.length)]⟩
  | .axiomUpper v => ⟨[(1, .boxUpper v), (1, .path prev.length)]⟩
  | .axiomClause c => ⟨[(1, .clause c), (1, .path prev.length)]⟩
  | .add i j => ⟨[(1, .path i), (1, .path j), (1, .path prev.length)]⟩
  | .scale k i => ⟨[(k, .path i), (1, .path prev.length)]⟩
  | .div d i => ⟨[(1, .path i), (d, .path prev.length)]⟩

/-- Every `cpStepCloseCert` has at most `3` terms. -/
theorem cpStepCloseCert_terms_le {n : Nat} (prev : List (CPLineq n)) (s : CPStep n) :
    (cpStepCloseCert prev s).terms.length ≤ 3 := by
  cases s <;> simp [cpStepCloseCert]

private theorem getD_append_self {n : Nat} (prev : List (CPLineq n)) (q : CPLineq n) :
    (prev ++ [q]).getD prev.length (.zero n) = q := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem getD_append_lt {n : Nat} (prev : List (CPLineq n)) (q : CPLineq n)
    {i : Nat} (hi : i < prev.length) :
    (prev ++ [q]).getD i (.zero n) = prev.getD i (.zero n) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem cplineq_scale_one {n : Nat} (l : CPLineq n) : l.scale 1 = l := by
  apply cplineq_ext
  · intro v; exact Int.one_mul _
  · exact Int.one_mul _

private theorem cplineq_add_zero {n : Nat} (l : CPLineq n) : l.add (.zero n) = l := by
  apply cplineq_ext
  · intro v; exact Int.add_zero _
  · exact Int.add_zero _

/-- Validity of `cpStepCloseCert` for any valid `CPStep`. -/
theorem cpStepCloseCert_valid {n : Nat} {cnf : CNF n} {prev : List (CPLineq n)} {s : CPStep n}
    (hs : s.isValid cnf prev = true) :
    (cpStepCloseCert prev s).isValid cnf (prev ++ [negSlab (s.ineq prev)]) = true := by
  have hlen : prev.length < (prev ++ [negSlab (s.ineq prev)]).length := by
    rw [List.length_append, List.length_singleton]; omega
  cases s with
  | axiomNonneg v =>
      dsimp only [cpStepCloseCert, FarkasCert.isValid, FarkasCert.combine, List.all_cons,
        List.all_nil, List.foldr_cons, List.foldr_nil, SPBaseSource.isValid, SPBaseSource.ineq]
      rw [getD_append_self, cplineq_scale_one, cplineq_scale_one, cplineq_add_zero]
      simp only [decide_eq_true hlen, Bool.and_true, Bool.true_and]
      exact add_negSlab_isContradiction (spBoxNonneg v)
  | axiomUpper v =>
      dsimp only [cpStepCloseCert, FarkasCert.isValid, FarkasCert.combine, List.all_cons,
        List.all_nil, List.foldr_cons, List.foldr_nil, SPBaseSource.isValid, SPBaseSource.ineq]
      rw [getD_append_self, cplineq_scale_one, cplineq_scale_one, cplineq_add_zero]
      simp only [decide_eq_true hlen, Bool.and_true, Bool.true_and]
      exact add_negSlab_isContradiction (spBoxUpper v)
  | axiomClause c =>
      dsimp only [CPStep.isValid] at hs
      dsimp only [cpStepCloseCert, FarkasCert.isValid, FarkasCert.combine, List.all_cons,
        List.all_nil, List.foldr_cons, List.foldr_nil, SPBaseSource.isValid, SPBaseSource.ineq]
      rw [getD_append_self, cplineq_scale_one, cplineq_scale_one, cplineq_add_zero]
      simp only [hs, decide_eq_true hlen, Bool.and_true, Bool.true_and]
      exact add_negSlab_isContradiction (clauseToCPLineq c)
  | add i j =>
      simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hs
      have hi' : i < (prev ++ [negSlab ((CPStep.add i j).ineq prev)]).length := by
        rw [List.length_append, List.length_singleton]; omega
      have hj' : j < (prev ++ [negSlab ((CPStep.add i j).ineq prev)]).length := by
        rw [List.length_append, List.length_singleton]; omega
      dsimp only [cpStepCloseCert, FarkasCert.isValid, FarkasCert.combine, List.all_cons,
        List.all_nil, List.foldr_cons, List.foldr_nil, SPBaseSource.isValid, SPBaseSource.ineq]
      rw [getD_append_self, getD_append_lt _ _ hs.1, getD_append_lt _ _ hs.2,
        cplineq_scale_one, cplineq_scale_one, cplineq_scale_one, cplineq_add_zero]
      simp only [decide_eq_true hi', decide_eq_true hj', decide_eq_true hlen,
        Bool.and_true, Bool.true_and]
      dsimp only [CPLineq.isContradiction, CPStep.ineq, CPLineq.add, negSlab]
      rw [Bool.and_eq_true]
      refine ⟨List.all_eq_true.mpr fun v _ => beq_iff_eq.mpr (by omega),
        decide_eq_true (by omega)⟩
  | scale k i =>
      simp only [CPStep.isValid, decide_eq_true_eq] at hs
      have hi' : i < (prev ++ [negSlab ((CPStep.scale k i).ineq prev)]).length := by
        rw [List.length_append, List.length_singleton]; omega
      dsimp only [cpStepCloseCert, FarkasCert.isValid, FarkasCert.combine, List.all_cons,
        List.all_nil, List.foldr_cons, List.foldr_nil, SPBaseSource.isValid, SPBaseSource.ineq]
      rw [getD_append_self, getD_append_lt _ _ hs, cplineq_scale_one, cplineq_add_zero]
      simp only [decide_eq_true hi', decide_eq_true hlen, Bool.and_true, Bool.true_and]
      exact add_negSlab_isContradiction ((prev.getD i (.zero n)).scale k)
  | div d i =>
      simp only [CPStep.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        beq_iff_eq] at hs
      have hi : i < prev.length := hs.1.1
      have hd : 0 < d := hs.1.2
      have hdiv := hs.2
      have hi' : i < (prev ++ [negSlab ((CPStep.div d i).ineq prev)]).length := by
        rw [List.length_append, List.length_singleton]; omega
      dsimp only [cpStepCloseCert, FarkasCert.isValid, FarkasCert.combine, List.all_cons,
        List.all_nil, List.foldr_cons, List.foldr_nil, SPBaseSource.isValid, SPBaseSource.ineq]
      rw [getD_append_self, getD_append_lt _ _ hi, cplineq_scale_one, cplineq_add_zero]
      simp only [decide_eq_true hi', decide_eq_true hlen, Bool.and_true, Bool.true_and]
      dsimp only [CPLineq.isContradiction, CPStep.ineq, CPLineq.add, CPLineq.scale,
        CPLineq.div, negSlab]
      rw [Bool.and_eq_true]
      refine ⟨List.all_eq_true.mpr fun v hv => beq_iff_eq.mpr ?_,
        decide_eq_true (ceilDiv_negSlab_slack (prev.getD i (.zero n)).rhs hd)⟩
      have hmod := hdiv v hv
      have hed := Int.mul_ediv_add_emod ((prev.getD i (.zero n)).coeffs v) (d : Int)
      rw [hmod, Int.add_zero] at hed
      rw [Int.mul_neg, hed]
      omega

/-- Compile a list of `CPStep`s (starting from context `prev`, ending with contradiction at index
`targetIdx`) into a linear-depth spine `StabbingPlanesTree`. -/
def cpStepsToSP {n : Nat} (targetIdx : Nat) :
    List (CPLineq n) → List (CPStep n) → StabbingPlanesTree n
  | _, [] => .leaf ⟨[(1, .path targetIdx)]⟩
  | prev, s :: ss =>
      let q := s.ineq prev
      .branch q (cpStepsToSP targetIdx (prev ++ [q]) ss) (.leaf (cpStepCloseCert prev s))

/-- Exact node count, depth, and Farkas-term bounds for `cpStepsToSP`. -/
theorem cpStepsToSP_metrics {n : Nat} (targetIdx : Nat) :
    ∀ (prev : List (CPLineq n)) (ss : List (CPStep n)),
      (cpStepsToSP targetIdx prev ss).nodeCount = 2 * ss.length + 1 ∧
      (cpStepsToSP targetIdx prev ss).depth = ss.length ∧
      (cpStepsToSP targetIdx prev ss).totalFarkasTerms ≤ 3 * ss.length + 1
  | _, [] => ⟨rfl, rfl, Nat.le_refl 1⟩
  | prev, s :: ss => by
      obtain ⟨hnc, hdp, hft⟩ := cpStepsToSP_metrics targetIdx (prev ++ [s.ineq prev]) ss
      have hct := cpStepCloseCert_terms_le prev s
      dsimp only [cpStepsToSP, StabbingPlanesTree.nodeCount, StabbingPlanesTree.depth,
        StabbingPlanesTree.totalFarkasTerms, List.length_cons]
      refine ⟨by omega, ?_, by omega⟩
      rw [hdp]; omega

/-- Validity of `cpStepsToSP` whenever all `CPStep`s are valid and the final line at `targetIdx`
is a syntactic contradiction. -/
theorem cpStepsToSP_valid {n : Nat} {cnf : CNF n} (targetIdx : Nat) :
    ∀ (prev : List (CPLineq n)) (ss : List (CPStep n)),
      cpStepsValid cnf prev ss = true →
      targetIdx < (cpRun prev ss).length →
      ((cpRun prev ss).getD targetIdx (.zero n)).isContradiction = true →
      (cpStepsToSP targetIdx prev ss).isValid cnf prev = true
  | prev, [], _, hlt, hcon => by
      dsimp only [cpStepsToSP, StabbingPlanesTree.isValid, FarkasCert.isValid,
        FarkasCert.combine, List.all_cons, List.all_nil, List.foldr_cons, List.foldr_nil,
        SPBaseSource.isValid, SPBaseSource.ineq]
      dsimp only [cpRun] at hlt hcon
      rw [cplineq_scale_one, cplineq_add_zero]
      simp only [decide_eq_true hlt, Bool.and_true, hcon]
  | prev, s :: ss, hv, hlt, hcon => by
      simp only [cpStepsValid, Bool.and_eq_true] at hv
      dsimp only [cpRun] at hlt hcon
      dsimp only [cpStepsToSP, StabbingPlanesTree.isValid]
      rw [Bool.and_eq_true]
      exact ⟨cpStepsToSP_valid targetIdx (prev ++ [s.ineq prev]) ss hv.2 hlt hcon,
        cpStepCloseCert_valid hv.1⟩

/-- **Constructive Compilation `CPProof cnf → StabbingPlanesProof cnf`:**
Compiles any `S`-line DAG Cutting Planes refutation into a tree-like Stabbing Planes refutation
of `2 * S + 1` nodes, depth `S`, and `spProofSize ≤ 5 * S + 2`. -/
def cpProofToSP {n : Nat} {cnf : CNF n} (π : CPProof cnf) : StabbingPlanesProof cnf where
  tree := cpStepsToSP (π.steps.length - 1) [] π.steps
  valid := by
    have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
    have hlt : π.steps.length - 1 < (cpRun [] π.steps).length := by
      rw [cpRun_length, List.length_nil, Nat.zero_add]
      exact Nat.sub_lt hpos Nat.one_pos
    exact cpStepsToSP_valid (π.steps.length - 1) [] π.steps π.valid hlt π.last_contra

/-- Exact metric bounds for `cpProofToSP`: `spSize = 2 * π.size + 1`, `spDepth = π.size`, and
`spProofSize ≤ 5 * π.size + 2`. -/
theorem cpProofToSP_metrics {n : Nat} {cnf : CNF n} (π : CPProof cnf) :
    spSize (cpProofToSP π) = 2 * π.size + 1 ∧
    spDepth (cpProofToSP π) = π.size ∧
    spProofSize (cpProofToSP π) ≤ 5 * π.size + 2 := by
  obtain ⟨hnc, hdp, hft⟩ := cpStepsToSP_metrics (π.steps.length - 1) [] π.steps
  refine ⟨hnc, hdp, ?_⟩
  dsimp only [spProofSize, cpProofToSP, StabbingPlanesTree.proofSize, CPProof.size]
  omega

/-- **Theorem (`sp_p_simulates_dagCP` — BFIKPPR 2018):**
Tree-like Stabbing Planes polynomially `p`-simulates full DAG Cutting Planes with linear overhead. -/
theorem sp_p_simulates_dagCP : PSimulates spSystem cuttingPlanesSystem := by
  refine ⟨5, 1, fun {n cnf} π => ⟨cpProofToSP π, ?_⟩⟩
  have h := (cpProofToSP_metrics π).2.2
  show spProofSize (cpProofToSP π) ≤ 5 * (π.size + cnfSize cnf + n + 2) ^ 1
  rw [Nat.pow_one]
  omega

/-- **Theorem (`sp_p_simulates_dagRes`):**
Tree-like Stabbing Planes polynomially `p`-simulates general DAG Resolution. -/
theorem sp_p_simulates_dagRes : PSimulates spSystem dagResSystem := by
  refine ⟨60, 2, fun {n cnf} π => ?_⟩
  obtain ⟨π_cp, hcp⟩ := cp_p_simulates_dagRes π
  refine ⟨cpProofToSP π_cp, ?_⟩
  have hsp := (cpProofToSP_metrics π_cp).2.2
  let Z := π.size + cnfSize cnf + n + 2
  change spProofSize (cpProofToSP π_cp) ≤ 60 * Z ^ 2
  have hZ1 : 1 ≤ Z := by dsimp only [Z]; omega
  have hn_le : n ≤ Z := by dsimp only [Z]; omega
  have hpi_le : π.size ≤ Z := by dsimp only [Z]; omega
  have hmul : (6 * n + 2) * π.size ≤ (8 * Z) * Z :=
    Nat.mul_le_mul (by omega) hpi_le
  have hmul2 : (8 * Z) * Z = 8 * Z ^ 2 := by
    rw [Nat.pow_two, Nat.mul_assoc]
  have h1 : 1 ≤ Z ^ 2 := Nat.pow_pos hZ1
  omega

/-! ## Section 3: Tree-Like `R(CP)` & Exact Equivalence `SP ≡_p Tree-Like R(CP)` -/

/-- A disjunction (clause) of integer linear inequalities in Krajíček's `R(CP)` calculus. -/
abbrev CPClause (n : Nat) := List (CPLineq n)

/-- Evaluate a `CPClause n` under Boolean assignment `a` (true iff at least one inequality holds). -/
def CPClause.eval {n : Nat} (Γ : CPClause n) (a : Assignment n) : Bool :=
  Γ.any (fun l => l.eval a)

/-- `CPClause.eval` holds iff some member inequality evaluates to `true`. -/
theorem CPClause.eval_eq_true_iff {n : Nat} (Γ : CPClause n) (a : Assignment n) :
    Γ.eval a = true ↔ ∃ l ∈ Γ, l.eval a = true := by
  dsimp only [CPClause.eval]
  exact List.any_eq_true

/-- Decidable list-equality check on `CPClause n`. -/
def cpClauseBeq {n : Nat} : CPClause n → CPClause n → Bool
  | [], [] => true
  | l₁ :: Γ₁, l₂ :: Γ₂ => cplineqBeq l₁ l₂ && cpClauseBeq Γ₁ Γ₂
  | _, _ => false

/-- `cpClauseBeq` reflects propositional equality on `CPClause n`. -/
theorem cpClauseBeq_iff {n : Nat} :
    ∀ (Γ₁ Γ₂ : CPClause n), cpClauseBeq Γ₁ Γ₂ = true ↔ Γ₁ = Γ₂
  | [], [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | [], _ :: _ => by constructor <;> intro h <;> cases h
  | _ :: _, [] => by constructor <;> intro h <;> cases h
  | l₁ :: Γ₁, l₂ :: Γ₂ => by
      dsimp only [cpClauseBeq]
      rw [Bool.and_eq_true, cplineqBeq_iff, cpClauseBeq_iff]
      exact ⟨fun ⟨h1, h2⟩ => by rw [h1, h2], fun h => by cases h; exact ⟨rfl, rfl⟩⟩

/-- Decidable membership check for a `CPLineq n` inside a `CPClause n`. -/
def cpClauseMem {n : Nat} (l : CPLineq n) (Γ : CPClause n) : Bool :=
  Γ.any (fun l' => cplineqBeq l l')

/-- `cpClauseMem l Γ = true` holds iff `l ∈ Γ`. -/
theorem cpClauseMem_iff {n : Nat} (l : CPLineq n) (Γ : CPClause n) :
    cpClauseMem l Γ = true ↔ l ∈ Γ := by
  dsimp only [cpClauseMem]
  rw [List.any_eq_true]
  exact ⟨fun ⟨l', hl', heq⟩ => (cplineqBeq_eq heq) ▸ hl',
    fun hl => ⟨l, hl, cplineqBeq_refl l⟩⟩

/-- Tree-like `R(CP)` (Krajíček's disjunctive Cutting Planes calculus) derivation tree. -/
inductive TreeRCPTree (n : Nat) where
  | axClause (c : Clause n)
  | axNonneg (v : Fin n)
  | axUpper (v : Fin n)
  | axSplit (q : CPLineq n)
  | weaken (target : CPClause n) (sub : TreeRCPTree n)
  | elimContra (l : CPLineq n) (Γ : CPClause n) (sub : TreeRCPTree n)
  | add (l₁ l₂ : CPLineq n) (Γ₁ Γ₂ : CPClause n) (t₁ t₂ : TreeRCPTree n)
  | scale (k : Nat) (l : CPLineq n) (Γ : CPClause n) (sub : TreeRCPTree n)
  | div (d : Nat) (l : CPLineq n) (Γ : CPClause n) (sub : TreeRCPTree n)
  | cut (q : CPLineq n) (Γ₁ Γ₂ : CPClause n) (t₁ t₂ : TreeRCPTree n)

/-- Conclusion `CPClause` derived at the root of a `TreeRCPTree`. -/
def TreeRCPTree.clause {n : Nat} : TreeRCPTree n → CPClause n
  | .axClause c => [clauseToCPLineq c]
  | .axNonneg v => [spBoxNonneg v]
  | .axUpper v => [spBoxUpper v]
  | .axSplit q => [q, negSlab q]
  | .weaken target _ => target
  | .elimContra _ Γ _ => Γ
  | .add l₁ l₂ Γ₁ Γ₂ _ _ => (l₁.add l₂) :: (Γ₁ ++ Γ₂)
  | .scale k l Γ _ => (l.scale k) :: Γ
  | .div d l Γ _ => (l.div d) :: Γ
  | .cut _ Γ₁ Γ₂ _ _ => Γ₁ ++ Γ₂

/-- Check local rule validity recursively across a `TreeRCPTree`. -/
def TreeRCPTree.isValid {n : Nat} (cnf : CNF n) : TreeRCPTree n → Bool
  | .axClause c => decide (c ∈ cnf)
  | .axNonneg _ => true
  | .axUpper _ => true
  | .axSplit _ => true
  | .weaken target sub =>
      sub.isValid cnf && sub.clause.all (fun l => cpClauseMem l target)
  | .elimContra l Γ sub =>
      sub.isValid cnf && cpClauseBeq sub.clause (l :: Γ) && l.isContradiction
  | .add l₁ l₂ Γ₁ Γ₂ t₁ t₂ =>
      t₁.isValid cnf && t₂.isValid cnf &&
      cpClauseBeq t₁.clause (l₁ :: Γ₁) && cpClauseBeq t₂.clause (l₂ :: Γ₂)
  | .scale _ l Γ sub =>
      sub.isValid cnf && cpClauseBeq sub.clause (l :: Γ)
  | .div d l Γ sub =>
      sub.isValid cnf && cpClauseBeq sub.clause (l :: Γ) &&
      decide (0 < d) && (List.finRange n).all (fun v => l.coeffs v % (d : Int) == 0)
  | .cut q Γ₁ Γ₂ t₁ t₂ =>
      t₁.isValid cnf && t₂.isValid cnf &&
      cpClauseBeq t₁.clause (q :: Γ₁) && cpClauseBeq t₂.clause (negSlab q :: Γ₂)

/-- Node count of a `TreeRCPTree`. -/
def TreeRCPTree.size {n : Nat} : TreeRCPTree n → Nat
  | .axClause _ => 1
  | .axNonneg _ => 1
  | .axUpper _ => 1
  | .axSplit _ => 1
  | .weaken _ sub => 1 + sub.size
  | .elimContra _ _ sub => 1 + sub.size
  | .add _ _ _ _ t₁ t₂ => 1 + t₁.size + t₂.size
  | .scale _ _ _ sub => 1 + sub.size
  | .div _ _ _ sub => 1 + sub.size
  | .cut _ _ _ t₁ t₂ => 1 + t₁.size + t₂.size

/-- Height (depth) of a `TreeRCPTree`. -/
def TreeRCPTree.depth {n : Nat} : TreeRCPTree n → Nat
  | .axClause _ => 0
  | .axNonneg _ => 0
  | .axUpper _ => 0
  | .axSplit _ => 0
  | .weaken _ sub => 1 + sub.depth
  | .elimContra _ _ sub => 1 + sub.depth
  | .add _ _ _ _ t₁ t₂ => 1 + max t₁.depth t₂.depth
  | .scale _ _ _ sub => 1 + sub.depth
  | .div _ _ _ sub => 1 + sub.depth
  | .cut _ _ _ t₁ t₂ => 1 + max t₁.depth t₂.depth

/-- A complete Tree-Like `R(CP)` refutation deriving the empty clause `[]`. -/
structure TreeRCPProof {n : Nat} (cnf : CNF n) where
  tree : TreeRCPTree n
  valid : tree.isValid cnf = true
  root_nil : tree.clause = []

/-- Proof size of a `TreeRCPProof`. -/
def TreeRCPProof.size {n : Nat} {cnf : CNF n} (π : TreeRCPProof cnf) : Nat :=
  π.tree.size

/-- Soundness of every `TreeRCPTree`: any satisfying assignment of `cnf` satisfies `t.clause`. -/
theorem TreeRCPTree.sound {n : Nat} {cnf : CNF n} :
    ∀ (t : TreeRCPTree n), t.isValid cnf = true →
      ∀ a : Assignment n, cnf.eval a = true → t.clause.eval a = true
  | .axClause c, hv, a, hcnf => by
      have hc : c ∈ cnf := of_decide_eq_true hv
      have hce := (CNF.eval_eq_true_iff cnf a).mp hcnf c hc
      exact (CPClause.eval_eq_true_iff _ a).mpr
        ⟨clauseToCPLineq c, List.mem_cons_self, clauseToCPLineq_sound c a hce⟩
  | .axNonneg v, _, a, _ =>
      (CPClause.eval_eq_true_iff _ a).mpr ⟨spBoxNonneg v, List.mem_cons_self, spBoxNonneg_eval v a⟩
  | .axUpper v, _, a, _ =>
      (CPClause.eval_eq_true_iff _ a).mpr ⟨spBoxUpper v, List.mem_cons_self, spBoxUpper_eval v a⟩
  | .axSplit q, _, a, _ => by
      rw [CPClause.eval_eq_true_iff]
      rcases eval_or_negSlab q a with hq | hnq
      · exact ⟨q, List.mem_cons_self, hq⟩
      · exact ⟨negSlab q, List.mem_cons_of_mem _ List.mem_cons_self, hnq⟩
  | .weaken target sub, hv, a, hcnf => by
      simp only [TreeRCPTree.isValid, Bool.and_eq_true, List.all_eq_true] at hv
      obtain ⟨l, hl, hle⟩ := (CPClause.eval_eq_true_iff _ a).mp (sub.sound hv.1 a hcnf)
      exact (CPClause.eval_eq_true_iff _ a).mpr ⟨l, (cpClauseMem_iff l target).mp (hv.2 l hl), hle⟩
  | .elimContra l Γ sub, hv, a, hcnf => by
      simp only [TreeRCPTree.isValid, Bool.and_eq_true] at hv
      have heq := (cpClauseBeq_iff _ _).mp hv.1.2
      have hsub := sub.sound hv.1.1 a hcnf
      rw [heq] at hsub
      obtain ⟨x, hx, hxe⟩ := (CPClause.eval_eq_true_iff _ a).mp hsub
      rcases List.mem_cons.mp hx with rfl | hx'
      · rw [CPLineq.isContradiction_unsat hv.2 a] at hxe; cases hxe
      · exact (CPClause.eval_eq_true_iff _ a).mpr ⟨x, hx', hxe⟩
  | .add l₁ l₂ Γ₁ Γ₂ t₁ t₂, hv, a, hcnf => by
      simp only [TreeRCPTree.isValid, Bool.and_eq_true] at hv
      have heq1 := (cpClauseBeq_iff _ _).mp hv.1.2
      have heq2 := (cpClauseBeq_iff _ _).mp hv.2
      have h1 := t₁.sound hv.1.1.1 a hcnf; rw [heq1] at h1
      have h2 := t₂.sound hv.1.1.2 a hcnf; rw [heq2] at h2
      obtain ⟨x₁, hx₁, hx₁e⟩ := (CPClause.eval_eq_true_iff _ a).mp h1
      obtain ⟨x₂, hx₂, hx₂e⟩ := (CPClause.eval_eq_true_iff _ a).mp h2
      rw [CPClause.eval_eq_true_iff]
      rcases List.mem_cons.mp hx₁ with rfl | hx₁'
      · rcases List.mem_cons.mp hx₂ with rfl | hx₂'
        · exact ⟨x₁.add x₂, List.mem_cons_self, CPLineq.add_sound hx₁e hx₂e⟩
        · exact ⟨x₂, List.mem_cons_of_mem _ (List.mem_append_right _ hx₂'), hx₂e⟩
      · exact ⟨x₁, List.mem_cons_of_mem _ (List.mem_append_left _ hx₁'), hx₁e⟩
  | .scale k l Γ sub, hv, a, hcnf => by
      simp only [TreeRCPTree.isValid, Bool.and_eq_true] at hv
      have heq := (cpClauseBeq_iff _ _).mp hv.2
      have hsub := sub.sound hv.1 a hcnf; rw [heq] at hsub
      obtain ⟨x, hx, hxe⟩ := (CPClause.eval_eq_true_iff _ a).mp hsub
      rw [CPClause.eval_eq_true_iff]
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨x.scale k, List.mem_cons_self, CPLineq.scale_sound k hxe⟩
      · exact ⟨x, List.mem_cons_of_mem _ hx', hxe⟩
  | .div d l Γ sub, hv, a, hcnf => by
      simp only [TreeRCPTree.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        beq_iff_eq] at hv
      have heq := (cpClauseBeq_iff _ _).mp hv.1.1.2
      have hsub := sub.sound hv.1.1.1 a hcnf; rw [heq] at hsub
      obtain ⟨x, hx, hxe⟩ := (CPClause.eval_eq_true_iff _ a).mp hsub
      rw [CPClause.eval_eq_true_iff]
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨x.div d, List.mem_cons_self, CPLineq.div_sound hv.1.2 hv.2 hxe⟩
      · exact ⟨x, List.mem_cons_of_mem _ hx', hxe⟩
  | .cut q Γ₁ Γ₂ t₁ t₂, hv, a, hcnf => by
      simp only [TreeRCPTree.isValid, Bool.and_eq_true] at hv
      have heq1 := (cpClauseBeq_iff _ _).mp hv.1.2
      have heq2 := (cpClauseBeq_iff _ _).mp hv.2
      have h1 := t₁.sound hv.1.1.1 a hcnf; rw [heq1] at h1
      have h2 := t₂.sound hv.1.1.2 a hcnf; rw [heq2] at h2
      obtain ⟨x₁, hx₁, hx₁e⟩ := (CPClause.eval_eq_true_iff _ a).mp h1
      obtain ⟨x₂, hx₂, hx₂e⟩ := (CPClause.eval_eq_true_iff _ a).mp h2
      rw [CPClause.eval_eq_true_iff]
      rcases List.mem_cons.mp hx₁ with rfl | hx₁'
      · rcases List.mem_cons.mp hx₂ with rfl | hx₂'
        · have hcon := CPLineq.add_sound hx₁e hx₂e
          have hf := CPLineq.isContradiction_unsat (add_negSlab_isContradiction x₁) a
          rw [hcon] at hf; cases hf
        · exact ⟨x₂, List.mem_append_right _ hx₂', hx₂e⟩
      · exact ⟨x₁, List.mem_append_left _ hx₁', hx₁e⟩

/-- Unconditional integer soundness of Tree-Like `R(CP)` (`[propext, Quot.sound]`). -/
theorem treeRCP_sound {n : Nat} {cnf : CNF n} (π : TreeRCPProof cnf) :
    cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      have h := π.tree.sound π.valid a ha
      rw [π.root_nil] at h
      cases h

/-- Tree-Like `R(CP)` packaged as a `CNFProofSystem`. -/
def treeRCPSystem : CNFProofSystem where
  Proof := fun cnf => TreeRCPProof cnf
  size := fun π => π.size
  sound := fun π => treeRCP_sound π

/-! ### Direction 1: `SP → Tree-Like R(CP)` -/

/-- Compile a single weighted Farkas source `(w, src)` into a `TreeRCPTree` deriving
`[(src.ineq ctx).scale w]` (for box/clause sources) or `[(ctx[idx]).scale w, (ctx[idx]).negSlab]`
(for path sources). -/
def farkasTermToRCP {n : Nat} (ctx : List (CPLineq n)) (w : Nat) (src : SPBaseSource n) :
    TreeRCPTree n :=
  match src with
  | .boxNonneg v => .scale w (spBoxNonneg v) [] (.axNonneg v)
  | .boxUpper v => .scale w (spBoxUpper v) [] (.axUpper v)
  | .clause c => .scale w (clauseToCPLineq c) [] (.axClause c)
  | .path idx =>
      let l := ctx.getD idx (.zero n)
      .scale w l [negSlab l] (.axSplit l)

/-- Tail clause (negated path inequalities) carried by `farkasTermToRCP`. -/
def farkasTermSide {n : Nat} (ctx : List (CPLineq n)) : SPBaseSource n → CPClause n
  | .boxNonneg _ => []
  | .boxUpper _ => []
  | .clause _ => []
  | .path idx => [negSlab (ctx.getD idx (.zero n))]

/-- Exact conclusion, size (`= 2`), and validity of `farkasTermToRCP`. -/
theorem farkasTermToRCP_spec {n : Nat} {cnf : CNF n} (ctx : List (CPLineq n))
    (w : Nat) (src : SPBaseSource n) (hv : src.isValid cnf ctx = true) :
    (farkasTermToRCP ctx w src).clause =
      ((src.ineq ctx).scale w) :: farkasTermSide ctx src ∧
    (farkasTermToRCP ctx w src).isValid cnf = true ∧
    (farkasTermToRCP ctx w src).size = 2 ∧
    ∀ l ∈ farkasTermSide ctx src, l ∈ ctx.map negSlab := by
  cases src with
  | boxNonneg v =>
      refine ⟨rfl, ?_, rfl, fun _ h => by cases h⟩
      simp only [farkasTermToRCP, TreeRCPTree.isValid, TreeRCPTree.clause, cpClauseBeq,
        cplineqBeq_refl, Bool.and_self]
  | boxUpper v =>
      refine ⟨rfl, ?_, rfl, fun _ h => by cases h⟩
      simp only [farkasTermToRCP, TreeRCPTree.isValid, TreeRCPTree.clause, cpClauseBeq,
        cplineqBeq_refl, Bool.and_self]
  | clause c =>
      refine ⟨rfl, ?_, rfl, fun _ h => by cases h⟩
      simp only [farkasTermToRCP, TreeRCPTree.isValid, TreeRCPTree.clause, cpClauseBeq,
        cplineqBeq_refl, Bool.and_true]
      exact hv
  | path idx =>
      have hlt : idx < ctx.length := of_decide_eq_true hv
      refine ⟨rfl, ?_, rfl, ?_⟩
      · simp only [farkasTermToRCP, TreeRCPTree.isValid, TreeRCPTree.clause, cpClauseBeq,
          cplineqBeq_refl, Bool.and_self]
      · intro l hl
        rw [farkasTermSide, List.mem_singleton] at hl
        subst hl
        apply List.mem_map_of_mem
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact List.getElem_mem hlt

/-- Fold a non-empty list of Farkas terms into a `TreeRCPTree` deriving
`(combine terms) :: sideClause`, where every member of `sideClause` lies in `ctx.map negSlab`. -/
def farkasTermsToRCPAux {n : Nat} (ctx : List (CPLineq n)) :
    List (Nat × SPBaseSource n) → TreeRCPTree n × CPClause n
  | [] => (.axSplit (.zero n), [negSlab (.zero n)])
  | [(w, src)] => (farkasTermToRCP ctx w src, farkasTermSide ctx src)
  | (w, src) :: rest =>
      let tHead := farkasTermToRCP ctx w src
      let sHead := farkasTermSide ctx src
      let (tRest, sRest) := farkasTermsToRCPAux ctx rest
      let lHead := (src.ineq ctx).scale w
      let lRest := FarkasCert.combine ctx ⟨rest⟩
      (.add lHead lRest sHead sRest tHead tRest, sHead ++ sRest)

private theorem cplineq_combine_singleton {n : Nat} (ctx : List (CPLineq n))
    (w : Nat) (src : SPBaseSource n) :
    FarkasCert.combine ctx ⟨[(w, src)]⟩ = (src.ineq ctx).scale w := by
  dsimp only [FarkasCert.combine, List.foldr_cons, List.foldr_nil]
  exact cplineq_add_zero _

/-- Specification of `farkasTermsToRCPAux` on any non-empty valid list of Farkas terms. -/
theorem farkasTermsToRCPAux_spec {n : Nat} {cnf : CNF n} (ctx : List (CPLineq n)) :
    ∀ (terms : List (Nat × SPBaseSource n)),
      terms ≠ [] →
      terms.all (fun p => p.2.isValid cnf ctx) = true →
      let res := farkasTermsToRCPAux ctx terms
      res.1.clause = FarkasCert.combine ctx ⟨terms⟩ :: res.2 ∧
      res.1.isValid cnf = true ∧
      res.1.size ≤ 3 * terms.length ∧
      ∀ l ∈ res.2, l ∈ ctx.map negSlab
  | [], hne, _ => absurd rfl hne
  | [(w, src)], _, hv => by
      simp only [List.all_cons, List.all_nil, Bool.and_true] at hv
      obtain ⟨hcl, hval, hsz, hmem⟩ := farkasTermToRCP_spec ctx w src hv
      dsimp only [farkasTermsToRCPAux]
      rw [cplineq_combine_singleton]
      exact ⟨hcl, hval, by simp only [hsz, List.length_singleton]; omega, hmem⟩
  | (w, src) :: p :: rest, _, hv => by
      simp only [List.all_cons, Bool.and_eq_true] at hv
      obtain ⟨hcl1, hval1, hsz1, hmem1⟩ := farkasTermToRCP_spec ctx w src hv.1
      have hrest_v : (p :: rest).all (fun x => x.2.isValid cnf ctx) = true := by
        simp only [List.all_cons, Bool.and_eq_true]; exact hv.2
      obtain ⟨hcl2, hval2, hsz2, hmem2⟩ :=
        farkasTermsToRCPAux_spec ctx (p :: rest) (List.cons_ne_nil _ _) hrest_v
      dsimp only [farkasTermsToRCPAux]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rfl
      · dsimp only [TreeRCPTree.isValid]
        rw [hval1, hval2, (cpClauseBeq_iff _ _).mpr hcl1, (cpClauseBeq_iff _ _).mpr hcl2]
        rfl
      · dsimp only [TreeRCPTree.size, List.length_cons] at hsz2 ⊢
        omega
      · intro l hl
        rcases List.mem_append.mp hl with h1 | h2
        · exact hmem1 l h1
        · exact hmem2 l h2

/-- Compile a valid leaf `FarkasCert` at context `ctx` into a `TreeRCPTree` deriving
`ctx.map negSlab`. -/
def farkasLeafToRCP {n : Nat} (ctx : List (CPLineq n)) (cert : FarkasCert n) : TreeRCPTree n :=
  let (tComb, sComb) := farkasTermsToRCPAux ctx cert.terms
  let tElim := TreeRCPTree.elimContra (cert.combine ctx) sComb tComb
  TreeRCPTree.weaken (ctx.map negSlab) tElim

private theorem cplineq_zero_not_contra (n : Nat) :
    (CPLineq.zero n).isContradiction = false := by
  dsimp only [CPLineq.isContradiction, CPLineq.zero]
  rw [Bool.and_eq_false_iff]
  exact Or.inr (decide_eq_false (by omega))

/-- Specification of `farkasLeafToRCP`: derives `ctx.map negSlab` in size `≤ 3 * terms + 2`. -/
theorem farkasLeafToRCP_spec {n : Nat} {cnf : CNF n} (ctx : List (CPLineq n)) (cert : FarkasCert n)
    (hv : cert.isValid cnf ctx = true) :
    (farkasLeafToRCP ctx cert).clause = ctx.map negSlab ∧
    (farkasLeafToRCP ctx cert).isValid cnf = true ∧
    (farkasLeafToRCP ctx cert).size ≤ 3 * cert.terms.length + 2 := by
  dsimp only [FarkasCert.isValid] at hv
  simp only [Bool.and_eq_true] at hv
  have hne : cert.terms ≠ [] := by
    intro hem
    have hc := hv.2
    dsimp only [FarkasCert.combine] at hc
    rw [hem, List.foldr_nil, cplineq_zero_not_contra] at hc
    cases hc
  cases cert with
  | mk terms =>
      obtain ⟨hcl, hval, hsz, hmem⟩ := farkasTermsToRCPAux_spec ctx terms hne hv.1
      dsimp only [farkasLeafToRCP]
      refine ⟨rfl, ?_, ?_⟩
      · have h1 : (TreeRCPTree.elimContra (FarkasCert.combine ctx ⟨terms⟩)
            (farkasTermsToRCPAux ctx terms).2 (farkasTermsToRCPAux ctx terms).1).isValid cnf = true := by
          dsimp only [TreeRCPTree.isValid]
          rw [hval, (cpClauseBeq_iff _ _).mpr hcl, hv.2]
          rfl
        have h2 : (farkasTermsToRCPAux ctx terms).2.all
            (fun l => cpClauseMem l (ctx.map negSlab)) = true :=
          List.all_eq_true.mpr fun l hl => (cpClauseMem_iff l _).mpr (hmem l hl)
        dsimp only [TreeRCPTree.isValid, TreeRCPTree.clause]
        exact Bool.and_eq_true _ _ |>.mpr ⟨h1, h2⟩
      · dsimp only [TreeRCPTree.size]
        omega

/-- Compile an entire `StabbingPlanesTree` at context `ctx` into a `TreeRCPTree` deriving
`ctx.map negSlab`. -/
def spTreeToRCP {n : Nat} (ctx : List (CPLineq n)) : StabbingPlanesTree n → TreeRCPTree n
  | .leaf cert => farkasLeafToRCP ctx cert
  | .branch q l r =>
      let Γ := ctx.map negSlab
      let tL := TreeRCPTree.weaken (negSlab q :: Γ) (spTreeToRCP (ctx ++ [q]) l)
      let tR := TreeRCPTree.weaken (q :: Γ) (spTreeToRCP (ctx ++ [negSlab q]) r)
      let tCut := TreeRCPTree.cut q Γ Γ tR tL
      TreeRCPTree.weaken Γ tCut

/-- Specification of `spTreeToRCP`: valid, derives `ctx.map negSlab`, and
`size ≤ 4 * t.proofSize`. -/
theorem spTreeToRCP_spec {n : Nat} {cnf : CNF n} :
    ∀ (t : StabbingPlanesTree n) (ctx : List (CPLineq n)),
      t.isValid cnf ctx = true →
      (spTreeToRCP ctx t).clause = ctx.map negSlab ∧
      (spTreeToRCP ctx t).isValid cnf = true ∧
      (spTreeToRCP ctx t).size ≤ 4 * t.proofSize
  | .leaf cert, ctx, hv => by
      obtain ⟨hcl, hval, hsz⟩ := farkasLeafToRCP_spec ctx cert hv
      refine ⟨hcl, hval, ?_⟩
      dsimp only [spTreeToRCP, StabbingPlanesTree.proofSize, StabbingPlanesTree.nodeCount,
        StabbingPlanesTree.totalFarkasTerms]
      omega
  | .branch q l r, ctx, hv => by
      simp only [StabbingPlanesTree.isValid, Bool.and_eq_true] at hv
      obtain ⟨hclL, hvalL, hszL⟩ := spTreeToRCP_spec l (ctx ++ [q]) hv.1
      obtain ⟨hclR, hvalR, hszR⟩ := spTreeToRCP_spec r (ctx ++ [negSlab q]) hv.2
      dsimp only [spTreeToRCP]
      refine ⟨rfl, ?_, ?_⟩
      · have hwL : (TreeRCPTree.weaken (negSlab q :: ctx.map negSlab)
            (spTreeToRCP (ctx ++ [q]) l)).isValid cnf = true := by
          dsimp only [TreeRCPTree.isValid]
          rw [hvalL, hclL, List.map_append, List.map_singleton, Bool.true_and, List.all_eq_true]
          intro x hx
          apply (cpClauseMem_iff x _).mpr
          rcases List.mem_append.mp hx with hx' | hx'
          · exact List.mem_cons_of_mem _ hx'
          · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self
        have hwR : (TreeRCPTree.weaken (q :: ctx.map negSlab)
            (spTreeToRCP (ctx ++ [negSlab q]) r)).isValid cnf = true := by
          dsimp only [TreeRCPTree.isValid]
          rw [hvalR, hclR, List.map_append, List.map_singleton, negSlab_negSlab, Bool.true_and,
            List.all_eq_true]
          intro x hx
          apply (cpClauseMem_iff x _).mpr
          rcases List.mem_append.mp hx with hx' | hx'
          · exact List.mem_cons_of_mem _ hx'
          · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self
        have hcut : (TreeRCPTree.cut q (ctx.map negSlab) (ctx.map negSlab)
            (TreeRCPTree.weaken (q :: ctx.map negSlab) (spTreeToRCP (ctx ++ [negSlab q]) r))
            (TreeRCPTree.weaken (negSlab q :: ctx.map negSlab)
              (spTreeToRCP (ctx ++ [q]) l))).isValid cnf = true := by
          change ((TreeRCPTree.weaken (q :: ctx.map negSlab)
              (spTreeToRCP (ctx ++ [negSlab q]) r)).isValid cnf &&
            (TreeRCPTree.weaken (negSlab q :: ctx.map negSlab)
              (spTreeToRCP (ctx ++ [q]) l)).isValid cnf &&
            cpClauseBeq (q :: ctx.map negSlab) (q :: ctx.map negSlab) &&
            cpClauseBeq (negSlab q :: ctx.map negSlab) (negSlab q :: ctx.map negSlab)) = true
          rw [hwR, hwL, (cpClauseBeq_iff _ _).mpr rfl, (cpClauseBeq_iff _ _).mpr rfl]
          rfl
        have hwCut : (ctx.map negSlab ++ ctx.map negSlab).all
            (fun x => cpClauseMem x (ctx.map negSlab)) = true :=
          List.all_eq_true.mpr fun x hx => (cpClauseMem_iff x _).mpr
            (by rcases List.mem_append.mp hx with hx' | hx' <;> exact hx')
        dsimp only [TreeRCPTree.isValid, TreeRCPTree.clause]
        exact (Bool.and_eq_true _ _).mpr ⟨hcut, hwCut⟩
      · dsimp only [TreeRCPTree.size, StabbingPlanesTree.proofSize, StabbingPlanesTree.nodeCount,
          StabbingPlanesTree.totalFarkasTerms] at hszL hszR ⊢
        omega

/-- Constructive compilation `StabbingPlanesProof cnf → TreeRCPProof cnf`. -/
def spToTreeRCP {n : Nat} {cnf : CNF n} (π : StabbingPlanesProof cnf) : TreeRCPProof cnf where
  tree := spTreeToRCP [] π.tree
  valid := (spTreeToRCP_spec π.tree [] π.valid).2.1
  root_nil := (spTreeToRCP_spec π.tree [] π.valid).1

/-- Linear size bound for `spToTreeRCP`: `(spToTreeRCP π).size ≤ 4 * spProofSize π`. -/
theorem spToTreeRCP_size_le {n : Nat} {cnf : CNF n} (π : StabbingPlanesProof cnf) :
    (spToTreeRCP π).size ≤ 4 * spProofSize π :=
  (spTreeToRCP_spec π.tree [] π.valid).2.2

/-! ### Direction 2: `Tree-Like R(CP) → SP` -/

/-- Find the first index `idx` of inequality `target` inside `ctx` (returning `ctx.length` if absent). -/
def findIneqIdx {n : Nat} (target : CPLineq n) : List (CPLineq n) → Nat
  | [] => 0
  | x :: xs => if cplineqBeq x target then 0 else findIneqIdx target xs + 1

/-- If `target ∈ ctx`, `findIneqIdx target ctx < ctx.length` and `ctx.getD (findIneqIdx target ctx) = target`. -/
theorem findIneqIdx_spec {n : Nat} (target : CPLineq n) :
    ∀ (ctx : List (CPLineq n)), target ∈ ctx →
      findIneqIdx target ctx < ctx.length ∧
      ctx.getD (findIneqIdx target ctx) (.zero n) = target
  | [], h => by cases h
  | x :: xs, h => by
      dsimp only [findIneqIdx]
      cases hbeq : cplineqBeq x target with
      | true =>
          simp only [↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
            Option.getD_some]
          exact ⟨Nat.zero_lt_succ _, cplineqBeq_eq hbeq⟩
      | false =>
          rcases List.mem_cons.mp h with rfl | hxs
          · rw [cplineqBeq_refl] at hbeq; cases hbeq
          · obtain ⟨hlt, hget⟩ := findIneqIdx_spec target xs hxs
            simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons,
              List.getD_eq_getElem?_getD, List.getElem?_cons_succ] at hget ⊢
            exact ⟨Nat.succ_lt_succ hlt, hget⟩

/-- Context-coverage invariant for `treeRCPToSP`: every disjunct `l ∈ Γ` has its integer complement
`negSlab l` already present in `ctx`. -/
def CtxCoversNeg {n : Nat} (ctx : List (CPLineq n)) (Γ : CPClause n) : Prop :=
  ∀ l ∈ Γ, negSlab l ∈ ctx

/-- Compile a `TreeRCPTree` (deriving `Γ`) into a `StabbingPlanesTree` refuting any context `ctx`
containing `negSlab l` for every `l ∈ Γ`. -/
def treeRCPToSP {n : Nat} (ctx : List (CPLineq n)) : TreeRCPTree n → StabbingPlanesTree n
  | .axClause c =>
      .leaf ⟨[(1, .clause c), (1, .path (findIneqIdx (negSlab (clauseToCPLineq c)) ctx))]⟩
  | .axNonneg v =>
      .leaf ⟨[(1, .boxNonneg v), (1, .path (findIneqIdx (negSlab (spBoxNonneg v)) ctx))]⟩
  | .axUpper v =>
      .leaf ⟨[(1, .boxUpper v), (1, .path (findIneqIdx (negSlab (spBoxUpper v)) ctx))]⟩
  | .axSplit q =>
      .leaf ⟨[(1, .path (findIneqIdx (negSlab q) ctx)), (1, .path (findIneqIdx q ctx))]⟩
  | .weaken _ sub => treeRCPToSP ctx sub
  | .elimContra l _ sub =>
      .branch l
        (.leaf ⟨[(1, .path ctx.length)]⟩)
        (treeRCPToSP (ctx ++ [negSlab l]) sub)
  | .add l₁ l₂ _ _ t₁ t₂ =>
      let idxSum := findIneqIdx (negSlab (l₁.add l₂)) ctx
      .branch l₁
        (.branch l₂
          (.leaf ⟨[(1, .path ctx.length), (1, .path (ctx.length + 1)), (1, .path idxSum)]⟩)
          (treeRCPToSP (ctx ++ [l₁] ++ [negSlab l₂]) t₂))
        (treeRCPToSP (ctx ++ [negSlab l₁]) t₁)
  | .scale k l _ sub =>
      let idxSc := findIneqIdx (negSlab (l.scale k)) ctx
      .branch l
        (.leaf ⟨[(k, .path ctx.length), (1, .path idxSc)]⟩)
        (treeRCPToSP (ctx ++ [negSlab l]) sub)
  | .div d l _ sub =>
      let idxDv := findIneqIdx (negSlab (l.div d)) ctx
      .branch l
        (.leaf ⟨[(1, .path ctx.length), (d, .path idxDv)]⟩)
        (treeRCPToSP (ctx ++ [negSlab l]) sub)
  | .cut q _ _ t₁ t₂ =>
      .branch q
        (treeRCPToSP (ctx ++ [q]) t₂)
        (treeRCPToSP (ctx ++ [negSlab q]) t₁)

private theorem getD_append_two_0 {n : Nat} (ctx : List (CPLineq n)) (a b : CPLineq n) :
    (ctx ++ [a] ++ [b]).getD ctx.length (.zero n) = a := by
  have hlt : ctx.length < (ctx ++ [a]).length := by
    rw [List.length_append, List.length_singleton]; omega
  rw [getD_append_lt _ _ hlt, getD_append_self]

private theorem getD_append_two_1 {n : Nat} (ctx : List (CPLineq n)) (a b : CPLineq n) :
    (ctx ++ [a] ++ [b]).getD (ctx.length + 1) (.zero n) = b := by
  have hlen : (ctx ++ [a]).length = ctx.length + 1 := by
    rw [List.length_append, List.length_singleton]
  rw [← hlen, getD_append_self]

private theorem getD_append_two_lt {n : Nat} (ctx : List (CPLineq n)) (a b : CPLineq n)
    {i : Nat} (hi : i < ctx.length) :
    (ctx ++ [a] ++ [b]).getD i (.zero n) = ctx.getD i (.zero n) := by
  have hi1 : i < (ctx ++ [a]).length := by
    rw [List.length_append, List.length_singleton]; omega
  rw [getD_append_lt _ _ hi1, getD_append_lt _ _ hi]

/-- Validity and linear size bound (`spProofSize ≤ 8 * t.size`) of `treeRCPToSP`. -/
theorem treeRCPToSP_spec {n : Nat} {cnf : CNF n} :
    ∀ (t : TreeRCPTree n) (ctx : List (CPLineq n)),
      t.isValid cnf = true →
      CtxCoversNeg ctx t.clause →
      (treeRCPToSP ctx t).isValid cnf ctx = true ∧
      (treeRCPToSP ctx t).proofSize ≤ 8 * t.size
  | .axClause c, ctx, hv, hcov => by
      obtain ⟨hlt, hget⟩ := findIneqIdx_spec (negSlab (clauseToCPLineq c)) ctx
        (hcov _ List.mem_cons_self)
      dsimp only [TreeRCPTree.isValid] at hv
      refine ⟨?_, by
        simp [treeRCPToSP, StabbingPlanesTree.proofSize, StabbingPlanesTree.nodeCount,
          StabbingPlanesTree.totalFarkasTerms, TreeRCPTree.size]⟩
      dsimp only [treeRCPToSP, StabbingPlanesTree.isValid, FarkasCert.isValid,
        FarkasCert.combine, List.all_cons, List.all_nil, List.foldr_cons, List.foldr_nil,
        SPBaseSource.isValid, SPBaseSource.ineq]
      rw [hget, cplineq_scale_one, cplineq_scale_one, cplineq_add_zero]
      simp only [hv, decide_eq_true hlt, Bool.and_true, Bool.true_and]
      exact add_negSlab_isContradiction (clauseToCPLineq c)
  | .axNonneg v, ctx, _, hcov => by
      obtain ⟨hlt, hget⟩ := findIneqIdx_spec (negSlab (spBoxNonneg v)) ctx
        (hcov _ List.mem_cons_self)
      refine ⟨?_, by
        simp [treeRCPToSP, StabbingPlanesTree.proofSize, StabbingPlanesTree.nodeCount,
          StabbingPlanesTree.totalFarkasTerms, TreeRCPTree.size]⟩
      dsimp only [treeRCPToSP, StabbingPlanesTree.isValid, FarkasCert.isValid,
        FarkasCert.combine, List.all_cons, List.all_nil, List.foldr_cons, List.foldr_nil,
        SPBaseSource.isValid, SPBaseSource.ineq]
      rw [hget, cplineq_scale_one, cplineq_scale_one, cplineq_add_zero]
      simp only [decide_eq_true hlt, Bool.and_true, Bool.true_and]
      exact add_negSlab_isContradiction (spBoxNonneg v)
  | .axUpper v, ctx, _, hcov => by
      obtain ⟨hlt, hget⟩ := findIneqIdx_spec (negSlab (spBoxUpper v)) ctx
        (hcov _ List.mem_cons_self)
      refine ⟨?_, by
        simp [treeRCPToSP, StabbingPlanesTree.proofSize, StabbingPlanesTree.nodeCount,
          StabbingPlanesTree.totalFarkasTerms, TreeRCPTree.size]⟩
      dsimp only [treeRCPToSP, StabbingPlanesTree.isValid, FarkasCert.isValid,
        FarkasCert.combine, List.all_cons, List.all_nil, List.foldr_cons, List.foldr_nil,
        SPBaseSource.isValid, SPBaseSource.ineq]
      rw [hget, cplineq_scale_one, cplineq_scale_one, cplineq_add_zero]
      simp only [decide_eq_true hlt, Bool.and_true, Bool.true_and]
      exact add_negSlab_isContradiction (spBoxUpper v)
  | .axSplit q, ctx, _, hcov => by
      have hm1 : negSlab q ∈ ctx := hcov q List.mem_cons_self
      have hm2 : q ∈ ctx := by
        have h := hcov (negSlab q) (List.mem_cons_of_mem _ List.mem_cons_self)
        rwa [negSlab_negSlab] at h
      obtain ⟨hlt1, hget1⟩ := findIneqIdx_spec (negSlab q) ctx hm1
      obtain ⟨hlt2, hget2⟩ := findIneqIdx_spec q ctx hm2
      refine ⟨?_, by
        simp [treeRCPToSP, StabbingPlanesTree.proofSize, StabbingPlanesTree.nodeCount,
          StabbingPlanesTree.totalFarkasTerms, TreeRCPTree.size]⟩
      dsimp only [treeRCPToSP, StabbingPlanesTree.isValid, FarkasCert.isValid,
        FarkasCert.combine, List.all_cons, List.all_nil, List.foldr_cons, List.foldr_nil,
        SPBaseSource.isValid, SPBaseSource.ineq]
      rw [hget1, hget2, cplineq_scale_one, cplineq_scale_one, cplineq_add_zero]
      simp only [decide_eq_true hlt1, decide_eq_true hlt2, Bool.and_true, Bool.true_and]
      exact negSlab_add_isContradiction q
  | .weaken target sub, ctx, hv, hcov => by
      simp only [TreeRCPTree.isValid, Bool.and_eq_true, List.all_eq_true] at hv
      have hcov' : CtxCoversNeg ctx sub.clause := fun l hl =>
        hcov l ((cpClauseMem_iff l target).mp (hv.2 l hl))
      obtain ⟨hsub_v, hsub_s⟩ := treeRCPToSP_spec sub ctx hv.1 hcov'
      dsimp only [treeRCPToSP, TreeRCPTree.size]
      exact ⟨hsub_v, by omega⟩
  | .elimContra l Γ sub, ctx, hv, hcov => by
      simp only [TreeRCPTree.isValid, Bool.and_eq_true] at hv
      have heq := (cpClauseBeq_iff _ _).mp hv.1.2
      have hcov' : CtxCoversNeg (ctx ++ [negSlab l]) sub.clause := by
        rw [heq]
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_append_right _ List.mem_cons_self
        · exact List.mem_append_left _ (hcov x hx')
      obtain ⟨hsub_v, hsub_s⟩ := treeRCPToSP_spec sub (ctx ++ [negSlab l]) hv.1.1 hcov'
      have hlen : ctx.length < (ctx ++ [l]).length := by
        rw [List.length_append, List.length_singleton]; omega
      refine ⟨?_, ?_⟩
      · dsimp only [treeRCPToSP, StabbingPlanesTree.isValid, FarkasCert.isValid,
          FarkasCert.combine, List.all_cons, List.all_nil, List.foldr_cons, List.foldr_nil,
          SPBaseSource.isValid, SPBaseSource.ineq]
        rw [getD_append_self, cplineq_scale_one, cplineq_add_zero, hsub_v, hv.2]
        simp only [decide_eq_true hlen, Bool.and_self]
      · dsimp only [treeRCPToSP, StabbingPlanesTree.proofSize, StabbingPlanesTree.nodeCount,
          StabbingPlanesTree.totalFarkasTerms, TreeRCPTree.size, List.length_cons, List.length_nil] at hsub_s ⊢
        omega
  | .add l₁ l₂ Γ₁ Γ₂ t₁ t₂, ctx, hv, hcov => by
      simp only [TreeRCPTree.isValid, Bool.and_eq_true] at hv
      have heq1 := (cpClauseBeq_iff _ _).mp hv.1.2
      have heq2 := (cpClauseBeq_iff _ _).mp hv.2
      obtain ⟨hltS, hgetS⟩ := findIneqIdx_spec (negSlab (l₁.add l₂)) ctx (hcov _ List.mem_cons_self)
      have hcov1 : CtxCoversNeg (ctx ++ [negSlab l₁]) t₁.clause := by
        rw [heq1]; intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_append_right _ List.mem_cons_self
        · exact List.mem_append_left _ (hcov x (List.mem_cons_of_mem _ (List.mem_append_left _ hx')))
      have hcov2 : CtxCoversNeg (ctx ++ [l₁] ++ [negSlab l₂]) t₂.clause := by
        rw [heq2]; intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_append_right _ List.mem_cons_self
        · exact List.mem_append_left _ (List.mem_append_left _
            (hcov x (List.mem_cons_of_mem _ (List.mem_append_right _ hx'))))
      obtain ⟨hv1, hs1⟩ := treeRCPToSP_spec t₁ (ctx ++ [negSlab l₁]) hv.1.1.1 hcov1
      obtain ⟨hv2, hs2⟩ := treeRCPToSP_spec t₂ (ctx ++ [l₁] ++ [negSlab l₂]) hv.1.1.2 hcov2
      have hlen0 : ctx.length < (ctx ++ [l₁] ++ [l₂]).length := by
        simp only [List.length_append, List.length_singleton]; omega
      have hlen1 : ctx.length + 1 < (ctx ++ [l₁] ++ [l₂]).length := by
        simp only [List.length_append, List.length_singleton]; omega
      have hlenS : findIneqIdx (negSlab (l₁.add l₂)) ctx < (ctx ++ [l₁] ++ [l₂]).length := by
        simp only [List.length_append, List.length_singleton]; omega
      refine ⟨?_, ?_⟩
      · dsimp only [treeRCPToSP, StabbingPlanesTree.isValid, FarkasCert.isValid,
          FarkasCert.combine, List.all_cons, List.all_nil, List.foldr_cons, List.foldr_nil,
          SPBaseSource.isValid, SPBaseSource.ineq]
        rw [getD_append_two_0, getD_append_two_1, getD_append_two_lt _ _ _ hltS, hgetS,
          cplineq_scale_one, cplineq_scale_one, cplineq_scale_one, cplineq_add_zero, hv1, hv2]
        simp only [decide_eq_true hlen0, decide_eq_true hlen1, decide_eq_true hlenS,
          Bool.and_true, Bool.true_and]
        dsimp only [CPLineq.isContradiction, CPLineq.add, negSlab]
        rw [Bool.and_eq_true]
        exact ⟨List.all_eq_true.mpr fun v _ => beq_iff_eq.mpr (by omega),
          decide_eq_true (by omega)⟩
      · dsimp only [treeRCPToSP, StabbingPlanesTree.proofSize, StabbingPlanesTree.nodeCount,
          StabbingPlanesTree.totalFarkasTerms, TreeRCPTree.size, List.length_cons, List.length_nil] at hs1 hs2 ⊢
        omega
  | .scale k l Γ sub, ctx, hv, hcov => by
      simp only [TreeRCPTree.isValid, Bool.and_eq_true] at hv
      have heq := (cpClauseBeq_iff _ _).mp hv.2
      obtain ⟨hltS, hgetS⟩ := findIneqIdx_spec (negSlab (l.scale k)) ctx (hcov _ List.mem_cons_self)
      have hcov' : CtxCoversNeg (ctx ++ [negSlab l]) sub.clause := by
        rw [heq]; intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_append_right _ List.mem_cons_self
        · exact List.mem_append_left _ (hcov x (List.mem_cons_of_mem _ hx'))
      obtain ⟨hsub_v, hsub_s⟩ := treeRCPToSP_spec sub (ctx ++ [negSlab l]) hv.1 hcov'
      have hlen0 : ctx.length < (ctx ++ [l]).length := by
        rw [List.length_append, List.length_singleton]; omega
      have hlenS : findIneqIdx (negSlab (l.scale k)) ctx < (ctx ++ [l]).length := by
        rw [List.length_append, List.length_singleton]; omega
      refine ⟨?_, ?_⟩
      · dsimp only [treeRCPToSP, StabbingPlanesTree.isValid, FarkasCert.isValid,
          FarkasCert.combine, List.all_cons, List.all_nil, List.foldr_cons, List.foldr_nil,
          SPBaseSource.isValid, SPBaseSource.ineq]
        rw [getD_append_self, getD_append_lt _ _ hltS, hgetS, cplineq_scale_one,
          cplineq_add_zero, hsub_v]
        simp only [decide_eq_true hlen0, decide_eq_true hlenS, Bool.and_true, Bool.true_and]
        exact add_negSlab_isContradiction (l.scale k)
      · dsimp only [treeRCPToSP, StabbingPlanesTree.proofSize, StabbingPlanesTree.nodeCount,
          StabbingPlanesTree.totalFarkasTerms, TreeRCPTree.size, List.length_cons, List.length_nil] at hsub_s ⊢
        omega
  | .div d l Γ sub, ctx, hv, hcov => by
      simp only [TreeRCPTree.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        beq_iff_eq] at hv
      have heq := (cpClauseBeq_iff _ _).mp hv.1.1.2
      obtain ⟨hltD, hgetD⟩ := findIneqIdx_spec (negSlab (l.div d)) ctx (hcov _ List.mem_cons_self)
      have hcov' : CtxCoversNeg (ctx ++ [negSlab l]) sub.clause := by
        rw [heq]; intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_append_right _ List.mem_cons_self
        · exact List.mem_append_left _ (hcov x (List.mem_cons_of_mem _ hx'))
      obtain ⟨hsub_v, hsub_s⟩ := treeRCPToSP_spec sub (ctx ++ [negSlab l]) hv.1.1.1 hcov'
      have hlen0 : ctx.length < (ctx ++ [l]).length := by
        rw [List.length_append, List.length_singleton]; omega
      have hlenD : findIneqIdx (negSlab (l.div d)) ctx < (ctx ++ [l]).length := by
        rw [List.length_append, List.length_singleton]; omega
      refine ⟨?_, ?_⟩
      · dsimp only [treeRCPToSP, StabbingPlanesTree.isValid, FarkasCert.isValid,
          FarkasCert.combine, List.all_cons, List.all_nil, List.foldr_cons, List.foldr_nil,
          SPBaseSource.isValid, SPBaseSource.ineq]
        rw [getD_append_self, getD_append_lt _ _ hltD, hgetD, cplineq_scale_one,
          cplineq_add_zero, hsub_v]
        simp only [decide_eq_true hlen0, decide_eq_true hlenD, Bool.and_true, Bool.true_and]
        dsimp only [CPLineq.isContradiction, CPLineq.add, CPLineq.scale, CPLineq.div,
          negSlab]
        rw [Bool.and_eq_true]
        refine ⟨List.all_eq_true.mpr fun v hvm => beq_iff_eq.mpr ?_,
          decide_eq_true (ceilDiv_negSlab_slack l.rhs hv.1.2)⟩
        have hmod := hv.2 v hvm
        have hed := Int.mul_ediv_add_emod (l.coeffs v) (d : Int)
        rw [hmod, Int.add_zero] at hed
        rw [Int.mul_neg, hed]
        omega
      · dsimp only [treeRCPToSP, StabbingPlanesTree.proofSize, StabbingPlanesTree.nodeCount,
          StabbingPlanesTree.totalFarkasTerms, TreeRCPTree.size, List.length_cons, List.length_nil] at hsub_s ⊢
        omega
  | .cut q Γ₁ Γ₂ t₁ t₂, ctx, hv, hcov => by
      simp only [TreeRCPTree.isValid, Bool.and_eq_true] at hv
      have heq1 := (cpClauseBeq_iff _ _).mp hv.1.2
      have heq2 := (cpClauseBeq_iff _ _).mp hv.2
      have hcov1 : CtxCoversNeg (ctx ++ [negSlab q]) t₁.clause := by
        rw [heq1]; intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact List.mem_append_right _ List.mem_cons_self
        · exact List.mem_append_left _ (hcov x (List.mem_append_left _ hx'))
      have hcov2 : CtxCoversNeg (ctx ++ [q]) t₂.clause := by
        rw [heq2]; intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · rw [negSlab_negSlab]; exact List.mem_append_right _ List.mem_cons_self
        · exact List.mem_append_left _ (hcov x (List.mem_append_right _ hx'))
      obtain ⟨hv1, hs1⟩ := treeRCPToSP_spec t₁ (ctx ++ [negSlab q]) hv.1.1.1 hcov1
      obtain ⟨hv2, hs2⟩ := treeRCPToSP_spec t₂ (ctx ++ [q]) hv.1.1.2 hcov2
      refine ⟨?_, ?_⟩
      · dsimp only [treeRCPToSP, StabbingPlanesTree.isValid]
        rw [hv1, hv2]; rfl
      · dsimp only [treeRCPToSP, StabbingPlanesTree.proofSize, StabbingPlanesTree.nodeCount,
          StabbingPlanesTree.totalFarkasTerms, TreeRCPTree.size, List.length_cons, List.length_nil] at hs1 hs2 ⊢
        omega

/-- Constructive compilation `TreeRCPProof cnf → StabbingPlanesProof cnf`. -/
def treeRCPProofToSP {n : Nat} {cnf : CNF n} (π : TreeRCPProof cnf) : StabbingPlanesProof cnf where
  tree := treeRCPToSP [] π.tree
  valid := (treeRCPToSP_spec π.tree [] π.valid (by rw [π.root_nil]; intro _ h; cases h)).1

/-- Linear size bound for `treeRCPProofToSP`: `spProofSize ≤ 8 * π.size`. -/
theorem treeRCPProofToSP_size_le {n : Nat} {cnf : CNF n} (π : TreeRCPProof cnf) :
    spProofSize (treeRCPProofToSP π) ≤ 8 * π.size :=
  (treeRCPToSP_spec π.tree [] π.valid (by rw [π.root_nil]; intro _ h; cases h)).2

/-- **Theorem (`sp_equiv_treeRCP` — BFIKPPR 2018 Theorem 2):**
Stabbing Planes (`spSystem`) and Tree-Like `R(CP)` (`treeRCPSystem`) are constructively
polynomially equivalent with linear overhead in both directions. -/
theorem sp_equiv_treeRCP :
    PSimulates spSystem treeRCPSystem ∧ PSimulates treeRCPSystem spSystem := by
  refine ⟨⟨8, 1, fun {n cnf} π => ⟨treeRCPProofToSP π, ?_⟩⟩,
    ⟨4, 1, fun {n cnf} π => ⟨spToTreeRCP π, ?_⟩⟩⟩
  · have h := treeRCPProofToSP_size_le π
    show spProofSize (treeRCPProofToSP π) ≤ 8 * (π.size + cnfSize cnf + n + 2) ^ 1
    rw [Nat.pow_one]; omega
  · have h := spToTreeRCP_size_le π
    show (spToTreeRCP π).size ≤ 4 * (spProofSize π + cnfSize cnf + n + 2) ^ 1
    rw [Nat.pow_one]; omega

/-! ## Section 4: Constant-Depth `TC⁰`-Frege `p`-Simulates Unary-Weight `SP` -/

local macro "sp_pkt_depth" : tactic =>
  `(tactic| ((try simp only [PKTSequent.depth, PKTFormula.depth, PKTFormula.depth.maxDepth,
      PKTFormula.maxDepth_append, depth_lineqToPKT] at *); omega))

local macro "sp_pkt_size" : tactic =>
  `(tactic| ((try simp only [PKTSequent.size, PKTFormula.size, PKTFormula.size.sumSize,
      PKTFormula.sumSize_append] at *); omega))

private theorem sp_coeffLits_mem_bounds {n : Nat} (v : Fin n) (c : Int) :
    ∀ f ∈ coeffLits v c, f.depth = 0 ∧ f.size ≤ 2 := by
  intro f hf
  dsimp only [coeffLits] at hf
  split at hf
  · rw [(List.mem_replicate.mp hf).2]; exact ⟨rfl, by simp [PKTFormula.size]⟩
  · rw [(List.mem_replicate.mp hf).2]; exact ⟨rfl, by simp [PKTFormula.size]⟩

private theorem sp_lineqLits_bounds {n : Nat} (l : CPLineq n) :
    PKTFormula.depth.maxDepth (lineqLits l) = 0 ∧
    PKTFormula.size.sumSize (lineqLits l) ≤ 2 * (lineqLits l).length := by
  have hall : ∀ f ∈ lineqLits l, f.depth = 0 ∧ f.size ≤ 2 := fun f hf => by
    obtain ⟨v, _, hfv⟩ := List.mem_flatMap.mp hf
    exact sp_coeffLits_mem_bounds v (l.coeffs v) f hfv
  refine ⟨Nat.eq_zero_of_le_zero ((PKTFormula.maxDepth_le_iff _ 0).mpr fun f hf =>
      Nat.le_of_eq (hall f hf).1), ?_⟩
  rw [Nat.mul_comm]
  exact PKTFormula.sumSize_le_length_mul 2 (lineqLits l) fun f hf => (hall f hf).2

private theorem sp_maxDepth_perm_eq {n : Nat} {xs ys : List (PKTFormula n)} (hp : xs.Perm ys) :
    PKTFormula.depth.maxDepth xs = PKTFormula.depth.maxDepth ys := by
  apply Nat.le_antisymm
  · rw [PKTFormula.maxDepth_le_iff]
    intro f hf
    exact PKTFormula.depth_le_maxDepth_of_mem (hp.subset hf)
  · rw [PKTFormula.maxDepth_le_iff]
    intro f hf
    exact PKTFormula.depth_le_maxDepth_of_mem (hp.symm.subset hf)

private theorem sp_perm_flatMap {α β : Type} {f g : α → List β} :
    ∀ (xs : List α), (∀ x ∈ xs, (f x).Perm (g x)) → (xs.flatMap f).Perm (xs.flatMap g)
  | [], _ => List.Perm.nil
  | x :: xs, h => by
      simp only [List.flatMap_cons]
      exact (h x List.mem_cons_self).append
        (sp_perm_flatMap xs fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem sp_perm_flatMap_append {α β : Type} (f g : α → List β) :
    ∀ xs : List α, (xs.flatMap f ++ xs.flatMap g).Perm (xs.flatMap fun x => f x ++ g x)
  | [] => List.Perm.nil
  | x :: xs => by
      simp only [List.flatMap_cons]
      have hmid : (xs.flatMap f ++ (g x ++ xs.flatMap g)).Perm
          (g x ++ (xs.flatMap f ++ xs.flatMap g)) := by
        rw [← List.append_assoc, ← List.append_assoc]
        exact List.Perm.append_right _ List.perm_append_comm
      have h1 : ((f x ++ xs.flatMap f) ++ (g x ++ xs.flatMap g)).Perm
          ((f x ++ g x) ++ (xs.flatMap f ++ xs.flatMap g)) := by
        rw [List.append_assoc (f x), List.append_assoc (f x) (g x)]
        exact List.Perm.append_left (f x) hmid
      exact h1.trans (List.Perm.append_left _ (sp_perm_flatMap_append f g xs))

private theorem sp_replicate_replicate_flatten {α : Type} (m : Nat) (x : α) :
    ∀ k : Nat, (List.replicate k (List.replicate m x)).flatten = List.replicate (k * m) x
  | 0 => by simp
  | k + 1 => by
      rw [List.replicate_succ, List.flatten_cons, sp_replicate_replicate_flatten m x k,
        Nat.succ_mul, Nat.add_comm, List.replicate_add]

private theorem sp_perm_replicate_pair {α : Type} (a b : α) :
    ∀ k : Nat, (List.replicate k [a, b]).flatten.Perm (List.replicate k a ++ List.replicate k b)
  | 0 => List.Perm.nil
  | k + 1 => by
      simp only [List.replicate_succ, List.flatten_cons, List.cons_append, List.nil_append]
      exact List.Perm.cons a
        ((List.Perm.cons b (sp_perm_replicate_pair a b k)).trans List.perm_middle.symm)

private theorem sp_perm_replicate_flatMap {α β : Type} (xs : List α) (f : α → List β) :
    ∀ k : Nat, (List.replicate k (xs.flatMap f)).flatten.Perm
      (xs.flatMap fun x => (List.replicate k (f x)).flatten)
  | 0 => by
      simp only [List.replicate_zero, List.flatten_nil]
      have hnil : (xs.flatMap fun _ => ([] : List β)) = [] := by
        induction xs with
        | nil => rfl
        | cons _ _ ih => exact ih
      rw [hnil]
  | k + 1 => by
      simp only [List.replicate_succ, List.flatten_cons]
      have ih := sp_perm_replicate_flatMap xs f k
      have h1 := List.Perm.append_left (xs.flatMap f) ih
      exact h1.trans (sp_perm_flatMap_append _ _ xs)

private def spCancelPairs (c₁ c₂ : Int) : Nat :=
  (coeffShift c₁ + coeffShift c₂) - coeffShift (c₁ + c₂)

private theorem sp_coeffShift_add_cancel (c₁ c₂ : Int) :
    coeffShift (c₁ + c₂) + spCancelPairs c₁ c₂ = coeffShift c₁ + coeffShift c₂ := by
  dsimp only [spCancelPairs, coeffShift]
  split <;> split <;> split <;> omega

private theorem sp_coeffLits_add_nonneg_neg {n : Nat} (v : Fin n) (c₁ c₂ : Int)
    (hc1 : 0 ≤ c₁) (hc2 : ¬ 0 ≤ c₂) :
    (coeffLits v c₁ ++ coeffLits v c₂).Perm
      (coeffLits v (c₁ + c₂) ++
        (List.replicate (spCancelPairs c₁ c₂) [.var v, .neg (.var v)]).flatten) := by
  have hp_pair := sp_perm_replicate_pair (PKTFormula.var v) (.neg (.var v)) (spCancelPairs c₁ c₂)
  if h12 : 0 ≤ c₁ + c₂ then
    have hk : spCancelPairs c₁ c₂ = (-c₂).toNat := by
      dsimp only [spCancelPairs, coeffShift]; simp only [hc1, hc2, h12, ↓reduceIte]; omega
    have hsplit : c₁.toNat = (c₁ + c₂).toNat + (-c₂).toNat := by omega
    dsimp only [coeffLits]
    simp only [hc1, hc2, h12, ↓reduceIte]
    rw [hsplit, List.replicate_add, List.append_assoc, ← hk]
    exact List.Perm.append_left _ hp_pair.symm
  else
    have hk : spCancelPairs c₁ c₂ = c₁.toNat := by
      dsimp only [spCancelPairs, coeffShift]; simp only [hc1, hc2, h12, ↓reduceIte]; omega
    have hsplit : (-c₂).toNat = (-(c₁ + c₂)).toNat + c₁.toNat := by omega
    dsimp only [coeffLits]
    simp only [hc1, hc2, h12, ↓reduceIte]
    rw [hsplit, Nat.add_comm (-(c₁ + c₂)).toNat c₁.toNat, List.replicate_add, ← hk,
      ← List.append_assoc]
    exact List.perm_append_comm.trans (List.Perm.append_left _ hp_pair.symm)

private theorem sp_coeffLits_add_perm {n : Nat} (v : Fin n) (c₁ c₂ : Int) :
    (coeffLits v c₁ ++ coeffLits v c₂).Perm
      (coeffLits v (c₁ + c₂) ++
        (List.replicate (spCancelPairs c₁ c₂) [.var v, .neg (.var v)]).flatten) := by
  if hc1 : 0 ≤ c₁ then
    if hc2 : 0 ≤ c₂ then
      have h12 : 0 ≤ c₁ + c₂ := by omega
      have hk : spCancelPairs c₁ c₂ = 0 := by
        dsimp only [spCancelPairs, coeffShift]; simp [hc1, hc2, h12]
      have hadd : c₁.toNat + c₂.toNat = (c₁ + c₂).toNat := by omega
      dsimp only [coeffLits]
      simp only [hc1, hc2, h12, ↓reduceIte, hk, List.replicate_zero, List.flatten_nil,
        List.append_nil, ← List.replicate_add, hadd]
      exact List.Perm.refl _
    else
      exact sp_coeffLits_add_nonneg_neg v c₁ c₂ hc1 hc2
  else
    if hc2 : 0 ≤ c₂ then
      have hcomm : c₁ + c₂ = c₂ + c₁ := Int.add_comm c₁ c₂
      have hkcomm : spCancelPairs c₁ c₂ = spCancelPairs c₂ c₁ := by
        dsimp only [spCancelPairs]; rw [Nat.add_comm, hcomm]
      rw [hcomm, hkcomm]
      exact List.perm_append_comm.trans (sp_coeffLits_add_nonneg_neg v c₂ c₁ hc2 hc1)
    else
      have h12 : ¬ 0 ≤ c₁ + c₂ := by omega
      have hk : spCancelPairs c₁ c₂ = 0 := by
        dsimp only [spCancelPairs, coeffShift]; simp only [hc1, hc2, h12, ↓reduceIte]; omega
      have hadd : (-c₁).toNat + (-c₂).toNat = (-(c₁ + c₂)).toNat := by omega
      dsimp only [coeffLits]
      simp only [hc1, hc2, h12, ↓reduceIte, hk, List.replicate_zero, List.flatten_nil,
        List.append_nil, ← List.replicate_add, hadd]
      exact List.Perm.refl _

private def spAddCancelBlocks {n : Nat} (l₁ l₂ : CPLineq n) : List (List (PKTFormula n)) :=
  (List.finRange n).flatMap fun v =>
    List.replicate (spCancelPairs (l₁.coeffs v) (l₂.coeffs v)) [.var v, .neg (.var v)]

private theorem sp_add_lineq_perm_and_shift {n : Nat} (l₁ l₂ : CPLineq n) :
    (lineqLits l₁ ++ lineqLits l₂).Perm
      (lineqLits (l₁.add l₂) ++ (spAddCancelBlocks l₁ l₂).flatten) ∧
    lineqShift (l₁.add l₂) + (spAddCancelBlocks l₁ l₂).length =
      lineqShift l₁ + lineqShift l₂ := by
  have hfl_eq : ∀ vs : List (Fin n),
      (vs.flatMap fun v =>
        List.replicate (spCancelPairs (l₁.coeffs v) (l₂.coeffs v))
          ([PKTFormula.var v, .neg (.var v)])).flatten =
      vs.flatMap fun v =>
        (List.replicate (spCancelPairs (l₁.coeffs v) (l₂.coeffs v))
          ([PKTFormula.var v, .neg (.var v)])).flatten := by
    intro vs
    induction vs with
    | nil => rfl
    | cons v vs ih => simp only [List.flatMap_cons, List.flatten_append, ih]
  refine ⟨?_, ?_⟩
  · dsimp only [lineqLits, spAddCancelBlocks]
    rw [hfl_eq]
    have hp_mid : ((List.finRange n).flatMap fun x =>
          coeffLits x (l₁.coeffs x) ++ coeffLits x (l₂.coeffs x)).Perm
        ((List.finRange n).flatMap fun x =>
          coeffLits x ((l₁.add l₂).coeffs x) ++
            (List.replicate (spCancelPairs (l₁.coeffs x) (l₂.coeffs x))
              [.var x, .neg (.var x)]).flatten) :=
      sp_perm_flatMap _ fun v _ => sp_coeffLits_add_perm v (l₁.coeffs v) (l₂.coeffs v)
    exact (sp_perm_flatMap_append _ _ _).trans
      (hp_mid.trans (sp_perm_flatMap_append _ _ _).symm)
  · dsimp only [lineqShift, spAddCancelBlocks, CPLineq.add]
    suffices ∀ vs : List (Fin n),
        shiftSum (fun v => l₁.coeffs v + l₂.coeffs v) vs +
          (vs.flatMap fun v =>
            List.replicate (spCancelPairs (l₁.coeffs v) (l₂.coeffs v))
              ([PKTFormula.var v, .neg (.var v)])).length =
          shiftSum l₁.coeffs vs + shiftSum l₂.coeffs vs from this (List.finRange n)
    intro vs
    induction vs with
    | nil => rfl
    | cons v vs ih =>
        have hc := sp_coeffShift_add_cancel (l₁.coeffs v) (l₂.coeffs v)
        simp only [shiftSum, List.flatMap_cons, List.length_append, List.length_replicate]
        omega

private theorem sp_coeffLits_scale {n : Nat} (k : Nat) (v : Fin n) (c : Int) :
    coeffLits v ((k : Int) * c) = (List.replicate k (coeffLits v c)).flatten := by
  cases k with
  | zero => simp [coeffLits]
  | succ k' =>
      dsimp only [coeffLits]
      if hc : 0 ≤ c then
        have hkc : 0 ≤ ((k' + 1 : Nat) : Int) * c := Int.mul_nonneg (Int.natCast_nonneg _) hc
        have hnat : (((k' + 1 : Nat) : Int) * c).toNat = (k' + 1) * c.toNat := by
          rw [Int.toNat_mul (Int.natCast_nonneg _) hc]; rfl
        simp only [hc, hkc, ↓reduceIte, hnat, sp_replicate_replicate_flatten]
      else
        have hkc : ¬ 0 ≤ ((k' + 1 : Nat) : Int) * c :=
          Int.not_le.mpr (Int.mul_neg_of_pos_of_neg (by omega) (Int.lt_of_not_ge hc))
        have hneg : -(((k' + 1 : Nat) : Int) * c) = ((k' + 1 : Nat) : Int) * (-c) :=
          (Int.mul_neg _ _).symm
        have hnat : (-(((k' + 1 : Nat) : Int) * c)).toNat = (k' + 1) * (-c).toNat := by
          rw [hneg, Int.toNat_mul (Int.natCast_nonneg _) (by omega)]; rfl
        simp only [hc, hkc, ↓reduceIte, hnat, sp_replicate_replicate_flatten]

private theorem sp_coeffShift_scale (k : Nat) (c : Int) :
    coeffShift ((k : Int) * c) = k * coeffShift c := by
  cases k with
  | zero => simp [coeffShift]
  | succ k' =>
      dsimp only [coeffShift]
      if hc : 0 ≤ c then
        have hkc : 0 ≤ ((k' + 1 : Nat) : Int) * c := Int.mul_nonneg (Int.natCast_nonneg _) hc
        simp [hc, hkc]
      else
        have hkc : ¬ 0 ≤ ((k' + 1 : Nat) : Int) * c :=
          Int.not_le.mpr (Int.mul_neg_of_pos_of_neg (by omega) (Int.lt_of_not_ge hc))
        have hneg : -(((k' + 1 : Nat) : Int) * c) = ((k' + 1 : Nat) : Int) * (-c) :=
          (Int.mul_neg _ _).symm
        have hnc : (0 : Int) ≤ -c := by omega
        have hmul_toNat : (((k' + 1 : Nat) : Int) * (-c)).toNat = (k' + 1) * (-c).toNat := by
          rw [Int.toNat_mul (Int.natCast_nonneg (k' + 1)) hnc, Int.toNat_natCast]
        simp only [hc, hkc, ↓reduceIte, hneg, hmul_toNat]

private theorem sp_scale_lineq_perm_and_shift {n : Nat} (k : Nat) (l : CPLineq n) :
    (List.replicate k (lineqLits l)).flatten.Perm (lineqLits (l.scale k)) ∧
    lineqShift (l.scale k) = k * lineqShift l := by
  refine ⟨?_, ?_⟩
  · dsimp only [lineqLits, CPLineq.scale]
    exact (sp_perm_replicate_flatMap (List.finRange n) (fun v => coeffLits v (l.coeffs v)) k).trans
      (by
        have heq : (fun v => (List.replicate k (coeffLits v (l.coeffs v))).flatten) =
            (fun v => coeffLits v ((k : Int) * l.coeffs v)) :=
          funext fun v => (sp_coeffLits_scale k v (l.coeffs v)).symm
        rw [heq])
  · dsimp only [lineqShift, CPLineq.scale]
    suffices ∀ vs : List (Fin n),
        shiftSum (fun v => (k : Int) * l.coeffs v) vs = k * shiftSum l.coeffs vs from
      this (List.finRange n)
    intro vs
    induction vs with
    | nil => simp [shiftSum]
    | cons v vs ih => simp only [shiftSum, sp_coeffShift_scale, ih, Nat.mul_add]

/-- Blocks `[x_v, ¬x_v]` matching `lineqLits q ++ lineqLits (negSlab q)`. -/
private def spDichotomyBlocks {n : Nat} (q : CPLineq n) : List (List (PKTFormula n)) :=
  (List.finRange n).flatMap fun v =>
    List.replicate (q.coeffs v).natAbs [.var v, .neg (.var v)]

private theorem sp_coeffLits_neg_perm {n : Nat} (v : Fin n) (c : Int) :
    (List.replicate c.natAbs ([PKTFormula.var v, .neg (.var v)])).flatten.Perm
      (coeffLits v c ++ coeffLits v (-c)) ∧
    coeffShift c + coeffShift (-c) = c.natAbs := by
  have hp := sp_perm_replicate_pair (PKTFormula.var v) (.neg (.var v)) c.natAbs
  dsimp only [coeffLits, coeffShift]
  if hc0 : c = 0 then
    subst hc0; simp
  else if hc : 0 ≤ c then
    have hnc : ¬ 0 ≤ -c := by omega
    have h1 : c.toNat = c.natAbs := by omega
    have h2 : (-(-c)).toNat = c.natAbs := by omega
    simp only [hc, hnc, ↓reduceIte, h1, h2, Nat.zero_add]
    exact ⟨hp, trivial⟩
  else
    have hnc : 0 ≤ -c := by omega
    have h1 : (-c).toNat = c.natAbs := by omega
    simp only [hc, hnc, ↓reduceIte, h1, Nat.add_zero]
    exact ⟨hp.trans List.perm_append_comm, trivial⟩

private theorem sp_dichotomy_perm_and_shift {n : Nat} (q : CPLineq n) :
    (spDichotomyBlocks q).flatten.Perm (lineqLits q ++ lineqLits (negSlab q)) ∧
    (spDichotomyBlocks q).length = lineqShift q + lineqShift (negSlab q) ∧
    (spDichotomyBlocks q).length = (lineqLits q).length := by
  have hfl_eq : ∀ vs : List (Fin n),
      (vs.flatMap fun v =>
        List.replicate (q.coeffs v).natAbs ([PKTFormula.var v, .neg (.var v)])).flatten =
      vs.flatMap fun v =>
        (List.replicate (q.coeffs v).natAbs ([PKTFormula.var v, .neg (.var v)])).flatten := by
    intro vs
    induction vs with
    | nil => rfl
    | cons v vs ih => simp only [List.flatMap_cons, List.flatten_append, ih]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [spDichotomyBlocks, lineqLits, negSlab]
    rw [hfl_eq]
    have hp_mid : ((List.finRange n).flatMap fun v =>
          (List.replicate (q.coeffs v).natAbs ([PKTFormula.var v, .neg (.var v)])).flatten).Perm
        ((List.finRange n).flatMap fun v => coeffLits v (q.coeffs v) ++ coeffLits v (-q.coeffs v)) :=
      sp_perm_flatMap _ fun v _ => (sp_coeffLits_neg_perm v (q.coeffs v)).1
    exact hp_mid.trans (sp_perm_flatMap_append _ _ _).symm
  · dsimp only [spDichotomyBlocks, lineqShift, negSlab]
    suffices ∀ vs : List (Fin n),
        (vs.flatMap fun v =>
          List.replicate (q.coeffs v).natAbs ([PKTFormula.var v, .neg (.var v)])).length =
        shiftSum q.coeffs vs + shiftSum (fun v => -q.coeffs v) vs from this (List.finRange n)
    intro vs
    induction vs with
    | nil => rfl
    | cons v vs ih =>
        have h := (sp_coeffLits_neg_perm v (q.coeffs v)).2
        simp only [List.flatMap_cons, List.length_append, List.length_replicate, shiftSum]
        omega
  · dsimp only [spDichotomyBlocks, lineqLits]
    suffices ∀ vs : List (Fin n),
        (vs.flatMap fun v =>
          List.replicate (q.coeffs v).natAbs ([PKTFormula.var v, .neg (.var v)])).length =
        (vs.flatMap fun v => coeffLits v (q.coeffs v)).length from this (List.finRange n)
    intro vs
    induction vs with
    | nil => rfl
    | cons v vs ih =>
        have hlen : (coeffLits v (q.coeffs v)).length = (q.coeffs v).natAbs := by
          dsimp only [coeffLits]
          split <;> simp only [List.length_replicate] <;> omega
        simp only [List.flatMap_cons, List.length_append, List.length_replicate, hlen, ih]

/-- Unary-weight upper bounds on `(lineqLits l).length`, `lineqShift l`, and `lineqThresh l`. -/
theorem lineqUnaryWeight_bounds {n : Nat} (l : CPLineq n) :
    (lineqLits l).length ≤ lineqUnaryWeight l ∧
    lineqShift l ≤ lineqUnaryWeight l ∧
    lineqThresh l ≤ lineqUnaryWeight l ∧
    (lineqToPKT l).size ≤ 2 * lineqUnaryWeight l := by
  have hs := size_lineqToPKT_le l
  dsimp only [lineqUnaryWeight, lineqThresh]
  refine ⟨by omega, by omega, by omega, by omega⟩

private theorem lineqUnaryWeight_add_le {n : Nat} (l₁ l₂ : CPLineq n) :
    lineqUnaryWeight (l₁.add l₂) ≤ lineqUnaryWeight l₁ + lineqUnaryWeight l₂ := by
  obtain ⟨hperm, hsh⟩ := sp_add_lineq_perm_and_shift l₁ l₂
  have hlen := hperm.length_eq
  rw [List.length_append, List.length_append] at hlen
  have hrhs : (l₁.add l₂).rhs.natAbs ≤ l₁.rhs.natAbs + l₂.rhs.natAbs := by
    dsimp only [CPLineq.add]; omega
  dsimp only [lineqUnaryWeight]
  omega

private theorem length_flatten_replicate {α : Type} (xs : List α) :
    ∀ k : Nat, (List.replicate k xs).flatten.length = k * xs.length
  | 0 => by simp
  | k + 1 => by
      rw [List.replicate_succ, List.flatten_cons, List.length_append,
        length_flatten_replicate xs k, Nat.succ_mul, Nat.add_comm]

private theorem lineqUnaryWeight_scale_le {n : Nat} (k : Nat) (l : CPLineq n) :
    lineqUnaryWeight (l.scale k) ≤ (k + 1) * lineqUnaryWeight l := by
  obtain ⟨hperm, hsh⟩ := sp_scale_lineq_perm_and_shift k l
  have hlen : (lineqLits (l.scale k)).length = k * (lineqLits l).length := by
    rw [← hperm.length_eq, length_flatten_replicate]
  have hrhs : (l.scale k).rhs.natAbs = k * l.rhs.natAbs := by
    dsimp only [CPLineq.scale]
    rw [Int.natAbs_mul, Int.natAbs_natCast]
  dsimp only [lineqUnaryWeight]
  rw [hlen, hsh, hrhs]
  have h1 : k * (lineqLits l).length + k * lineqShift l + k * l.rhs.natAbs + 1 ≤
      (k + 1) * ((lineqLits l).length + lineqShift l + l.rhs.natAbs + 1) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  exact h1

private theorem farkasCombine_unaryWeight_le {n : Nat} (ctx : List (CPLineq n)) :
    ∀ (terms : List (Nat × SPBaseSource n)),
      lineqUnaryWeight (FarkasCert.combine ctx ⟨terms⟩) ≤
        (FarkasCert.mk terms).unaryWeight ctx
  | [] => by
      have h0 : lineqLits (CPLineq.zero n) = [] := by
        dsimp only [lineqLits, CPLineq.zero]
        exact List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
      have hs0 : lineqShift (CPLineq.zero n) = 0 := by
        dsimp only [lineqShift, CPLineq.zero]
        suffices ∀ vs : List (Fin n), shiftSum (fun _ => (0 : Int)) vs = 0 from this _
        intro vs
        induction vs with
        | nil => rfl
        | cons _ _ ih => simp [shiftSum, coeffShift, ih]
      dsimp only [FarkasCert.combine, FarkasCert.unaryWeight, List.foldr_nil, lineqUnaryWeight]
      rw [h0, hs0]; simp [CPLineq.zero]
  | (w, src) :: rest => by
      have ih := farkasCombine_unaryWeight_le ctx rest
      have hadd := lineqUnaryWeight_add_le ((src.ineq ctx).scale w) (FarkasCert.combine ctx ⟨rest⟩)
      have hsc := lineqUnaryWeight_scale_le w (src.ineq ctx)
      have hmul : (w + 1) * lineqUnaryWeight (src.ineq ctx) ≤
          (w + 1) * (lineqUnaryWeight (src.ineq ctx) + 1) :=
        Nat.mul_le_mul_left _ (Nat.le_succ _)
      dsimp only [FarkasCert.combine, FarkasCert.unaryWeight, List.foldr_cons] at ih hadd ⊢
      omega

/-- Sequent symbol-size width budget for compiling a unary-weight `SP` proof into `PKT`. -/
private def spPktW (M : Nat) : Nat := 200 * M

/-- Per-unit step budget for a single `PKT` linear-inequality inference at parameter `M`. -/
private def spUnitCost (M : Nat) : Nat := 200000 * (M + 4) ^ 5

private theorem sp_mul_pow1_pow2_le_pow5 {Q a b : Nat} (hQ : 1 ≤ Q) {x y : Nat}
    (hx : x ≤ a * Q) (hy : y ≤ b * Q ^ 2) : x * y ≤ a * b * Q ^ 5 := by
  have hm := Nat.mul_le_mul hx hy
  have h1 : (a * Q) * (b * Q ^ 2) = a * b * Q ^ 3 := by
    rw [Nat.mul_assoc a Q, Nat.mul_left_comm Q b, ← Nat.mul_assoc a b,
      Nat.mul_comm Q (Q ^ 2), ← Nat.pow_succ]
  rw [h1] at hm
  exact Nat.le_trans hm (Nat.mul_le_mul_left (a * b) (Nat.pow_le_pow_right hQ (by decide : 3 ≤ 5)))

private theorem sp_mul4_le_pow5 {Q a b c e : Nat} (hQ : 1 ≤ Q) {x y z u : Nat}
    (hx : x ≤ a * Q) (hy : y ≤ b * Q) (hz : z ≤ c * Q) (hu : u ≤ e * Q) :
    x * y * z * u ≤ a * b * c * e * Q ^ 5 := by
  have hm := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hx hy) hz) hu
  have h1 : a * Q * (b * Q) * (c * Q) * (e * Q) = a * b * c * e * Q ^ 4 := by
    have hq4 : Q ^ 4 = Q * Q * Q * Q := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
    rw [hq4]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rw [h1] at hm
  exact Nat.le_trans hm (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hQ (by decide : 4 ≤ 5)))

private theorem sp_mul_const_sq (a b Q : Nat) :
    a * Q * (b * Q) = (a * b) * Q ^ 2 := by
  rw [Nat.pow_two, Nat.mul_assoc a Q, Nat.mul_left_comm Q b, ← Nat.mul_assoc a b]

private abbrev spCube3 (m : Nat) : Nat := m * m * m

private theorem sp_cube3_le {m Q : Nat} (hm : m ≤ 2 * Q) :
    spCube3 m ≤ 8 * Q ^ 3 := by
  dsimp only [spCube3]
  have hm3 := Nat.mul_le_mul (Nat.mul_le_mul hm hm) hm
  have heq : 2 * Q * (2 * Q) * (2 * Q) = 8 * Q ^ 3 := by
    have hq3 : Q ^ 3 = Q * Q * Q := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
    rw [hq3]
    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  rwa [heq] at hm3

private theorem pkt_th_superadd_sp {n : Nat} {cnf : CNF n} {d w : Nat}
    (a b : Nat) (xs ys : List (PKTFormula n))
    (hd : PKTFormula.depth.maxDepth (xs ++ ys) + 1 ≤ d)
    (hw : 6 * PKTFormula.size.sumSize (xs ++ ys) + 16 ≤ w) :
    PKTDerives cnf [] d w ⟨[.th a xs, .th b ys], [.th (a + b) (xs ++ ys)]⟩
      ((xs.length + 1) * (60 * spCube3 (xs.length + ys.length + 2) +
        20 * (b + 2) * (xs.length + ys.length + 2)) +
        14 * (xs.length + 1) * (a + 1) + 3 * a + 10) :=
  pkt_th_superadd a b xs ys hd hw

private theorem pkt_th_subadd_sp {n : Nat} {cnf : CNF n} {d w : Nat}
    (a b : Nat) (xs ys : List (PKTFormula n))
    (hd : PKTFormula.depth.maxDepth (xs ++ ys) + 1 ≤ d)
    (hw : 6 * PKTFormula.size.sumSize (xs ++ ys) + 16 ≤ w) :
    PKTDerives cnf [] d w ⟨[.th (a + b + 1) (xs ++ ys)], [.th (a + 1) xs, .th (b + 1) ys]⟩
      ((xs.length + 1) * (100 * spCube3 (xs.length + ys.length + 2) +
        20 * (b + 3) * (xs.length + ys.length + 2)) +
        14 * (xs.length + ys.length + 1) * (a + b + 2) + 3 * (a + b + 1) + 12) :=
  pkt_th_subadd a b xs ys hd hw

private theorem sumOnesStepCost_eq (B M s : Nat) :
    sumOnesStepCost B M s =
      s + (M + 1) * (60 * spCube3 (M + 2) + 20 * (B + 2) * (M + 2)) + 28 * (M + 1) + 20 := rfl

private theorem refuteAtMostOneStepCost_eq (B M s : Nat) :
    refuteAtMostOneStepCost B M s =
      s + (M + 1) * (100 * spCube3 (M + 2) + 20 * (B + 3) * (M + 2)) +
        14 * (M + 1) * (B + 3) + 3 * (B + 2) + 24 := rfl

private theorem pkt_sp_clause_cases {n : Nat} (c : Clause n) :
    lineqThresh (clauseToCPLineq c) = 0 ∨
    (lineqThresh (clauseToCPLineq c) = 1 ∧
      ∀ lt ∈ c, litToPKT lt ∈ lineqLits (clauseToCPLineq c)) := by
  let posCnt (v : Fin n) : Nat := (c.filter fun l => l.var == v && l.sign).length
  let negCnt (v : Fin n) : Nat := (c.filter fun l => l.var == v && !l.sign).length
  have hneg_cons : ∀ (lt : Lit n) (cs : Clause n) (v : Fin n),
      (List.filter (fun l => l.var == v && !l.sign) (lt :: cs)).length =
        (if lt.var = v ∧ lt.sign = false then 1 else 0) +
          (List.filter (fun l => l.var == v && !l.sign) cs).length := by
    intro lt cs v
    rw [List.filter_cons]
    cases hv : (lt.var == v) <;> cases hs : lt.sign
    · simp [beq_eq_false_iff_ne.mp hv]
    · simp [beq_eq_false_iff_ne.mp hv]
    · simp [beq_iff_eq.mp hv]; omega
    · simp [beq_iff_eq.mp hv]
  have hcoeff : ∀ v : Fin n,
      (clauseToCPLineq c).coeffs v = (posCnt v : Int) - (negCnt v : Int) := by
    intro v
    dsimp only [clauseToCPLineq, posCnt, negCnt]
    induction c with
    | nil => simp [intSum_nil]
    | cons lt cs ih =>
        rw [intSum_cons, ih]
        simp only [List.filter_cons]
        cases hv : (lt.var == v) <;> cases hs : lt.sign <;> simp <;> omega
  have hneg_sum : intSum c (fun l => if l.sign then (0 : Int) else 1) =
      ((List.finRange n).foldr (fun v acc => negCnt v + acc) 0 : Nat) := by
    clear hcoeff
    dsimp only [negCnt]
    induction c with
    | nil =>
        have h0 : ∀ vs : List (Fin n),
            vs.foldr (fun v acc => (List.filter (fun l : Lit n => l.var == v && !l.sign) []).length + acc) 0 = 0 := by
          intro vs; induction vs with | nil => rfl | cons _ _ ih => simp [ih]
        rw [intSum_nil, h0]; rfl
    | cons lt cs ih =>
        rw [intSum_cons, ih]
        cases hs : lt.sign
        · have h1 : ∀ (vs : List (Fin n)), vs.Nodup →
              vs.foldr (fun v acc => (List.filter (fun l : Lit n => l.var == v && !l.sign) (lt :: cs)).length + acc) 0 =
              (if lt.var ∈ vs then 1 else 0) +
                vs.foldr (fun v acc => (List.filter (fun l : Lit n => l.var == v && !l.sign) cs).length + acc) 0 := by
            intro vs hnd
            induction vs with
            | nil => simp
            | cons u us ihu =>
                obtain ⟨hu_nin, hus_nd⟩ := List.nodup_cons.mp hnd
                rw [List.foldr_cons, List.foldr_cons, ihu hus_nd, hneg_cons]
                simp only [hs, and_true, List.mem_cons]
                if hlu : lt.var = u then
                  subst hlu; simp only [↓reduceIte, true_or, hu_nin]; omega
                else
                  simp only [hlu, false_or, ↓reduceIte]; split <;> omega
          rw [h1 (List.finRange n) (List.nodup_finRange n)]
          simp only [Bool.false_eq_true, ↓reduceIte, List.mem_finRange]
          omega
        · have h0 : ∀ vs : List (Fin n),
              vs.foldr (fun v acc => (List.filter (fun l : Lit n => l.var == v && !l.sign) (lt :: cs)).length + acc) 0 =
              vs.foldr (fun v acc => (List.filter (fun l : Lit n => l.var == v && !l.sign) cs).length + acc) 0 := by
            intro vs
            induction vs with
            | nil => rfl
            | cons u us ihu => rw [List.foldr_cons, List.foldr_cons, ihu, hneg_cons]; simp [hs]
          rw [h0 (List.finRange n)]
          simp only [↓reduceIte, Int.zero_add]
  have hshift_le : ∀ vs : List (Fin n),
      shiftSum (clauseToCPLineq c).coeffs vs +
        vs.foldr (fun v acc => min (posCnt v) (negCnt v) + acc) 0 =
      vs.foldr (fun v acc => negCnt v + acc) 0 := by
    intro vs
    induction vs with
    | nil => rfl
    | cons v vs ih =>
        rw [shiftSum, List.foldr_cons, List.foldr_cons]
        have hv : coeffShift ((clauseToCPLineq c).coeffs v) + min (posCnt v) (negCnt v) =
            negCnt v := by
          rw [hcoeff v]; dsimp only [coeffShift]; split <;> omega
        omega
  have hmain := hshift_le (List.finRange n)
  let cancelSum := (List.finRange n).foldr (fun v acc => min (posCnt v) (negCnt v) + acc) 0
  have hrhs_eq : (clauseToCPLineq c).rhs + (lineqShift (clauseToCPLineq c) : Int) =
      1 - (cancelSum : Int) := by
    dsimp only [lineqShift, clauseToCPLineq]
    rw [hneg_sum]
    change 1 - (((List.finRange n).foldr (fun v acc => negCnt v + acc) 0 : Nat) : Int) +
      (shiftSum (clauseToCPLineq c).coeffs (List.finRange n) : Int) = 1 - (cancelSum : Int)
    omega
  if hcz : cancelSum = 0 then
    right
    refine ⟨by unfold lineqThresh; rw [hrhs_eq, hcz]; rfl, ?_⟩
    have hall0 : ∀ vs : List (Fin n),
        vs.foldr (fun v acc => min (posCnt v) (negCnt v) + acc) 0 = 0 →
        ∀ v ∈ vs, posCnt v = 0 ∨ negCnt v = 0 := by
      intro vs hz v hv
      induction vs with
      | nil => cases hv
      | cons u us ih =>
          rw [List.foldr_cons] at hz
          rcases List.mem_cons.mp hv with rfl | hmem
          · omega
          · exact ih (by omega) hmem
    have hmin0 := hall0 (List.finRange n) hcz
    intro lt hlt
    dsimp only [lineqLits]
    rw [List.mem_flatMap]
    refine ⟨lt.var, List.mem_finRange lt.var, ?_⟩
    have hco := hcoeff lt.var
    have hdisj := hmin0 lt.var (List.mem_finRange lt.var)
    cases hs : lt.sign
    · have hnp : 0 < negCnt lt.var :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hlt, by simp [hs]⟩)
      have hp0 : posCnt lt.var = 0 := by omega
      dsimp only [litToPKT, coeffLits]
      rw [hs, hco, hp0]
      have hneg : ¬ (0 : Int) ≤ ((0 : Nat) : Int) - (negCnt lt.var : Int) := by omega
      simp only [Bool.false_eq_true, hneg, ↓reduceIte, List.mem_replicate]
      exact ⟨by omega, trivial⟩
    · have hpp : 0 < posCnt lt.var :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hlt, by simp [hs]⟩)
      have hn0 : negCnt lt.var = 0 := by omega
      dsimp only [litToPKT, coeffLits]
      rw [hs, hco, hn0]
      have hpos : (0 : Int) ≤ (posCnt lt.var : Int) - ((0 : Nat) : Int) := by omega
      simp only [hpos, ↓reduceIte, List.mem_replicate]
      exact ⟨by omega, trivial⟩
  else
    left
    unfold lineqThresh; rw [hrhs_eq]; omega

/-- Depth-`1` `PKT` derivation of `⇒ lineqToPKT (clauseToCPLineq c)` for any `c ∈ cnf`. -/
private theorem pkt_sp_clause {n : Nat} {cnf : CNF n} {d M : Nat} (hd : 1 ≤ d) (hM1 : 1 ≤ M)
    (c : Clause n) (hc : c ∈ cnf) (hclen : c.length ≤ M)
    (hout_l : (lineqLits (clauseToCPLineq c)).length ≤ M) :
    PKTDerives cnf [] d (spPktW M) ⟨[], [lineqToPKT (clauseToCPLineq c)]⟩ (spUnitCost M) := by
  have hQ1 : 1 ≤ M + 4 := by omega
  have hM5 : 1024 ≤ (M + 4) ^ 5 := Nat.pow_le_pow_left (show 4 ≤ M + 4 by omega) 5
  obtain ⟨hd_out, hs_out⟩ := sp_lineqLits_bounds (clauseToCPLineq c)
  have hcsz := size_clauseToPKT_le c
  have hcd := depth_clauseToPKT c
  rcases pkt_sp_clause_cases c with ht0 | ⟨ht1, hmem_all⟩
  · dsimp only [lineqToPKT]; rw [ht0]
    exact (PKTDerives.thZeroR _ (by sp_pkt_depth) (by dsimp only [spPktW]; sp_pkt_size)).steps_le
      (by dsimp only [spUnitCost]; omega)
  · dsimp only [lineqToPKT]; rw [ht1]
    have hhyp := PKTDerives.hyp (avail := []) (d := d) (w := spPktW M) hc hd
      (by dsimp only [spPktW]; sp_pkt_size)
    have hcl_d : PKTFormula.depth.maxDepth (c.map litToPKT) = 0 := by
      apply Nat.eq_zero_of_le_zero
      rw [PKTFormula.maxDepth_le_iff]
      intro f hf
      obtain ⟨lt, _, rfl⟩ := List.mem_map.mp hf
      rw [depth_litToPKT]
    have hcl_s : PKTFormula.size.sumSize (c.map litToPKT) ≤ 2 * c.length := by
      rw [Nat.mul_comm, ← List.length_map litToPKT]
      exact PKTFormula.sumSize_le_length_mul 2 _ fun f hf => by
        obtain ⟨lt, _, rfl⟩ := List.mem_map.mp hf
        exact size_litToPKT_le lt
    have hor_th : PKTDerives cnf [] d (spPktW M)
        ⟨[.orList (c.map litToPKT)], [.th 1 (lineqLits (clauseToCPLineq c))]⟩
        (40 * ((lineqLits (clauseToCPLineq c)).length + 1) *
          ((lineqLits (clauseToCPLineq c)).length + 1) * c.length + 1) := by
      have hm := PKTDerivesL.of_forall_mem (cnf := cnf) (avail := []) (d := d) (w := spPktW M)
        (c.map litToPKT) (fun φ => ⟨[φ], [.th 1 (lineqLits (clauseToCPLineq c))]⟩)
        (40 * ((lineqLits (clauseToCPLineq c)).length + 1) *
          ((lineqLits (clauseToCPLineq c)).length + 1))
        (fun φ hφ => by
          obtain ⟨lt, hlt, rfl⟩ := List.mem_map.mp hφ
          exact pkt_mem_imp_th1 (lineqLits (clauseToCPLineq c)) (hmem_all lt hlt)
            (by sp_pkt_depth) (by dsimp only [spPktW]; sp_pkt_size))
      have hres := PKTDerives.orL (c.map litToPKT) hm (by sp_pkt_depth)
        (by dsimp only [spPktW]; sp_pkt_size)
      rwa [List.length_map] at hres
    have hfin := PKTDerives.mp0 hhyp hor_th (by sp_pkt_depth) (by sp_pkt_depth)
      (by dsimp only [spPktW]; sp_pkt_size)
    refine hfin.steps_le ?_
    have hcb : 40 * ((lineqLits (clauseToCPLineq c)).length + 1) *
        ((lineqLits (clauseToCPLineq c)).length + 1) * c.length ≤ 40 * (M + 4) ^ 5 := by
      have h4 := sp_mul4_le_pow5 (a := 40) (b := 1) (c := 1) (e := 1) hQ1
        (show 40 * ((lineqLits (clauseToCPLineq c)).length + 1) ≤ 40 * (M + 4) by omega)
        (show (lineqLits (clauseToCPLineq c)).length + 1 ≤ 1 * (M + 4) by omega)
        (show c.length ≤ 1 * (M + 4) by omega)
        (show 1 ≤ 1 * (M + 4) by omega)
      simpa [Nat.mul_one] using h4
    dsimp only [spUnitCost]; omega

/-- Depth-`1` `PKT` derivation of `[lineqToPKT l₁, lineqToPKT l₂] ⇒ [lineqToPKT (l₁.add l₂)]`. -/
private theorem pkt_sp_add {n : Nat} {cnf : CNF n} {d M : Nat} (hd : 1 ≤ d) (hM1 : 1 ≤ M)
    (l₁ l₂ : CPLineq n)
    (hl1_len : (lineqLits l₁).length ≤ M) (ht1_le : lineqThresh l₁ ≤ M)
    (hl2_len : (lineqLits l₂).length ≤ M) (ht2_le : lineqThresh l₂ ≤ M)
    (hout_l : (lineqLits (l₁.add l₂)).length ≤ M)
    (_hout_t : lineqThresh (l₁.add l₂) ≤ M) :
    PKTDerives cnf [] d (spPktW M)
      ⟨[lineqToPKT l₁, lineqToPKT l₂], [lineqToPKT (l₁.add l₂)]⟩ (spUnitCost M) := by
  have hQ1 : 1 ≤ M + 4 := by omega
  have hM5 : 1024 ≤ (M + 4) ^ 5 := Nat.pow_le_pow_left (show 4 ≤ M + 4 by omega) 5
  obtain ⟨hd_out, hs_out⟩ := sp_lineqLits_bounds (l₁.add l₂)
  obtain ⟨hd1, hs1⟩ := sp_lineqLits_bounds l₁
  obtain ⟨hd2, hs2⟩ := sp_lineqLits_bounds l₂
  dsimp only [lineqToPKT]
  cases ht_eq : lineqThresh (l₁.add l₂) with
  | zero =>
      exact (PKTDerives.thZeroR _ (by sp_pkt_depth) (by dsimp only [spPktW]; sp_pkt_size)).steps_le
        (by dsimp only [spUnitCost]; omega)
  | succ m =>
      obtain ⟨hperm, hsh_eq⟩ := sp_add_lineq_perm_and_shift l₁ l₂
      have hfl_len : (lineqLits (l₁.add l₂)).length + (spAddCancelBlocks l₁ l₂).flatten.length =
          (lineqLits l₁).length + (lineqLits l₂).length := by
        have h := hperm.length_eq.symm
        rwa [List.length_append, List.length_append] at h
      have hblk_mem : ∀ b ∈ spAddCancelBlocks l₁ l₂,
          ∃ v : Fin n, b = [.var v, .neg (.var v)] := fun b hb => by
        dsimp only [spAddCancelBlocks] at hb
        obtain ⟨v, _, hbv⟩ := List.mem_flatMap.mp hb
        exact ⟨v, (List.mem_replicate.mp hbv).2⟩
      have hK_le : 2 * (spAddCancelBlocks l₁ l₂).length ≤
          (spAddCancelBlocks l₁ l₂).flatten.length := by
        have h2 : ∀ bs : List (List (PKTFormula n)),
            (∀ b ∈ bs, b.length = 2) → 2 * bs.length ≤ bs.flatten.length := by
          intro bs h
          induction bs with
          | nil => exact Nat.zero_le 0
          | cons b bs ih =>
              have hb2 := h b List.mem_cons_self
              have hih := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
              simp only [List.length_cons, List.flatten_cons, List.length_append, hb2]; omega
        exact h2 _ fun b hb => by obtain ⟨v, rfl⟩ := hblk_mem b hb; rfl
      have hK_M : (spAddCancelBlocks l₁ l₂).length ≤ M := by omega
      have hfl_d : PKTFormula.depth.maxDepth (spAddCancelBlocks l₁ l₂).flatten = 0 := by
        apply Nat.eq_zero_of_le_zero
        rw [PKTFormula.maxDepth_le_iff]
        intro f hf
        obtain ⟨b, hb, hfb⟩ := List.mem_flatten.mp hf
        obtain ⟨v, rfl⟩ := hblk_mem b hb
        rcases List.mem_cons.mp hfb with rfl | hfb'
        · rfl
        · rw [List.mem_singleton.mp hfb']; rfl
      have hfl_s : PKTFormula.size.sumSize (spAddCancelBlocks l₁ l₂).flatten ≤
          2 * (spAddCancelBlocks l₁ l₂).flatten.length := by
        rw [Nat.mul_comm]
        exact PKTFormula.sumSize_le_length_mul 2 _ fun f hf => by
          obtain ⟨b, hb, hfb⟩ := List.mem_flatten.mp hf
          obtain ⟨v, rfl⟩ := hblk_mem b hb
          rcases List.mem_cons.mp hfb with rfl | hfb'
          · exact by simp [PKTFormula.size]
          · rw [List.mem_singleton.mp hfb']; exact by simp [PKTFormula.size]
      have ht_ineq : (m + 1) + (spAddCancelBlocks l₁ l₂).length ≤
          lineqThresh l₁ + lineqThresh l₂ := by
        have ht_eq' := ht_eq
        unfold lineqThresh at ht_eq' ⊢
        have hrhs : (l₁.add l₂).rhs = l₁.rhs + l₂.rhs := rfl
        rw [hrhs] at ht_eq'
        omega
      have hsup := pkt_th_superadd_sp (cnf := cnf) (d := d) (w := spPktW M)
        (lineqThresh l₁) (lineqThresh l₂) (lineqLits l₁) (lineqLits l₂)
        (by sp_pkt_depth) (by dsimp only [spPktW]; sp_pkt_size)
      have hmo := pkt_th_mono (cnf := cnf) (avail := []) (d := d) (w := spPktW M)
        (a := (m + 1) + (spAddCancelBlocks l₁ l₂).length)
        (b := lineqThresh l₁ + lineqThresh l₂)
        (lineqLits l₁ ++ lineqLits l₂) ht_ineq (by sp_pkt_depth)
        (by dsimp only [spPktW]; sp_pkt_size)
      have hc1 := PKTDerives.cutGen (.th (lineqThresh l₁ + lineqThresh l₂) (lineqLits l₁ ++ lineqLits l₂))
        hsup hmo (Γ := [.th (lineqThresh l₁) (lineqLits l₁), .th (lineqThresh l₂) (lineqLits l₂)])
        (Δ := [.th ((m + 1) + (spAddCancelBlocks l₁ l₂).length) (lineqLits l₁ ++ lineqLits l₂)])
        (fun x hx => hx) (fun _ hx => by cases hx) (fun _ hx => by cases hx) (fun x hx => hx)
        (by sp_pkt_depth) (by sp_pkt_depth) (by dsimp only [spPktW]; sp_pkt_size)
      have hp_drv := pkt_th_of_perm (cnf := cnf) (avail := []) (d := d) (w := spPktW M)
        ((m + 1) + (spAddCancelBlocks l₁ l₂).length) hperm
        (by sp_pkt_depth) (by dsimp only [spPktW]; sp_pkt_size)
      have hc2 := PKTDerives.cutGen
        (.th ((m + 1) + (spAddCancelBlocks l₁ l₂).length) (lineqLits l₁ ++ lineqLits l₂))
        hc1 hp_drv
        (Γ := [.th (lineqThresh l₁) (lineqLits l₁), .th (lineqThresh l₂) (lineqLits l₂)])
        (Δ := [.th ((m + 1) + (spAddCancelBlocks l₁ l₂).length)
          (lineqLits (l₁.add l₂) ++ (spAddCancelBlocks l₁ l₂).flatten)])
        (fun x hx => hx) (fun _ hx => by cases hx) (fun _ hx => by cases hx) (fun x hx => hx)
        (by sp_pkt_depth) (by sp_pkt_depth) (by dsimp only [spPktW]; sp_pkt_size)
      have hsub := pkt_th_subadd_sp (cnf := cnf) (d := d) (w := spPktW M)
        m (spAddCancelBlocks l₁ l₂).length (lineqLits (l₁.add l₂))
        (spAddCancelBlocks l₁ l₂).flatten (by sp_pkt_depth) (by dsimp only [spPktW]; sp_pkt_size)
      have heq_mK : (m + 1) + (spAddCancelBlocks l₁ l₂).length =
          m + (spAddCancelBlocks l₁ l₂).length + 1 := by omega
      rw [heq_mK] at hc2
      have hc3 := PKTDerives.cutGen
        (.th (m + (spAddCancelBlocks l₁ l₂).length + 1)
          (lineqLits (l₁.add l₂) ++ (spAddCancelBlocks l₁ l₂).flatten))
        hc2 hsub
        (Γ := [.th (lineqThresh l₁) (lineqLits l₁), .th (lineqThresh l₂) (lineqLits l₂)])
        (Δ := [.th (m + 1) (lineqLits (l₁.add l₂)),
          .th ((spAddCancelBlocks l₁ l₂).length + 1) (spAddCancelBlocks l₁ l₂).flatten])
        (fun x hx => hx) (fun _ hx => by cases hx) (fun _ hx => by cases hx) (fun x hx => hx)
        (by sp_pkt_depth) (by sp_pkt_depth) (by dsimp only [spPktW]; sp_pkt_size)
      have href_blk := pkt_th_refute_atMostOne (cnf := cnf) (avail := [])
        (d := d) (w := spPktW M) M (2 * M) 16 (spAddCancelBlocks l₁ l₂) hK_M (by omega)
        (fun b hb => by
          obtain ⟨v, rfl⟩ := hblk_mem b hb
          exact pkt_comp_pair_lt2 (.var v) (by sp_pkt_depth) (by dsimp only [spPktW]; sp_pkt_size))
        (by sp_pkt_depth) (by dsimp only [spPktW]; sp_pkt_size)
      have hc_sw := PKTDerives.struct hc3 (fun x hx => hx)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
        (Γ' := [.th (lineqThresh l₁) (lineqLits l₁), .th (lineqThresh l₂) (lineqLits l₂)])
        (Δ' := [.th ((spAddCancelBlocks l₁ l₂).length + 1) (spAddCancelBlocks l₁ l₂).flatten,
          .th (m + 1) (lineqLits (l₁.add l₂))])
        (by sp_pkt_depth) (by dsimp only [spPktW]; sp_pkt_size)
      have hc_fin := PKTDerives.cutGen
        (.th ((spAddCancelBlocks l₁ l₂).length + 1) (spAddCancelBlocks l₁ l₂).flatten)
        hc_sw href_blk
        (Γ := [.th (lineqThresh l₁) (lineqLits l₁), .th (lineqThresh l₂) (lineqLits l₂)])
        (Δ := [.th (m + 1) (lineqLits (l₁.add l₂))])
        (fun x hx => hx) (fun x hx => hx) (fun _ hx => by cases hx) (fun _ hx => by cases hx)
        (by sp_pkt_depth) (by sp_pkt_depth) (by dsimp only [spPktW]; sp_pkt_size)
      refine hc_fin.steps_le ?_
      rw [List.length_append]
      have hcb1 : spCube3 ((lineqLits l₁).length + (lineqLits l₂).length + 2) ≤ 8 * (M + 4) ^ 3 :=
        sp_cube3_le (Q := M + 4) (by omega)
      have hcb2 : spCube3 ((lineqLits (l₁.add l₂)).length + (spAddCancelBlocks l₁ l₂).flatten.length + 2) ≤
          8 * (M + 4) ^ 3 := sp_cube3_le (Q := M + 4) (by omega)
      have hcb3 : spCube3 (2 * M + 2) ≤ 8 * (M + 4) ^ 3 := sp_cube3_le (Q := M + 4) (by omega)
      have hQ3_le : (M + 4) ^ 3 ≤ (M + 4) ^ 4 :=
        Nat.pow_le_pow_right hQ1 (by decide : 3 ≤ 4)
      have hQ2_le : (M + 4) ^ 2 ≤ (M + 4) ^ 5 :=
        Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 5)
      have hQ15 : M + 4 ≤ (M + 4) ^ 5 := by
        have := Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 5); rwa [Nat.pow_one] at this
      have hQ4_mul : ∀ c : Nat, c * (M + 4) * (M + 4) ^ 3 ≤ c * (M + 4) ^ 5 := fun c => by
        have h1 : (M + 4) * (M + 4) ^ 3 = (M + 4) ^ 4 := by
          rw [Nat.mul_comm, ← Nat.pow_succ]
        rw [Nat.mul_assoc, h1]
        exact Nat.mul_le_mul_left c (Nat.pow_le_pow_right hQ1 (by decide : 4 ≤ 5))
      have hsup_bd : ((lineqLits l₁).length + 1) *
            (60 * spCube3 ((lineqLits l₁).length + (lineqLits l₂).length + 2) +
              20 * (lineqThresh l₂ + 2) * ((lineqLits l₁).length + (lineqLits l₂).length + 2)) +
          14 * ((lineqLits l₁).length + 1) * (lineqThresh l₁ + 1) + 3 * lineqThresh l₁ + 10 ≤
          1000 * (M + 4) ^ 5 := by
        have hp1 := sp_mul_pow1_pow2_le_pow5 (a := 20) (b := 2) hQ1
          (show 20 * (lineqThresh l₂ + 2) ≤ 20 * (M + 4) by omega)
          (show (lineqLits l₁).length + (lineqLits l₂).length + 2 ≤ 2 * (M + 4) ^ 2 by
            have := Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 2); rw [Nat.pow_one] at this; omega)
        have hm1 : 60 * spCube3 ((lineqLits l₁).length + (lineqLits l₂).length + 2) +
            20 * (lineqThresh l₂ + 2) * ((lineqLits l₁).length + (lineqLits l₂).length + 2) ≤
            520 * (M + 4) ^ 3 := by
          have ht2 : 20 * (lineqThresh l₂ + 2) * ((lineqLits l₁).length + (lineqLits l₂).length + 2) ≤
              40 * (M + 4) ^ 3 := by
            have hq2 := Nat.mul_le_mul (show 20 * (lineqThresh l₂ + 2) ≤ 20 * (M + 4) by omega)
              (show (lineqLits l₁).length + (lineqLits l₂).length + 2 ≤ 2 * (M + 4) by omega)
            have hq3 : (20 * (M + 4)) * (2 * (M + 4)) = 40 * (M + 4) ^ 2 := sp_mul_const_sq 20 2 (M + 4)
            rw [hq3] at hq2
            exact Nat.le_trans hq2 (Nat.mul_le_mul_left 40 (Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 3)))
          omega
        have hm2 : ((lineqLits l₁).length + 1) *
            (60 * spCube3 ((lineqLits l₁).length + (lineqLits l₂).length + 2) +
              20 * (lineqThresh l₂ + 2) * ((lineqLits l₁).length + (lineqLits l₂).length + 2)) ≤
            520 * (M + 4) ^ 5 := by
          have ha := Nat.mul_le_mul (show (lineqLits l₁).length + 1 ≤ M + 4 by omega) hm1
          have h5 := hQ4_mul 520
          have heq : (M + 4) * (520 * (M + 4) ^ 3) = 520 * (M + 4) * (M + 4) ^ 3 := by
            rw [Nat.mul_left_comm (M + 4) 520, Nat.mul_assoc]
          rw [heq] at ha; exact Nat.le_trans ha h5
        have hm3 : 14 * ((lineqLits l₁).length + 1) * (lineqThresh l₁ + 1) ≤ 14 * (M + 4) ^ 5 := by
          have h := Nat.mul_le_mul (show 14 * ((lineqLits l₁).length + 1) ≤ 14 * (M + 4) by omega)
            (show lineqThresh l₁ + 1 ≤ M + 4 by omega)
          have hq : 14 * (M + 4) * (M + 4) = 14 * (M + 4) ^ 2 := by rw [Nat.pow_two, Nat.mul_assoc]
          rw [hq] at h; exact Nat.le_trans h (Nat.mul_le_mul_left 14 hQ2_le)
        omega
      have hmo_bd : 14 * ((lineqLits l₁).length + (lineqLits l₂).length + 1) *
            (lineqThresh l₁ + lineqThresh l₂ + 1) + 3 * (lineqThresh l₁ + lineqThresh l₂) + 2 ≤
          100 * (M + 4) ^ 5 := by
        have h := Nat.mul_le_mul
          (show 14 * ((lineqLits l₁).length + (lineqLits l₂).length + 1) ≤ 28 * (M + 4) by omega)
          (show lineqThresh l₁ + lineqThresh l₂ + 1 ≤ 2 * (M + 4) by omega)
        have hq : 28 * (M + 4) * (2 * (M + 4)) = 56 * (M + 4) ^ 2 := sp_mul_const_sq 28 2 (M + 4)
        rw [hq] at h
        have := Nat.le_trans h (Nat.mul_le_mul_left 56 hQ2_le)
        omega
      have hp_bd : 160 * ((lineqLits l₁).length + (lineqLits l₂).length + 1) *
            ((lineqLits l₁).length + (lineqLits l₂).length + 4) *
            ((lineqLits l₁).length + (lineqLits l₂).length + 4) *
            (m + 1 + (spAddCancelBlocks l₁ l₂).length + 1) + 10 ≤
          5000 * (M + 4) ^ 5 := by
        have h4 := sp_mul4_le_pow5 (a := 2) (b := 2) (c := 2) (e := 2) hQ1
          (show (lineqLits l₁).length + (lineqLits l₂).length + 1 ≤ 2 * (M + 4) by omega)
          (show (lineqLits l₁).length + (lineqLits l₂).length + 4 ≤ 2 * (M + 4) by omega)
          (show (lineqLits l₁).length + (lineqLits l₂).length + 4 ≤ 2 * (M + 4) by omega)
          (show m + 1 + (spAddCancelBlocks l₁ l₂).length + 1 ≤ 2 * (M + 4) by omega)
        have h160 := Nat.mul_le_mul_left 160 h4
        simp only [Nat.mul_assoc] at h160 ⊢
        omega
      have hsub_bd : ((lineqLits (l₁.add l₂)).length + 1) *
            (100 * spCube3 ((lineqLits (l₁.add l₂)).length + (spAddCancelBlocks l₁ l₂).flatten.length + 2) +
              20 * ((spAddCancelBlocks l₁ l₂).length + 3) *
                ((lineqLits (l₁.add l₂)).length + (spAddCancelBlocks l₁ l₂).flatten.length + 2)) +
          14 * ((lineqLits (l₁.add l₂)).length + (spAddCancelBlocks l₁ l₂).flatten.length + 1) *
            (m + (spAddCancelBlocks l₁ l₂).length + 2) +
          3 * (m + (spAddCancelBlocks l₁ l₂).length + 1) + 12 ≤
          2000 * (M + 4) ^ 5 := by
        have ht2 : 20 * ((spAddCancelBlocks l₁ l₂).length + 3) *
              ((lineqLits (l₁.add l₂)).length + (spAddCancelBlocks l₁ l₂).flatten.length + 2) ≤
            40 * (M + 4) ^ 3 := by
          have h := Nat.mul_le_mul
            (show 20 * ((spAddCancelBlocks l₁ l₂).length + 3) ≤ 20 * (M + 4) by omega)
            (show (lineqLits (l₁.add l₂)).length + (spAddCancelBlocks l₁ l₂).flatten.length + 2 ≤
              2 * (M + 4) by omega)
          have hq : 20 * (M + 4) * (2 * (M + 4)) = 40 * (M + 4) ^ 2 := sp_mul_const_sq 20 2 (M + 4)
          rw [hq] at h
          exact Nat.le_trans h (Nat.mul_le_mul_left 40 (Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 3)))
        have hm1 : 100 * spCube3 ((lineqLits (l₁.add l₂)).length + (spAddCancelBlocks l₁ l₂).flatten.length + 2) +
            20 * ((spAddCancelBlocks l₁ l₂).length + 3) *
              ((lineqLits (l₁.add l₂)).length + (spAddCancelBlocks l₁ l₂).flatten.length + 2) ≤
            840 * (M + 4) ^ 3 :=
          Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left 100 hcb2) ht2) (by omega)
        have hm2 : ((lineqLits (l₁.add l₂)).length + 1) *
            (100 * spCube3 ((lineqLits (l₁.add l₂)).length + (spAddCancelBlocks l₁ l₂).flatten.length + 2) +
              20 * ((spAddCancelBlocks l₁ l₂).length + 3) *
                ((lineqLits (l₁.add l₂)).length + (spAddCancelBlocks l₁ l₂).flatten.length + 2)) ≤
            840 * (M + 4) ^ 5 := by
          have ha := Nat.mul_le_mul (show (lineqLits (l₁.add l₂)).length + 1 ≤ M + 4 by omega) hm1
          have h5 := hQ4_mul 840
          have heq : (M + 4) * (840 * (M + 4) ^ 3) = 840 * (M + 4) * (M + 4) ^ 3 := by
            rw [Nat.mul_left_comm (M + 4) 840, Nat.mul_assoc]
          rw [heq] at ha; exact Nat.le_trans ha h5
        have hm3 : 14 * ((lineqLits (l₁.add l₂)).length + (spAddCancelBlocks l₁ l₂).flatten.length + 1) *
            (m + (spAddCancelBlocks l₁ l₂).length + 2) ≤ 56 * (M + 4) ^ 5 := by
          have h := Nat.mul_le_mul
            (show 14 * ((lineqLits (l₁.add l₂)).length + (spAddCancelBlocks l₁ l₂).flatten.length + 1) ≤
              28 * (M + 4) by omega)
            (show m + (spAddCancelBlocks l₁ l₂).length + 2 ≤ 2 * (M + 4) by omega)
          have hq : 28 * (M + 4) * (2 * (M + 4)) = 56 * (M + 4) ^ 2 := sp_mul_const_sq 28 2 (M + 4)
          rw [hq] at h; exact Nat.le_trans h (Nat.mul_le_mul_left 56 hQ2_le)
        omega
      have href_bd : (spAddCancelBlocks l₁ l₂).length * refuteAtMostOneStepCost M (2 * M) 16 + 2 ≤
          20000 * (M + 4) ^ 5 := by
        have hrc : refuteAtMostOneStepCost M (2 * M) 16 ≤ 3000 * (M + 4) ^ 4 := by
          rw [refuteAtMostOneStepCost_eq]
          have ht1 : 20 * (M + 3) * (2 * M + 2) ≤ 40 * (M + 4) ^ 3 := by
            have h := Nat.mul_le_mul (show 20 * (M + 3) ≤ 20 * (M + 4) by omega)
              (show 2 * M + 2 ≤ 2 * (M + 4) by omega)
            have hq : 20 * (M + 4) * (2 * (M + 4)) = 40 * (M + 4) ^ 2 := sp_mul_const_sq 20 2 (M + 4)
            rw [hq] at h
            exact Nat.le_trans h (Nat.mul_le_mul_left 40 (Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 3)))
          have hm1 : (2 * M + 1) * (100 * spCube3 (2 * M + 2) + 20 * (M + 3) * (2 * M + 2)) ≤
              1680 * (M + 4) ^ 4 := by
            have ha := Nat.mul_le_mul (show 2 * M + 1 ≤ 2 * (M + 4) by omega)
              (Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left 100 hcb3) ht1) (by omega) :
                100 * spCube3 (2 * M + 2) + 20 * (M + 3) * (2 * M + 2) ≤ 840 * (M + 4) ^ 3)
            have hq : 2 * (M + 4) * (840 * (M + 4) ^ 3) = 1680 * (M + 4) ^ 4 := by
              rw [Nat.mul_assoc 2 (M + 4), Nat.mul_left_comm (M + 4) 840, ← Nat.pow_succ',
                ← Nat.mul_assoc]
            rwa [hq] at ha
          have hm2 : 14 * (2 * M + 1) * (M + 3) ≤ 28 * (M + 4) ^ 4 := by
            have h := Nat.mul_le_mul (show 14 * (2 * M + 1) ≤ 28 * (M + 4) by omega)
              (show M + 3 ≤ M + 4 by omega)
            have hq : 28 * (M + 4) * (M + 4) = 28 * (M + 4) ^ 2 := by rw [Nat.pow_two, Nat.mul_assoc]
            rw [hq] at h
            exact Nat.le_trans h (Nat.mul_le_mul_left 28 (Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 4)))
          have hQ14 := Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 4)
          rw [Nat.pow_one] at hQ14
          have h14 : 1 ≤ (M + 4) ^ 4 := Nat.pow_pos hQ1
          omega
        have hm := Nat.mul_le_mul (show (spAddCancelBlocks l₁ l₂).length ≤ M + 4 by omega) hrc
        have hq : (M + 4) * (3000 * (M + 4) ^ 4) = 3000 * (M + 4) ^ 5 := by
          rw [Nat.mul_left_comm (M + 4) 3000, ← Nat.pow_succ']
        rw [hq] at hm; omega
      dsimp only [spUnitCost]
      generalize (lineqLits l₁).length = a₁ at hsup_bd hmo_bd hp_bd ⊢
      generalize (lineqLits l₂).length = a₂ at hsup_bd hmo_bd hp_bd ⊢
      generalize (lineqLits (l₁.add l₂)).length = a₃ at hsub_bd ⊢
      generalize (spAddCancelBlocks l₁ l₂).flatten.length = fl at hsub_bd ⊢
      generalize (spAddCancelBlocks l₁ l₂).length = K at hmo_bd hp_bd hsub_bd href_bd ⊢
      generalize lineqThresh l₁ = t₁ at hsup_bd hmo_bd ⊢
      generalize lineqThresh l₂ = t₂ at hsup_bd hmo_bd ⊢
      generalize refuteAtMostOneStepCost M (2 * M) 16 = R at href_bd ⊢
      generalize spCube3 (a₁ + a₂ + 2) = c₁ at hsup_bd ⊢
      generalize spCube3 (a₃ + fl + 2) = c₂ at hsub_bd ⊢
      rw [show m + 1 + K + 1 = m + K + 2 by omega] at hp_bd
      rw [show m + K + 1 + 1 = m + K + 2 by omega]
      omega

/-- Replicate `[Th_t xs] ⇒ [Th_{k * t} ((replicate k xs).flatten)]` by induction on `k`. -/
private theorem pkt_sp_scale_rep {n : Nat} {cnf : CNF n} {d M t : Nat} (hd : 1 ≤ d) (hM1 : 1 ≤ M)
    (ht : t ≤ M) (xs : List (PKTFormula n)) (hxl : xs.length ≤ M)
    (hxd : PKTFormula.depth.maxDepth xs = 0)
    (hxs : PKTFormula.size.sumSize xs ≤ 2 * xs.length) :
    ∀ k : Nat, k ≤ M → k * xs.length ≤ M →
      PKTDerives cnf [] d (spPktW M)
        ⟨[.th t xs], [.th (k * t) (List.replicate k xs).flatten]⟩
        (k * (1000 * (M + 4) ^ 4) + 2)
  | 0, _, _ => by
      simp only [Nat.zero_mul, Nat.zero_add, List.replicate_zero, List.flatten_nil]
      exact (PKTDerives.thZeroR [] (Γ := [.th t xs]) (Δ := []) (by sp_pkt_depth)
        (by dsimp only [spPktW]; sp_pkt_size)).steps_le (by omega)
  | k + 1, hk, hlen => by
      have hQ1 : 1 ≤ M + 4 := by omega
      have hlen_sub : k * xs.length ≤ M := by
        rw [Nat.succ_mul] at hlen; omega
      have ih := pkt_sp_scale_rep (cnf := cnf) hd hM1 ht xs hxl hxd hxs k (by omega) hlen_sub
      have hrep_len : (List.replicate k xs).flatten.length = k * xs.length :=
        length_flatten_replicate xs k
      have hrep_d : PKTFormula.depth.maxDepth (List.replicate k xs).flatten = 0 := by
        apply Nat.eq_zero_of_le_zero
        rw [PKTFormula.maxDepth_le_iff]
        intro f hf
        obtain ⟨b, hb, hfb⟩ := List.mem_flatten.mp hf
        rw [(List.mem_replicate.mp hb).2] at hfb
        have := PKTFormula.depth_le_maxDepth_of_mem hfb
        omega
      have hrep_s : PKTFormula.size.sumSize (List.replicate k xs).flatten ≤ 2 * (k * xs.length) := by
        have hs_all : ∀ k' : Nat,
            PKTFormula.size.sumSize (List.replicate k' xs).flatten =
              k' * PKTFormula.size.sumSize xs := by
          intro k'
          induction k' with
          | zero => simp [PKTFormula.size.sumSize]
          | succ m ihm =>
              rw [List.replicate_succ, List.flatten_cons, PKTFormula.sumSize_append, ihm,
                Nat.succ_mul, Nat.add_comm]
        rw [hs_all k]
        have := Nat.mul_le_mul_left k hxs
        rw [← Nat.mul_assoc, Nat.mul_comm k 2, Nat.mul_assoc] at this
        exact this
      have hxs_le : xs.length ≤ M := by
        rw [Nat.succ_mul] at hlen; omega
      have hsup := pkt_th_superadd_sp (cnf := cnf) (d := d) (w := spPktW M)
        t (k * t) xs (List.replicate k xs).flatten
        (by sp_pkt_depth) (by dsimp only [spPktW]; sp_pkt_size)
      have hsup_sw := PKTDerives.swapL hsup (by sp_pkt_depth) (by dsimp only [spPktW]; sp_pkt_size)
      have hc1 := PKTDerives.cutGen (.th (k * t) (List.replicate k xs).flatten)
        ih hsup_sw (Γ := [.th t xs]) (Δ := [.th (t + k * t) (xs ++ (List.replicate k xs).flatten)])
        (fun x hx => hx) (fun _ hx => by cases hx)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_cons_self
          · cases hx')
        (fun x hx => hx)
        (by sp_pkt_depth) (by sp_pkt_depth) (by dsimp only [spPktW]; sp_pkt_size)
      have hsucc_eq : t + k * t = (k + 1) * t := by rw [Nat.succ_mul, Nat.add_comm]
      have hfl_eq : xs ++ (List.replicate k xs).flatten = (List.replicate (k + 1) xs).flatten := by
        rw [List.replicate_succ, List.flatten_cons]
      rw [hsucc_eq, hfl_eq] at hc1
      refine hc1.steps_le ?_
      have hcb : spCube3 (xs.length + (List.replicate k xs).flatten.length + 2) ≤ 8 * (M + 4) ^ 3 :=
        sp_cube3_le (Q := M + 4) (by rw [hrep_len]; rw [Nat.succ_mul] at hlen; omega)
      have hkt : k * t ≤ (M + 4) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
      have ht2 : 20 * (k * t + 2) * (xs.length + (List.replicate k xs).flatten.length + 2) ≤
          40 * (M + 4) ^ 3 := by
        have h1 : k * t + 2 ≤ 2 * (M + 4) ^ 2 := by
          have : 4 ≤ (M + 4) ^ 2 := by
            rw [Nat.pow_two]; exact Nat.mul_le_mul (show 2 ≤ M + 4 by omega) (show 2 ≤ M + 4 by omega)
          omega
        have hm := Nat.mul_le_mul (show 20 * (k * t + 2) ≤ 40 * (M + 4) ^ 2 by omega)
          (show xs.length + (List.replicate k xs).flatten.length + 2 ≤ M + 4 by
            rw [hrep_len]; rw [Nat.succ_mul] at hlen; omega)
        have hq : 40 * (M + 4) ^ 2 * (M + 4) = 40 * (M + 4) ^ 3 := by
          rw [Nat.mul_assoc, ← Nat.pow_succ]
        rwa [hq] at hm
      have hm1 : (xs.length + 1) *
          (60 * spCube3 (xs.length + (List.replicate k xs).flatten.length + 2) +
            20 * (k * t + 2) * (xs.length + (List.replicate k xs).flatten.length + 2)) ≤
          520 * (M + 4) ^ 4 := by
        have ha := Nat.mul_le_mul (show xs.length + 1 ≤ M + 4 by omega)
          (show 60 * spCube3 (xs.length + (List.replicate k xs).flatten.length + 2) +
            20 * (k * t + 2) * (xs.length + (List.replicate k xs).flatten.length + 2) ≤
            520 * (M + 4) ^ 3 by omega)
        have hq : (M + 4) * (520 * (M + 4) ^ 3) = 520 * (M + 4) ^ 4 := by
          rw [Nat.mul_left_comm (M + 4) 520, ← Nat.pow_succ']
        rwa [hq] at ha
      have hm2 : 14 * (xs.length + 1) * (t + 1) ≤ 14 * (M + 4) ^ 4 := by
        have h := Nat.mul_le_mul (show 14 * (xs.length + 1) ≤ 14 * (M + 4) by omega)
          (show t + 1 ≤ M + 4 by omega)
        have hq : 14 * (M + 4) * (M + 4) = 14 * (M + 4) ^ 2 := by rw [Nat.pow_two, Nat.mul_assoc]
        rw [hq] at h
        exact Nat.le_trans h (Nat.mul_le_mul_left 14 (Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 4)))
      have hQ14 : M + 4 ≤ (M + 4) ^ 4 := by
        have := Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 4); rwa [Nat.pow_one] at this
      have h14 : 1 ≤ (M + 4) ^ 4 := Nat.pow_pos hQ1
      rw [Nat.succ_mul k (1000 * (M + 4) ^ 4)]
      omega

/-- Depth-`1` `PKT` derivation of `[lineqToPKT l] ⇒ [lineqToPKT (l.scale k)]`. -/
private theorem pkt_sp_scale {n : Nat} {cnf : CNF n} {d M : Nat} (hd : 1 ≤ d) (hM1 : 1 ≤ M)
    (k : Nat) (l : CPLineq n) (hk : k ≤ M)
    (hl_len : (lineqLits l).length ≤ M) (ht_le : lineqThresh l ≤ M)
    (hout_l : (lineqLits (l.scale k)).length ≤ M) (hout_t : lineqThresh (l.scale k) ≤ M) :
    PKTDerives cnf [] d (spPktW M)
      ⟨[lineqToPKT l], [lineqToPKT (l.scale k)]⟩ (spUnitCost M) := by
  have hQ1 : 1 ≤ M + 4 := by omega
  have hM5 : 1024 ≤ (M + 4) ^ 5 := Nat.pow_le_pow_left (show 4 ≤ M + 4 by omega) 5
  obtain ⟨hd_out, hs_out⟩ := sp_lineqLits_bounds (l.scale k)
  obtain ⟨hdl, hsl⟩ := sp_lineqLits_bounds l
  dsimp only [lineqToPKT]
  cases ht_eq : lineqThresh (l.scale k) with
  | zero =>
      exact (PKTDerives.thZeroR _ (by sp_pkt_depth) (by dsimp only [spPktW]; sp_pkt_size)).steps_le
        (by dsimp only [spUnitCost]; omega)
  | succ m =>
      obtain ⟨hperm, hsh_eq⟩ := sp_scale_lineq_perm_and_shift k l
      have hrep_len : (List.replicate k (lineqLits l)).flatten.length =
          (lineqLits (l.scale k)).length := hperm.length_eq
      have hkl_le : k * (lineqLits l).length ≤ M := by
        rw [length_flatten_replicate] at hrep_len
        omega
      have hrep := pkt_sp_scale_rep (cnf := cnf) hd hM1 ht_le (lineqLits l) hl_len hdl hsl k hk hkl_le
      have ht_le_kt : m + 1 ≤ k * lineqThresh l := by
        have ht_eq' := ht_eq
        unfold lineqThresh at ht_eq'
        have hrhs : (l.scale k).rhs = (k : Int) * l.rhs := rfl
        rw [hrhs, hsh_eq, Int.natCast_mul, ← Int.mul_add] at ht_eq'
        have h1 : l.rhs + (lineqShift l : Int) ≤ (lineqThresh l : Int) := by
          unfold lineqThresh; omega
        have h2 := Int.mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg k)
        rw [← Int.natCast_mul k (lineqThresh l)] at h2
        omega
      have hrep_d : PKTFormula.depth.maxDepth (List.replicate k (lineqLits l)).flatten = 0 := by
        rw [sp_maxDepth_perm_eq hperm]; exact hd_out
      have hrep_s : PKTFormula.size.sumSize (List.replicate k (lineqLits l)).flatten ≤ 2 * M := by
        rw [PKTFormula.sumSize_perm hperm]; omega
      have hmo := pkt_th_mono (cnf := cnf) (avail := []) (d := d) (w := spPktW M)
        (a := m + 1) (b := k * lineqThresh l) (List.replicate k (lineqLits l)).flatten
        ht_le_kt (by sp_pkt_depth) (by dsimp only [spPktW]; sp_pkt_size)
      have hc1 := PKTDerives.cutGen
        (.th (k * lineqThresh l) (List.replicate k (lineqLits l)).flatten)
        hrep hmo (Γ := [.th (lineqThresh l) (lineqLits l)])
        (Δ := [.th (m + 1) (List.replicate k (lineqLits l)).flatten])
        (fun x hx => hx) (fun _ hx => by cases hx) (fun _ hx => by cases hx) (fun x hx => hx)
        (by sp_pkt_depth) (by sp_pkt_depth) (by dsimp only [spPktW]; sp_pkt_size)
      have hp_drv := pkt_th_of_perm (cnf := cnf) (avail := []) (d := d) (w := spPktW M)
        (m + 1) hperm (by sp_pkt_depth) (by dsimp only [spPktW]; sp_pkt_size)
      have hc2 := PKTDerives.cutGen
        (.th (m + 1) (List.replicate k (lineqLits l)).flatten)
        hc1 hp_drv (Γ := [.th (lineqThresh l) (lineqLits l)])
        (Δ := [.th (m + 1) (lineqLits (l.scale k))])
        (fun x hx => hx) (fun _ hx => by cases hx) (fun _ hx => by cases hx) (fun x hx => hx)
        (by sp_pkt_depth) (by sp_pkt_depth) (by dsimp only [spPktW]; sp_pkt_size)
      refine hc2.steps_le ?_
      have hk_bd : k * (1000 * (M + 4) ^ 4) ≤ 1000 * (M + 4) ^ 5 := by
        have hm := Nat.mul_le_mul_right (1000 * (M + 4) ^ 4) (show k ≤ M + 4 by omega)
        have hq : (M + 4) * (1000 * (M + 4) ^ 4) = 1000 * (M + 4) ^ 5 := by
          rw [Nat.mul_left_comm (M + 4) 1000, ← Nat.pow_succ']
        rwa [hq] at hm
      have hkt : k * lineqThresh l ≤ (M + 4) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
      have hmo_bd : 14 * ((List.replicate k (lineqLits l)).flatten.length + 1) *
            (k * lineqThresh l + 1) + 3 * (k * lineqThresh l) + 2 ≤ 100 * (M + 4) ^ 5 := by
        have h12 : 1 ≤ (M + 4) ^ 2 := Nat.pow_pos hQ1
        have hm := sp_mul_pow1_pow2_le_pow5 (a := 14) (b := 2) hQ1
          (show 14 * ((List.replicate k (lineqLits l)).flatten.length + 1) ≤ 14 * (M + 4) by omega)
          (show k * lineqThresh l + 1 ≤ 2 * (M + 4) ^ 2 by omega)
        have hp25 := Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 5)
        have := Nat.mul_le_mul_left 3 (Nat.le_trans hkt hp25)
        omega
      have hp_bd : 160 * ((List.replicate k (lineqLits l)).flatten.length + 1) *
            ((List.replicate k (lineqLits l)).flatten.length + 4) *
            ((List.replicate k (lineqLits l)).flatten.length + 4) * (m + 1 + 1) + 10 ≤
          3000 * (M + 4) ^ 5 := by
        have h4 := sp_mul4_le_pow5 (a := 2) (b := 2) (c := 2) (e := 2) hQ1
          (show (List.replicate k (lineqLits l)).flatten.length + 1 ≤ 2 * (M + 4) by omega)
          (show (List.replicate k (lineqLits l)).flatten.length + 4 ≤ 2 * (M + 4) by omega)
          (show (List.replicate k (lineqLits l)).flatten.length + 4 ≤ 2 * (M + 4) by omega)
          (show m + 1 + 1 ≤ 2 * (M + 4) by omega)
        have h160 := Nat.mul_le_mul_left 160 h4
        simp only [Nat.mul_assoc] at h160 ⊢
        omega
      dsimp only [spUnitCost]; omega

/-- **Depth-`1` Slab Dichotomy in `PKT` (`pkt_sp_dichotomy`):**
Derives `⇒ lineqToPKT q, lineqToPKT (negSlab q)` for any integer query `q : CPLineq n`. -/
private theorem pkt_sp_dichotomy {n : Nat} {cnf : CNF n} {d M : Nat} (hd : 1 ≤ d) (hM1 : 1 ≤ M)
    (q : CPLineq n)
    (hq_w : lineqUnaryWeight q ≤ M) (hnq_w : lineqUnaryWeight (negSlab q) ≤ M) :
    PKTDerives cnf [] d (spPktW M)
      ⟨[], [lineqToPKT q, lineqToPKT (negSlab q)]⟩ (spUnitCost M) := by
  have hQ1 : 1 ≤ M + 4 := by omega
  have hM5 : 1024 ≤ (M + 4) ^ 5 := Nat.pow_le_pow_left (show 4 ≤ M + 4 by omega) 5
  obtain ⟨hlq, hshq, htq, _⟩ := lineqUnaryWeight_bounds q
  obtain ⟨hlnq, hshnq, htnq, _⟩ := lineqUnaryWeight_bounds (negSlab q)
  obtain ⟨hdq, hsq⟩ := sp_lineqLits_bounds q
  obtain ⟨hdnq, hsnq⟩ := sp_lineqLits_bounds (negSlab q)
  dsimp only [lineqToPKT]
  cases ht1 : lineqThresh q with
  | zero =>
      have hz := PKTDerives.thZeroR (cnf := cnf) (avail := []) (d := d) (w := spPktW M)
        (lineqLits q) (Γ := []) (Δ := [.th (lineqThresh (negSlab q)) (lineqLits (negSlab q))])
        (by sp_pkt_depth) (by dsimp only [spPktW]; sp_pkt_size)
      exact hz.steps_le (by dsimp only [spUnitCost]; omega)
  | succ a =>
      cases ht2 : lineqThresh (negSlab q) with
      | zero =>
          have hz := PKTDerives.thZeroR (cnf := cnf) (avail := []) (d := d) (w := spPktW M)
            (lineqLits (negSlab q)) (Γ := []) (Δ := []) (by sp_pkt_depth)
            (by dsimp only [spPktW]; sp_pkt_size)
          have hst := PKTDerives.struct hz (fun _ h => h)
            (fun x hx => List.mem_cons_of_mem _ hx)
            (Γ' := []) (Δ' := [.th (a + 1) (lineqLits q), .th 0 (lineqLits (negSlab q))])
            (by sp_pkt_depth) (by dsimp only [spPktW]; sp_pkt_size)
          exact hst.steps_le (by dsimp only [spUnitCost]; omega)
      | succ b =>
          obtain ⟨hperm, hblen_sh, hblen_q⟩ := sp_dichotomy_perm_and_shift q
          have hab_eq : a + b + 1 = (spDichotomyBlocks q).length := by
            have ht1' := ht1; have ht2' := ht2
            unfold lineqThresh at ht1' ht2'
            have hrhs : (negSlab q).rhs = 1 - q.rhs := rfl
            rw [hrhs] at ht2'
            omega
          have hblk_mem : ∀ blk ∈ spDichotomyBlocks q,
              ∃ v : Fin n, blk = [.var v, .neg (.var v)] := fun blk hb => by
            dsimp only [spDichotomyBlocks] at hb
            obtain ⟨v, _, hbv⟩ := List.mem_flatMap.mp hb
            exact ⟨v, (List.mem_replicate.mp hbv).2⟩
          have hfl_len : (spDichotomyBlocks q).flatten.length =
              (lineqLits q).length + (lineqLits (negSlab q)).length := by
            have h := hperm.length_eq
            rwa [List.length_append] at h
          have hfl_d : PKTFormula.depth.maxDepth (spDichotomyBlocks q).flatten = 0 := by
            rw [sp_maxDepth_perm_eq hperm]
            rw [PKTFormula.maxDepth_append, hdq, hdnq]; rfl
          have hfl_s : PKTFormula.size.sumSize (spDichotomyBlocks q).flatten ≤
              2 * ((lineqLits q).length + (lineqLits (negSlab q)).length) := by
            rw [PKTFormula.sumSize_perm hperm, PKTFormula.sumSize_append]; omega
          have hsum := pkt_th_sum_ones (cnf := cnf) (avail := []) (d := d) (w := spPktW M)
            M (2 * M) 10 (spDichotomyBlocks q) (by omega) (by omega)
            (fun blk hb => by
              obtain ⟨v, rfl⟩ := hblk_mem blk hb
              exact pkt_comp_pair_ge1 (.var v) (by sp_pkt_depth)
                (by dsimp only [spPktW, PKTFormula.size]; omega))
            (by sp_pkt_depth) (by dsimp only [spPktW]; sp_pkt_size)
          have hp_drv := pkt_th_of_perm (cnf := cnf) (avail := []) (d := d) (w := spPktW M)
            (spDichotomyBlocks q).length hperm (by sp_pkt_depth)
            (by dsimp only [spPktW]; sp_pkt_size)
          have hc1 := PKTDerives.mp0 hsum hp_drv (by sp_pkt_depth) (by sp_pkt_depth)
            (by dsimp only [spPktW]; sp_pkt_size)
          rw [← hab_eq] at hc1
          have hsub := pkt_th_subadd_sp (cnf := cnf) (d := d) (w := spPktW M)
            a b (lineqLits q) (lineqLits (negSlab q))
            (by sp_pkt_depth) (by dsimp only [spPktW]; sp_pkt_size)
          have hc2 := PKTDerives.mp0 hc1 hsub (by sp_pkt_depth) (by sp_pkt_depth)
            (by dsimp only [spPktW]; sp_pkt_size)
          refine hc2.steps_le ?_
          have hcb1 : spCube3 (2 * M + 2) ≤ 8 * (M + 4) ^ 3 := sp_cube3_le (Q := M + 4) (by omega)
          have hcb2 : spCube3 ((lineqLits q).length + (lineqLits (negSlab q)).length + 2) ≤
              8 * (M + 4) ^ 3 := sp_cube3_le (Q := M + 4) (by omega)
          have hQ2_le : (M + 4) ^ 2 ≤ (M + 4) ^ 5 :=
            Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 5)
          have hQ15 : M + 4 ≤ (M + 4) ^ 5 := by
            have := Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 5); rwa [Nat.pow_one] at this
          have hsum_bd : (spDichotomyBlocks q).length * sumOnesStepCost M (2 * M) 10 + 2 ≤
              10000 * (M + 4) ^ 5 := by
            have hsc : sumOnesStepCost M (2 * M) 10 ≤ 2000 * (M + 4) ^ 4 := by
              rw [sumOnesStepCost_eq]
              have ht1' : 20 * (M + 2) * (2 * M + 2) ≤ 40 * (M + 4) ^ 3 := by
                have h := Nat.mul_le_mul (show 20 * (M + 2) ≤ 20 * (M + 4) by omega)
                  (show 2 * M + 2 ≤ 2 * (M + 4) by omega)
                have hq : 20 * (M + 4) * (2 * (M + 4)) = 40 * (M + 4) ^ 2 := sp_mul_const_sq 20 2 (M + 4)
                rw [hq] at h
                exact Nat.le_trans h
                  (Nat.mul_le_mul_left 40 (Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 3)))
              have hm1 : (2 * M + 1) * (60 * spCube3 (2 * M + 2) + 20 * (M + 2) * (2 * M + 2)) ≤
                  1040 * (M + 4) ^ 4 := by
                have ha := Nat.mul_le_mul (show 2 * M + 1 ≤ 2 * (M + 4) by omega)
                  (Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left 60 hcb1) ht1') (by omega) :
                    60 * spCube3 (2 * M + 2) + 20 * (M + 2) * (2 * M + 2) ≤ 520 * (M + 4) ^ 3)
                have hq : 2 * (M + 4) * (520 * (M + 4) ^ 3) = 1040 * (M + 4) ^ 4 := by
                  rw [Nat.mul_assoc 2 (M + 4), Nat.mul_left_comm (M + 4) 520, ← Nat.pow_succ',
                    ← Nat.mul_assoc]
                rwa [hq] at ha
              have hQ14 := Nat.pow_le_pow_right hQ1 (by decide : 1 ≤ 4)
              rw [Nat.pow_one] at hQ14
              have h14 : 1 ≤ (M + 4) ^ 4 := Nat.pow_pos hQ1
              omega
            have hm := Nat.mul_le_mul (show (spDichotomyBlocks q).length ≤ M + 4 by omega) hsc
            have hq : (M + 4) * (2000 * (M + 4) ^ 4) = 2000 * (M + 4) ^ 5 := by
              rw [Nat.mul_left_comm (M + 4) 2000, ← Nat.pow_succ']
            rw [hq] at hm; omega
          have hp_bd : 160 * ((spDichotomyBlocks q).flatten.length + 1) *
                ((spDichotomyBlocks q).flatten.length + 4) *
                ((spDichotomyBlocks q).flatten.length + 4) *
                ((spDichotomyBlocks q).length + 1) + 10 ≤
              5000 * (M + 4) ^ 5 := by
            have h4 := sp_mul4_le_pow5 (a := 2) (b := 2) (c := 2) (e := 2) hQ1
              (show (spDichotomyBlocks q).flatten.length + 1 ≤ 2 * (M + 4) by omega)
              (show (spDichotomyBlocks q).flatten.length + 4 ≤ 2 * (M + 4) by omega)
              (show (spDichotomyBlocks q).flatten.length + 4 ≤ 2 * (M + 4) by omega)
              (show (spDichotomyBlocks q).length + 1 ≤ 2 * (M + 4) by omega)
            have h160 := Nat.mul_le_mul_left 160 h4
            simp only [Nat.mul_assoc] at h160 ⊢
            omega
          have hsub_bd : ((lineqLits q).length + 1) *
                (100 * spCube3 ((lineqLits q).length + (lineqLits (negSlab q)).length + 2) +
                  20 * (b + 3) * ((lineqLits q).length + (lineqLits (negSlab q)).length + 2)) +
              14 * ((lineqLits q).length + (lineqLits (negSlab q)).length + 1) * (a + b + 2) +
              3 * (a + b + 1) + 12 ≤ 2000 * (M + 4) ^ 5 := by
            have ht2' : 20 * (b + 3) * ((lineqLits q).length + (lineqLits (negSlab q)).length + 2) ≤
                40 * (M + 4) ^ 3 := by
              have h := Nat.mul_le_mul (show 20 * (b + 3) ≤ 20 * (M + 4) by omega)
                (show (lineqLits q).length + (lineqLits (negSlab q)).length + 2 ≤
                  2 * (M + 4) by omega)
              have hq : 20 * (M + 4) * (2 * (M + 4)) = 40 * (M + 4) ^ 2 := sp_mul_const_sq 20 2 (M + 4)
              rw [hq] at h
              exact Nat.le_trans h
                (Nat.mul_le_mul_left 40 (Nat.pow_le_pow_right hQ1 (by decide : 2 ≤ 3)))
            have hm1 : ((lineqLits q).length + 1) *
                (100 * spCube3 ((lineqLits q).length + (lineqLits (negSlab q)).length + 2) +
                  20 * (b + 3) * ((lineqLits q).length + (lineqLits (negSlab q)).length + 2)) ≤
                840 * (M + 4) ^ 5 := by
              have ha := Nat.mul_le_mul (show (lineqLits q).length + 1 ≤ M + 4 by omega)
                (Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_left 100 hcb2) ht2') (by omega) :
                  100 * spCube3 ((lineqLits q).length + (lineqLits (negSlab q)).length + 2) +
                    20 * (b + 3) * ((lineqLits q).length + (lineqLits (negSlab q)).length + 2) ≤
                    840 * (M + 4) ^ 3)
              have hq : (M + 4) * (840 * (M + 4) ^ 3) = 840 * (M + 4) ^ 4 := by
                rw [Nat.mul_left_comm (M + 4) 840, ← Nat.pow_succ']
              rw [hq] at ha
              exact Nat.le_trans ha
                (Nat.mul_le_mul_left 840 (Nat.pow_le_pow_right hQ1 (by decide : 4 ≤ 5)))
            have hm2 : 14 * ((lineqLits q).length + (lineqLits (negSlab q)).length + 1) * (a + b + 2) ≤
                56 * (M + 4) ^ 5 := by
              have h := Nat.mul_le_mul
                (show 14 * ((lineqLits q).length + (lineqLits (negSlab q)).length + 1) ≤
                  28 * (M + 4) by omega)
                (show a + b + 2 ≤ 2 * (M + 4) by omega)
              have hq : 28 * (M + 4) * (2 * (M + 4)) = 56 * (M + 4) ^ 2 := sp_mul_const_sq 28 2 (M + 4)
              rw [hq] at h; exact Nat.le_trans h (Nat.mul_le_mul_left 56 hQ2_le)
            omega
          dsimp only [spUnitCost]
          rw [hab_eq]
          generalize (spDichotomyBlocks q).length = K at hsum_bd hp_bd hab_eq ⊢
          generalize (spDichotomyBlocks q).flatten.length = fl at hp_bd ⊢
          generalize (lineqLits q).length = a₁ at hsub_bd ⊢
          generalize (lineqLits (negSlab q)).length = a₂ at hsub_bd ⊢
          generalize sumOnesStepCost M (2 * M) 10 = S at hsum_bd ⊢
          generalize spCube3 (a₁ + a₂ + 2) = c₂ at hsub_bd ⊢
          omega

private theorem lineqThresh_zero_eq_zero (n : Nat) : lineqThresh (CPLineq.zero n) = 0 := by
  have hs0 : lineqShift (CPLineq.zero n) = 0 := by
    dsimp only [lineqShift, CPLineq.zero]
    suffices ∀ vs : List (Fin n), shiftSum (fun _ => (0 : Int)) vs = 0 from this _
    intro vs; induction vs with | nil => rfl | cons _ _ ih => simp [shiftSum, coeffShift, ih]
  dsimp only [lineqThresh]; rw [hs0]; rfl

private theorem lineqThresh_boxNonneg_eq_zero {n : Nat} (v : Fin n) :
    lineqThresh (spBoxNonneg v) = 0 := by
  have hs0 : lineqShift (spBoxNonneg v) = 0 := by
    dsimp only [lineqShift, spBoxNonneg]
    suffices ∀ vs : List (Fin n), shiftSum (fun w => if w == v then (1 : Int) else 0) vs = 0 from
      this _
    intro vs
    induction vs with
    | nil => rfl
    | cons u us ih =>
        rw [shiftSum, ih]
        cases (u == v) <;> simp [coeffShift]
  dsimp only [lineqThresh]; rw [hs0]; rfl

private theorem lineqThresh_boxUpper_eq_zero {n : Nat} (v : Fin n) :
    lineqThresh (spBoxUpper v) = 0 := by
  have hs1 : lineqShift (spBoxUpper v) = 1 := by
    dsimp only [lineqShift, spBoxUpper]
    suffices ∀ (vs : List (Fin n)), vs.Nodup →
        shiftSum (fun w => if w == v then (-1 : Int) else 0) vs = if v ∈ vs then 1 else 0 by
      have h := this (List.finRange n) (List.nodup_finRange n)
      simpa [List.mem_finRange] using h
    intro vs hnd
    induction vs with
    | nil => rfl
    | cons u us ih =>
        obtain ⟨hu_nin, hus_nd⟩ := List.nodup_cons.mp hnd
        rw [shiftSum, ih hus_nd]
        by_cases huv : u = v
        · subst huv
          have hbeq : (u == u) = true := beq_self_eq_true u
          simp [hbeq, coeffShift, hu_nin]
        · have hbeq : (u == v) = false := beq_false_of_ne huv
          have hvu : v ≠ u := fun h => huv h.symm
          simp [hbeq, coeffShift, hvu]
  dsimp only [lineqThresh]; rw [hs1]; rfl

private theorem maxDepth_map_lineqToPKT {n : Nat} (ctx : List (CPLineq n)) :
    PKTFormula.depth.maxDepth (ctx.map lineqToPKT) ≤ 1 := by
  rw [PKTFormula.maxDepth_le_iff]
  intro f hf
  obtain ⟨l, _, rfl⟩ := List.mem_map.mp hf
  rw [depth_lineqToPKT]

/-- Derive `ctx.map lineqToPKT ⇒ [lineqToPKT (src.ineq ctx)]` for any valid `SPBaseSource`. -/
private theorem pkt_sp_source {n : Nat} {cnf : CNF n} {d M : Nat} (hd : 1 ≤ d) (hM1 : 1 ≤ M)
    (hcnf_M : ∀ c ∈ cnf, c.length ≤ M)
    (ctx : List (CPLineq n)) (hctx_s : PKTFormula.size.sumSize (ctx.map lineqToPKT) ≤ 2 * M)
    (src : SPBaseSource n) (hv : src.isValid cnf ctx = true)
    (hw_src : lineqUnaryWeight (src.ineq ctx) ≤ M) :
    PKTDerives cnf [] d (spPktW M)
      ⟨ctx.map lineqToPKT, [lineqToPKT (src.ineq ctx)]⟩ (spUnitCost M + 2) := by
  have hmd := maxDepth_map_lineqToPKT ctx
  obtain ⟨hll, _, _, hsz⟩ := lineqUnaryWeight_bounds (src.ineq ctx)
  have hM5 : 1024 ≤ (M + 4) ^ 5 := Nat.pow_le_pow_left (show 4 ≤ M + 4 by omega) 5
  cases src with
  | boxNonneg v =>
      dsimp only [SPBaseSource.ineq] at hw_src hll hsz
      have h0 : PKTDerives cnf [] d (spPktW M) ⟨ctx.map lineqToPKT, [lineqToPKT (spBoxNonneg v)]⟩ 2 := by
        dsimp only [lineqToPKT]; rw [lineqThresh_boxNonneg_eq_zero]
        have hbd := sp_lineqLits_bounds (spBoxNonneg v)
        exact PKTDerives.thZeroR _ (by sp_pkt_depth) (by dsimp only [spPktW]; sp_pkt_size)
      exact h0.steps_le (by dsimp only [spUnitCost]; omega)
  | boxUpper v =>
      dsimp only [SPBaseSource.ineq] at hw_src hll hsz
      have h0 : PKTDerives cnf [] d (spPktW M) ⟨ctx.map lineqToPKT, [lineqToPKT (spBoxUpper v)]⟩ 2 := by
        dsimp only [lineqToPKT]; rw [lineqThresh_boxUpper_eq_zero]
        have hbd := sp_lineqLits_bounds (spBoxUpper v)
        exact PKTDerives.thZeroR _ (by sp_pkt_depth) (by dsimp only [spPktW]; sp_pkt_size)
      exact h0.steps_le (by dsimp only [spUnitCost]; omega)
  | clause c =>
      dsimp only [SPBaseSource.ineq] at hw_src hll hsz
      have hc : c ∈ cnf := of_decide_eq_true hv
      have hcl := pkt_sp_clause hd hM1 c hc (hcnf_M c hc) (by omega)
      have hst := PKTDerives.struct hcl (fun _ h => by cases h) (fun x hx => hx)
        (Γ' := ctx.map lineqToPKT) (Δ' := [lineqToPKT (clauseToCPLineq c)])
        (by sp_pkt_depth) (by dsimp only [spPktW]; sp_pkt_size)
      exact hst.steps_le (by omega)
  | path idx =>
      dsimp only [SPBaseSource.ineq] at hw_src hll hsz
      have hlt : idx < ctx.length := of_decide_eq_true hv
      have hmem : lineqToPKT (ctx.getD idx (.zero n)) ∈ ctx.map lineqToPKT := by
        apply List.mem_map_of_mem
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact List.getElem_mem hlt
      have hax := PKTDerives.ax (cnf := cnf) (avail := []) (d := d) (w := spPktW M)
        (lineqToPKT (ctx.getD idx (.zero n)))
        (Γ := ctx.map lineqToPKT) (Δ := [lineqToPKT (ctx.getD idx (.zero n))])
        hmem List.mem_cons_self
        (by sp_pkt_depth) (by dsimp only [spPktW]; sp_pkt_size)
      exact hax.steps_le (by dsimp only [spUnitCost]; omega)

/-- Derive `ctx.map lineqToPKT ⇒ [lineqToPKT (FarkasCert.combine ctx ⟨terms⟩)]`. -/
private theorem pkt_sp_farkas_combine {n : Nat} {cnf : CNF n} {d M : Nat}
    (hd : 1 ≤ d) (hM1 : 1 ≤ M) (hcnf_M : ∀ c ∈ cnf, c.length ≤ M)
    (ctx : List (CPLineq n)) (hctx_s : PKTFormula.size.sumSize (ctx.map lineqToPKT) ≤ 2 * M) :
    ∀ (terms : List (Nat × SPBaseSource n)),
      terms.all (fun p => p.2.isValid cnf ctx) = true →
      (FarkasCert.mk terms).unaryWeight ctx ≤ M →
      PKTDerives cnf [] d (spPktW M)
        ⟨ctx.map lineqToPKT, [lineqToPKT (FarkasCert.combine ctx ⟨terms⟩)]⟩
        ((terms.length + 1) * (3 * spUnitCost M + 20))
  | [], _, _ => by
      have hmd := maxDepth_map_lineqToPKT ctx
      have hbd := sp_lineqLits_bounds (CPLineq.zero n)
      have h0 : lineqLits (CPLineq.zero n) = [] := by
        dsimp only [lineqLits, CPLineq.zero]
        exact List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
      have hz : PKTDerives cnf [] d (spPktW M)
          ⟨ctx.map lineqToPKT, [lineqToPKT (CPLineq.zero n)]⟩ 2 := by
        dsimp only [lineqToPKT]; rw [lineqThresh_zero_eq_zero, h0]
        exact PKTDerives.thZeroR _ (by sp_pkt_depth) (by dsimp only [spPktW]; sp_pkt_size)
      exact hz.steps_le (by simp only [List.length_nil, Nat.zero_add, Nat.one_mul]; omega)
  | (w, src) :: rest, hv, hwt => by
      simp only [List.all_cons, Bool.and_eq_true] at hv
      have hwt_eq : (FarkasCert.mk ((w, src) :: rest)).unaryWeight ctx =
          (FarkasCert.mk rest).unaryWeight ctx + (w + 1) * (lineqUnaryWeight (src.ineq ctx) + 1) + 1 := rfl
      rw [hwt_eq] at hwt
      have hwt_rest : (FarkasCert.mk rest).unaryWeight ctx ≤ M := by omega
      have hw_w : w ≤ M := by
        have hpos : 1 ≤ lineqUnaryWeight (src.ineq ctx) + 1 := by omega
        have := Nat.mul_le_mul_left (w + 1) hpos
        omega
      have hw_src : lineqUnaryWeight (src.ineq ctx) ≤ M := by
        have hpos : 1 ≤ w + 1 := by omega
        have := Nat.mul_le_mul_right (lineqUnaryWeight (src.ineq ctx) + 1) hpos
        omega
      have hw_sc : lineqUnaryWeight ((src.ineq ctx).scale w) ≤ M := by
        have hsc := lineqUnaryWeight_scale_le w (src.ineq ctx)
        have hmul := Nat.mul_le_mul_left (w + 1)
          (show lineqUnaryWeight (src.ineq ctx) ≤ lineqUnaryWeight (src.ineq ctx) + 1 by omega)
        omega
      have hw_rest_comb : lineqUnaryWeight (FarkasCert.combine ctx ⟨rest⟩) ≤ M :=
        Nat.le_trans (farkasCombine_unaryWeight_le ctx rest) hwt_rest
      have hw_tot : lineqUnaryWeight (((src.ineq ctx).scale w).add (FarkasCert.combine ctx ⟨rest⟩)) ≤ M := by
        have h := farkasCombine_unaryWeight_le ctx ((w, src) :: rest)
        rw [hwt_eq] at h
        exact Nat.le_trans h hwt
      have ih := pkt_sp_farkas_combine hd hM1 hcnf_M ctx hctx_s rest hv.2 hwt_rest
      have hsrc := pkt_sp_source hd hM1 hcnf_M ctx hctx_s src hv.1 hw_src
      obtain ⟨hl_s, _, ht_s, hsz_s⟩ := lineqUnaryWeight_bounds (src.ineq ctx)
      obtain ⟨hl_sc, _, ht_sc, hsz_sc⟩ := lineqUnaryWeight_bounds ((src.ineq ctx).scale w)
      obtain ⟨hl_r, _, ht_r, hsz_r⟩ := lineqUnaryWeight_bounds (FarkasCert.combine ctx ⟨rest⟩)
      obtain ⟨hl_t, _, ht_t, hsz_t⟩ :=
        lineqUnaryWeight_bounds (((src.ineq ctx).scale w).add (FarkasCert.combine ctx ⟨rest⟩))
      have hsc_drv := pkt_sp_scale (cnf := cnf) hd hM1 w (src.ineq ctx) hw_w
        (by omega) (by omega) (by omega) (by omega)
      have hmd := maxDepth_map_lineqToPKT ctx
      have hgot_sc := PKTDerives.cutGen (lineqToPKT (src.ineq ctx)) hsrc hsc_drv
        (Γ := ctx.map lineqToPKT) (Δ := [lineqToPKT ((src.ineq ctx).scale w)])
        (fun x hx => hx) (fun _ hx => by cases hx) (fun _ hx => by cases hx) (fun x hx => hx)
        (by sp_pkt_depth) (by sp_pkt_depth) (by dsimp only [spPktW]; sp_pkt_size)
      have hadd_drv := pkt_sp_add (cnf := cnf) hd hM1 ((src.ineq ctx).scale w)
        (FarkasCert.combine ctx ⟨rest⟩) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      have hc1 := PKTDerives.cutGen (lineqToPKT ((src.ineq ctx).scale w)) hgot_sc hadd_drv
        (Γ := lineqToPKT (FarkasCert.combine ctx ⟨rest⟩) :: ctx.map lineqToPKT)
        (Δ := [lineqToPKT (((src.ineq ctx).scale w).add (FarkasCert.combine ctx ⟨rest⟩))])
        (fun x hx => List.mem_cons_of_mem _ hx) (fun _ hx => by cases hx)
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact List.mem_cons_self
          · cases hx')
        (fun x hx => hx)
        (by sp_pkt_depth) (by sp_pkt_depth) (by dsimp only [spPktW]; sp_pkt_size)
      have hc2 := PKTDerives.cutGen (lineqToPKT (FarkasCert.combine ctx ⟨rest⟩)) ih hc1
        (Γ := ctx.map lineqToPKT)
        (Δ := [lineqToPKT (((src.ineq ctx).scale w).add (FarkasCert.combine ctx ⟨rest⟩))])
        (fun x hx => hx) (fun _ hx => by cases hx) (fun x hx => hx) (fun x hx => hx)
        (by sp_pkt_depth) (by sp_pkt_depth) (by dsimp only [spPktW]; sp_pkt_size)
      refine hc2.steps_le ?_
      rw [List.length_cons, Nat.add_mul (rest.length + 1) 1, Nat.one_mul]
      omega

/-- Compile a valid `StabbingPlanesTree` at context `ctx` into `PKTDerives` of `ctx.map lineqToPKT ⇒`. -/
private theorem pkt_sp_tree {n : Nat} {cnf : CNF n} {d M : Nat}
    (hd : 1 ≤ d) (hM1 : 1 ≤ M) (hcnf_M : ∀ c ∈ cnf, c.length ≤ M) :
    ∀ (t : StabbingPlanesTree n) (ctx : List (CPLineq n)),
      t.isValid cnf ctx = true →
      PKTFormula.size.sumSize (ctx.map lineqToPKT) + 2 * t.unarySize ctx ≤ 2 * M →
      PKTDerives cnf [] d (spPktW M) ⟨ctx.map lineqToPKT, []⟩
        ((t.nodeCount + t.totalFarkasTerms) * (3 * spUnitCost M + 40))
  | .leaf cert, ctx, hv, hbud => by
      dsimp only [StabbingPlanesTree.isValid, FarkasCert.isValid] at hv
      simp only [Bool.and_eq_true] at hv
      have hctx_s : PKTFormula.size.sumSize (ctx.map lineqToPKT) ≤ 2 * M := by omega
      have hwt : cert.unaryWeight ctx ≤ M := by
        dsimp only [StabbingPlanesTree.unarySize] at hbud; omega
      have hcomb := pkt_sp_farkas_combine hd hM1 hcnf_M ctx hctx_s cert.terms hv.1 hwt
      let l_bot := cert.combine ctx
      have hcon : l_bot.isContradiction = true := hv.2
      dsimp only [CPLineq.isContradiction] at hcon
      simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hcon
      have hl0 : lineqLits l_bot = [] := by
        dsimp only [lineqLits]
        exact List.flatMap_eq_nil_iff.mpr fun v hvm => by rw [hcon.1 v hvm]; rfl
      have hsh0 : lineqShift l_bot = 0 := by
        dsimp only [lineqShift]
        suffices ∀ vs : List (Fin n), (∀ v ∈ vs, l_bot.coeffs v = 0) → shiftSum l_bot.coeffs vs = 0 from
          this (List.finRange n) hcon.1
        intro vs h
        induction vs with
        | nil => rfl
        | cons v vs ih =>
            rw [shiftSum, ih (fun u hu => h u (List.mem_cons_of_mem _ hu)), h v List.mem_cons_self]
            rfl
      have ht_pos : 1 ≤ lineqThresh l_bot := by
        dsimp only [lineqThresh]; rw [hsh0]; omega
      have hsz_bot : (lineqToPKT l_bot).size ≤ 1 := by
        have h := size_lineqToPKT_le l_bot; rw [hl0] at h; simpa using h
      have hmd := maxDepth_map_lineqToPKT ctx
      have hem : PKTDerives cnf [] d (spPktW M) ⟨[lineqToPKT l_bot], []⟩ 2 := by
        dsimp only [lineqToPKT]
        rw [hl0, show lineqThresh l_bot = (lineqThresh l_bot - 1) + 1 by omega]
        exact PKTDerives.thEmptyL (lineqThresh l_bot - 1) (Γ := []) (Δ := [])
          (by sp_pkt_depth) (by dsimp only [spPktW]; sp_pkt_size)
      have href := PKTDerives.cutGen (lineqToPKT l_bot) hcomb hem
        (Γ := ctx.map lineqToPKT) (Δ := [])
        (fun x hx => hx) (fun _ hx => by cases hx) (fun _ hx => by cases hx) (fun _ hx => by cases hx)
        (by sp_pkt_depth) (by sp_pkt_depth) (by dsimp only [spPktW]; sp_pkt_size)
      refine href.steps_le ?_
      dsimp only [StabbingPlanesTree.nodeCount, StabbingPlanesTree.totalFarkasTerms]
      rw [Nat.add_comm 1 cert.terms.length]
      have hmul_le : (cert.terms.length + 1) * (3 * spUnitCost M + 20) + 20 ≤
          (cert.terms.length + 1) * (3 * spUnitCost M + 40) := by
        rw [Nat.mul_add (cert.terms.length + 1), Nat.mul_add (cert.terms.length + 1),
          Nat.add_mul cert.terms.length 1 20, Nat.add_mul cert.terms.length 1 40]
        omega
      omega
  | .branch q l r, ctx, hv, hbud => by
      simp only [StabbingPlanesTree.isValid, Bool.and_eq_true] at hv
      obtain ⟨_, _, _, hsz_q⟩ := lineqUnaryWeight_bounds q
      obtain ⟨_, _, _, hsz_nq⟩ := lineqUnaryWeight_bounds (negSlab q)
      have hbud' : PKTFormula.size.sumSize (ctx.map lineqToPKT) +
          2 * lineqUnaryWeight q + 2 * lineqUnaryWeight (negSlab q) +
          2 * l.unarySize (ctx ++ [q]) + 2 * r.unarySize (ctx ++ [negSlab q]) + 2 ≤ 2 * M := by
        dsimp only [StabbingPlanesTree.unarySize] at hbud; omega
      have hbudL : PKTFormula.size.sumSize ((ctx ++ [q]).map lineqToPKT) +
          2 * l.unarySize (ctx ++ [q]) ≤ 2 * M := by
        rw [List.map_append, List.map_singleton, PKTFormula.sumSize_append]
        dsimp only [PKTFormula.size.sumSize]; omega
      have hbudR : PKTFormula.size.sumSize ((ctx ++ [negSlab q]).map lineqToPKT) +
          2 * r.unarySize (ctx ++ [negSlab q]) ≤ 2 * M := by
        rw [List.map_append, List.map_singleton, PKTFormula.sumSize_append]
        dsimp only [PKTFormula.size.sumSize]; omega
      have ihL := pkt_sp_tree hd hM1 hcnf_M l (ctx ++ [q]) hv.1 hbudL
      have ihR := pkt_sp_tree hd hM1 hcnf_M r (ctx ++ [negSlab q]) hv.2 hbudR
      have hctx_s : PKTFormula.size.sumSize (ctx.map lineqToPKT) ≤ 2 * M := by omega
      have hmd := maxDepth_map_lineqToPKT ctx
      have hdich := pkt_sp_dichotomy (cnf := cnf) hd hM1 q (by omega) (by omega)
      have ihL' := PKTDerives.struct ihL
        (fun x hx => by
          rw [List.map_append, List.map_singleton] at hx
          rcases List.mem_append.mp hx with hx' | hx'
          · exact List.mem_cons_of_mem _ hx'
          · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
        (fun _ hx => by cases hx)
        (Γ' := lineqToPKT q :: ctx.map lineqToPKT) (Δ' := [])
        (by sp_pkt_depth) (by dsimp only [spPktW]; sp_pkt_size)
      have ihR' := PKTDerives.struct ihR
        (fun x hx => by
          rw [List.map_append, List.map_singleton] at hx
          rcases List.mem_append.mp hx with hx' | hx'
          · exact List.mem_cons_of_mem _ hx'
          · rw [List.mem_singleton.mp hx']; exact List.mem_cons_self)
        (fun _ hx => by cases hx)
        (Γ' := lineqToPKT (negSlab q) :: ctx.map lineqToPKT) (Δ' := [])
        (by sp_pkt_depth) (by dsimp only [spPktW]; sp_pkt_size)
      have hc1 := PKTDerives.cutGen (lineqToPKT q) hdich ihL'
        (Γ := ctx.map lineqToPKT) (Δ := [lineqToPKT (negSlab q)])
        (fun _ hx => by cases hx) (fun x hx => hx) (fun x hx => hx) (fun _ hx => by cases hx)
        (by sp_pkt_depth) (by sp_pkt_depth) (by dsimp only [spPktW]; sp_pkt_size)
      have hc2 := PKTDerives.cutGen (lineqToPKT (negSlab q)) hc1 ihR'
        (Γ := ctx.map lineqToPKT) (Δ := [])
        (fun x hx => hx) (fun _ hx => by cases hx) (fun x hx => hx) (fun _ hx => by cases hx)
        (by sp_pkt_depth) (by sp_pkt_depth) (by dsimp only [spPktW]; sp_pkt_size)
      refine hc2.steps_le ?_
      dsimp only [StabbingPlanesTree.nodeCount, StabbingPlanesTree.totalFarkasTerms]
      have heq : (1 + l.nodeCount + r.nodeCount + (l.totalFarkasTerms + r.totalFarkasTerms)) *
            (3 * spUnitCost M + 40) =
          (3 * spUnitCost M + 40) +
          (l.nodeCount + l.totalFarkasTerms) * (3 * spUnitCost M + 40) +
          (r.nodeCount + r.totalFarkasTerms) * (3 * spUnitCost M + 40) := by
        rw [show 1 + l.nodeCount + r.nodeCount + (l.totalFarkasTerms + r.totalFarkasTerms) =
          1 + (l.nodeCount + l.totalFarkasTerms) + (r.nodeCount + r.totalFarkasTerms) by omega,
          Nat.add_mul, Nat.add_mul, Nat.one_mul]
      rw [heq]; omega

private theorem spProofSize_le_unarySize {n : Nat} :
    ∀ (t : StabbingPlanesTree n) (ctx : List (CPLineq n)),
      t.proofSize ≤ t.unarySize ctx
  | .leaf ⟨terms⟩, ctx => by
      have hlen : ∀ (ts : List (Nat × SPBaseSource n)),
          ts.length + 1 ≤ (FarkasCert.mk ts).unaryWeight ctx := by
        intro ts
        induction ts with
        | nil => exact Nat.le_refl 1
        | cons p ps ih =>
            dsimp only [FarkasCert.unaryWeight, List.foldr_cons, List.length_cons] at ih ⊢
            omega
      have h := hlen terms
      dsimp only [StabbingPlanesTree.proofSize, StabbingPlanesTree.nodeCount,
        StabbingPlanesTree.totalFarkasTerms, StabbingPlanesTree.unarySize]
      omega
  | .branch q l r, ctx => by
      have ihl := spProofSize_le_unarySize l (ctx ++ [q])
      have ihr := spProofSize_le_unarySize r (ctx ++ [negSlab q])
      dsimp only [StabbingPlanesTree.proofSize, StabbingPlanesTree.nodeCount,
        StabbingPlanesTree.totalFarkasTerms, StabbingPlanesTree.unarySize] at ihl ihr ⊢
      omega

/-- **Direct Depth-`1` Compilation `StabbingPlanesProof cnf → PKTRefutation cnf d` (`d ≥ 1`):**
Compiles every unary-weight Stabbing Planes refutation into a constant-depth `TC⁰`-Frege (`PKT`)
refutation of symbol size `≤ 2 ^ 42 * (spUnarySize π + cnfSize cnf + n + 2) ^ 7`. -/
theorem unarySP_to_tc0_frege {n : Nat} {cnf : CNF n} {d : Nat} (hd : 1 ≤ d)
    (π : StabbingPlanesProof cnf) :
    ∃ π' : PKTRefutation cnf d,
      π'.symbolSize ≤ 2 ^ 42 * (spUnarySize π + cnfSize cnf + n + 2) ^ 7 := by
  let M := spUnarySize π + cnfSize cnf + n + 2
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  have hM2 : 2 ≤ M := by dsimp only [M]; omega
  have hcnf_M : ∀ c ∈ cnf, c.length ≤ M := fun c hc => by
    have := length_lt_cnfSize hc; dsimp only [M]; omega
  have hbud : PKTFormula.size.sumSize (([] : List (CPLineq n)).map lineqToPKT) +
      2 * π.tree.unarySize [] ≤ 2 * M := by
    simp only [List.map_nil, PKTFormula.size.sumSize, Nat.zero_add]
    dsimp only [M, spUnarySize]; omega
  have hdrv := pkt_sp_tree hd hM1 hcnf_M π.tree [] π.valid hbud
  obtain ⟨π', _, hsz⟩ := hdrv.toRefutation (by dsimp only [spPktW]; omega)
  refine ⟨π', Nat.le_trans hsz ?_⟩
  have hps_le : π.tree.nodeCount + π.tree.totalFarkasTerms ≤ M := by
    have h := spProofSize_le_unarySize π.tree []
    dsimp only [StabbingPlanesTree.proofSize] at h
    dsimp only [M, spUnarySize]; omega
  have hQ_le : M + 4 ≤ 3 * M := by omega
  have hQ5 : (M + 4) ^ 5 ≤ 243 * M ^ 5 := by
    have hp := Nat.pow_le_pow_left hQ_le 5
    rw [Nat.mul_pow] at hp
    exact hp
  have hM5 : 1 ≤ M ^ 5 := Nat.pow_pos hM1
  have hunit_le : 3 * spUnitCost M + 40 ≤ 146000000 * M ^ 5 := by
    dsimp only [spUnitCost]; omega
  have hsteps_le : (π.tree.nodeCount + π.tree.totalFarkasTerms) * (3 * spUnitCost M + 40) + 1 ≤
      146000001 * M ^ 6 := by
    have hm := Nat.mul_le_mul hps_le hunit_le
    have hq : M * (146000000 * M ^ 5) = 146000000 * M ^ 6 := by
      rw [Nat.mul_left_comm M 146000000, ← Nat.pow_succ']
    rw [hq] at hm
    have hM6 : 1 ≤ M ^ 6 := Nat.pow_pos hM1
    omega
  have hprod : ((π.tree.nodeCount + π.tree.totalFarkasTerms) * (3 * spUnitCost M + 40) + 1) *
      spPktW M + 1 ≤ 29200000201 * M ^ 7 := by
    have hm := Nat.mul_le_mul hsteps_le (Nat.le_refl (spPktW M))
    have hq : 146000001 * M ^ 6 * spPktW M = 29200000200 * M ^ 7 := by
      dsimp only [spPktW]
      rw [Nat.mul_assoc 146000001, Nat.mul_left_comm (M ^ 6) 200, ← Nat.pow_succ, ← Nat.mul_assoc]
    rw [hq] at hm
    have hM7 : 1 ≤ M ^ 7 := Nat.pow_pos hM1
    omega
  exact Nat.le_trans hprod (Nat.mul_le_mul_right (M ^ 7) (by decide : 29200000201 ≤ 2 ^ 42))

/-- **Theorem (`tc0Frege_p_simulates_unarySP` — BFIKPPR 2018):**
For every alternation depth `d ≥ 1`, constant-depth `TC⁰`-Frege (`tc0PKFregeSystem d`)
polynomially `p`-simulates unary-weight (bounded-coefficient) Stabbing Planes (`unarySPSystem`). -/
theorem tc0Frege_p_simulates_unarySP {d : Nat} (hd : 1 ≤ d) :
    PSimulates (tc0PKFregeSystem d) unarySPSystem :=
  ⟨2 ^ 42, 7, fun π => unarySP_to_tc0_frege hd π⟩

/-- **Corollary (`frege_p_simulates_unarySP`):**
Unrestricted propositional Frege (`pkFregeSystem`) polynomially `p`-simulates unary-weight
Stabbing Planes (`unarySPSystem`). -/
theorem frege_p_simulates_unarySP : PSimulates pkFregeSystem unarySPSystem :=
  PSimulates.trans (frege_p_simulates_tc0_frege 1) (tc0Frege_p_simulates_unarySP (Nat.le_refl 1))

end PNP.StabbingPlanes
