/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.StabbingPlanesTseitinAndPHP
import PNP.PudlakCuttingPlanesLowerBound
import PNP.ChvatalGomoryRankBounds

/-!
# Stabbing Planes Lower Bounds: Real Communication, Feasible Interpolation, Depth, & Atlas

Establishes the core lower-bound machinery for Stabbing Planes (`SP`), unconditional separations
between `SP` depth and Chvátal–Gomory (`CG`) rank, and the unified geometric proof-complexity
atlas synthesizing all three modules:

1. **Rational Soundness, Fractional Slab Cover, & Real Communication Protocol Extraction:**
   - Proves `FarkasCert.rat_unsat` and `sp_fractional_slab_cover`: every fractional solution
     `x ∈ FracSol (cnfToPolySystem cnf)` lies in the open integer-free slab
     `(q.rhs - 1, q.rhs)` of at least one internal query `q` of any valid `SP` refutation.
   - Defines deterministic real communication protocols (`RealCommProtocol`) and compiles any
     `SP` refutation of a `SplitCNF` into a side-search protocol in depth `≤ spDepth π + 1`
     (`sp_extracts_realProtocol`) and any `SP` refutation of an arbitrary partitioned CNF into
     an exact falsified-clause search protocol in depth
     `≤ spDepth π + Nat.log 2 (spMaxLeafTerms π + 1) + 1`
     (`sp_extracts_clause_search_realProtocol`, Beame et al. Lemma 17), yielding the direct
     depth lower-bound transfer `sp_depth_ge_real_cc`.

2. **Split-Monotone `SP` Feasible Interpolation & `Clique–Coloring` Lower Bound:**
   - Proves `cliqueColoringSplitCNF_zNegOnlyInB` and defines split-separated `SP` trees whose
     queries are pure `A`-queries, pure `B`-queries, or single shared `z`-variable queries.
   - Extracts a well-formed `MonotoneRealCircuit nZ` of size
     `≤ 4 * spSize π + π.tree.totalFarkasTerms * maxZLiterals S.clausesA` directly from any
     arbitrary-weight split-separated `SP` refutation (`sp_split_extracts_monotone_real_circuit`).
   - Composes with Pudlák's `2 ^ Ω(n ^ (1/8))` monotone real circuit lower bound to establish
     the exponential and superpolynomial split-monotone `SP` lower bounds on `Clique–Coloring`
     (`sp_split_clique_coloring_lb`, `sp_split_clique_coloring_superpoly`).

3. **Unconditional Tight `Ω(n)` `SP` Depth & `2 ^ (n - 1)` Size Lower Bounds & `SP` vs `CG`-Rank:**
   - Using rational midpoint convexity (`cpHoldsQ_midpoint`) and the `2 ^ (n - 1)` even-parity
     assignments (pairwise Hamming distance `≥ 2`), proves unconditionally for **unrestricted
     arbitrary-coefficient `SP`** that every refutation `π` of `allCubeCNF n` or `unsatParityCNF n`
     (`n ≥ 2`) satisfies `2 ^ (n - 1) ≤ spLeaves π`, `2 ^ n - 1 ≤ spSize π`, and
     `n - 1 ≤ spDepth π` (`sp_depth_lower_bound`), together with a matching depth-`(n - 1)` upper
     bound on `allCubeCNF n` (`sp_allCube_depth_tight`).
   - Proves `sp_vs_cg_rank_separation`: `SP` depth is unboundedly smaller than Chvátal–Gomory
     rank (`CG`-rank / `CP` division depth) both on general edge-expander Tseitin graphs and
     unconditionally on `completeGraph n` (`Ω(n ^ 2)` `CG`-rank vs `O(n)` `SP` depth).

4. **Grand Geometric Proof-Complexity Atlas (`stabbing_planes_grand_atlas`):**
   - Synthesizes the complete hierarchy `TreeRes ⊊_p DAGRes ⊊_p SP`
     (`DAGRes ≤_p DAG-CP ≤_p SP ≡_p Tree-R(CP)`, `Unary-SP ≤_p TC⁰-Frege ≤_p Frege`),
     `PHP_n` and `Tseitin` refutations, real communication extraction, split-monotone
     `Clique–Coloring` lower bounds, unconditional `SP` depth lower bounds, and `SP` vs
     `CG`-rank separation.

## References

- Paul Beame, Noah Fleming, Russell Impagliazzo, Antonina Kolokolova, Denis Pankratov,
  Toniann Pitassi, and Robert Robere (2018 / 2022), *Stabbing Planes*, ITCS 2018 / J. ACM 69(5).
- Daniel Dadush and Samarth Tiwari (2020), *On the Complexity of Branching Proofs*, IPCO 2020.
- Santanu S. Dey, Yatharth Dubey, and Marco Molinaro (2021), *Lower Bounds on the Size of
  General Branch-and-Bound Trees*, SODA 2021.
- Pavel Pudlák (1997), *Lower Bounds for Resolution and Cutting Plane Proofs and Monotone
  Computations*, J. Symbolic Logic 62(3), 981–998.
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
open PNP.PudlakCuttingPlanesLowerBound
open PNP.MonotoneKWAndRazborovBarrier
open PNP.ChvatalGomoryRankCore
open PNP.ChvatalGomoryRankBounds
open PNP.TC0Frege
open PNP.BussFregePHP
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append intSum_map
  intSum_congr intSum_add intSum_sub intSum_neg intSum_mul_left intSum_mul_right intSum_const
  intSum_comm)

/-! ## Section 1: Rational Soundness, Fractional Slab Cover, & Real Communication Extraction -/

/-- Rational evaluation of the complemented slab inequality `negSlab q` negates `cpLhsQ q x`. -/
theorem cpLhsQ_negSlab {n : Nat} (q : CPLineq n) (x : Fin n → ℚ) :
    cpLhsQ (negSlab q) x = -cpLhsQ q x := by
  dsimp only [cpLhsQ, negSlab]
  have hneg : ratSum (List.finRange n) (fun i => ((-q.coeffs i : Int) : ℚ) * x i) =
      ratSum (List.finRange n) (fun i => (-1 : ℚ) * ((q.coeffs i : ℚ) * x i)) := by
    refine ratSum_congr fun i _ => ?_
    rw [Int.cast_neg, neg_mul, neg_one_mul]
  rw [hneg, ratSum_mul_left, neg_one_mul]

/-- Rational satisfaction of `negSlab q` holds iff `cpLhsQ q x ≤ (q.rhs : ℚ) - 1`. -/
theorem cpHoldsQ_negSlab_iff {n : Nat} (q : CPLineq n) (x : Fin n → ℚ) :
    cpHoldsQ (negSlab q) x ↔ cpLhsQ q x ≤ (q.rhs : ℚ) - 1 := by
  dsimp only [cpHoldsQ]
  rw [cpLhsQ_negSlab]
  dsimp only [negSlab]
  rw [Int.cast_sub, Int.cast_one]
  constructor <;> intro h <;> linarith

/-- Every point in `InUnitCube` satisfies `CPLineq.zero n`. -/
theorem cpHoldsQ_zero {n : Nat} (x : Fin n → ℚ) : cpHoldsQ (.zero n) x := by
  dsimp only [cpHoldsQ, cpLhsQ, CPLineq.zero]
  rw [Int.cast_zero]
  have hz : ratSum (List.finRange n) (fun i => (0 : ℚ) * x i) = 0 :=
    (ratSum_congr fun _ _ => zero_mul _).trans (ratSum_zero (List.finRange n))
  rw [hz]

/-- Every valid `SPBaseSource` holds rationally at any fractional solution satisfying `ctx`. -/
theorem spBaseSource_holdsQ {n : Nat} {cnf : CNF n} {ctx : List (CPLineq n)}
    {src : SPBaseSource n} (hv : src.isValid cnf ctx = true) {x : Fin n → ℚ}
    (hx : FracSol (cnfToPolySystem cnf) x) (hctx : ∀ l ∈ ctx, cpHoldsQ l x) :
    cpHoldsQ (src.ineq ctx) x := by
  cases src with
  | boxNonneg v => exact boxNonneg_holdsQ v hx.1
  | boxUpper v => exact boxUpper_holdsQ v hx.1
  | clause c =>
      have hmem : c ∈ cnf := of_decide_eq_true hv
      exact hx.2 (clauseToCPLineq c) (List.mem_map_of_mem hmem)
  | path idx =>
      have hlt : idx < ctx.length := of_decide_eq_true hv
      dsimp only [SPBaseSource.ineq]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact hctx _ (List.getElem_mem hlt)

/-- Rational soundness of `FarkasCert.combine`. -/
theorem FarkasCert.combine_holdsQ {n : Nat} {cnf : CNF n} {ctx : List (CPLineq n)}
    (cert : FarkasCert n) (hv : cert.terms.all (fun p => p.2.isValid cnf ctx) = true)
    {x : Fin n → ℚ} (hx : FracSol (cnfToPolySystem cnf) x)
    (hctx : ∀ l ∈ ctx, cpHoldsQ l x) :
    cpHoldsQ (cert.combine ctx) x := by
  rcases cert with ⟨ts⟩
  induction ts with
  | nil => exact cpHoldsQ_zero x
  | cons p ps ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hv
      dsimp only [FarkasCert.combine, List.foldr_cons]
      exact cpHoldsQ_add (cpHoldsQ_scale p.1 (spBaseSource_holdsQ hv.1 hx hctx)) (ih hv.2)

/-- **Rational Leaf Infeasibility (`FarkasCert.rat_unsat`):**
No fractional solution `x ∈ FracSol (cnfToPolySystem cnf)` can satisfy every path inequality in
`ctx` at a valid Stabbing Planes leaf `cert`. -/
theorem FarkasCert.rat_unsat {n : Nat} {cnf : CNF n} {ctx : List (CPLineq n)}
    (cert : FarkasCert n) (hv : cert.isValid cnf ctx = true)
    {x : Fin n → ℚ} (hx : FracSol (cnfToPolySystem cnf) x)
    (hctx : ∀ l ∈ ctx, cpHoldsQ l x) : False := by
  simp only [FarkasCert.isValid, Bool.and_eq_true] at hv
  exact not_cpHoldsQ_of_isContradiction hv.2 x (cert.combine_holdsQ hv.1 hx hctx)

/-- Predicate stating that `q` occurs as an internal query hyperplane of `t`. -/
def QueryInTree {n : Nat} (q : CPLineq n) : StabbingPlanesTree n → Prop
  | .leaf _ => False
  | .branch q' l r => q = q' ∨ QueryInTree q l ∨ QueryInTree q r

/-- **Fractional Slab Cover (`StabbingPlanesTree.rat_slab_cover`):**
Every fractional solution `x ∈ FracSol (cnfToPolySystem cnf)` satisfying `ctx` falls strictly
inside the open integer-free slab `(q.rhs - 1, q.rhs)` of some internal query `q` of `t`. -/
theorem StabbingPlanesTree.rat_slab_cover {n : Nat} {cnf : CNF n} :
    ∀ (t : StabbingPlanesTree n) (ctx : List (CPLineq n)),
      t.isValid cnf ctx = true →
      ∀ {x : Fin n → ℚ}, FracSol (cnfToPolySystem cnf) x →
      (∀ l ∈ ctx, cpHoldsQ l x) →
      ∃ q : CPLineq n, QueryInTree q t ∧
        (q.rhs : ℚ) - 1 < cpLhsQ q x ∧ cpLhsQ q x < (q.rhs : ℚ)
  | .leaf cert, ctx, hv, _, hx, hctx =>
      False.elim (cert.rat_unsat hv hx hctx)
  | .branch q l r, ctx, hv, x, hx, hctx => by
      simp only [StabbingPlanesTree.isValid, Bool.and_eq_true] at hv
      if hge : (q.rhs : ℚ) ≤ cpLhsQ q x then
        have hctxL : ∀ u ∈ ctx ++ [q], cpHoldsQ u x := fun u hu => by
          rcases List.mem_append.mp hu with h1 | h2
          · exact hctx u h1
          · rw [List.mem_singleton.mp h2]; exact hge
        obtain ⟨q', hq', hlo, hhi⟩ := l.rat_slab_cover (ctx ++ [q]) hv.1 hx hctxL
        exact ⟨q', Or.inr (Or.inl hq'), hlo, hhi⟩
      else if hle : cpLhsQ q x ≤ (q.rhs : ℚ) - 1 then
        have hctxR : ∀ u ∈ ctx ++ [negSlab q], cpHoldsQ u x := fun u hu => by
          rcases List.mem_append.mp hu with h1 | h2
          · exact hctx u h1
          · rw [List.mem_singleton.mp h2]; exact (cpHoldsQ_negSlab_iff q x).mpr hle
        obtain ⟨q', hq', hlo, hhi⟩ := r.rat_slab_cover (ctx ++ [negSlab q]) hv.2 hx hctxR
        exact ⟨q', Or.inr (Or.inr hq'), hlo, hhi⟩
      else
        exact ⟨q, Or.inl rfl, lt_of_not_ge hle, lt_of_not_ge hge⟩

/-- **Root Fractional Slab Cover (`sp_fractional_slab_cover`):**
Every fractional solution `x ∈ FracSol (cnfToPolySystem cnf)` lies inside the open slab
`(q.rhs - 1, q.rhs)` of some query `q` of any Stabbing Planes refutation `π`. -/
theorem sp_fractional_slab_cover {n : Nat} {cnf : CNF n} (π : StabbingPlanesProof cnf)
    {x : Fin n → ℚ} (hx : FracSol (cnfToPolySystem cnf) x) :
    ∃ q : CPLineq n, QueryInTree q π.tree ∧
      (q.rhs : ℚ) - 1 < cpLhsQ q x ∧ cpLhsQ q x < (q.rhs : ℚ) :=
  π.tree.rat_slab_cover [] π.valid hx (fun _ h => by cases h)

/-! ### Part 1B: Deterministic Real Communication Protocols (`RealCommProtocol`) -/

/-- A deterministic two-party **real communication protocol** (Krajíček 1998; Beame et al. 2018):
at each internal node, Alice computes `aliceVal x : ℚ`, Bob computes `bobVal y : ℚ`, and a
single real comparison `bobVal y ≤ aliceVal x` determines the branch. -/
inductive RealCommProtocol (nA nB : Nat) (Ans : Type) where
  | leaf (ans : Ans)
  | cmp (aliceVal : Assignment nA → ℚ) (bobVal : Assignment nB → ℚ)
        (geBranch ltBranch : RealCommProtocol nA nB Ans)

/-- Evaluate a `RealCommProtocol` on Alice's input `x` and Bob's input `y`. -/
def RealCommProtocol.eval {nA nB : Nat} {Ans : Type} :
    RealCommProtocol nA nB Ans → Assignment nA → Assignment nB → Ans
  | .leaf ans, _, _ => ans
  | .cmp f g l r, x, y => if g y ≤ f x then l.eval x y else r.eval x y

/-- Worst-case communication depth (number of real comparisons) of a `RealCommProtocol`. -/
def RealCommProtocol.depth {nA nB : Nat} {Ans : Type} : RealCommProtocol nA nB Ans → Nat
  | .leaf _ => 0
  | .cmp _ _ l r => 1 + max l.depth r.depth

/-- Total node count of a `RealCommProtocol`. -/
def RealCommProtocol.size {nA nB : Nat} {Ans : Type} : RealCommProtocol nA nB Ans → Nat
  | .leaf _ => 1
  | .cmp _ _ l r => 1 + l.size + r.size

/-- Leaf count of a `RealCommProtocol`. -/
def RealCommProtocol.leaves {nA nB : Nat} {Ans : Type} : RealCommProtocol nA nB Ans → Nat
  | .leaf _ => 1
  | .cmp _ _ l r => l.leaves + r.leaves

/-- Maximum number of Farkas terms at any leaf of `t`. -/
def StabbingPlanesTree.maxLeafTerms {n : Nat} : StabbingPlanesTree n → Nat
  | .leaf cert => cert.terms.length
  | .branch _ l r => max l.maxLeafTerms r.maxLeafTerms

/-- Maximum leaf Farkas-term count of a Stabbing Planes refutation `π`. -/
def spMaxLeafTerms {n : Nat} {cnf : CNF n} (π : StabbingPlanesProof cnf) : Nat :=
  π.tree.maxLeafTerms

/-- Compile a Stabbing Planes tree for `S.toCNF` at fixed `z : Assignment nZ` into a
`RealCommProtocol nA nB Bool` that returns `false` if `S.evalA x z = false` and `true` if
`S.evalB y z = false`. -/
def spTreeToSplitRealProtocol {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) (z : Assignment nZ) :
    StabbingPlanesTree (nA + nB + nZ) → RealCommProtocol nA nB Bool
  | .leaf _ =>
      .cmp (fun x => if S.evalA x z then 1 else 0) (fun _ => 1) (.leaf true) (.leaf false)
  | .branch q l r =>
      .cmp
        (fun x => ((lhsX q x + lhsZ q z : Int) : ℚ))
        (fun y => ((q.rhs - lhsY q y : Int) : ℚ))
        (spTreeToSplitRealProtocol S z l)
        (spTreeToSplitRealProtocol S z r)

/-- Exact depth and size bounds for `spTreeToSplitRealProtocol`. -/
theorem spTreeToSplitRealProtocol_metrics {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (z : Assignment nZ) :
    ∀ t : StabbingPlanesTree (nA + nB + nZ),
      (spTreeToSplitRealProtocol S z t).depth ≤ t.depth + 1 ∧
      (spTreeToSplitRealProtocol S z t).size ≤ 3 * t.nodeCount
  | .leaf _ => ⟨Nat.le_refl 1, Nat.le_refl 3⟩
  | .branch _ l r => by
      obtain ⟨dl, sl⟩ := spTreeToSplitRealProtocol_metrics S z l
      obtain ⟨dr, sr⟩ := spTreeToSplitRealProtocol_metrics S z r
      dsimp only [spTreeToSplitRealProtocol, RealCommProtocol.depth, RealCommProtocol.size,
        StabbingPlanesTree.depth, StabbingPlanesTree.nodeCount]
      omega

private theorem splitAssign_clausesA_eval {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (x : Assignment nA) (y : Assignment nB) (z : Assignment nZ) :
    S.clausesA.eval (splitAssign x y z) = S.evalA x z := by
  dsimp only [SplitCNF.evalA]
  have hcl : ∀ c : Clause (nA + nB + nZ), isAClause nA nB nZ c = true →
      c.eval (splitAssign x y z) = c.eval (splitAssign x (fun _ => false) z) := by
    intro c
    induction c with
    | nil => intro _; rfl
    | cons l ls ihl =>
        intro hcA
        simp only [isAClause, List.all_cons, Bool.and_eq_true] at hcA
        simp only [Clause.eval, List.any_cons] at ihl ⊢
        have hlit : l.eval (splitAssign x y z) = l.eval (splitAssign x (fun _ => false) z) := by
          dsimp only [Lit.eval, splitAssign]
          have hnotY : isVarY nA nB nZ l.var = false := by
            cases hy : isVarY nA nB nZ l.var
            · rfl
            · rw [hy] at hcA; cases hcA.1
          dsimp only [isVarY] at hnotY
          by_cases hlt1 : l.var.val < nA
          · simp [hlt1]
          · have hge : ¬ l.var.val < nA + nB := by
              intro hlt2
              have : (decide (nA ≤ l.var.val) && decide (l.var.val < nA + nB)) = true := by
                rw [Bool.and_eq_true]
                exact ⟨decide_eq_true (by omega), decide_eq_true hlt2⟩
              rw [this] at hnotY; cases hnotY
            simp [hlt1, hge]
        rw [hlit, ihl hcA.2]
  suffices ∀ cs : CNF (nA + nB + nZ), (∀ c ∈ cs, isAClause nA nB nZ c = true) →
      cs.eval (splitAssign x y z) = cs.eval (splitAssign x (fun _ => false) z) from
    this S.clausesA S.onlyXZ
  intro cs hcs
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      simp only [CNF.eval, List.all_cons] at ih ⊢
      rw [hcl c (hcs c List.mem_cons_self),
        ih (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc'))]

private theorem splitAssign_clausesB_eval {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (x : Assignment nA) (y : Assignment nB) (z : Assignment nZ) :
    S.clausesB.eval (splitAssign x y z) = S.evalB y z := by
  dsimp only [SplitCNF.evalB]
  have hcl : ∀ c : Clause (nA + nB + nZ), isBClause nA nB nZ c = true →
      c.eval (splitAssign x y z) = c.eval (splitAssign (fun _ => false) y z) := by
    intro c
    induction c with
    | nil => intro _; rfl
    | cons l ls ihl =>
        intro hcB
        simp only [isBClause, List.all_cons, Bool.and_eq_true] at hcB
        simp only [Clause.eval, List.any_cons] at ihl ⊢
        have hlit : l.eval (splitAssign x y z) = l.eval (splitAssign (fun _ => false) y z) := by
          dsimp only [Lit.eval, splitAssign]
          have hnotX : isVarX nA nB nZ l.var = false := by
            cases hx : isVarX nA nB nZ l.var
            · rfl
            · rw [hx] at hcB; cases hcB.1
          dsimp only [isVarX] at hnotX
          have hge : ¬ l.var.val < nA := fun hlt => by
            rw [decide_eq_true hlt] at hnotX; cases hnotX
          simp [hge]
        rw [hlit, ihl hcB.2]
  suffices ∀ cs : CNF (nA + nB + nZ), (∀ c ∈ cs, isBClause nA nB nZ c = true) →
      cs.eval (splitAssign x y z) = cs.eval (splitAssign (fun _ => false) y z) from
    this S.clausesB S.onlyYZ
  intro cs hcs
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      simp only [CNF.eval, List.all_cons] at ih ⊢
      rw [hcl c (hcs c List.mem_cons_self),
        ih (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc'))]

/-- **Theorem (`sp_extracts_realProtocol`):**
Every Stabbing Planes refutation `π` of `S.toCNF` yields, for each fixed `z : Assignment nZ`,
a deterministic real communication protocol `P : RealCommProtocol nA nB Bool` of depth
`≤ spDepth π + 1` and size `≤ 3 * spSize π` that correctly identifies a falsified half of
`S` on every input pair `(x, y)` (returning `false` only when `S.evalA x z = false` and `true`
only when `S.evalB y z = false`). -/
theorem sp_extracts_realProtocol {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) (z : Assignment nZ)
    (π : StabbingPlanesProof S.toCNF) :
    ∃ P : RealCommProtocol nA nB Bool,
      P.depth ≤ spDepth π + 1 ∧
      P.size ≤ 3 * spSize π ∧
      ∀ (x : Assignment nA) (y : Assignment nB),
        (P.eval x y = false → S.evalA x z = false) ∧
        (P.eval x y = true → S.evalB y z = false) := by
  refine ⟨spTreeToSplitRealProtocol S z π.tree,
    (spTreeToSplitRealProtocol_metrics S z π.tree).1,
    (spTreeToSplitRealProtocol_metrics S z π.tree).2, ?_⟩
  intro x y
  suffices ∀ (t : StabbingPlanesTree (nA + nB + nZ)) (ctx : List (CPLineq (nA + nB + nZ))),
      t.isValid S.toCNF ctx = true →
      (∀ l ∈ ctx, l.eval (splitAssign x y z) = true) →
      ((spTreeToSplitRealProtocol S z t).eval x y = false → S.evalA x z = false) ∧
      ((spTreeToSplitRealProtocol S z t).eval x y = true → S.evalB y z = false) from
    this π.tree [] π.valid (fun _ h => by cases h)
  intro t
  induction t with
  | leaf cert =>
      intro ctx hv hctx
      dsimp only [spTreeToSplitRealProtocol, RealCommProtocol.eval]
      have hleaf : ∀ (a b : Bool), (a = true → b = true → False) →
          ((if (1 : ℚ) ≤ (if a = true then 1 else 0) then true else false) = false → a = false) ∧
          ((if (1 : ℚ) ≤ (if a = true then 1 else 0) then true else false) = true → b = false) := by
        intro a b hab
        cases a <;> cases b <;> norm_num
        exact False.elim (hab rfl rfl)
      exact hleaf (S.evalA x z) (S.evalB y z) fun hA hB => by
        have hcnf : S.toCNF.eval (splitAssign x y z) = true := by
          dsimp only [SplitCNF.toCNF, CNF.eval]
          rw [List.all_append]
          change (S.clausesA.eval (splitAssign x y z) && S.clausesB.eval (splitAssign x y z)) = true
          rw [splitAssign_clausesA_eval, splitAssign_clausesB_eval, hA, hB]; rfl
        exact StabbingPlanesTree.sound (.leaf cert) ctx hv (splitAssign x y z) hcnf hctx
  | branch q l r ihl ihr =>
      intro ctx hv hctx
      simp only [StabbingPlanesTree.isValid, Bool.and_eq_true] at hv
      dsimp only [spTreeToSplitRealProtocol, RealCommProtocol.eval]
      have hsplit := cpLineq_lhs_split q x y z
      have hcmp_iff : (((q.rhs - lhsY q y : Int) : ℚ) ≤ ((lhsX q x + lhsZ q z : Int) : ℚ)) ↔
          q.eval (splitAssign x y z) = true := by
        rw [Int.cast_le, CPLineq.eval_eq_true_iff, hsplit]; omega
      if hge : ((q.rhs - lhsY q y : Int) : ℚ) ≤ ((lhsX q x + lhsZ q z : Int) : ℚ) then
        simp only [hge, ↓reduceIte]
        have hq := hcmp_iff.mp hge
        exact ihl (ctx ++ [q]) hv.1 (fun u hu => by
          rcases List.mem_append.mp hu with h1 | h2
          · exact hctx u h1
          · rw [List.mem_singleton.mp h2]; exact hq)
      else
        simp only [hge, ↓reduceIte]
        have hnq : (negSlab q).eval (splitAssign x y z) = true := by
          rcases eval_or_negSlab q (splitAssign x y z) with h1 | h2
          · exact False.elim (hge (hcmp_iff.mpr h1))
          · exact h2
        exact ihr (ctx ++ [negSlab q]) hv.2 (fun u hu => by
          rcases List.mem_append.mp hu with h1 | h2
          · exact hctx u h1
          · rw [List.mem_singleton.mp h2]; exact hnq)

/-- Concatenate two assignments `(x : Assignment nA, y : Assignment nB)` into `Assignment (nA + nB)`. -/
def split2Assign {nA nB : Nat} (x : Assignment nA) (y : Assignment nB) : Assignment (nA + nB) :=
  fun v => if h : v.val < nA then x ⟨v.val, h⟩ else y ⟨v.val - nA, by omega⟩

/-- Alice's (`nA`-coordinate) contribution to `l.lhs (split2Assign x y)`. -/
def lhsLeft2 {nA nB : Nat} (l : CPLineq (nA + nB)) (x : Assignment nA) : Int :=
  intSum (List.finRange nA) (fun i => if x i then l.coeffs ⟨i.val, by omega⟩ else 0)

/-- Bob's (`nB`-coordinate) contribution to `l.lhs (split2Assign x y)`. -/
def lhsRight2 {nA nB : Nat} (l : CPLineq (nA + nB)) (y : Assignment nB) : Int :=
  intSum (List.finRange nB) (fun j => if y j then l.coeffs ⟨nA + j.val, by omega⟩ else 0)

private theorem cplineq_lhs_split2 {nA nB : Nat} (l : CPLineq (nA + nB))
    (x : Assignment nA) (y : Assignment nB) :
    l.lhs (split2Assign x y) = lhsLeft2 l x + lhsRight2 l y := by
  have hfr : List.finRange (nA + nB) =
      (List.finRange nA).map (fun i => ⟨i.val, by omega⟩) ++
      (List.finRange nB).map (fun j => ⟨nA + j.val, by omega⟩) := by
    apply List.ext_getElem
    · simp only [List.length_finRange, List.length_append, List.length_map]
    · intro idx h1 h2
      apply Fin.ext
      by_cases hlt : idx < nA
      · have hlt' : idx < ((List.finRange nA).map (fun i : Fin nA => (⟨i.val, by omega⟩ : Fin (nA + nB)))).length := by
          rw [List.length_map, List.length_finRange]; exact hlt
        rw [List.getElem_append_left hlt', List.getElem_map]
        simp only [List.getElem_finRange, Fin.val_cast]
      · have hge : ((List.finRange nA).map (fun i : Fin nA => (⟨i.val, by omega⟩ : Fin (nA + nB)))).length ≤ idx := by
          rw [List.length_map, List.length_finRange]; omega
        rw [List.getElem_append_right hge, List.getElem_map]
        simp only [List.length_map, List.length_finRange, List.getElem_finRange, Fin.val_cast]; omega
  dsimp only [CPLineq.lhs, lhsLeft2, lhsRight2]
  rw [hfr, intSum_append, intSum_map, intSum_map]
  congr 1
  · refine intSum_congr fun i _ => ?_
    dsimp only [split2Assign]; simp [i.isLt]
  · refine intSum_congr fun j _ => ?_
    dsimp only [split2Assign]
    have hge : ¬ nA + j.val < nA := by omega
    simp only [hge, ↓reduceDIte]
    have hsub : (⟨nA + j.val - nA, by omega⟩ : Fin nB) = j := by ext; dsimp only; omega
    rw [hsub]

/-- Weighted integer slack of a list of Farkas terms at `(x, y)` split into Alice/Bob parts:
`aliceSlack ts x + bobSlack ts y = ∑ (w, src) ∈ ts, w * (lhs(src) - rhs(src))`. -/
def farkasAliceSlack {nA nB : Nat} (ctx : List (CPLineq (nA + nB)))
    (ts : List (Nat × SPBaseSource (nA + nB))) (x : Assignment nA) : Int :=
  intSum ts fun p => (p.1 : Int) * (lhsLeft2 (p.2.ineq ctx) x - (p.2.ineq ctx).rhs)

/-- Bob's half of the weighted Farkas slack for `ts`. -/
def farkasBobSlack {nA nB : Nat} (ctx : List (CPLineq (nA + nB)))
    (ts : List (Nat × SPBaseSource (nA + nB))) (y : Assignment nB) : Int :=
  intSum ts fun p => (p.1 : Int) * lhsRight2 (p.2.ineq ctx) y

private theorem farkasSlack_combine_eq {nA nB : Nat} (ctx : List (CPLineq (nA + nB)))
    (ts : List (Nat × SPBaseSource (nA + nB))) (x : Assignment nA) (y : Assignment nB) :
    farkasAliceSlack ctx ts x + farkasBobSlack ctx ts y =
      (FarkasCert.combine ctx ⟨ts⟩).lhs (split2Assign x y) -
      (FarkasCert.combine ctx ⟨ts⟩).rhs := by
  induction ts with
  | nil =>
      dsimp only [farkasAliceSlack, farkasBobSlack, FarkasCert.combine, List.foldr_nil, intSum_nil]
      have hz : (CPLineq.zero (nA + nB)).lhs (split2Assign x y) = 0 := by
        dsimp only [CPLineq.lhs, CPLineq.zero]
        have h0 : intSum (List.finRange (nA + nB)) (fun _ => (0 : Int)) = 0 := by
          rw [intSum_const, Int.mul_zero]
        exact (intSum_congr fun i _ => by split <;> rfl).trans h0
      rw [hz]; rfl
  | cons p ps ih =>
      dsimp only [farkasAliceSlack, farkasBobSlack, FarkasCert.combine, List.foldr_cons] at ih ⊢
      rw [intSum_cons, intSum_cons, cplineq_lhs_add, cplineq_lhs_scale, cplineq_lhs_split2]
      have hadd_rhs : ∀ a b : CPLineq (nA + nB), (a.add b).rhs = a.rhs + b.rhs := fun _ _ => rfl
      have hsc_rhs : ∀ w (a : CPLineq (nA + nB)), (a.scale w).rhs = (w : Int) * a.rhs := fun _ _ => rfl
      rw [hadd_rhs, hsc_rhs]
      have hmul : (p.1 : Int) * (lhsLeft2 (p.2.ineq ctx) x + lhsRight2 (p.2.ineq ctx) y) =
          (p.1 : Int) * lhsLeft2 (p.2.ineq ctx) x + (p.1 : Int) * lhsRight2 (p.2.ineq ctx) y :=
        Int.mul_add _ _ _
      have hmul2 : (p.1 : Int) * (lhsLeft2 (p.2.ineq ctx) x - (p.2.ineq ctx).rhs) =
          (p.1 : Int) * lhsLeft2 (p.2.ineq ctx) x - (p.1 : Int) * (p.2.ineq ctx).rhs :=
        Int.mul_sub _ _ _
      omega

/-- Binary-search a non-empty list of Farkas terms with strictly negative total slack to locate
a single term whose source is falsified by `split2Assign x y` (Beame et al. Lemma 17). -/
def farkasTermSearchProtocol {nA nB : Nat} (ctx : List (CPLineq (nA + nB)))
    (ts : List (Nat × SPBaseSource (nA + nB))) :
    RealCommProtocol nA nB (Clause (nA + nB)) :=
  match ts with
  | [] => .leaf []
  | [(_, src)] => match src with | .clause c => .leaf c | _ => .leaf []
  | p₁ :: p₂ :: rest =>
      let full := p₁ :: p₂ :: rest
      let half := full.length / 2
      let ts₁ := full.take half
      let ts₂ := full.drop half
      .cmp
        (fun x => (farkasAliceSlack ctx ts₁ x : ℚ))
        (fun y => ((-farkasBobSlack ctx ts₁ y : Int) : ℚ))
        (farkasTermSearchProtocol ctx ts₂)
        (farkasTermSearchProtocol ctx ts₁)
termination_by ts.length
decreasing_by
  · rw [List.length_drop]; simp; omega
  · rw [List.length_take]; simp; omega

private theorem farkasTermSearchProtocol_spec {nA nB : Nat} {cnf : CNF (nA + nB)}
    (ctx : List (CPLineq (nA + nB))) :
    ∀ (k : Nat) (ts : List (Nat × SPBaseSource (nA + nB))), ts.length = k →
      (farkasTermSearchProtocol ctx ts).depth ≤ (if k ≤ 1 then 0 else Nat.log 2 (k - 1) + 1) ∧
      ∀ (x : Assignment nA) (y : Assignment nB),
        ts.all (fun p => p.2.isValid cnf ctx) = true →
        (∀ l ∈ ctx, l.eval (split2Assign x y) = true) →
        farkasAliceSlack ctx ts x + farkasBobSlack ctx ts y < 0 →
        let c := (farkasTermSearchProtocol ctx ts).eval x y
        c ∈ cnf ∧ c.eval (split2Assign x y) = false := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro ts hlen
      match ts with
      | [] =>
          refine ⟨by rw [farkasTermSearchProtocol.eq_def]; exact Nat.zero_le _,
            fun x y _ _ hneg => ?_⟩
          dsimp only [farkasAliceSlack, farkasBobSlack, intSum_nil] at hneg; omega
      | [p] =>
          refine ⟨by
              rw [farkasTermSearchProtocol.eq_def]
              rcases p with ⟨_, _ | _ | _ | _⟩ <;> exact Nat.zero_le _,
            fun x y hval hctx hneg => ?_⟩
          simp only [List.all_cons, List.all_nil, Bool.and_true] at hval
          dsimp only [farkasAliceSlack, farkasBobSlack] at hneg
          rw [intSum_cons, intSum_nil, intSum_cons, intSum_nil] at hneg
          have hcomb : (p.1 : Int) * ((p.2.ineq ctx).lhs (split2Assign x y) - (p.2.ineq ctx).rhs) < 0 := by
            rw [cplineq_lhs_split2]
            have hm1 := Int.mul_sub (p.1 : Int) (lhsLeft2 (p.2.ineq ctx) x) (p.2.ineq ctx).rhs
            have hm2 := Int.mul_add (p.1 : Int) (lhsLeft2 (p.2.ineq ctx) x) (lhsRight2 (p.2.ineq ctx) y)
            have hm3 := Int.mul_sub (p.1 : Int) (lhsLeft2 (p.2.ineq ctx) x + lhsRight2 (p.2.ineq ctx) y)
              (p.2.ineq ctx).rhs
            omega
          have hlt_eval : (p.2.ineq ctx).lhs (split2Assign x y) < (p.2.ineq ctx).rhs := by
            by_contra hge
            have hge' : 0 ≤ (p.2.ineq ctx).lhs (split2Assign x y) - (p.2.ineq ctx).rhs := by omega
            have hnn := Int.mul_nonneg (Int.natCast_nonneg p.1) hge'
            omega
          have hfalse : (p.2.ineq ctx).eval (split2Assign x y) = false := by
            cases hev : (p.2.ineq ctx).eval (split2Assign x y) with
            | false => rfl
            | true =>
                have := (CPLineq.eval_eq_true_iff _ _).mp hev; omega
          rcases p with ⟨w, src⟩
          cases src with
          | boxNonneg v =>
              have := spBoxNonneg_eval v (split2Assign x y)
              dsimp only [SPBaseSource.ineq] at hfalse; rw [this] at hfalse; cases hfalse
          | boxUpper v =>
              have := spBoxUpper_eval v (split2Assign x y)
              dsimp only [SPBaseSource.ineq] at hfalse; rw [this] at hfalse; cases hfalse
          | path idx =>
              have hlt : idx < ctx.length := of_decide_eq_true hval
              dsimp only [SPBaseSource.ineq] at hfalse
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hfalse
              have := hctx _ (List.getElem_mem hlt)
              rw [this] at hfalse; cases hfalse
          | clause c =>
              have hmem : c ∈ cnf := of_decide_eq_true hval
              have heval : (farkasTermSearchProtocol ctx [(w, .clause c)]).eval x y = c := by
                rw [farkasTermSearchProtocol.eq_def]; rfl
              dsimp only
              rw [heval]
              refine ⟨hmem, ?_⟩
              cases hc : c.eval (split2Assign x y) with
              | false => rfl
              | true =>
                  have := clauseToCPLineq_sound c (split2Assign x y) hc
                  dsimp only [SPBaseSource.ineq] at hfalse
                  rw [this] at hfalse; cases hfalse
      | p₁ :: p₂ :: rest =>
          let full := p₁ :: p₂ :: rest
          have hk2 : 2 ≤ k := by rw [← hlen]; simp
          let half := k / 2
          have hhalf_eq : (p₁ :: p₂ :: rest).length / 2 = half := by dsimp only [half]; rw [hlen]
          let ts₁ := full.take half
          let ts₂ := full.drop half
          have hfull_eq : full = ts₁ ++ ts₂ := (List.take_append_drop half full).symm
          have hlen1 : ts₁.length = half := by dsimp only [ts₁, full]; rw [List.length_take, hlen]; omega
          have hlen2 : ts₂.length = k - half := by dsimp only [ts₂, full]; rw [List.length_drop, hlen]
          obtain ⟨hd1, hok1⟩ := ih half (by dsimp only [half]; omega) ts₁ hlen1
          obtain ⟨hd2, hok2⟩ := ih (k - half) (by dsimp only [half]; omega) ts₂ hlen2
          have hprot_eq : farkasTermSearchProtocol ctx full =
              .cmp (fun x => (farkasAliceSlack ctx ts₁ x : ℚ))
                   (fun y => ((-farkasBobSlack ctx ts₁ y : Int) : ℚ))
                   (farkasTermSearchProtocol ctx ts₂)
                   (farkasTermSearchProtocol ctx ts₁) := by
            rw [farkasTermSearchProtocol.eq_def]
            dsimp only [full]
            rw [hhalf_eq]
          constructor
          · rw [hprot_eq]
            dsimp only [RealCommProtocol.depth]
            have hstep : ∀ m : Nat, 1 ≤ m → m ≤ (k + 1) / 2 →
                (if m ≤ 1 then 0 else Nat.log 2 (m - 1) + 1) + 1 ≤ Nat.log 2 (k - 1) + 1 := by
              intro m hm1 hle
              if hm : m ≤ 1 then simp [hm]
              else
                simp only [hm, ↓reduceIte]
                have h1 : Nat.log 2 (2 * (m - 1)) = Nat.log 2 (m - 1) + 1 := by
                  rw [Nat.mul_comm, Nat.log_mul_base (by decide : 1 < 2) (by omega)]
                rw [← h1]
                have := Nat.log_mono_right (b := 2) (show 2 * (m - 1) ≤ k - 1 by omega)
                omega
            have hL := hstep half (by dsimp only [half]; omega) (by dsimp only [half]; omega)
            have hR := hstep (k - half) (by dsimp only [half]; omega) (by dsimp only [half]; omega)
            have hnk : ¬ k ≤ 1 := by omega
            simp only [hnk, ↓reduceIte]
            omega
          · intro x y hval hctx hneg
            dsimp only
            rw [hprot_eq]
            dsimp only [RealCommProtocol.eval]
            have hval_split : ts₁.all (fun p => p.2.isValid cnf ctx) = true ∧
                ts₂.all (fun p => p.2.isValid cnf ctx) = true := by
              have hval' : (ts₁ ++ ts₂).all (fun p => p.2.isValid cnf ctx) = true := hfull_eq ▸ hval
              rw [List.all_append, Bool.and_eq_true] at hval'
              exact hval'
            have hslack_split :
                farkasAliceSlack ctx full x + farkasBobSlack ctx full y =
                (farkasAliceSlack ctx ts₁ x + farkasBobSlack ctx ts₁ y) +
                (farkasAliceSlack ctx ts₂ x + farkasBobSlack ctx ts₂ y) := by
              have hA : farkasAliceSlack ctx full x =
                  farkasAliceSlack ctx ts₁ x + farkasAliceSlack ctx ts₂ x := by
                dsimp only [farkasAliceSlack]; rw [hfull_eq, intSum_append]
              have hB : farkasBobSlack ctx full y =
                  farkasBobSlack ctx ts₁ y + farkasBobSlack ctx ts₂ y := by
                dsimp only [farkasBobSlack]; rw [hfull_eq, intSum_append]
              omega
            if hge : ((-farkasBobSlack ctx ts₁ y : Int) : ℚ) ≤ (farkasAliceSlack ctx ts₁ x : ℚ) then
              simp only [hge, ↓reduceIte]
              have hge_int : 0 ≤ farkasAliceSlack ctx ts₁ x + farkasBobSlack ctx ts₁ y := by
                have := Int.cast_le.mp hge; omega
              dsimp only [full] at hslack_split
              have hneg2 : farkasAliceSlack ctx ts₂ x + farkasBobSlack ctx ts₂ y < 0 := by omega
              exact hok2 x y hval_split.2 hctx hneg2
            else
              simp only [hge, ↓reduceIte]
              have hneg1 : farkasAliceSlack ctx ts₁ x + farkasBobSlack ctx ts₁ y < 0 := by
                have hlt : (farkasAliceSlack ctx ts₁ x : ℚ) < ((-farkasBobSlack ctx ts₁ y : Int) : ℚ) :=
                  lt_of_not_ge hge
                have := Int.cast_lt.mp hlt; omega
              exact hok1 x y hval_split.1 hctx hneg1

/-- Compile any Stabbing Planes tree for `cnf : CNF (nA + nB)` into an exact falsified-clause
search `RealCommProtocol nA nB (Clause (nA + nB))` (Beame et al. Lemma 17). -/
def spTreeToClauseSearchProtocol {nA nB : Nat} :
    StabbingPlanesTree (nA + nB) → List (CPLineq (nA + nB)) →
    RealCommProtocol nA nB (Clause (nA + nB))
  | .leaf cert, ctx => farkasTermSearchProtocol ctx cert.terms
  | .branch q l r, ctx =>
      .cmp
        (fun x => (lhsLeft2 q x : ℚ))
        (fun y => ((q.rhs - lhsRight2 q y : Int) : ℚ))
        (spTreeToClauseSearchProtocol l (ctx ++ [q]))
        (spTreeToClauseSearchProtocol r (ctx ++ [negSlab q]))

/-- **Theorem (`sp_extracts_clause_search_realProtocol`, Beame et al. Lemma 17):**
Every Stabbing Planes refutation `π` of `cnf : CNF (nA + nB)` compiles to a deterministic
`RealCommProtocol` solving the exact `Search(cnf)` relation in depth
`≤ spDepth π + Nat.log 2 (spMaxLeafTerms π + 1) + 1`. -/
theorem sp_extracts_clause_search_realProtocol {nA nB : Nat} {cnf : CNF (nA + nB)}
    (π : StabbingPlanesProof cnf) :
    ∃ P : RealCommProtocol nA nB (Clause (nA + nB)),
      P.depth ≤ spDepth π + Nat.log 2 (spMaxLeafTerms π + 1) + 1 ∧
      ∀ (x : Assignment nA) (y : Assignment nB),
        P.eval x y ∈ cnf ∧ (P.eval x y).eval (split2Assign x y) = false := by
  refine ⟨spTreeToClauseSearchProtocol π.tree [], ?_, ?_⟩
  · suffices ∀ (t : StabbingPlanesTree (nA + nB)) (ctx : List (CPLineq (nA + nB))),
        (spTreeToClauseSearchProtocol t ctx).depth ≤
          t.depth + Nat.log 2 (t.maxLeafTerms + 1) + 1 from this π.tree []
    intro t
    induction t with
    | leaf cert =>
        intro ctx
        have hd := (farkasTermSearchProtocol_spec (cnf := cnf) ctx cert.terms.length cert.terms rfl).1
        dsimp only [spTreeToClauseSearchProtocol, StabbingPlanesTree.depth,
          StabbingPlanesTree.maxLeafTerms]
        split at hd
        · omega
        · have := Nat.log_mono_right (b := 2) (show cert.terms.length - 1 ≤ cert.terms.length + 1 by omega)
          omega
    | branch q l r ihl ihr =>
        intro ctx
        have hl := ihl (ctx ++ [q])
        have hr := ihr (ctx ++ [negSlab q])
        have hml : Nat.log 2 (l.maxLeafTerms + 1) ≤ Nat.log 2 (max l.maxLeafTerms r.maxLeafTerms + 1) :=
          Nat.log_mono_right (by omega)
        have hmr : Nat.log 2 (r.maxLeafTerms + 1) ≤ Nat.log 2 (max l.maxLeafTerms r.maxLeafTerms + 1) :=
          Nat.log_mono_right (by omega)
        dsimp only [spTreeToClauseSearchProtocol, RealCommProtocol.depth,
          StabbingPlanesTree.depth, StabbingPlanesTree.maxLeafTerms]
        omega
  · intro x y
    suffices ∀ (t : StabbingPlanesTree (nA + nB)) (ctx : List (CPLineq (nA + nB))),
        t.isValid cnf ctx = true →
        (∀ l ∈ ctx, l.eval (split2Assign x y) = true) →
        (spTreeToClauseSearchProtocol t ctx).eval x y ∈ cnf ∧
        ((spTreeToClauseSearchProtocol t ctx).eval x y).eval (split2Assign x y) = false from
      this π.tree [] π.valid (fun _ h => by cases h)
    intro t
    induction t with
    | leaf cert =>
        intro ctx hv hctx
        rcases cert with ⟨ts⟩
        simp only [StabbingPlanesTree.isValid, FarkasCert.isValid, Bool.and_eq_true] at hv
        have hok := (farkasTermSearchProtocol_spec (cnf := cnf) ctx ts.length ts rfl).2
        have hneg : farkasAliceSlack ctx ts x + farkasBobSlack ctx ts y < 0 := by
          rw [farkasSlack_combine_eq]
          have hcon := hv.2
          dsimp only [CPLineq.isContradiction] at hcon
          simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hcon
          have hlhs0 : (FarkasCert.combine ctx ⟨ts⟩).lhs (split2Assign x y) = 0 := by
            dsimp only [CPLineq.lhs]
            have h0 : intSum (List.finRange (nA + nB)) (fun _ => (0 : Int)) = 0 := by
              rw [intSum_const, Int.mul_zero]
            exact (intSum_congr fun i hi => by
              rw [hcon.1 i hi]; split <;> rfl).trans h0
          omega
        exact hok x y hv.1 hctx hneg
    | branch q l r ihl ihr =>
        intro ctx hv hctx
        simp only [StabbingPlanesTree.isValid, Bool.and_eq_true] at hv
        dsimp only [spTreeToClauseSearchProtocol, RealCommProtocol.eval]
        have hsplit := cplineq_lhs_split2 q x y
        have hcmp : (((q.rhs - lhsRight2 q y : Int) : ℚ) ≤ (lhsLeft2 q x : ℚ)) ↔
            q.eval (split2Assign x y) = true := by
          rw [Int.cast_le, CPLineq.eval_eq_true_iff, hsplit]; omega
        if hge : ((q.rhs - lhsRight2 q y : Int) : ℚ) ≤ (lhsLeft2 q x : ℚ) then
          simp only [hge, ↓reduceIte]
          exact ihl (ctx ++ [q]) hv.1 (fun u hu => by
            rcases List.mem_append.mp hu with h1 | h2
            · exact hctx u h1
            · rw [List.mem_singleton.mp h2]; exact hcmp.mp hge)
        else
          simp only [hge, ↓reduceIte]
          have hnq : (negSlab q).eval (split2Assign x y) = true := by
            rcases eval_or_negSlab q (split2Assign x y) with h1 | h2
            · exact False.elim (hge (hcmp.mpr h1))
            · exact h2
          exact ihr (ctx ++ [negSlab q]) hv.2 (fun u hu => by
            rcases List.mem_append.mp hu with h1 | h2
            · exact hctx u h1
            · rw [List.mem_singleton.mp h2]; exact hnq)

/-- **Real Communication Depth Lower-Bound Transfer (`sp_depth_ge_real_cc`):**
Any lower bound `D` on deterministic real communication protocols solving `SplitCNF` side-search
(or exact `Search(cnf)`) directly bounds Stabbing Planes refutation depth. -/
theorem sp_depth_ge_real_cc {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) (z : Assignment nZ)
    (D : Nat)
    (hLB : ∀ P : RealCommProtocol nA nB Bool,
      (∀ x y, (P.eval x y = false → S.evalA x z = false) ∧
              (P.eval x y = true → S.evalB y z = false)) → D ≤ P.depth)
    (π : StabbingPlanesProof S.toCNF) :
    D ≤ spDepth π + 1 := by
  obtain ⟨P, hdp, _, hok⟩ := sp_extracts_realProtocol S z π
  exact Nat.le_trans (hLB P hok) hdp

/-! ## Section 2: Split-Monotone `SP` Feasible Interpolation & `Clique–Coloring` Lower Bound -/

/-- Dual monotonicity condition on `S : SplitCNF nA nB nZ`: every shared `z`-literal in
`S.clausesB` occurs negatively (`sign = false`). -/
def splitCNF_zNegOnlyInB {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) : Prop :=
  ∀ c ∈ S.clausesB, ∀ l ∈ c, isVarZ nA nB nZ l.var = true → l.sign = false

/-- Every shared `z`-literal in the coloring half of `cliqueColoringSplitCNF n k` is negative. -/
theorem cliqueColoringSplitCNF_zNegOnlyInB (n k : Nat) :
    splitCNF_zNegOnlyInB (cliqueColoringSplitCNF n k) := by
  intro c hc l hl hz
  dsimp only [cliqueColoringSplitCNF] at hc
  rcases List.mem_append.mp hc with h1 | h2
  · obtain ⟨u, _, rfl⟩ := List.mem_map.mp h1
    obtain ⟨col, _, rfl⟩ := List.mem_map.mp hl
    dsimp only [isVarZ, splitVarY] at hz
    have hlt : k * n + (colorSlotVar n k u col).val < k * n + n * (k - 1) := by
      have := (colorSlotVar n k u col).isLt; omega
    have hff : decide (k * n + n * (k - 1) ≤ k * n + (colorSlotVar n k u col).val) = false :=
      decide_eq_false (by omega)
    rw [hff] at hz; cases hz
  · simp only [ccClausesB2, List.mem_flatMap] at h2
    obtain ⟨u, _, v, _, hmem⟩ := h2
    split at hmem
    · obtain ⟨col, _, rfl⟩ := List.mem_map.mp hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> rfl
    · cases hmem

/-- Pure `A`-query on `SplitCNF nA nB nZ`: zero `y`- and `z`-coefficients. -/
def isPureAQueryB (nA nB nZ : Nat) (q : CPLineq (nA + nB + nZ)) : Bool :=
  (List.finRange nB).all (fun j => q.coeffs (splitVarY nA nB nZ j) == 0) &&
  (List.finRange nZ).all (fun k => q.coeffs (splitVarZ nA nB nZ k) == 0)

/-- Pure `B`-query on `SplitCNF nA nB nZ`: zero `x`- and `z`-coefficients. -/
def isPureBQueryB (nA nB nZ : Nat) (q : CPLineq (nA + nB + nZ)) : Bool :=
  (List.finRange nA).all (fun i => q.coeffs (splitVarX nA nB nZ i) == 0) &&
  (List.finRange nZ).all (fun k => q.coeffs (splitVarZ nA nB nZ k) == 0)

/-- Unit Boolean query `z_k ≥ 1` on shared variable `k : Fin nZ`. -/
def zUnitQuery (nA nB nZ : Nat) (k : Fin nZ) : CPLineq (nA + nB + nZ) :=
  ⟨fun v => if v == splitVarZ nA nB nZ k then 1 else 0, 1⟩

/-- Computable search for a shared variable `k` such that `q = zUnitQuery nA nB nZ k`. -/
def findZUnitQuery (nA nB nZ : Nat) (q : CPLineq (nA + nB + nZ)) : Option (Fin nZ) :=
  (List.finRange nZ).find? fun k => cplineqBeq q (zUnitQuery nA nB nZ k)

/-- A query `q` is **split-separated** over `(nA, nB, nZ)` if it is a pure `A`-query, a pure
`B`-query, or a single shared Boolean `z_k ≥ 1` query. -/
def IsSplitSeparatedQuery (nA nB nZ : Nat) (q : CPLineq (nA + nB + nZ)) : Prop :=
  isPureAQueryB nA nB nZ q = true ∨
  isPureBQueryB nA nB nZ q = true ∨
  ∃ k : Fin nZ, q = zUnitQuery nA nB nZ k

/-- A Stabbing Planes tree is **split-separated** if every internal query satisfies
`IsSplitSeparatedQuery`. -/
def IsSplitSeparatedTree (nA nB nZ : Nat) : StabbingPlanesTree (nA + nB + nZ) → Prop
  | .leaf _ => True
  | .branch q l r =>
      IsSplitSeparatedQuery nA nB nZ q ∧
      IsSplitSeparatedTree nA nB nZ l ∧
      IsSplitSeparatedTree nA nB nZ r

private theorem isPureAQueryB_spec {nA nB nZ : Nat} {q : CPLineq (nA + nB + nZ)}
    (h : isPureAQueryB nA nB nZ q = true) :
    (∀ j : Fin nB, q.coeffs (splitVarY nA nB nZ j) = 0) ∧
    (∀ k : Fin nZ, q.coeffs (splitVarZ nA nB nZ k) = 0) := by
  simp only [isPureAQueryB, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact ⟨fun j => h.1 j (List.mem_finRange j), fun k => h.2 k (List.mem_finRange k)⟩

private theorem isPureBQueryB_spec {nA nB nZ : Nat} {q : CPLineq (nA + nB + nZ)}
    (h : isPureBQueryB nA nB nZ q = true) :
    (∀ i : Fin nA, q.coeffs (splitVarX nA nB nZ i) = 0) ∧
    (∀ k : Fin nZ, q.coeffs (splitVarZ nA nB nZ k) = 0) := by
  simp only [isPureBQueryB, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact ⟨fun i => h.1 i (List.mem_finRange i), fun k => h.2 k (List.mem_finRange k)⟩

private theorem isPureAQueryB_negSlab {nA nB nZ : Nat} {q : CPLineq (nA + nB + nZ)}
    (h : isPureAQueryB nA nB nZ q = true) :
    isPureAQueryB nA nB nZ (negSlab q) = true := by
  obtain ⟨hY, hZ⟩ := isPureAQueryB_spec h
  simp only [isPureAQueryB, negSlab, Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
  exact ⟨fun j _ => by rw [hY j]; rfl, fun k _ => by rw [hZ k]; rfl⟩

private theorem isPureBQueryB_negSlab {nA nB nZ : Nat} {q : CPLineq (nA + nB + nZ)}
    (h : isPureBQueryB nA nB nZ q = true) :
    isPureBQueryB nA nB nZ (negSlab q) = true := by
  obtain ⟨hX, hZ⟩ := isPureBQueryB_spec h
  simp only [isPureBQueryB, negSlab, Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
  exact ⟨fun i _ => by rw [hX i]; rfl, fun k _ => by rw [hZ k]; rfl⟩

/-! ### Part 2B: `MonotoneRealCircuit` Combinators (`shift`, `substFalse`, `clamp01`, `combineBinary`) -/

/-- Shift every gate-index reference inside an `MRCWire n` upward by `offset`. -/
def mrcWireShift {n : Nat} (offset : Nat) : MRCWire n → MRCWire n
  | .const c => .const c
  | .var v => .var v
  | .gate idx => .gate (offset + idx)

/-- Shift every gate-index reference inside an `MRCGate n` upward by `offset`. -/
def mrcGateShift {n : Nat} (offset : Nat) : MRCGate n → MRCGate n
  | .unary f hm w => .unary f hm (mrcWireShift offset w)
  | .binary g hm wL wR => .binary g hm (mrcWireShift offset wL) (mrcWireShift offset wR)

/-- Substitute `false` (`0`) for shared input variable `k` inside an `MRCWire n`. -/
def mrcWireSubstFalse {n : Nat} (k : Fin n) : MRCWire n → MRCWire n
  | .const c => .const c
  | .var v => if v = k then .const 0 else .var v
  | .gate idx => .gate idx

/-- Substitute `false` (`0`) for shared input variable `k` inside an `MRCGate n`. -/
def mrcGateSubstFalse {n : Nat} (k : Fin n) : MRCGate n → MRCGate n
  | .unary f hm w => .unary f hm (mrcWireSubstFalse k w)
  | .binary g hm wL wR => .binary g hm (mrcWireSubstFalse k wL) (mrcWireSubstFalse k wR)

/-- Substitute `false` for variable `k` in a `MonotoneRealCircuit n`, preserving `size` and
`WellFormed`. -/
def mrcSubstFalse {n : Nat} (k : Fin n) (C : MonotoneRealCircuit n) :
    MonotoneRealCircuit n where
  gates := C.gates.map (mrcGateSubstFalse k)
  output := mrcWireSubstFalse k C.output

private theorem mrcWire_shift_valid {n : Nat} {offset b : Nat} {w : MRCWire n}
    (hw : w.valid b = true) : (mrcWireShift offset w).valid (offset + b) = true := by
  cases w with
  | const _ => rfl
  | var _ => rfl
  | gate idx =>
      dsimp only [mrcWireShift, MRCWire.valid] at hw ⊢
      exact decide_eq_true (by have := of_decide_eq_true hw; omega)

private theorem mrcGate_shift_valid {n : Nat} {offset b : Nat} {g : MRCGate n}
    (hg : g.valid b = true) : (mrcGateShift offset g).valid (offset + b) = true := by
  cases g with
  | unary _ _ w => exact mrcWire_shift_valid hg
  | binary _ _ wL wR =>
      simp only [MRCGate.valid, Bool.and_eq_true] at hg
      dsimp only [mrcGateShift, MRCGate.valid]
      rw [mrcWire_shift_valid hg.1, mrcWire_shift_valid hg.2]; rfl

private theorem mrcWire_eval_shift {n : Nat} (x : Assignment n) (pref vals : List ℚ)
    (w : MRCWire n) : (mrcWireShift pref.length w).eval x (pref ++ vals) = w.eval x vals := by
  cases w with
  | const _ => rfl
  | var _ => rfl
  | gate idx =>
      dsimp only [mrcWireShift, MRCWire.eval]
      simp only [List.getD_eq_getElem?_getD,
        List.getElem?_append_right (Nat.le_add_right pref.length idx), Nat.add_sub_cancel_left]

private theorem evalMRCGates_shift {n : Nat} (x : Assignment n) (pref : List ℚ) :
    ∀ (gs : List (MRCGate n)) (acc : List ℚ),
      evalMRCGates x (gs.map (mrcGateShift pref.length)) (pref ++ acc) =
        pref ++ evalMRCGates x gs acc
  | [], _ => rfl
  | g :: gs, acc => by
      rw [List.map_cons]
      dsimp only [evalMRCGates]
      have hge : (mrcGateShift pref.length g).eval x (pref ++ acc) = g.eval x acc := by
        cases g with
        | unary _ _ w => dsimp only [mrcGateShift, MRCGate.eval]; rw [mrcWire_eval_shift]
        | binary _ _ wL wR =>
            dsimp only [mrcGateShift, MRCGate.eval]
            rw [mrcWire_eval_shift, mrcWire_eval_shift]
      rw [hge, List.append_assoc]
      exact evalMRCGates_shift x pref gs (acc ++ [g.eval x acc])

private theorem mrcWire_substFalse_valid {n : Nat} (k : Fin n) {b : Nat} {w : MRCWire n}
    (hw : w.valid b = true) : (mrcWireSubstFalse k w).valid b = true := by
  cases w with
  | const _ => rfl
  | var v => dsimp only [mrcWireSubstFalse]; split <;> rfl
  | gate idx => exact hw

private theorem mrcGate_substFalse_valid {n : Nat} (k : Fin n) {b : Nat} {g : MRCGate n}
    (hg : g.valid b = true) : (mrcGateSubstFalse k g).valid b = true := by
  cases g with
  | unary _ _ w => exact mrcWire_substFalse_valid k hg
  | binary _ _ wL wR =>
      simp only [MRCGate.valid, Bool.and_eq_true] at hg
      dsimp only [mrcGateSubstFalse, MRCGate.valid]
      rw [mrcWire_substFalse_valid k hg.1, mrcWire_substFalse_valid k hg.2]; rfl

private theorem mrcSubstFalse_spec {n : Nat} (k : Fin n)
    (C : MonotoneRealCircuit n) (hwf : C.WellFormed) :
    (mrcSubstFalse k C).size = C.size ∧
    (mrcSubstFalse k C).WellFormed ∧
    ∀ z : Assignment n,
      (mrcSubstFalse k C).eval z = C.eval (fun j => if j = k then false else z j) := by
  have hlen : (mrcSubstFalse k C).gates.length = C.gates.length := List.length_map _
  refine ⟨hlen, ?_, ?_⟩
  · refine ⟨by rw [hlen]; exact mrcWire_substFalse_valid k hwf.1, fun i hi => ?_⟩
    dsimp only [mrcSubstFalse] at hi ⊢
    rw [List.getElem_map]
    have hi' : i < C.gates.length := by rwa [List.length_map] at hi
    exact mrcGate_substFalse_valid k (hwf.2 i hi')
  · intro z
    let z' : Assignment n := fun j => if j = k then false else z j
    have hw_eval : ∀ (vals : List ℚ) (w : MRCWire n),
        (mrcWireSubstFalse k w).eval z vals = w.eval z' vals := fun vals w => by
      cases w with
      | const _ => rfl
      | var v =>
          dsimp only [mrcWireSubstFalse, MRCWire.eval, z']
          by_cases hvk : v = k
          · simp [hvk, boolToRat]
          · simp [hvk]
      | gate _ => rfl
    have hg_eval : ∀ (gs : List (MRCGate n)) (acc : List ℚ),
        evalMRCGates z (gs.map (mrcGateSubstFalse k)) acc = evalMRCGates z' gs acc := by
      intro gs
      induction gs with
      | nil => intro _; rfl
      | cons g gs ih =>
          intro acc
          rw [List.map_cons]
          dsimp only [evalMRCGates]
          have h1 : (mrcGateSubstFalse k g).eval z acc = g.eval z' acc := by
            cases g with
            | unary _ _ w => dsimp only [mrcGateSubstFalse, MRCGate.eval]; rw [hw_eval]
            | binary _ _ wL wR =>
                dsimp only [mrcGateSubstFalse, MRCGate.eval]; rw [hw_eval, hw_eval]
          rw [h1, ih]
    dsimp only [MonotoneRealCircuit.eval, mrcSubstFalse]
    rw [hg_eval, hw_eval]

private theorem append_snoc_valid {n : Nat} {gs : List (MRCGate n)} {g : MRCGate n}
    (hgs : ∀ (i : Nat) (hi : i < gs.length), gs[i].valid i = true)
    (hg : g.valid gs.length = true) :
    ∀ (i : Nat) (hi : i < (gs ++ [g]).length),
      (GetElem.getElem (gs ++ [g]) i hi).valid i = true := by
  intro i hi
  rw [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < gs.length
  · rw [List.getElem_append_left hlt]; exact hgs i hlt
  · have heq : i = gs.length := by omega
    subst heq
    simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
    exact hg

/-- Combine two `MonotoneRealCircuit n`s with a binary monotone gate `g` (`size = C₁.size + C₂.size + 1`). -/
def mrcCombineBinary {n : Nat} (g : ℚ → ℚ → ℚ)
    (hm : ∀ a a' b b' : ℚ, a ≤ a' → b ≤ b' → g a b ≤ g a' b')
    (C₁ C₂ : MonotoneRealCircuit n) : MonotoneRealCircuit n where
  gates :=
    C₁.gates ++ C₂.gates.map (mrcGateShift C₁.gates.length) ++
    [.binary g hm C₁.output (mrcWireShift C₁.gates.length C₂.output)]
  output := .gate (C₁.gates.length + C₂.gates.length)

private theorem mrcCombineBinary_spec {n : Nat} (g : ℚ → ℚ → ℚ)
    (hm : ∀ a a' b b' : ℚ, a ≤ a' → b ≤ b' → g a b ≤ g a' b')
    {C₁ C₂ : MonotoneRealCircuit n} (hwf1 : C₁.WellFormed) (hwf2 : C₂.WellFormed) :
    (mrcCombineBinary g hm C₁ C₂).size = C₁.size + C₂.size + 1 ∧
    (mrcCombineBinary g hm C₁ C₂).WellFormed ∧
    ∀ z : Assignment n, (mrcCombineBinary g hm C₁ C₂).eval z = g (C₁.eval z) (C₂.eval z) := by
  let gs12 := C₁.gates ++ C₂.gates.map (mrcGateShift C₁.gates.length)
  have hlen12 : gs12.length = C₁.gates.length + C₂.gates.length := by
    dsimp only [gs12]; rw [List.length_append, List.length_map]
  have hwf12 : ∀ (i : Nat) (hi : i < gs12.length), gs12[i].valid i = true := by
    intro i hi
    by_cases hlt : i < C₁.gates.length
    · dsimp only [gs12]; rw [List.getElem_append_left hlt]; exact hwf1.2 i hlt
    · have hge : C₁.gates.length ≤ i := by omega
      dsimp only [gs12]
      rw [List.getElem_append_right hge, List.getElem_map]
      have hidx : i - C₁.gates.length < C₂.gates.length := by rw [hlen12] at hi; omega
      have hv := mrcGate_shift_valid (offset := C₁.gates.length) (hwf2.2 (i - C₁.gates.length) hidx)
      have heq : C₁.gates.length + (i - C₁.gates.length) = i := by omega
      rwa [heq] at hv
  let gTop : MRCGate n := .binary g hm C₁.output (mrcWireShift C₁.gates.length C₂.output)
  have hgTop : gTop.valid gs12.length = true := by
    dsimp only [gTop, MRCGate.valid]
    rw [hlen12, MRCWire.valid_mono (Nat.le_add_right _ _) hwf1.1, mrcWire_shift_valid hwf2.1]; rfl
  refine ⟨by dsimp only [MonotoneRealCircuit.size, mrcCombineBinary]
             simp only [List.length_append, List.length_map, List.length_singleton],
    ⟨by dsimp only [mrcCombineBinary, MRCWire.valid]
        simp only [List.length_append, List.length_map, List.length_singleton]
        exact decide_eq_true (Nat.lt_succ_self _),
     append_snoc_valid hwf12 hgTop⟩, ?_⟩
  intro z
  dsimp only [MonotoneRealCircuit.eval, mrcCombineBinary]
  change (MRCWire.gate (C₁.gates.length + C₂.gates.length)).eval z
    (evalMRCGates z (gs12 ++ [gTop]) []) = g (C₁.eval z) (C₂.eval z)
  dsimp only [MRCWire.eval]
  rw [← hlen12, evalMRCGates_snoc_getD]
  dsimp only [gTop, MRCGate.eval]
  have h12 : evalMRCGates z gs12 [] =
      evalMRCGates z C₁.gates [] ++ evalMRCGates z C₂.gates [] := by
    dsimp only [gs12]
    rw [evalMRCGates_append]
    have hl : (evalMRCGates z C₁.gates []).length = C₁.gates.length := by
      rw [evalMRCGates_length, List.length_nil, Nat.zero_add]
    have hsh := evalMRCGates_shift z (evalMRCGates z C₁.gates []) C₂.gates []
    rw [hl, List.append_nil] at hsh
    exact hsh
  have hL : C₁.output.eval z (evalMRCGates z gs12 []) = C₁.eval z := by
    dsimp only [gs12, MonotoneRealCircuit.eval]
    exact MRCWire.eval_append z C₁.gates _ hwf1.1
  have hR : (mrcWireShift C₁.gates.length C₂.output).eval z (evalMRCGates z gs12 []) = C₂.eval z := by
    rw [h12]
    have hl : (evalMRCGates z C₁.gates []).length = C₁.gates.length := by
      rw [evalMRCGates_length, List.length_nil, Nat.zero_add]
    rw [← hl, mrcWire_eval_shift]; rfl
  rw [hL, hR]

/-- Append a unary clamping gate `u ↦ max 0 (min 1 u)` to a `MonotoneRealCircuit n` (`+1` gate). -/
def mrcClamp01 {n : Nat} (C : MonotoneRealCircuit n) : MonotoneRealCircuit n where
  gates := C.gates ++ [.unary (fun u => max 0 (min 1 u))
    (fun _ _ h => max_le_max_left 0 (min_le_min_left 1 h)) C.output]
  output := .gate C.gates.length

private theorem mrcClamp01_spec {n : Nat} {C : MonotoneRealCircuit n}
    (hwf : C.WellFormed) :
    (mrcClamp01 C).size = C.size + 1 ∧
    (mrcClamp01 C).WellFormed ∧
    ∀ z : Assignment n, (mrcClamp01 C).eval z = max 0 (min 1 (C.eval z)) := by
  refine ⟨by dsimp only [MonotoneRealCircuit.size, mrcClamp01]
             rw [List.length_append, List.length_singleton],
    ⟨by dsimp only [mrcClamp01, MRCWire.valid]
        rw [List.length_append, List.length_singleton]
        exact decide_eq_true (Nat.lt_succ_self _),
     append_snoc_valid hwf.2 hwf.1⟩, ?_⟩
  intro z
  dsimp only [MonotoneRealCircuit.eval, mrcClamp01, MRCWire.eval]
  rw [evalMRCGates_snoc_getD]
  rfl

/-- Append a binary `min (var k) C.output` gate to `C` (`+1` gate). -/
def mrcMinWithVar {n : Nat} (k : Fin n) (C : MonotoneRealCircuit n) :
    MonotoneRealCircuit n where
  gates := C.gates ++ [.binary min (fun _ _ _ _ ha hb => min_le_min ha hb) (.var k) C.output]
  output := .gate C.gates.length

private theorem mrcMinWithVar_spec {n : Nat} (k : Fin n)
    {C : MonotoneRealCircuit n} (hwf : C.WellFormed) :
    (mrcMinWithVar k C).size = C.size + 1 ∧
    (mrcMinWithVar k C).WellFormed ∧
    ∀ z : Assignment n, (mrcMinWithVar k C).eval z = min (boolToRat (z k)) (C.eval z) := by
  refine ⟨by dsimp only [MonotoneRealCircuit.size, mrcMinWithVar]
             rw [List.length_append, List.length_singleton],
    ⟨by dsimp only [mrcMinWithVar, MRCWire.valid]
        rw [List.length_append, List.length_singleton]
        exact decide_eq_true (Nat.lt_succ_self _),
     append_snoc_valid hwf.2 (by dsimp only [MRCGate.valid]; rw [hwf.1]; rfl)⟩, ?_⟩
  intro z
  dsimp only [MonotoneRealCircuit.eval, mrcMinWithVar, MRCWire.eval]
  rw [evalMRCGates_snoc_getD]
  rfl

/-- Append a chain of weighted monotone additions `acc + (w : ℚ) * z_k` for `k ∈ zs`. -/
def buildWeightedZSumGates {nZ : Nat} (w : Nat) (gs : List (MRCGate nZ)) (w0 : MRCWire nZ) :
    List (Fin nZ) → List (MRCGate nZ) × MRCWire nZ
  | [] => (gs, w0)
  | k :: ks =>
      let g : MRCGate nZ := .binary (fun a b => a + (w : ℚ) * b)
        (fun _ _ _ _ ha hb => add_le_add ha (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg w)))
        w0 (.var k)
      buildWeightedZSumGates w (gs ++ [g]) (.gate gs.length) ks

private theorem buildWeightedZSumGates_spec {nZ : Nat} (w : Nat) (zs : List (Fin nZ)) :
    ∀ (gs : List (MRCGate nZ)) (w0 : MRCWire nZ) (base : Assignment nZ → Int),
      w0.valid gs.length = true →
      (∀ (i : Nat) (hi : i < gs.length), gs[i].valid i = true) →
      (∀ z : Assignment nZ, w0.eval z (evalMRCGates z gs []) = (base z : ℚ)) →
      let res := buildWeightedZSumGates w gs w0 zs
      res.1.length = gs.length + zs.length ∧
      res.2.valid res.1.length = true ∧
      (∀ (i : Nat) (hi : i < res.1.length), res.1[i].valid i = true) ∧
      (∀ z : Assignment nZ,
        res.2.eval z (evalMRCGates z res.1 []) =
          ((base z + (w : Int) * intSum zs (fun k => boolToInt (z k)) : Int) : ℚ)) := by
  induction zs with
  | nil =>
      intro gs w0 base hw0 hwf hev
      refine ⟨by simp [buildWeightedZSumGates], hw0, hwf, fun z => ?_⟩
      simpa only [buildWeightedZSumGates, intSum_nil, Int.mul_zero, Int.add_zero] using hev z
  | cons k ks ih =>
      intro gs w0 base hw0 hwf hev
      let g : MRCGate nZ := .binary (fun a b => a + (w : ℚ) * b)
        (fun _ _ _ _ ha hb => add_le_add ha (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg w)))
        w0 (.var k)
      have hg_v : g.valid gs.length = true := by dsimp only [g, MRCGate.valid]; rw [hw0]; rfl
      have hwf1 := append_snoc_valid hwf hg_v
      have hw1 : (MRCWire.gate gs.length : MRCWire nZ).valid (gs ++ [g]).length = true := by
        simp only [MRCWire.valid, List.length_append, List.length_singleton]
        exact decide_eq_true (Nat.lt_succ_self _)
      have hev1 : ∀ z : Assignment nZ,
          (MRCWire.gate gs.length : MRCWire nZ).eval z (evalMRCGates z (gs ++ [g]) []) =
            ((base z + (w : Int) * boolToInt (z k) : Int) : ℚ) := by
        intro z
        dsimp only [MRCWire.eval]
        rw [evalMRCGates_snoc_getD]
        dsimp only [g, MRCGate.eval]
        rw [hev z]
        dsimp only [MRCWire.eval]
        have hb : boolToRat (z k) = ((boolToInt (z k) : Int) : ℚ) := by
          cases z k <;> simp [boolToRat, boolToInt]
        rw [hb, Int.cast_add, Int.cast_mul, Int.cast_natCast]
      obtain ⟨hl, hw_out, hwf_out, hev_out⟩ :=
        ih (gs ++ [g]) (.gate gs.length) (fun z => base z + (w : Int) * boolToInt (z k))
          hw1 hwf1 hev1
      refine ⟨by dsimp only [buildWeightedZSumGates]
                 rw [hl, List.length_append, List.length_singleton, List.length_cons]; omega,
        hw_out, hwf_out, fun z => ?_⟩
      dsimp only [buildWeightedZSumGates]
      rw [hev_out z, intSum_cons, Int.mul_add, Int.add_assoc]

/-! ### Part 2C: Leaf Partition & Split-Monotone `SP` Feasible Interpolation -/

/-- Decide whether an `SPBaseSource` belongs to the `A`-part of `S : SplitCNF nA nB nZ`. -/
def isASource {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) (ctx : List (CPLineq (nA + nB + nZ))) :
    SPBaseSource (nA + nB + nZ) → Bool
  | .boxNonneg v => decide (v.val < nA)
  | .boxUpper v => decide (v.val < nA)
  | .clause c => decide (c ∈ S.clausesA)
  | .path idx => isPureAQueryB nA nB nZ (ctx.getD idx (.zero _))

private theorem intSum_eq_zero_of_all_zero {α : Type} {l : List α} {f : α → Int}
    (h : ∀ a ∈ l, f a = 0) : intSum l f = 0 :=
  (intSum_congr h).trans (by rw [intSum_const, Int.mul_zero])

private theorem lhsZ_clause_eq_zVarsOfClause {nA nB nZ : Nat} {c : Clause (nA + nB + nZ)}
    (hpos : ∀ l ∈ c, isVarZ nA nB nZ l.var = true → l.sign = true) (z : Assignment nZ) :
    lhsZ (clauseToCPLineq c) z = intSum (zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) c)
      (fun k => boolToInt (z k)) := by
  induction c with
  | nil =>
      dsimp only [lhsZ, clauseToCPLineq, zVarsOfClause, intSum_nil]
      exact intSum_eq_zero_of_all_zero fun k _ => by split <;> rfl
  | cons l ls ih =>
      have hpos_ls : ∀ l' ∈ ls, isVarZ nA nB nZ l'.var = true → l'.sign = true :=
        fun l' hl' => hpos l' (List.mem_cons_of_mem _ hl')
      have hstep : lhsZ (clauseToCPLineq (l :: ls)) z =
          intSum (List.finRange nZ)
            (fun k => if z k then (if l.var == splitVarZ nA nB nZ k then
              (if l.sign then (1 : Int) else -1) else 0) else 0) +
          lhsZ (clauseToCPLineq ls) z := by
        dsimp only [lhsZ, clauseToCPLineq]
        rw [← intSum_add]
        refine intSum_congr fun k _ => ?_
        rw [intSum_cons]
        cases z k <;> simp
      rw [hstep, ih hpos_ls]
      dsimp only [zVarsOfClause]
      by_cases hz : nA + nB ≤ l.var.val
      · have hisZ : isVarZ nA nB nZ l.var = true := decide_eq_true hz
        have hsign : l.sign = true := hpos l List.mem_cons_self hisZ
        simp only [hz, ↓reduceDIte, intSum_cons]
        let k0 : Fin nZ := ⟨l.var.val - (nA + nB), by omega⟩
        have hvar_eq : splitVarZ nA nB nZ k0 = l.var := by
          ext; dsimp only [splitVarZ, k0]; omega
        have hsingle : intSum (List.finRange nZ)
            (fun k => if z k then (if l.var == splitVarZ nA nB nZ k then
              (if l.sign then (1 : Int) else -1) else 0) else 0) = boolToInt (z k0) := by
          suffices ∀ (ks : List (Fin nZ)), ks.Nodup → k0 ∈ ks →
              intSum ks (fun k => if k = k0 then boolToInt (z k0) else 0) = boolToInt (z k0) by
            have hcongr := intSum_congr (l := List.finRange nZ)
              (f := fun k => if z k then (if l.var == splitVarZ nA nB nZ k then
                (if l.sign then (1 : Int) else -1) else 0) else 0)
              (g := fun k => if k = k0 then boolToInt (z k0) else 0)
              (fun k _ => by
                by_cases hkk : k = k0
                · subst hkk
                  rw [hvar_eq, beq_self_eq_true, hsign]
                  cases z k0 <;> simp [boolToInt]
                · have hne : l.var ≠ splitVarZ nA nB nZ k := fun heq => hkk (by
                    have := congrArg Fin.val (hvar_eq.trans heq)
                    dsimp only [splitVarZ] at this; ext; omega)
                  simp [beq_false_of_ne hne, hkk])
            rw [hcongr]
            exact this (List.finRange nZ) (List.nodup_finRange nZ) (List.mem_finRange k0)
          intro ks hnd hmem
          induction ks with
          | nil => cases hmem
          | cons a as iha =>
              obtain ⟨ha_nin, has_nd⟩ := List.nodup_cons.mp hnd
              rw [intSum_cons]
              rcases List.mem_cons.mp hmem with hka | hmem'
              · subst hka
                have h0 : intSum as (fun k => if k = k0 then boolToInt (z k0) else 0) = 0 :=
                  intSum_eq_zero_of_all_zero fun k hk => by
                    have hne : k ≠ k0 := fun h => ha_nin (h ▸ hk)
                    simp [hne]
                simp [h0]
              · have hne : a ≠ k0 := fun h => ha_nin (h ▸ hmem')
                simp [hne, iha has_nd hmem']
        rw [hsingle]
      · simp only [hz, ↓reduceDIte]
        have h0 : intSum (List.finRange nZ)
            (fun k => if z k then (if l.var == splitVarZ nA nB nZ k then
              (if l.sign then (1 : Int) else -1) else 0) else 0) = 0 :=
          intSum_eq_zero_of_all_zero fun k _ => by
            have hne : l.var ≠ splitVarZ nA nB nZ k := fun heq => by
              have := congrArg Fin.val heq; dsimp only [splitVarZ] at this; omega
            simp [beq_false_of_ne hne]
        rw [h0, Int.zero_add]

/-- Build the leaf `MonotoneRealCircuit nZ` computing `lhsZ lA z - lA.rhs + 1` from the `A`-part
of `cert.terms`, adding at most `cert.terms.length * maxZLiterals S.clausesA` monotone gates. -/
def buildLeafZCircuitAux {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (ctx : List (CPLineq (nA + nB + nZ)))
    (gs : List (MRCGate nZ)) (w0 : MRCWire nZ) :
    List (Nat × SPBaseSource (nA + nB + nZ)) → List (MRCGate nZ) × MRCWire nZ
  | [] => (gs, w0)
  | (w, src) :: rest =>
      match src with
      | .clause c =>
          if c ∈ S.clausesA then
            let res := buildWeightedZSumGates w gs w0 (zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) c)
            buildLeafZCircuitAux S ctx res.1 res.2 rest
          else
            buildLeafZCircuitAux S ctx gs w0 rest
      | _ => buildLeafZCircuitAux S ctx gs w0 rest

/-- Construct the leaf `MonotoneRealCircuit nZ` for a valid Farkas certificate `cert`. -/
def buildLeafZCircuit {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (ctx : List (CPLineq (nA + nB + nZ))) (cert : FarkasCert (nA + nB + nZ)) :
    MonotoneRealCircuit nZ :=
  let tsA := cert.terms.filter fun p => isASource S ctx p.2
  let lA := FarkasCert.combine ctx ⟨tsA⟩
  let res := buildLeafZCircuitAux S ctx [] (.const ((1 - lA.rhs : Int) : ℚ)) cert.terms
  ⟨res.1, res.2⟩

private theorem lhsZ_add {nA nB nZ : Nat} (l₁ l₂ : CPLineq (nA + nB + nZ)) (z : Assignment nZ) :
    lhsZ (l₁.add l₂) z = lhsZ l₁ z + lhsZ l₂ z := by
  dsimp only [lhsZ, CPLineq.add]
  rw [← intSum_add]
  exact intSum_congr fun k _ => by cases z k <;> simp

private theorem lhsZ_scale {nA nB nZ : Nat} (w : Nat) (l : CPLineq (nA + nB + nZ))
    (z : Assignment nZ) : lhsZ (l.scale w) z = (w : Int) * lhsZ l z := by
  dsimp only [lhsZ, CPLineq.scale]
  rw [intSum_mul_left]
  exact intSum_congr fun k _ => by cases z k <;> simp

private theorem lhsZ_zero_of_coeffs_zero {nA nB nZ : Nat} {l : CPLineq (nA + nB + nZ)}
    (hz : ∀ k : Fin nZ, l.coeffs (splitVarZ nA nB nZ k) = 0) (z : Assignment nZ) :
    lhsZ l z = 0 := by
  dsimp only [lhsZ]
  exact intSum_eq_zero_of_all_zero fun k _ => by rw [hz k]; cases z k <;> rfl

private theorem buildLeafZCircuit_spec {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (hpos : S.zPosOnlyInA) (ctx : List (CPLineq (nA + nB + nZ)))
    (cert : FarkasCert (nA + nB + nZ)) :
    let C := buildLeafZCircuit S ctx cert
    let lA := FarkasCert.combine ctx ⟨cert.terms.filter fun p => isASource S ctx p.2⟩
    C.size ≤ cert.terms.length * maxZLiterals S.clausesA ∧
    C.WellFormed ∧
    ∀ z : Assignment nZ, C.eval z = ((1 - lA.rhs + lhsZ lA z : Int) : ℚ) := by
  suffices ∀ (ts : List (Nat × SPBaseSource (nA + nB + nZ)))
      (gs : List (MRCGate nZ)) (w0 : MRCWire nZ) (base : Assignment nZ → Int),
      w0.valid gs.length = true →
      (∀ (i : Nat) (hi : i < gs.length), gs[i].valid i = true) →
      (∀ z : Assignment nZ, w0.eval z (evalMRCGates z gs []) = (base z : ℚ)) →
      let res := buildLeafZCircuitAux S ctx gs w0 ts
      let lA_ts := FarkasCert.combine ctx ⟨ts.filter fun p => isASource S ctx p.2⟩
      res.1.length ≤ gs.length + ts.length * maxZLiterals S.clausesA ∧
      res.2.valid res.1.length = true ∧
      (∀ (i : Nat) (hi : i < res.1.length), res.1[i].valid i = true) ∧
      (∀ z : Assignment nZ,
        res.2.eval z (evalMRCGates z res.1 []) = ((base z + lhsZ lA_ts z : Int) : ℚ)) by
    let lA := FarkasCert.combine ctx ⟨cert.terms.filter fun p => isASource S ctx p.2⟩
    obtain ⟨hlen, hw, hwf, hev⟩ := this cert.terms [] (.const ((1 - lA.rhs : Int) : ℚ))
      (fun _ => 1 - lA.rhs) rfl (fun _ h => by cases h) (fun _ => rfl)
    refine ⟨by simpa [buildLeafZCircuit, MonotoneRealCircuit.size] using hlen, ⟨hw, hwf⟩, hev⟩
  intro ts
  induction ts with
  | nil =>
      intro gs w0 base hw0 hwf hev
      refine ⟨by simp [buildLeafZCircuitAux], hw0, hwf, fun z => ?_⟩
      have hz0 : lhsZ (CPLineq.zero (nA + nB + nZ)) z = 0 :=
        lhsZ_zero_of_coeffs_zero (fun _ => rfl) z
      simpa only [buildLeafZCircuitAux, List.filter_nil, FarkasCert.combine, List.foldr_nil,
        hz0, Int.add_zero] using hev z
  | cons p ps ih =>
      intro gs w0 base hw0 hwf hev
      rcases p with ⟨w, src⟩
      cases src with
      | clause c =>
          by_cases hc : c ∈ S.clausesA
          · have hstep := buildWeightedZSumGates_spec w
              (zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) c) gs w0 base hw0 hwf hev
            obtain ⟨hl1, hw1, hwf1, hev1⟩ := hstep
            let res1 := buildWeightedZSumGates w gs w0
              (zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) c)
            obtain ⟨hl2, hw2, hwf2, hev2⟩ := ih res1.1 res1.2
              (fun z => base z + (w : Int) * intSum (zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) c)
                (fun k => boolToInt (z k))) hw1 hwf1 hev1
            have hzlen : (zVarsOfClause (nA := nA) (nB := nB) (nZ := nZ) c).length ≤
                maxZLiterals S.clausesA :=
              length_zVarsOfClause_le_maxZLiterals hc
            refine ⟨?_, ?_, ?_, fun z => ?_⟩
            · simp only [buildLeafZCircuitAux, hc, ↓reduceIte]
              rw [List.length_cons, Nat.succ_mul]
              dsimp only [res1] at hl2
              omega
            · simp only [buildLeafZCircuitAux, hc, ↓reduceIte]; exact hw2
            · simp only [buildLeafZCircuitAux, hc, ↓reduceIte]; exact hwf2
            · simp only [buildLeafZCircuitAux, hc, ↓reduceIte]
              rw [hev2 z]
              have hfilt : ((w, SPBaseSource.clause c) :: ps).filter (fun p => isASource S ctx p.2) =
                  (w, .clause c) :: ps.filter (fun p => isASource S ctx p.2) := by
                simp only [List.filter_cons, isASource, decide_eq_true hc, ↓reduceIte]
              rw [hfilt]
              dsimp only [FarkasCert.combine, List.foldr_cons, SPBaseSource.ineq]
              rw [lhsZ_add, lhsZ_scale, lhsZ_clause_eq_zVarsOfClause (hpos c hc) z, Int.add_assoc]
          · obtain ⟨hl2, hw2, hwf2, hev2⟩ := ih gs w0 base hw0 hwf hev
            have hfilt : ((w, SPBaseSource.clause c) :: ps).filter (fun p => isASource S ctx p.2) =
                ps.filter (fun p => isASource S ctx p.2) := by
              simp only [List.filter_cons, isASource, decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
            refine ⟨by simp only [buildLeafZCircuitAux, hc, ↓reduceIte]
                       rw [List.length_cons, Nat.succ_mul]; omega,
              by simp only [buildLeafZCircuitAux, hc, ↓reduceIte]; exact hw2,
              by simp only [buildLeafZCircuitAux, hc, ↓reduceIte]; exact hwf2,
              fun z => by
                simp only [buildLeafZCircuitAux, hc, ↓reduceIte]
                rw [hfilt]; exact hev2 z⟩
      | boxNonneg v =>
          obtain ⟨hl2, hw2, hwf2, hev2⟩ := ih gs w0 base hw0 hwf hev
          refine ⟨by dsimp only [buildLeafZCircuitAux]; rw [List.length_cons, Nat.succ_mul]; omega,
            hw2, hwf2, fun z => ?_⟩
          dsimp only [buildLeafZCircuitAux]
          rw [hev2 z]
          by_cases hv : v.val < nA
          · have hfilt : ((w, SPBaseSource.boxNonneg v) :: ps).filter (fun p => isASource S ctx p.2) =
                (w, .boxNonneg v) :: ps.filter (fun p => isASource S ctx p.2) := by
              simp [List.filter_cons, isASource, hv]
            rw [hfilt]
            dsimp only [FarkasCert.combine, List.foldr_cons, SPBaseSource.ineq]
            have hz0 : lhsZ (spBoxNonneg v) z = 0 := lhsZ_zero_of_coeffs_zero (fun k => by
              dsimp only [spBoxNonneg]
              have hne : splitVarZ nA nB nZ k ≠ v := fun h => by
                have := congrArg Fin.val h; dsimp only [splitVarZ] at this; omega
              simp [beq_false_of_ne hne]) z
            rw [lhsZ_add, lhsZ_scale, hz0, Int.mul_zero, Int.zero_add]
          · have hfilt : ((w, SPBaseSource.boxNonneg v) :: ps).filter (fun p => isASource S ctx p.2) =
                ps.filter (fun p => isASource S ctx p.2) := by
              simp [List.filter_cons, isASource, hv]
            rw [hfilt]
      | boxUpper v =>
          obtain ⟨hl2, hw2, hwf2, hev2⟩ := ih gs w0 base hw0 hwf hev
          refine ⟨by dsimp only [buildLeafZCircuitAux]; rw [List.length_cons, Nat.succ_mul]; omega,
            hw2, hwf2, fun z => ?_⟩
          dsimp only [buildLeafZCircuitAux]
          rw [hev2 z]
          by_cases hv : v.val < nA
          · have hfilt : ((w, SPBaseSource.boxUpper v) :: ps).filter (fun p => isASource S ctx p.2) =
                (w, .boxUpper v) :: ps.filter (fun p => isASource S ctx p.2) := by
              simp [List.filter_cons, isASource, hv]
            rw [hfilt]
            dsimp only [FarkasCert.combine, List.foldr_cons, SPBaseSource.ineq]
            have hz0 : lhsZ (spBoxUpper v) z = 0 := lhsZ_zero_of_coeffs_zero (fun k => by
              dsimp only [spBoxUpper]
              have hne : splitVarZ nA nB nZ k ≠ v := fun h => by
                have := congrArg Fin.val h; dsimp only [splitVarZ] at this; omega
              simp [beq_false_of_ne hne]) z
            rw [lhsZ_add, lhsZ_scale, hz0, Int.mul_zero, Int.zero_add]
          · have hfilt : ((w, SPBaseSource.boxUpper v) :: ps).filter (fun p => isASource S ctx p.2) =
                ps.filter (fun p => isASource S ctx p.2) := by
              simp [List.filter_cons, isASource, hv]
            rw [hfilt]
      | path idx =>
          obtain ⟨hl2, hw2, hwf2, hev2⟩ := ih gs w0 base hw0 hwf hev
          refine ⟨by dsimp only [buildLeafZCircuitAux]; rw [List.length_cons, Nat.succ_mul]; omega,
            hw2, hwf2, fun z => ?_⟩
          dsimp only [buildLeafZCircuitAux]
          rw [hev2 z]
          cases hp : isPureAQueryB nA nB nZ (ctx.getD idx (.zero _)) with
          | false =>
              have hfilt : ((w, SPBaseSource.path idx) :: ps).filter (fun p => isASource S ctx p.2) =
                  ps.filter (fun p => isASource S ctx p.2) := by
                simp only [List.filter_cons, isASource, hp, Bool.false_eq_true, ↓reduceIte]
              rw [hfilt]
          | true =>
              have hfilt : ((w, SPBaseSource.path idx) :: ps).filter (fun p => isASource S ctx p.2) =
                  (w, .path idx) :: ps.filter (fun p => isASource S ctx p.2) := by
                simp only [List.filter_cons, isASource, hp, ↓reduceIte]
              rw [hfilt]
              dsimp only [FarkasCert.combine, List.foldr_cons, SPBaseSource.ineq]
              have hz0 : lhsZ (ctx.getD idx (.zero _)) z = 0 :=
                lhsZ_zero_of_coeffs_zero (isPureAQueryB_spec hp).2 z
              rw [lhsZ_add, lhsZ_scale, hz0, Int.mul_zero, Int.zero_add]

/-- Extract a `MonotoneRealCircuit nZ` from a split-separated `StabbingPlanesTree`. -/
def extractSplitSPInterpolant {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) :
    StabbingPlanesTree (nA + nB + nZ) → List (CPLineq (nA + nB + nZ)) → MonotoneRealCircuit nZ
  | .leaf cert, ctx => buildLeafZCircuit S ctx cert
  | .branch q l r, ctx =>
      let cL := extractSplitSPInterpolant S l (ctx ++ [q])
      let cR := extractSplitSPInterpolant S r (ctx ++ [negSlab q])
      if isPureAQueryB nA nB nZ q then
        mrcCombineBinary max (fun _ _ _ _ ha hb => max_le_max ha hb) cL cR
      else if isPureBQueryB nA nB nZ q then
        mrcCombineBinary min (fun _ _ _ _ ha hb => min_le_min ha hb) cL cR
      else
        match findZUnitQuery nA nB nZ q with
        | some k =>
            if ctx.any (fun u => cplineqBeq u (zUnitQuery nA nB nZ k)) then
              cL
            else if ctx.any (fun u => cplineqBeq u (negSlab (zUnitQuery nA nB nZ k))) then
              cR
            else
              let cL1 := mrcMinWithVar k (mrcClamp01 cL)
              let cR1 := mrcClamp01 (mrcSubstFalse k cR)
              mrcCombineBinary max (fun _ _ _ _ ha hb => max_le_max ha hb) cL1 cR1
        | none =>
            mrcCombineBinary max (fun _ _ _ _ ha hb => max_le_max ha hb) cL cR

private theorem farkasCombine_filter_partition {n : Nat} (ctx : List (CPLineq n))
    (pred : SPBaseSource n → Bool) (ts : List (Nat × SPBaseSource n)) :
    (FarkasCert.combine ctx ⟨ts.filter fun p => pred p.2⟩).add
      (FarkasCert.combine ctx ⟨ts.filter fun p => !pred p.2⟩) =
      FarkasCert.combine ctx ⟨ts⟩ := by
  induction ts with
  | nil =>
      dsimp only [List.filter_nil, FarkasCert.combine, List.foldr_nil]
      exact cplineq_zero_add _
  | cons p ps ih =>
      cases hp : pred p.2 with
      | true =>
          simp only [List.filter_cons, hp, Bool.not_true, ↓reduceIte, Bool.false_eq_true]
          dsimp only [FarkasCert.combine, List.foldr_cons] at ih ⊢
          rw [cplineq_add_assoc, ih]
      | false =>
          simp only [List.filter_cons, hp, Bool.not_false, ↓reduceIte, Bool.false_eq_true]
          dsimp only [FarkasCert.combine, List.foldr_cons] at ih ⊢
          have hcomm : ∀ a b c : CPLineq n, a.add (b.add c) = b.add (a.add c) := fun a b c => by
            apply cplineq_ext
            · intro v; dsimp only [CPLineq.add]; omega
            · dsimp only [CPLineq.add]; omega
          rw [hcomm, ih]

private theorem evalB_mono_dec_z {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (hneg : splitCNF_zNegOnlyInB S) (y : Assignment nB) {z z' : Assignment nZ}
    (hle : ∀ k : Fin nZ, z' k = true → z k = true)
    (hB : S.evalB y z = true) : S.evalB y z' = true := by
  dsimp only [SplitCNF.evalB, CNF.eval] at hB ⊢
  rw [List.all_eq_true] at hB ⊢
  intro c hc
  have hcl := hB c hc
  dsimp only [Clause.eval] at hcl ⊢
  rw [List.any_eq_true] at hcl ⊢
  obtain ⟨l, hl, hlev⟩ := hcl
  refine ⟨l, hl, ?_⟩
  by_cases hz : isVarZ nA nB nZ l.var = true
  · have hsf : l.sign = false := hneg c hc l hl hz
    dsimp only [Lit.eval] at hlev ⊢
    rw [hsf] at hlev ⊢
    have hge : nA + nB ≤ l.var.val := of_decide_eq_true hz
    let k : Fin nZ := ⟨l.var.val - (nA + nB), by omega⟩
    have hv : l.var = splitVarZ nA nB nZ k := by ext; dsimp only [splitVarZ, k]; omega
    rw [hv, splitAssign_varZ] at hlev ⊢
    cases hzk : z k with
    | true => rw [hzk] at hlev; cases hlev
    | false =>
        cases hzk' : z' k with
        | false => rfl
        | true => have := hle k hzk'; rw [hzk] at this; cases this
  · have hlt : l.var.val < nA + nB := by
      have : decide (nA + nB ≤ l.var.val) = false := by
        cases h : isVarZ nA nB nZ l.var
        · exact h
        · exact False.elim (hz h)
      have := of_decide_eq_false this; omega
    dsimp only [Lit.eval, splitAssign] at hlev ⊢
    by_cases hlt1 : l.var.val < nA
    · simp [hlt1] at hlev ⊢; exact hlev
    · simp [hlt1, hlt] at hlev ⊢; exact hlev

/-- Context invariant for split-separated `SP` feasible interpolation: every inequality in `ctx`
is pure `A`, pure `B`, `z_k ≥ 1`, or `negSlab (z_k ≥ 1)`. -/
def SplitCtxInv (nA nB nZ : Nat) (ctx : List (CPLineq (nA + nB + nZ))) : Prop :=
  ∀ l ∈ ctx,
    isPureAQueryB nA nB nZ l = true ∨
    isPureBQueryB nA nB nZ l = true ∨
    ∃ k : Fin nZ, l = zUnitQuery nA nB nZ k ∨ l = negSlab (zUnitQuery nA nB nZ k)

/-- **Theorem (`sp_split_extracts_monotone_real_circuit`):**
Every arbitrary-weight split-separated Stabbing Planes refutation `π` of `S.toCNF` (where
`S.zPosOnlyInA` and `S.zNegOnlyInB`) compiles to a well-formed `MonotoneRealCircuit nZ` of size
`≤ 4 * spSize π + π.tree.totalFarkasTerms * maxZLiterals S.clausesA` separating `A`-satisfiable
inputs from `B`-satisfiable inputs. -/
theorem sp_split_extracts_monotone_real_circuit {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (hpos : S.zPosOnlyInA) (hneg : splitCNF_zNegOnlyInB S)
    (π : StabbingPlanesProof S.toCNF) (hsep : IsSplitSeparatedTree nA nB nZ π.tree) :
    ∃ C : MonotoneRealCircuit nZ,
      C.WellFormed ∧
      C.size ≤ 4 * spSize π + π.tree.totalFarkasTerms * maxZLiterals S.clausesA ∧
      SeparatesMRC C
        (fun z => ∃ x : Assignment nA, S.evalA x z = true)
        (fun z => ∃ y : Assignment nB, S.evalB y z = true) := by
  let C := extractSplitSPInterpolant S π.tree []
  have hmain : ∀ (t : StabbingPlanesTree (nA + nB + nZ)) (ctx : List (CPLineq (nA + nB + nZ))),
      t.isValid S.toCNF ctx = true →
      IsSplitSeparatedTree nA nB nZ t →
      SplitCtxInv nA nB nZ ctx →
      let C := extractSplitSPInterpolant S t ctx
      C.WellFormed ∧
      C.size ≤ 4 * t.nodeCount + t.totalFarkasTerms * maxZLiterals S.clausesA ∧
      (∀ (z : Assignment nZ) (x : Assignment nA),
        S.evalA x z = true →
        (∀ l ∈ ctx, isPureAQueryB nA nB nZ l = true → l.eval (splitAssign x (fun _ => false) z) = true) →
        (∀ l ∈ ctx, (∃ k : Fin nZ, l = zUnitQuery nA nB nZ k ∨ l = negSlab (zUnitQuery nA nB nZ k)) →
          l.eval (splitAssign (fun _ => false) (fun _ => false) z) = true) →
        (1 : ℚ) ≤ C.eval z) ∧
      (∀ (z : Assignment nZ) (y : Assignment nB),
        S.evalB y z = true →
        (∀ l ∈ ctx, isPureAQueryB nA nB nZ l = false → isPureBQueryB nA nB nZ l = true →
          l.eval (splitAssign (fun _ => false) y z) = true) →
        (∀ l ∈ ctx, (∃ k : Fin nZ, l = zUnitQuery nA nB nZ k ∨ l = negSlab (zUnitQuery nA nB nZ k)) →
          l.eval (splitAssign (fun _ => false) (fun _ => false) z) = true) →
        C.eval z ≤ 0) := by
    intro t
    induction t with
    | leaf cert =>
        intro ctx hv _ hctxInv
        obtain ⟨hsz, hwf, hev⟩ := buildLeafZCircuit_spec S hpos ctx cert
        refine ⟨hwf, by dsimp only [extractSplitSPInterpolant, StabbingPlanesTree.nodeCount,
          StabbingPlanesTree.totalFarkasTerms]; omega, ?_, ?_⟩
        · -- `A`-soundness at leaf
          intro z x hA hctxA _
          dsimp only [extractSplitSPInterpolant]
          rw [hev z]
          let tsA := cert.terms.filter fun p => isASource S ctx p.2
          let tsB := cert.terms.filter fun p => !isASource S ctx p.2
          let lA := FarkasCert.combine ctx ⟨tsA⟩
          let lB := FarkasCert.combine ctx ⟨tsB⟩
          have hpart : lA.add lB = cert.combine ctx :=
            farkasCombine_filter_partition ctx (isASource S ctx) cert.terms
          simp only [StabbingPlanesTree.isValid, FarkasCert.isValid, Bool.and_eq_true] at hv
          -- Every term in `tsB` has zero `x`-coeffs
          have hB_noX : ∀ i : Fin nA, lB.coeffs (splitVarX nA nB nZ i) = 0 := by
            suffices ∀ ts : List (Nat × SPBaseSource (nA + nB + nZ)),
                ts.all (fun p => p.2.isValid S.toCNF ctx) = true →
                ∀ i : Fin nA,
                  (FarkasCert.combine ctx ⟨ts.filter fun p => !isASource S ctx p.2⟩).coeffs
                    (splitVarX nA nB nZ i) = 0 from this cert.terms hv.1
            intro ts hts i
            induction ts with
            | nil => rfl
            | cons p ps ih =>
                simp only [List.all_cons, Bool.and_eq_true] at hts
                cases hp : isASource S ctx p.2 with
                | true =>
                    simp only [List.filter_cons, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    exact ih hts.2
                | false =>
                    simp only [List.filter_cons, hp, Bool.not_false, ↓reduceIte]
                    dsimp only [FarkasCert.combine, List.foldr_cons]
                    change (p.1 : Int) * (p.2.ineq ctx).coeffs (splitVarX nA nB nZ i) +
                      (FarkasCert.combine ctx ⟨ps.filter fun p => !isASource S ctx p.2⟩).coeffs
                        (splitVarX nA nB nZ i) = 0
                    rw [ih hts.2, Int.add_zero]
                    have hc0 : (p.2.ineq ctx).coeffs (splitVarX nA nB nZ i) = 0 := by
                      cases hsrc : p.2 with
                      | boxNonneg v =>
                          rw [hsrc] at hp; dsimp only [isASource] at hp
                          have hge : ¬ v.val < nA := of_decide_eq_false hp
                          have hne : splitVarX nA nB nZ i ≠ v := fun h => by
                            have := congrArg Fin.val h; dsimp only [splitVarX] at this; omega
                          dsimp only [SPBaseSource.ineq, spBoxNonneg]; simp [beq_false_of_ne hne]
                      | boxUpper v =>
                          rw [hsrc] at hp; dsimp only [isASource] at hp
                          have hge : ¬ v.val < nA := of_decide_eq_false hp
                          have hne : splitVarX nA nB nZ i ≠ v := fun h => by
                            have := congrArg Fin.val h; dsimp only [splitVarX] at this; omega
                          dsimp only [SPBaseSource.ineq, spBoxUpper]; simp [beq_false_of_ne hne]
                      | clause c =>
                          rw [hsrc] at hp hts; dsimp only [isASource] at hp
                          have hninA : c ∉ S.clausesA := of_decide_eq_false hp
                          have hmem : c ∈ S.clausesA ++ S.clausesB := of_decide_eq_true hts.1
                          have hmemB : c ∈ S.clausesB := (List.mem_append.mp hmem).resolve_left hninA
                          have hcB := S.onlyYZ c hmemB
                          dsimp only [SPBaseSource.ineq, clauseToCPLineq]
                          refine intSum_eq_zero_of_all_zero fun l hl => ?_
                          have hnx : isVarX nA nB nZ l.var = false := by
                            have h1 := List.all_eq_true.mp hcB l hl
                            cases hx : isVarX nA nB nZ l.var
                            · rfl
                            · rw [hx] at h1; cases h1
                          have hne : l.var ≠ splitVarX nA nB nZ i := fun heq => by
                            rw [heq] at hnx; dsimp only [isVarX, splitVarX] at hnx
                            rw [decide_eq_true i.isLt] at hnx; cases hnx
                          simp [beq_false_of_ne hne]
                      | path idx =>
                          rw [hsrc] at hp hts; dsimp only [isASource] at hp
                          have hlt : idx < ctx.length := of_decide_eq_true hts.1
                          dsimp only [SPBaseSource.ineq]
                          have hmem : ctx.getD idx (.zero _) ∈ ctx := by
                            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
                            exact List.getElem_mem hlt
                          rcases hctxInv _ hmem with h1 | h2 | ⟨k, h3 | h3⟩
                          · rw [h1] at hp; cases hp
                          · exact (isPureBQueryB_spec h2).1 i
                          · rw [h3]; dsimp only [zUnitQuery]
                            have hne : splitVarX nA nB nZ i ≠ splitVarZ nA nB nZ k := fun h => by
                              have := congrArg Fin.val h; dsimp only [splitVarX, splitVarZ] at this; omega
                            simp [beq_false_of_ne hne]
                          · rw [h3]; dsimp only [negSlab, zUnitQuery]
                            have hne : splitVarX nA nB nZ i ≠ splitVarZ nA nB nZ k := fun h => by
                              have := congrArg Fin.val h; dsimp only [splitVarX, splitVarZ] at this; omega
                            simp [beq_false_of_ne hne]
                    rw [hc0, Int.mul_zero]
          -- Every term in `tsA` has zero `y`-coeffs
          have hA_noY : ∀ j : Fin nB, lA.coeffs (splitVarY nA nB nZ j) = 0 := by
            suffices ∀ ts : List (Nat × SPBaseSource (nA + nB + nZ)),
                ∀ j : Fin nB,
                  (FarkasCert.combine ctx ⟨ts.filter fun p => isASource S ctx p.2⟩).coeffs
                    (splitVarY nA nB nZ j) = 0 from this cert.terms
            intro ts j
            induction ts with
            | nil => rfl
            | cons p ps ih =>
                cases hp : isASource S ctx p.2 with
                | false =>
                    simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]
                    exact ih
                | true =>
                    simp only [List.filter_cons, hp, ↓reduceIte]
                    dsimp only [FarkasCert.combine, List.foldr_cons]
                    change (p.1 : Int) * (p.2.ineq ctx).coeffs (splitVarY nA nB nZ j) +
                      (FarkasCert.combine ctx ⟨ps.filter fun p => isASource S ctx p.2⟩).coeffs
                        (splitVarY nA nB nZ j) = 0
                    rw [ih, Int.add_zero]
                    have hc0 : (p.2.ineq ctx).coeffs (splitVarY nA nB nZ j) = 0 := by
                      cases hsrc : p.2 with
                      | boxNonneg v =>
                          rw [hsrc] at hp; dsimp only [isASource] at hp
                          have hlt : v.val < nA := of_decide_eq_true hp
                          have hne : splitVarY nA nB nZ j ≠ v := fun h => by
                            have := congrArg Fin.val h; dsimp only [splitVarY] at this; omega
                          dsimp only [SPBaseSource.ineq, spBoxNonneg]; simp [beq_false_of_ne hne]
                      | boxUpper v =>
                          rw [hsrc] at hp; dsimp only [isASource] at hp
                          have hlt : v.val < nA := of_decide_eq_true hp
                          have hne : splitVarY nA nB nZ j ≠ v := fun h => by
                            have := congrArg Fin.val h; dsimp only [splitVarY] at this; omega
                          dsimp only [SPBaseSource.ineq, spBoxUpper]; simp [beq_false_of_ne hne]
                      | clause c =>
                          rw [hsrc] at hp; dsimp only [isASource] at hp
                          have hcA := S.onlyXZ c (of_decide_eq_true hp)
                          dsimp only [SPBaseSource.ineq, clauseToCPLineq]
                          refine intSum_eq_zero_of_all_zero fun l hl => ?_
                          have hny : isVarY nA nB nZ l.var = false := by
                            have h1 := List.all_eq_true.mp hcA l hl
                            cases hy : isVarY nA nB nZ l.var
                            · rfl
                            · rw [hy] at h1; cases h1
                          have hne : l.var ≠ splitVarY nA nB nZ j := fun heq => by
                            rw [heq] at hny; dsimp only [isVarY, splitVarY] at hny
                            have : (decide (nA ≤ nA + j.val) && decide (nA + j.val < nA + nB)) = true := by
                              rw [Bool.and_eq_true]
                              exact ⟨decide_eq_true (by omega), decide_eq_true (by have := j.isLt; omega)⟩
                            rw [this] at hny; cases hny
                          simp [beq_false_of_ne hne]
                      | path idx =>
                          rw [hsrc] at hp; dsimp only [isASource] at hp
                          exact (isPureAQueryB_spec hp).1 j
                    rw [hc0, Int.mul_zero]
          -- Since `lA + lB` is a contradiction (`coeffs = 0`), `lA` also has zero `x`-coeffs!
          have hcon := hv.2
          dsimp only [CPLineq.isContradiction] at hcon
          simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hcon
          have hA_noX : ∀ i : Fin nA, lA.coeffs (splitVarX nA nB nZ i) = 0 := fun i => by
            have h0 := hcon.1 (splitVarX nA nB nZ i) (List.mem_finRange _)
            rw [← hpart] at h0; dsimp only [CPLineq.add] at h0
            rw [hB_noX i] at h0; omega
          -- Every term in `tsA` holds at `splitAssign x (fun _ => false) z`
          have hlA_eval : lA.eval (splitAssign x (fun _ => false) z) = true := by
            suffices ∀ ts : List (Nat × SPBaseSource (nA + nB + nZ)),
                ts.all (fun p => p.2.isValid S.toCNF ctx) = true →
                (FarkasCert.combine ctx ⟨ts.filter fun p => isASource S ctx p.2⟩).eval
                  (splitAssign x (fun _ => false) z) = true from this cert.terms hv.1
            intro ts hts
            induction ts with
            | nil => exact cplineq_zero_eval _
            | cons p ps ih =>
                simp only [List.all_cons, Bool.and_eq_true] at hts
                cases hp : isASource S ctx p.2 with
                | false =>
                    simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]
                    exact ih hts.2
                | true =>
                    simp only [List.filter_cons, hp, ↓reduceIte]
                    dsimp only [FarkasCert.combine, List.foldr_cons]
                    apply CPLineq.add_sound _ (ih hts.2)
                    apply CPLineq.scale_sound p.1
                    cases hsrc : p.2 with
                    | boxNonneg v => exact spBoxNonneg_eval v _
                    | boxUpper v => exact spBoxUpper_eval v _
                    | clause c =>
                        rw [hsrc] at hp; dsimp only [isASource] at hp
                        have hmemA : c ∈ S.clausesA := of_decide_eq_true hp
                        have hcev : c.eval (splitAssign x (fun _ => false) z) = true := by
                          dsimp only [SplitCNF.evalA, CNF.eval] at hA
                          exact List.all_eq_true.mp hA c hmemA
                        exact clauseToCPLineq_sound c _ hcev
                    | path idx =>
                        rw [hsrc] at hp hts; dsimp only [isASource] at hp
                        have hlt : idx < ctx.length := of_decide_eq_true hts.1
                        have hmem : ctx.getD idx (.zero _) ∈ ctx := by
                          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
                          exact List.getElem_mem hlt
                        exact hctxA _ hmem hp
          have hlA_ge := (CPLineq.eval_eq_true_iff _ _).mp hlA_eval
          rw [cpLineq_lhs_split] at hlA_ge
          have hlX0 : lhsX lA x = 0 :=
            intSum_eq_zero_of_all_zero fun i _ => by rw [hA_noX i]; cases x i <;> rfl
          have hlY0 : lhsY lA (fun _ => false) = 0 :=
            intSum_eq_zero_of_all_zero fun _ _ => rfl
          rw [hlX0, hlY0, Int.zero_add, Int.zero_add] at hlA_ge
          have h1 : (1 : Int) ≤ 1 - lA.rhs + lhsZ lA z := by omega
          exact_mod_cast h1
        · -- `B`-soundness at leaf
          intro z y hB hctxB hctxZ
          dsimp only [extractSplitSPInterpolant]
          rw [hev z]
          let tsA := cert.terms.filter fun p => isASource S ctx p.2
          let tsB := cert.terms.filter fun p => !isASource S ctx p.2
          let lA := FarkasCert.combine ctx ⟨tsA⟩
          let lB := FarkasCert.combine ctx ⟨tsB⟩
          have hpart : lA.add lB = cert.combine ctx :=
            farkasCombine_filter_partition ctx (isASource S ctx) cert.terms
          simp only [StabbingPlanesTree.isValid, FarkasCert.isValid, Bool.and_eq_true] at hv
          have hcon := hv.2
          dsimp only [CPLineq.isContradiction] at hcon
          simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hcon
          -- Every term in `tsA` has zero `y`-coeffs
          have hA_noY : ∀ j : Fin nB, lA.coeffs (splitVarY nA nB nZ j) = 0 := by
            suffices ∀ ts : List (Nat × SPBaseSource (nA + nB + nZ)),
                ∀ j : Fin nB,
                  (FarkasCert.combine ctx ⟨ts.filter fun p => isASource S ctx p.2⟩).coeffs
                    (splitVarY nA nB nZ j) = 0 from this cert.terms
            intro ts j
            induction ts with
            | nil => rfl
            | cons p ps ih =>
                cases hp : isASource S ctx p.2 with
                | false =>
                    simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]; exact ih
                | true =>
                    simp only [List.filter_cons, hp, ↓reduceIte]
                    dsimp only [FarkasCert.combine, List.foldr_cons]
                    change (p.1 : Int) * (p.2.ineq ctx).coeffs (splitVarY nA nB nZ j) +
                      (FarkasCert.combine ctx ⟨ps.filter fun p => isASource S ctx p.2⟩).coeffs
                        (splitVarY nA nB nZ j) = 0
                    rw [ih, Int.add_zero]
                    have hc0 : (p.2.ineq ctx).coeffs (splitVarY nA nB nZ j) = 0 := by
                      cases hsrc : p.2 with
                      | boxNonneg v =>
                          rw [hsrc] at hp; dsimp only [isASource] at hp
                          have hlt : v.val < nA := of_decide_eq_true hp
                          have hne : splitVarY nA nB nZ j ≠ v := fun h => by
                            have := congrArg Fin.val h; dsimp only [splitVarY] at this; omega
                          dsimp only [SPBaseSource.ineq, spBoxNonneg]; simp [beq_false_of_ne hne]
                      | boxUpper v =>
                          rw [hsrc] at hp; dsimp only [isASource] at hp
                          have hlt : v.val < nA := of_decide_eq_true hp
                          have hne : splitVarY nA nB nZ j ≠ v := fun h => by
                            have := congrArg Fin.val h; dsimp only [splitVarY] at this; omega
                          dsimp only [SPBaseSource.ineq, spBoxUpper]; simp [beq_false_of_ne hne]
                      | clause c =>
                          rw [hsrc] at hp; dsimp only [isASource] at hp
                          have hcA := S.onlyXZ c (of_decide_eq_true hp)
                          dsimp only [SPBaseSource.ineq, clauseToCPLineq]
                          refine intSum_eq_zero_of_all_zero fun l hl => ?_
                          have hny : isVarY nA nB nZ l.var = false := by
                            have h1 := List.all_eq_true.mp hcA l hl
                            cases hy : isVarY nA nB nZ l.var
                            · rfl
                            · rw [hy] at h1; cases h1
                          have hne : l.var ≠ splitVarY nA nB nZ j := fun heq => by
                            rw [heq] at hny; dsimp only [isVarY, splitVarY] at hny
                            have : (decide (nA ≤ nA + j.val) && decide (nA + j.val < nA + nB)) = true := by
                              rw [Bool.and_eq_true]
                              exact ⟨decide_eq_true (by omega), decide_eq_true (by have := j.isLt; omega)⟩
                            rw [this] at hny; cases hny
                          simp [beq_false_of_ne hne]
                      | path idx =>
                          rw [hsrc] at hp; dsimp only [isASource] at hp
                          exact (isPureAQueryB_spec hp).1 j
                    rw [hc0, Int.mul_zero]
          have hB_noY : ∀ j : Fin nB, lB.coeffs (splitVarY nA nB nZ j) = 0 := fun j => by
            have h0 := hcon.1 (splitVarY nA nB nZ j) (List.mem_finRange _)
            rw [← hpart] at h0; dsimp only [CPLineq.add] at h0
            rw [hA_noY j] at h0; omega
          -- Every term in `tsB` holds at `splitAssign (fun _ => false) y z`
          have hlB_eval : lB.eval (splitAssign (fun _ => false) y z) = true := by
            suffices ∀ ts : List (Nat × SPBaseSource (nA + nB + nZ)),
                ts.all (fun p => p.2.isValid S.toCNF ctx) = true →
                (FarkasCert.combine ctx ⟨ts.filter fun p => !isASource S ctx p.2⟩).eval
                  (splitAssign (fun _ => false) y z) = true from this cert.terms hv.1
            intro ts hts
            induction ts with
            | nil => exact cplineq_zero_eval _
            | cons p ps ih =>
                simp only [List.all_cons, Bool.and_eq_true] at hts
                cases hp : isASource S ctx p.2 with
                | true =>
                    simp only [List.filter_cons, hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                    exact ih hts.2
                | false =>
                    simp only [List.filter_cons, hp, Bool.not_false, ↓reduceIte]
                    dsimp only [FarkasCert.combine, List.foldr_cons]
                    apply CPLineq.add_sound _ (ih hts.2)
                    apply CPLineq.scale_sound p.1
                    cases hsrc : p.2 with
                    | boxNonneg v => exact spBoxNonneg_eval v _
                    | boxUpper v => exact spBoxUpper_eval v _
                    | clause c =>
                        rw [hsrc] at hp hts; dsimp only [isASource] at hp
                        have hninA : c ∉ S.clausesA := of_decide_eq_false hp
                        have hmem : c ∈ S.clausesA ++ S.clausesB := of_decide_eq_true hts.1
                        have hmemB : c ∈ S.clausesB := (List.mem_append.mp hmem).resolve_left hninA
                        have hcev : c.eval (splitAssign (fun _ => false) y z) = true := by
                          dsimp only [SplitCNF.evalB, CNF.eval] at hB
                          exact List.all_eq_true.mp hB c hmemB
                        exact clauseToCPLineq_sound c _ hcev
                    | path idx =>
                        rw [hsrc] at hp hts; dsimp only [isASource] at hp
                        have hlt : idx < ctx.length := of_decide_eq_true hts.1
                        have hmem : ctx.getD idx (.zero _) ∈ ctx := by
                          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
                          exact List.getElem_mem hlt
                        rcases hctxInv _ hmem with h1 | h2 | ⟨k, h3⟩
                        · rw [h1] at hp; cases hp
                        · exact hctxB _ hmem hp h2
                        · have hz_ev := hctxZ _ hmem ⟨k, h3⟩
                          dsimp only [SPBaseSource.ineq]
                          rcases h3 with h3a | h3b
                          · rw [h3a] at hz_ev ⊢
                            rw [CPLineq.eval_eq_true_iff] at hz_ev ⊢
                            rw [cpLineq_lhs_split] at hz_ev ⊢
                            have h0x : ∀ x', lhsX (zUnitQuery nA nB nZ k) x' = 0 := fun x' =>
                              intSum_eq_zero_of_all_zero fun i _ => by
                                dsimp only [zUnitQuery]
                                have hne : splitVarX nA nB nZ i ≠ splitVarZ nA nB nZ k := fun h => by
                                  have := congrArg Fin.val h; dsimp only [splitVarX, splitVarZ] at this; omega
                                simp [beq_false_of_ne hne]
                            have h0y : ∀ y', lhsY (zUnitQuery nA nB nZ k) y' = 0 := fun y' =>
                              intSum_eq_zero_of_all_zero fun j _ => by
                                dsimp only [zUnitQuery]
                                have hne : splitVarY nA nB nZ j ≠ splitVarZ nA nB nZ k := fun h => by
                                  have := congrArg Fin.val h; dsimp only [splitVarY, splitVarZ] at this; omega
                                simp [beq_false_of_ne hne]
                            rw [h0x, h0y] at hz_ev ⊢; exact hz_ev
                          · rw [h3b] at hz_ev ⊢
                            rw [CPLineq.eval_eq_true_iff] at hz_ev ⊢
                            rw [cpLineq_lhs_split] at hz_ev ⊢
                            have h0x : ∀ x', lhsX (negSlab (zUnitQuery nA nB nZ k)) x' = 0 := fun x' =>
                              intSum_eq_zero_of_all_zero fun i _ => by
                                dsimp only [negSlab, zUnitQuery]
                                have hne : splitVarX nA nB nZ i ≠ splitVarZ nA nB nZ k := fun h => by
                                  have := congrArg Fin.val h; dsimp only [splitVarX, splitVarZ] at this; omega
                                simp [beq_false_of_ne hne]
                            have h0y : ∀ y', lhsY (negSlab (zUnitQuery nA nB nZ k)) y' = 0 := fun y' =>
                              intSum_eq_zero_of_all_zero fun j _ => by
                                dsimp only [negSlab, zUnitQuery]
                                have hne : splitVarY nA nB nZ j ≠ splitVarZ nA nB nZ k := fun h => by
                                  have := congrArg Fin.val h; dsimp only [splitVarY, splitVarZ] at this; omega
                                simp [beq_false_of_ne hne]
                            rw [h0x, h0y] at hz_ev ⊢; exact hz_ev
          have hlB_ge := (CPLineq.eval_eq_true_iff _ _).mp hlB_eval
          rw [cpLineq_lhs_split] at hlB_ge
          have hlX0 : lhsX lB (fun _ => false) = 0 :=
            intSum_eq_zero_of_all_zero fun _ _ => rfl
          have hlY0 : lhsY lB y = 0 :=
            intSum_eq_zero_of_all_zero fun j _ => by rw [hB_noY j]; cases y j <;> rfl
          rw [hlX0, hlY0, Int.zero_add, Int.zero_add] at hlB_ge
          have hsumZ : lhsZ lA z + lhsZ lB z = 0 := by
            rw [← lhsZ_add, hpart]
            exact lhsZ_zero_of_coeffs_zero (fun k => hcon.1 (splitVarZ nA nB nZ k) (List.mem_finRange _)) z
          have hrhs_ge : (1 : Int) ≤ lA.rhs + lB.rhs := by
            have := hcon.2; rw [← hpart] at this; exact this
          have h0 : 1 - lA.rhs + lhsZ lA z ≤ (0 : Int) := by omega
          exact_mod_cast h0
    | branch q l r ihl ihr =>
        intro ctx hv hsepB hctxInv
        simp only [StabbingPlanesTree.isValid, Bool.and_eq_true] at hv
        rcases hsepB with ⟨hqSep, hsepL, hsepR⟩
        have hctxInvL : SplitCtxInv nA nB nZ (ctx ++ [q]) := fun u hu => by
          rcases List.mem_append.mp hu with h1 | h2
          · exact hctxInv u h1
          · rw [List.mem_singleton.mp h2]
            rcases hqSep with hA | hB | ⟨k, hZ⟩
            · exact Or.inl hA
            · exact Or.inr (Or.inl hB)
            · exact Or.inr (Or.inr ⟨k, Or.inl hZ⟩)
        have hctxInvR : SplitCtxInv nA nB nZ (ctx ++ [negSlab q]) := fun u hu => by
          rcases List.mem_append.mp hu with h1 | h2
          · exact hctxInv u h1
          · rw [List.mem_singleton.mp h2]
            rcases hqSep with hA | hB | ⟨k, hZ⟩
            · exact Or.inl (isPureAQueryB_negSlab hA)
            · exact Or.inr (Or.inl (isPureBQueryB_negSlab hB))
            · exact Or.inr (Or.inr ⟨k, Or.inr (congrArg negSlab hZ)⟩)
        obtain ⟨hwfL, hszL, hAL, hBL⟩ := ihl (ctx ++ [q]) hv.1 hsepL hctxInvL
        obtain ⟨hwfR, hszR, hAR, hBR⟩ := ihr (ctx ++ [negSlab q]) hv.2 hsepR hctxInvR
        dsimp only [extractSplitSPInterpolant]
        cases hqA : isPureAQueryB nA nB nZ q with
        | true =>
            simp only [↓reduceIte]
            obtain ⟨hsz, hwf, hev⟩ := mrcCombineBinary_spec max
              (fun _ _ _ _ ha hb => max_le_max ha hb) hwfL hwfR
            refine ⟨hwf, by
              dsimp only [StabbingPlanesTree.nodeCount, StabbingPlanesTree.totalFarkasTerms]
              rw [Nat.add_mul]; omega, ?_, ?_⟩
            · intro z x hA hctxA hctxZ
              rw [hev z]
              rcases eval_or_negSlab q (splitAssign x (fun _ => false) z) with h1 | h2
              · have hL := hAL z x hA (fun u hu huA => by
                  rcases List.mem_append.mp hu with h' | h'
                  · exact hctxA u h' huA
                  · rw [List.mem_singleton.mp h']; exact h1) (fun u hu huZ => by
                  rcases List.mem_append.mp hu with h' | h'
                  · exact hctxZ u h' huZ
                  · rw [List.mem_singleton.mp h'] at huZ
                    obtain ⟨k, hzk | hzk⟩ := huZ
                    · have := (isPureAQueryB_spec hqA).2 k; rw [hzk] at this
                      dsimp only [zUnitQuery] at this; simp [beq_self_eq_true] at this
                    · have := (isPureAQueryB_spec hqA).2 k; rw [hzk] at this
                      dsimp only [negSlab, zUnitQuery] at this; simp [beq_self_eq_true] at this)
                exact le_trans hL (le_max_left _ _)
              · have hR := hAR z x hA (fun u hu huA => by
                  rcases List.mem_append.mp hu with h' | h'
                  · exact hctxA u h' huA
                  · rw [List.mem_singleton.mp h']; exact h2) (fun u hu huZ => by
                  rcases List.mem_append.mp hu with h' | h'
                  · exact hctxZ u h' huZ
                  · rw [List.mem_singleton.mp h'] at huZ
                    have hnqA := isPureAQueryB_negSlab hqA
                    obtain ⟨k, hzk | hzk⟩ := huZ
                    · have := (isPureAQueryB_spec hnqA).2 k; rw [hzk] at this
                      dsimp only [zUnitQuery] at this; simp [beq_self_eq_true] at this
                    · have := (isPureAQueryB_spec hnqA).2 k; rw [hzk] at this
                      dsimp only [negSlab, zUnitQuery] at this; simp [beq_self_eq_true] at this)
                exact le_trans hR (le_max_right _ _)
            · intro z y hB hctxB hctxZ
              rw [hev z]
              have hBL' := hBL z y hB (fun u hu huNA huB => by
                rcases List.mem_append.mp hu with h' | h'
                · exact hctxB u h' huNA huB
                · rw [List.mem_singleton.mp h'] at huNA; rw [hqA] at huNA; cases huNA)
                (fun u hu huZ => by
                  rcases List.mem_append.mp hu with h' | h'
                  · exact hctxZ u h' huZ
                  · rw [List.mem_singleton.mp h'] at huZ
                    obtain ⟨k, hzk | hzk⟩ := huZ
                    · have := (isPureAQueryB_spec hqA).2 k; rw [hzk] at this
                      dsimp only [zUnitQuery] at this; simp [beq_self_eq_true] at this
                    · have := (isPureAQueryB_spec hqA).2 k; rw [hzk] at this
                      dsimp only [negSlab, zUnitQuery] at this; simp [beq_self_eq_true] at this)
              have hnqA := isPureAQueryB_negSlab hqA
              have hBR' := hBR z y hB (fun u hu huNA huB => by
                rcases List.mem_append.mp hu with h' | h'
                · exact hctxB u h' huNA huB
                · rw [List.mem_singleton.mp h'] at huNA; rw [hnqA] at huNA; cases huNA)
                (fun u hu huZ => by
                  rcases List.mem_append.mp hu with h' | h'
                  · exact hctxZ u h' huZ
                  · rw [List.mem_singleton.mp h'] at huZ
                    obtain ⟨k, hzk | hzk⟩ := huZ
                    · have := (isPureAQueryB_spec hnqA).2 k; rw [hzk] at this
                      dsimp only [zUnitQuery] at this; simp [beq_self_eq_true] at this
                    · have := (isPureAQueryB_spec hnqA).2 k; rw [hzk] at this
                      dsimp only [negSlab, zUnitQuery] at this; simp [beq_self_eq_true] at this)
              exact max_le hBL' hBR'
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hnqA : isPureAQueryB nA nB nZ (negSlab q) = false := by
              cases hb : isPureAQueryB nA nB nZ (negSlab q)
              · rfl
              · have := isPureAQueryB_negSlab hb
                rw [negSlab_negSlab] at this; rw [hqA] at this; cases this
            cases hqB : isPureBQueryB nA nB nZ q with
            | true =>
                simp only [↓reduceIte]
                obtain ⟨hsz, hwf, hev⟩ := mrcCombineBinary_spec min
                  (fun _ _ _ _ ha hb => min_le_min ha hb) hwfL hwfR
                have hnqB := isPureBQueryB_negSlab hqB
                refine ⟨hwf, by
                  dsimp only [StabbingPlanesTree.nodeCount, StabbingPlanesTree.totalFarkasTerms]
                  rw [Nat.add_mul]; omega, ?_, ?_⟩
                · intro z x hA hctxA hctxZ
                  rw [hev z]
                  have hAL' := hAL z x hA (fun u hu huA => by
                    rcases List.mem_append.mp hu with h' | h'
                    · exact hctxA u h' huA
                    · rw [List.mem_singleton.mp h'] at huA; rw [hqA] at huA; cases huA)
                    (fun u hu huZ => by
                      rcases List.mem_append.mp hu with h' | h'
                      · exact hctxZ u h' huZ
                      · rw [List.mem_singleton.mp h'] at huZ
                        obtain ⟨k, hzk | hzk⟩ := huZ
                        · have := (isPureBQueryB_spec hqB).2 k; rw [hzk] at this
                          dsimp only [zUnitQuery] at this; simp [beq_self_eq_true] at this
                        · have := (isPureBQueryB_spec hqB).2 k; rw [hzk] at this
                          dsimp only [negSlab, zUnitQuery] at this; simp [beq_self_eq_true] at this)
                  have hAR' := hAR z x hA (fun u hu huA => by
                    rcases List.mem_append.mp hu with h' | h'
                    · exact hctxA u h' huA
                    · rw [List.mem_singleton.mp h'] at huA; rw [hnqA] at huA; cases huA)
                    (fun u hu huZ => by
                      rcases List.mem_append.mp hu with h' | h'
                      · exact hctxZ u h' huZ
                      · rw [List.mem_singleton.mp h'] at huZ
                        obtain ⟨k, hzk | hzk⟩ := huZ
                        · have := (isPureBQueryB_spec hnqB).2 k; rw [hzk] at this
                          dsimp only [zUnitQuery] at this; simp [beq_self_eq_true] at this
                        · have := (isPureBQueryB_spec hnqB).2 k; rw [hzk] at this
                          dsimp only [negSlab, zUnitQuery] at this; simp [beq_self_eq_true] at this)
                  exact le_min hAL' hAR'
                · intro z y hB hctxB hctxZ
                  rw [hev z]
                  rcases eval_or_negSlab q (splitAssign (fun _ => false) y z) with h1 | h2
                  · have hL := hBL z y hB (fun u hu huNA huB => by
                      rcases List.mem_append.mp hu with h' | h'
                      · exact hctxB u h' huNA huB
                      · rw [List.mem_singleton.mp h']; exact h1) (fun u hu huZ => by
                      rcases List.mem_append.mp hu with h' | h'
                      · exact hctxZ u h' huZ
                      · rw [List.mem_singleton.mp h'] at huZ
                        obtain ⟨k, hzk | hzk⟩ := huZ
                        · have := (isPureBQueryB_spec hqB).2 k; rw [hzk] at this
                          dsimp only [zUnitQuery] at this; simp [beq_self_eq_true] at this
                        · have := (isPureBQueryB_spec hqB).2 k; rw [hzk] at this
                          dsimp only [negSlab, zUnitQuery] at this; simp [beq_self_eq_true] at this)
                    exact le_trans (min_le_left _ _) hL
                  · have hR := hBR z y hB (fun u hu huNA huB => by
                      rcases List.mem_append.mp hu with h' | h'
                      · exact hctxB u h' huNA huB
                      · rw [List.mem_singleton.mp h']; exact h2) (fun u hu huZ => by
                      rcases List.mem_append.mp hu with h' | h'
                      · exact hctxZ u h' huZ
                      · rw [List.mem_singleton.mp h'] at huZ
                        obtain ⟨k, hzk | hzk⟩ := huZ
                        · have := (isPureBQueryB_spec hnqB).2 k; rw [hzk] at this
                          dsimp only [zUnitQuery] at this; simp [beq_self_eq_true] at this
                        · have := (isPureBQueryB_spec hnqB).2 k; rw [hzk] at this
                          dsimp only [negSlab, zUnitQuery] at this; simp [beq_self_eq_true] at this)
                    exact le_trans (min_le_right _ _) hR
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hnqB : isPureBQueryB nA nB nZ (negSlab q) = false := by
                  cases hb : isPureBQueryB nA nB nZ (negSlab q)
                  · rfl
                  · have := isPureBQueryB_negSlab hb
                    rw [negSlab_negSlab] at this; rw [hqB] at this; cases this
                have hexK : ∃ k : Fin nZ, q = zUnitQuery nA nB nZ k := by
                  rcases hqSep with h1 | h2 | h3
                  · rw [h1] at hqA; cases hqA
                  · rw [h2] at hqB; cases hqB
                  · exact h3
                obtain ⟨k0, hk0_eq⟩ := hexK
                have hfind_some : ∃ k : Fin nZ, findZUnitQuery nA nB nZ q = some k ∧
                    q = zUnitQuery nA nB nZ k := by
                  cases hf : findZUnitQuery nA nB nZ q with
                  | some k =>
                      have hpred := List.find?_some hf
                      exact ⟨k, rfl, (cplineqBeq_iff _ _).mp hpred⟩
                  | none =>
                      have hnone := List.find?_eq_none.mp hf k0 (List.mem_finRange k0)
                      rw [hk0_eq, cplineqBeq_refl] at hnone
                      exact False.elim (hnone rfl)
                obtain ⟨k, hfind_eq, hq_eq⟩ := hfind_some
                rw [hfind_eq]
                have hzUnit_eval : ∀ (j : Fin nZ) (z : Assignment nZ),
                    (zUnitQuery nA nB nZ j).eval (splitAssign (fun _ => false) (fun _ => false) z) =
                      z j := fun j z => by
                  have hlhs : (zUnitQuery nA nB nZ j).lhs
                      (splitAssign (fun _ => false) (fun _ => false) z) = boolToInt (z j) := by
                    rw [cpLineq_lhs_split]
                    have hx0 : lhsX (zUnitQuery nA nB nZ j) (fun _ => false) = 0 := by
                      dsimp only [lhsX]; have := intSum_const (List.finRange nA) (0 : Int)
                      rw [Int.mul_zero] at this; exact (intSum_congr fun _ _ => rfl).trans this
                    have hy0 : lhsY (zUnitQuery nA nB nZ j) (fun _ => false) = 0 := by
                      dsimp only [lhsY]; have := intSum_const (List.finRange nB) (0 : Int)
                      rw [Int.mul_zero] at this; exact (intSum_congr fun _ _ => rfl).trans this
                    have hz1 : lhsZ (zUnitQuery nA nB nZ j) z = boolToInt (z j) := by
                      dsimp only [lhsZ, zUnitQuery]
                      suffices ∀ (ks : List (Fin nZ)), ks.Nodup → j ∈ ks →
                          intSum ks (fun u => if z u then
                            (if splitVarZ nA nB nZ u == splitVarZ nA nB nZ j then (1 : Int) else 0)
                            else 0) = boolToInt (z j) from
                        this (List.finRange nZ) (List.nodup_finRange nZ) (List.mem_finRange j)
                      intro ks hnd hmem
                      induction ks with
                      | nil => cases hmem
                      | cons a as iha =>
                          obtain ⟨ha_nin, has_nd⟩ := List.nodup_cons.mp hnd
                          rw [intSum_cons]
                          rcases List.mem_cons.mp hmem with hja | hmem'
                          · subst hja
                            have h0 : intSum as (fun u => if z u then
                                (if splitVarZ nA nB nZ u == splitVarZ nA nB nZ j then (1 : Int) else 0)
                                else 0) = 0 := by
                              have := intSum_const as (0 : Int); rw [Int.mul_zero] at this
                              exact (intSum_congr fun u hu => by
                                have hne : splitVarZ nA nB nZ u ≠ splitVarZ nA nB nZ j := fun h =>
                                  ha_nin (by
                                    have hv := congrArg Fin.val h; dsimp only [splitVarZ] at hv
                                    have : u = j := Fin.ext (by omega)
                                    rwa [this] at hu)
                                simp [beq_false_of_ne hne]).trans this
                            rw [h0, Int.add_zero, beq_self_eq_true]
                            cases z j <;> rfl
                          · have hne : splitVarZ nA nB nZ a ≠ splitVarZ nA nB nZ j := fun h =>
                              ha_nin (by
                                have hv := congrArg Fin.val h; dsimp only [splitVarZ] at hv
                                have : a = j := Fin.ext (by omega)
                                rwa [← this] at hmem')
                            simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte,
                              ite_self, Int.zero_add]
                            exact iha has_nd hmem'
                    rw [hx0, hy0, hz1, Int.zero_add, Int.zero_add]
                  cases hzj : z j with
                  | true =>
                      rw [CPLineq.eval_eq_true_iff, hlhs, hzj]
                      simp only [zUnitQuery, boolToInt, ↓reduceIte]; omega
                  | false =>
                      cases hev : (zUnitQuery nA nB nZ j).eval
                          (splitAssign (fun _ => false) (fun _ => false) z) with
                      | false => rfl
                      | true =>
                          have := (CPLineq.eval_eq_true_iff _ _).mp hev
                          rw [hlhs, hzj] at this
                          simp only [zUnitQuery, boolToInt, Bool.false_eq_true, ↓reduceIte] at this
                          omega
                have hnegZUnit_eval : ∀ (j : Fin nZ) (z : Assignment nZ),
                    (negSlab (zUnitQuery nA nB nZ j)).eval
                      (splitAssign (fun _ => false) (fun _ => false) z) = !(z j) := fun j z => by
                  have hl := hzUnit_eval j z
                  cases hzj : z j with
                  | true =>
                      rw [hzj] at hl
                      cases hev : (negSlab (zUnitQuery nA nB nZ j)).eval
                          (splitAssign (fun _ => false) (fun _ => false) z) with
                      | false => rfl
                      | true =>
                          have := CPLineq.add_sound hl hev
                          have hf := CPLineq.isContradiction_unsat
                            (add_negSlab_isContradiction (zUnitQuery nA nB nZ j))
                            (splitAssign (fun _ => false) (fun _ => false) z)
                          rw [this] at hf; cases hf
                  | false =>
                      rw [hzj] at hl
                      rcases eval_or_negSlab (zUnitQuery nA nB nZ j)
                          (splitAssign (fun _ => false) (fun _ => false) z) with h1 | h2
                      · rw [hl] at h1; cases h1
                      · exact h2
                -- Handle repeated `z_k` ancestor queries first
                cases hInPos : ctx.any (fun u => cplineqBeq u (zUnitQuery nA nB nZ k)) with
                | true =>
                    simp only [hInPos, ↓reduceIte]
                    obtain ⟨u0, hu0_mem, hu0_eq⟩ := List.any_eq_true.mp hInPos
                    have hu0 : u0 = zUnitQuery nA nB nZ k := (cplineqBeq_iff _ _).mp hu0_eq
                    have hq_mem : q ∈ ctx := by rw [hq_eq, ← hu0]; exact hu0_mem
                    refine ⟨hwfL, by
                      dsimp only [StabbingPlanesTree.nodeCount, StabbingPlanesTree.totalFarkasTerms]
                      rw [Nat.add_mul]; omega, ?_, ?_⟩
                    · intro z x hA hctxA hctxZ
                      exact hAL z x hA (fun u hu huA => by
                        rcases List.mem_append.mp hu with h' | h'
                        · exact hctxA u h' huA
                        · rw [List.mem_singleton.mp h'] at huA; rw [hqA] at huA; cases huA)
                        (fun u hu huZ => by
                          rcases List.mem_append.mp hu with h' | h'
                          · exact hctxZ u h' huZ
                          · rw [List.mem_singleton.mp h']; exact hctxZ q hq_mem ⟨k, Or.inl hq_eq⟩)
                    · intro z y hB hctxB hctxZ
                      exact hBL z y hB (fun u hu huNA huB => by
                        rcases List.mem_append.mp hu with h' | h'
                        · exact hctxB u h' huNA huB
                        · rw [List.mem_singleton.mp h'] at huB; rw [hqB] at huB; cases huB)
                        (fun u hu huZ => by
                          rcases List.mem_append.mp hu with h' | h'
                          · exact hctxZ u h' huZ
                          · rw [List.mem_singleton.mp h']; exact hctxZ q hq_mem ⟨k, Or.inl hq_eq⟩)
                | false =>
                    simp only [hInPos, Bool.false_eq_true, ↓reduceIte]
                    cases hInNeg : ctx.any (fun u => cplineqBeq u (negSlab (zUnitQuery nA nB nZ k))) with
                    | true =>
                        simp only [hInNeg, ↓reduceIte]
                        obtain ⟨u0, hu0_mem, hu0_eq⟩ := List.any_eq_true.mp hInNeg
                        have hu0 : u0 = negSlab (zUnitQuery nA nB nZ k) := (cplineqBeq_iff _ _).mp hu0_eq
                        have hnq_mem : negSlab q ∈ ctx := by rw [hq_eq, ← hu0]; exact hu0_mem
                        refine ⟨hwfR, by
                          dsimp only [StabbingPlanesTree.nodeCount, StabbingPlanesTree.totalFarkasTerms]
                          rw [Nat.add_mul]; omega, ?_, ?_⟩
                        · intro z x hA hctxA hctxZ
                          exact hAR z x hA (fun u hu huA => by
                            rcases List.mem_append.mp hu with h' | h'
                            · exact hctxA u h' huA
                            · rw [List.mem_singleton.mp h'] at huA; rw [hnqA] at huA; cases huA)
                            (fun u hu huZ => by
                              rcases List.mem_append.mp hu with h' | h'
                              · exact hctxZ u h' huZ
                              · rw [List.mem_singleton.mp h']
                                exact hctxZ (negSlab q) hnq_mem ⟨k, Or.inr (congrArg negSlab hq_eq)⟩)
                        · intro z y hB hctxB hctxZ
                          exact hBR z y hB (fun u hu huNA huB => by
                            rcases List.mem_append.mp hu with h' | h'
                            · exact hctxB u h' huNA huB
                            · rw [List.mem_singleton.mp h'] at huB; rw [hnqB] at huB; cases huB)
                            (fun u hu huZ => by
                              rcases List.mem_append.mp hu with h' | h'
                              · exact hctxZ u h' huZ
                              · rw [List.mem_singleton.mp h']
                                exact hctxZ (negSlab q) hnq_mem ⟨k, Or.inr (congrArg negSlab hq_eq)⟩)
                    | false =>
                        simp only [hInNeg, Bool.false_eq_true, ↓reduceIte]
                        -- Fresh shared variable `k`: 4 monotone real gates
                        obtain ⟨hszL1, hwfL1, hevL1⟩ := mrcClamp01_spec hwfL
                        obtain ⟨hszL2, hwfL2, hevL2⟩ := mrcMinWithVar_spec k hwfL1
                        obtain ⟨hszR0, hwfR0, hevR0⟩ := mrcSubstFalse_spec k _ hwfR
                        obtain ⟨hszR1, hwfR1, hevR1⟩ := mrcClamp01_spec hwfR0
                        obtain ⟨hszTop, hwfTop, hevTop⟩ := mrcCombineBinary_spec max
                          (fun _ _ _ _ ha hb => max_le_max ha hb) hwfL2 hwfR1
                        refine ⟨hwfTop, by
                          dsimp only [StabbingPlanesTree.nodeCount, StabbingPlanesTree.totalFarkasTerms]
                          rw [Nat.add_mul]; omega, ?_, ?_⟩
                        · intro z x hA hctxA hctxZ
                          rw [hevTop z, hevL2 z, hevL1 z, hevR1 z, hevR0 z]
                          cases hzk : z k with
                          | true =>
                              have hL := hAL z x hA (fun u hu huA => by
                                rcases List.mem_append.mp hu with h' | h'
                                · exact hctxA u h' huA
                                · rw [List.mem_singleton.mp h'] at huA; rw [hqA] at huA; cases huA)
                                (fun u hu huZ => by
                                  rcases List.mem_append.mp hu with h' | h'
                                  · exact hctxZ u h' huZ
                                  · rw [List.mem_singleton.mp h', hq_eq, hzUnit_eval k z]; exact hzk)
                              have hcl : max (0 : ℚ)
                                  (min 1 ((extractSplitSPInterpolant S l (ctx ++ [q])).eval z)) =
                                  1 := by
                                rw [min_eq_left hL]; exact max_eq_right zero_le_one
                              rw [hcl]
                              simp only [boolToRat, ↓reduceIte, min_self]
                              exact le_max_left _ _
                          | false =>
                              have hz_eq : (fun j => if j = k then false else z j) = z := by
                                funext j; by_cases hj : j = k <;> simp [hj, hzk]
                              rw [hz_eq]
                              have hR := hAR z x hA (fun u hu huA => by
                                rcases List.mem_append.mp hu with h' | h'
                                · exact hctxA u h' huA
                                · rw [List.mem_singleton.mp h'] at huA; rw [hnqA] at huA; cases huA)
                                (fun u hu huZ => by
                                  rcases List.mem_append.mp hu with h' | h'
                                  · exact hctxZ u h' huZ
                                  · rw [List.mem_singleton.mp h', hq_eq, hnegZUnit_eval k z, hzk]; rfl)
                              have hcr : max (0 : ℚ)
                                  (min 1 ((extractSplitSPInterpolant S r (ctx ++ [negSlab q])).eval z)) =
                                  1 := by
                                rw [min_eq_left hR]; exact max_eq_right zero_le_one
                              rw [hcr]; exact le_max_right _ _
                        · intro z y hB hctxB hctxZ
                          rw [hevTop z, hevL2 z, hevL1 z, hevR1 z, hevR0 z]
                          let z' : Assignment nZ := fun j => if j = k then false else z j
                          have hz'_le : ∀ j : Fin nZ, z' j = true → z j = true := fun j hj => by
                            dsimp only [z'] at hj
                            by_cases hjk : j = k
                            · simp [hjk] at hj
                            · simpa [hjk] using hj
                          have hB' : S.evalB y z' = true := evalB_mono_dec_z S hneg y hz'_le hB
                          have hctxB' : ∀ u ∈ ctx, isPureAQueryB nA nB nZ u = false →
                              isPureBQueryB nA nB nZ u = true →
                              u.eval (splitAssign (fun _ => false) y z') = true := fun u hu huNA huB => by
                            have h1 := (CPLineq.eval_eq_true_iff _ _).mp (hctxB u hu huNA huB)
                            rw [cpLineq_lhs_split] at h1
                            rw [CPLineq.eval_eq_true_iff, cpLineq_lhs_split]
                            have hz0 := lhsZ_zero_of_coeffs_zero (isPureBQueryB_spec huB).2
                            rw [hz0 z] at h1; rw [hz0 z']; exact h1
                          have hctxZ' : ∀ u ∈ ctx ++ [negSlab q],
                              (∃ j : Fin nZ, u = zUnitQuery nA nB nZ j ∨ u = negSlab (zUnitQuery nA nB nZ j)) →
                              u.eval (splitAssign (fun _ => false) (fun _ => false) z') = true := fun u hu huZ => by
                            rcases List.mem_append.mp hu with h' | h'
                            · obtain ⟨j, hj | hj⟩ := huZ
                              · have hjk : j ≠ k := fun heq => by
                                  subst heq
                                  have htrue : ctx.any (fun u => cplineqBeq u (zUnitQuery nA nB nZ j)) = true :=
                                    List.any_eq_true.mpr ⟨u, h', by rw [hj, cplineqBeq_refl]⟩
                                  rw [hInPos] at htrue; cases htrue
                                have h1 := hctxZ u h' ⟨j, Or.inl hj⟩
                                rw [hj, hzUnit_eval j z] at h1
                                rw [hj, hzUnit_eval j z']; dsimp only [z']; simp [hjk, h1]
                              · have hjk : j ≠ k := fun heq => by
                                  subst heq
                                  have htrue :
                                      ctx.any (fun u => cplineqBeq u (negSlab (zUnitQuery nA nB nZ j))) = true :=
                                    List.any_eq_true.mpr ⟨u, h', by rw [hj, cplineqBeq_refl]⟩
                                  rw [hInNeg] at htrue; cases htrue
                                have h1 := hctxZ u h' ⟨j, Or.inr hj⟩
                                rw [hj, hnegZUnit_eval j z] at h1
                                rw [hj, hnegZUnit_eval j z']; dsimp only [z']; simp [hjk, h1]
                            · rw [List.mem_singleton.mp h', hq_eq, hnegZUnit_eval k z']
                              dsimp only [z']; simp
                          have hR := hBR z' y hB' (fun u hu huNA huB => by
                            rcases List.mem_append.mp hu with h' | h'
                            · exact hctxB' u h' huNA huB
                            · rw [List.mem_singleton.mp h'] at huB; rw [hnqB] at huB; cases huB) hctxZ'
                          have hcr : max (0 : ℚ)
                              (min 1 ((extractSplitSPInterpolant S r (ctx ++ [negSlab q])).eval z')) ≤
                              0 := by
                            have h1 : min (1 : ℚ)
                                ((extractSplitSPInterpolant S r (ctx ++ [negSlab q])).eval z') ≤ 0 :=
                              le_trans (min_le_right _ _) hR
                            exact max_le (le_refl 0) h1
                          have hcl_le0 : min (boolToRat (z k))
                              (max 0 (min 1 ((extractSplitSPInterpolant S l (ctx ++ [q])).eval z))) ≤ 0 := by
                            cases hzk : z k with
                            | false =>
                                dsimp only [boolToRat]; exact min_le_left _ _
                            | true =>
                                have hL := hBL z y hB (fun u hu huNA huB => by
                                  rcases List.mem_append.mp hu with h' | h'
                                  · exact hctxB u h' huNA huB
                                  · rw [List.mem_singleton.mp h'] at huB; rw [hqB] at huB; cases huB)
                                  (fun u hu huZ => by
                                    rcases List.mem_append.mp hu with h' | h'
                                    · exact hctxZ u h' huZ
                                    · rw [List.mem_singleton.mp h', hq_eq, hzUnit_eval k z]; exact hzk)
                                have h1 : max (0 : ℚ)
                                    (min 1 ((extractSplitSPInterpolant S l (ctx ++ [q])).eval z)) ≤ 0 :=
                                  max_le (le_refl 0) (le_trans (min_le_right _ _) hL)
                                exact le_trans (min_le_right _ _) h1
                          exact max_le hcl_le0 hcr
  obtain ⟨hwf, hsz, hA, hB⟩ := hmain π.tree [] π.valid hsep (fun _ h => by cases h)
  exact ⟨C, hwf, hsz,
    fun z ⟨x, hx⟩ => hA z x hx (fun _ h => by cases h) (fun _ h => by cases h),
    fun z ⟨y, hy⟩ => hB z y hy (fun _ h => by cases h) (fun _ h => by cases h)⟩

/-- **Theorem (`sp_split_clique_coloring_lb`):**
Exponential `2 ^ Ω(n ^ (1/8))` lower bound for arbitrary-weight split-separated Stabbing Planes
refutations of the `Clique–Coloring` contradiction (`k = t ^ 2 + 1`, `n ≥ 2048 * t ^ 8`, `t ≥ 2`):
every split-separated `SP` refutation `π` satisfies `2 ^ t ≤ 4 * spProofSize π`. -/
theorem sp_split_clique_coloring_lb {t n : Nat} (ht : 2 ≤ t) (hn : 2048 * t ^ 8 ≤ n)
    (π : StabbingPlanesProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF)
    (hsep : IsSplitSeparatedTree ((t ^ 2 + 1) * n) (n * ((t ^ 2 + 1) - 1)) (n * n) π.tree) :
    2 ^ t ≤ 4 * spProofSize π := by
  let k := t ^ 2 + 1
  obtain ⟨C, _, hsz, hSepMRC⟩ := sp_split_extracts_monotone_real_circuit
    (cliqueColoringSplitCNF n k)
    (cliqueColoringSplitCNF_zPosOnlyInA n k)
    (cliqueColoringSplitCNF_zNegOnlyInB n k) π hsep
  have hSepCC : SeparatesMRCCliqueColoring n k C := by
    refine ⟨fun K hK => hSepMRC.1 (cliqueAssign K) ?_, fun col => hSepMRC.2 (coloringAssign col) ?_⟩
    · exact cliqueColoringSplitCNF_evalA_of_clique hK
    · exact cliqueColoringSplitCNF_evalB_of_coloring col
  have hlb := monotone_real_circuit_clique_coloring_exp_lb ht hn
    (strictlySeparatesMRCCliqueColoring_of_separates hSepCC)
  have hmaxZ := cliqueColoringSplitCNF_maxZLiterals_le_one n k
  have hft : π.tree.totalFarkasTerms * maxZLiterals (cliqueColoringSplitCNF n k).clausesA ≤
      π.tree.totalFarkasTerms := by
    have := Nat.mul_le_mul_left π.tree.totalFarkasTerms hmaxZ
    rwa [Nat.mul_one] at this
  dsimp only [spProofSize, spSize, StabbingPlanesTree.proofSize] at hsz ⊢
  omega

/-- **Corollary (`sp_split_clique_coloring_superpoly`):**
Superpolynomial lower bound for arbitrary-weight split-separated Stabbing Planes on
`Clique–Coloring`: for every constant `A` and degree `d`, for all sufficiently large `n` there is
`k ≤ n` such that every split-separated `SP` refutation of `cliqueColoringSplitCNF n k` has
`spProofSize π > A * n ^ d`. -/
theorem sp_split_clique_coloring_superpoly (A d : Nat) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n →
      ∃ k : Nat, k ≤ n ∧
        ∀ π : StabbingPlanesProof (cliqueColoringSplitCNF n k).toCNF,
          IsSplitSeparatedTree (k * n) (n * (k - 1)) (n * n) π.tree →
          A * n ^ d < spProofSize π := by
  obtain ⟨N, hN⟩ := monotone_real_circuit_clique_coloring_superpoly (4 * A + 4) d
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨k, hk, hLB⟩ := hN n hn
  refine ⟨k, hk, fun π hsep => ?_⟩
  obtain ⟨C, _, hsz, hSepMRC⟩ := sp_split_extracts_monotone_real_circuit
    (cliqueColoringSplitCNF n k)
    (cliqueColoringSplitCNF_zPosOnlyInA n k)
    (cliqueColoringSplitCNF_zNegOnlyInB n k) π hsep
  have hSepCC : SeparatesMRCCliqueColoring n k C := by
    refine ⟨fun K hK => hSepMRC.1 (cliqueAssign K) ?_, fun col => hSepMRC.2 (coloringAssign col) ?_⟩
    · exact cliqueColoringSplitCNF_evalA_of_clique hK
    · exact cliqueColoringSplitCNF_evalB_of_coloring col
  have hlt := hLB C (strictlySeparatesMRCCliqueColoring_of_separates hSepCC)
  have hmaxZ := cliqueColoringSplitCNF_maxZLiterals_le_one n k
  have hft : π.tree.totalFarkasTerms * maxZLiterals (cliqueColoringSplitCNF n k).clausesA ≤
      π.tree.totalFarkasTerms := by
    have := Nat.mul_le_mul_left π.tree.totalFarkasTerms hmaxZ; rwa [Nat.mul_one] at this
  have h4 : C.size ≤ 4 * spProofSize π := by
    dsimp only [spProofSize, spSize, StabbingPlanesTree.proofSize] at hsz ⊢; omega
  have h4A : (4 * A + 4) * n ^ d = 4 * (A * n ^ d) + 4 * n ^ d := by
    rw [Nat.add_mul, Nat.mul_assoc]
  omega

/-! ## Section 3: Unconditional Tight `Ω(n)` `SP` Depth & `2 ^ (n - 1)` Size LB & `SP` vs `CG` -/

/-- Rational midpoint `((a i + b i) / 2)` of two `{0, 1}^n` assignments `a, b : Assignment n`. -/
def assignMidpoint {n : Nat} (a b : Assignment n) : Fin n → ℚ :=
  fun i => (assignToRat a i + assignToRat b i) / 2

private theorem assignMidpoint_halfIntegral {n : Nat} (a b : Assignment n) :
    HalfIntegral (assignMidpoint a b) := by
  intro i
  dsimp only [assignMidpoint, assignToRat]
  cases a i <;> cases b i
  · left; norm_num
  · right; left; norm_num
  · right; left; norm_num
  · right; right; norm_num

private theorem cpLhsQ_midpoint {n : Nat} (l : CPLineq n) (a b : Assignment n) :
    cpLhsQ l (assignMidpoint a b) =
      (cpLhsQ l (assignToRat a) + cpLhsQ l (assignToRat b)) / 2 := by
  dsimp only [cpLhsQ, assignMidpoint]
  have hsum : ratSum (List.finRange n) (fun i => (l.coeffs i : ℚ) * ((assignToRat a i + assignToRat b i) / 2)) =
      ratSum (List.finRange n)
        (fun i => ((l.coeffs i : ℚ) * assignToRat a i + (l.coeffs i : ℚ) * assignToRat b i) * ((1 : ℚ) / 2)) := by
    refine ratSum_congr fun i _ => ?_; ring
  rw [hsum, ratSum_mul_right, ratSum_add]; ring

/-- Convexity of rational linear inequalities: if `l` holds at both `a` and `b`, it holds at
`assignMidpoint a b`. -/
theorem cpHoldsQ_midpoint {n : Nat} {l : CPLineq n} {a b : Assignment n}
    (ha : l.eval a = true) (hb : l.eval b = true) :
    cpHoldsQ l (assignMidpoint a b) := by
  have haQ := (cpHoldsQ_assignToRat_iff l a).mpr ha
  have hbQ := (cpHoldsQ_assignToRat_iff l b).mpr hb
  dsimp only [cpHoldsQ] at haQ hbQ ⊢
  rw [cpLhsQ_midpoint]
  linarith

private theorem assignMidpoint_halfFace_two {n : Nat} {a b : Assignment n} {i₁ i₂ : Fin n}
    (hne : i₁ ≠ i₂) (h1 : a i₁ ≠ b i₁) (h2 : a i₂ ≠ b i₂) :
    HalfFace 2 (assignMidpoint a b) := by
  refine ⟨assignMidpoint_halfIntegral a b, ?_⟩
  dsimp only [numHalves]
  have hhalf : ∀ i : Fin n, a i ≠ b i → assignMidpoint a b i = (1 : ℚ) / 2 := fun i hi => by
    dsimp only [assignMidpoint, assignToRat]
    cases ha : a i <;> cases hb : b i
    · exact False.elim (hi (ha.trans hb.symm))
    · norm_num
    · norm_num
    · exact False.elim (hi (ha.trans hb.symm))
  have hnd2 : [i₁, i₂].Nodup := by
    rw [List.nodup_cons]; exact ⟨fun h => hne (List.mem_singleton.mp h), List.nodup_singleton _⟩
  have hsub : ∀ i ∈ [i₁, i₂],
      i ∈ (List.finRange n).filter (fun j => decide (assignMidpoint a b j = (1 : ℚ) / 2)) := by
    intro i hi
    rw [List.mem_filter]
    refine ⟨List.mem_finRange i, decide_eq_true ?_⟩
    rcases List.mem_cons.mp hi with hi1 | h'
    · rw [hi1]; exact hhalf i₁ h1
    · rw [List.mem_singleton.mp h']; exact hhalf i₂ h2
  exact nodup_length_le_of_subset _ _ hnd2 hsub

/-- Follow the unique root-to-leaf path in `t` satisfied by Boolean assignment `a` (`false` = left,
`true` = right). -/
def traceLeafPath {n : Nat} : StabbingPlanesTree n → Assignment n → List Bool
  | .leaf _, _ => []
  | .branch q l r, a =>
      if q.eval a then false :: traceLeafPath l a else true :: traceLeafPath r a

/-- Complete list of all root-to-leaf branch paths of `t` (length equals `t.leaves`). -/
def allLeafPaths {n : Nat} : StabbingPlanesTree n → List (List Bool)
  | .leaf _ => [[]]
  | .branch _ l r => (allLeafPaths l).map (false :: ·) ++ (allLeafPaths r).map (true :: ·)

private theorem allLeafPaths_length {n : Nat} :
    ∀ t : StabbingPlanesTree n, (allLeafPaths t).length = t.leaves
  | .leaf _ => rfl
  | .branch _ l r => by
      dsimp only [allLeafPaths, StabbingPlanesTree.leaves]
      rw [List.length_append, List.length_map, List.length_map,
        allLeafPaths_length l, allLeafPaths_length r]

private theorem traceLeafPath_mem_allLeafPaths {n : Nat} (a : Assignment n) :
    ∀ t : StabbingPlanesTree n, traceLeafPath t a ∈ allLeafPaths t
  | .leaf _ => List.mem_cons_self
  | .branch q l r => by
      dsimp only [traceLeafPath, allLeafPaths]
      cases q.eval a with
      | true => exact List.mem_append_left _ (List.mem_map_of_mem (traceLeafPath_mem_allLeafPaths a l))
      | false => exact List.mem_append_right _ (List.mem_map_of_mem (traceLeafPath_mem_allLeafPaths a r))

/-- **Midpoint Collision Principle:** If two Boolean assignments `a, b` reach the same leaf of a
valid `SP` refutation `π`, then their rational midpoint `assignMidpoint a b` CANNOT be a
fractional solution of `cnfToPolySystem cnf`. -/
theorem sp_no_same_leaf_of_midpoint_fracSol {n : Nat} {cnf : CNF n} (π : StabbingPlanesProof cnf)
    {a b : Assignment n} (hmid : FracSol (cnfToPolySystem cnf) (assignMidpoint a b))
    (hsame : traceLeafPath π.tree a = traceLeafPath π.tree b) : False := by
  suffices ∀ (t : StabbingPlanesTree n) (ctx : List (CPLineq n)),
      t.isValid cnf ctx = true →
      (∀ l ∈ ctx, l.eval a = true ∧ l.eval b = true) →
      traceLeafPath t a = traceLeafPath t b → False from
    this π.tree [] π.valid (fun _ h => by cases h) hsame
  intro t
  induction t with
  | leaf cert =>
      intro ctx hv hctx _
      exact cert.rat_unsat hv hmid (fun l hl => cpHoldsQ_midpoint (hctx l hl).1 (hctx l hl).2)
  | branch q l r ihl ihr =>
      intro ctx hv hctx hpath
      simp only [StabbingPlanesTree.isValid, Bool.and_eq_true] at hv
      dsimp only [traceLeafPath] at hpath
      cases ha : q.eval a <;> cases hb : q.eval b <;> simp only [ha, hb, ↓reduceIte, Bool.false_eq_true] at hpath
      · have hna : (negSlab q).eval a = true := (eval_or_negSlab q a).resolve_left (by rw [ha]; decide)
        have hnb : (negSlab q).eval b = true := (eval_or_negSlab q b).resolve_left (by rw [hb]; decide)
        exact ihr (ctx ++ [negSlab q]) hv.2 (fun u hu => by
          rcases List.mem_append.mp hu with h1 | h2
          · exact hctx u h1
          · rw [List.mem_singleton.mp h2]; exact ⟨hna, hnb⟩) (List.cons.inj hpath).2
      · cases hpath
      · cases hpath
      · exact ihl (ctx ++ [q]) hv.1 (fun u hu => by
          rcases List.mem_append.mp hu with h1 | h2
          · exact hctx u h1
          · rw [List.mem_singleton.mp h2]; exact ⟨ha, hb⟩) (List.cons.inj hpath).2

/-- Extend an `m`-variable assignment `a` to an even-parity `(m + 1)`-variable assignment. -/
def extendEven (m : Nat) (a : Assignment m) : Assignment (m + 1) :=
  Fin.cases (xorList a (List.finRange m)) a

private theorem allAssignments_length : ∀ m : Nat, (ChvatalGomoryRankBounds.allAssignments m).length = 2 ^ m
  | 0 => rfl
  | m + 1 => by
      dsimp only [ChvatalGomoryRankBounds.allAssignments]
      rw [List.length_append, List.length_map, List.length_map, allAssignments_length m,
        Nat.pow_succ, Nat.mul_two]

private theorem allAssignments_nodup : ∀ m : Nat, (ChvatalGomoryRankBounds.allAssignments m).Nodup
  | 0 => List.nodup_singleton _
  | m + 1 => by
      dsimp only [ChvatalGomoryRankBounds.allAssignments]
      have ih := allAssignments_nodup m
      have hinjF : Function.Injective
          (fun (a : Assignment m) (i : Fin (m + 1)) => Fin.cases (motive := fun _ => Bool) false a i) := by
        intro a b h; funext j; exact congrFun h j.succ
      have hinjT : Function.Injective
          (fun (a : Assignment m) (i : Fin (m + 1)) => Fin.cases (motive := fun _ => Bool) true a i) := by
        intro a b h; funext j; exact congrFun h j.succ
      rw [List.nodup_append]
      refine ⟨ih.map hinjF, ih.map hinjT, fun x hx y hy hxy => ?_⟩
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy
      have h0 := congrFun hxy 0
      cases h0

private theorem xorList_ne_of_single_diff {m : Nat} {a b : Assignment m} {j0 : Fin m}
    (hdiff : a j0 ≠ b j0) (hother : ∀ j : Fin m, j ≠ j0 → a j = b j) :
    xorList a (List.finRange m) ≠ xorList b (List.finRange m) := by
  suffices ∀ (xs : List (Fin m)), xs.Nodup → j0 ∈ xs → xorList a xs ≠ xorList b xs from
    this (List.finRange m) (List.nodup_finRange m) (List.mem_finRange j0)
  intro xs hnd hmem
  induction xs with
  | nil => cases hmem
  | cons x xs ih =>
      obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
      dsimp only [xorList]
      rcases List.mem_cons.mp hmem with hxj | hmem'
      · subst hxj
        have heq_tail : xorList a xs = xorList b xs := by
          clear ih hxs_nd hnd hmem
          induction xs with
          | nil => rfl
          | cons y ys ihy =>
              have hne : y ≠ j0 := fun h => hx_nin (h ▸ List.mem_cons_self)
              have hnin' : j0 ∉ ys := fun h => hx_nin (List.mem_cons_of_mem _ h)
              dsimp only [xorList]
              rw [hother y hne, ihy hnin']
        rw [heq_tail]
        cases ha : a j0 <;> cases hb : b j0 <;> cases xorList b xs <;> simp [ha, hb] at hdiff ⊢
      · have hne : x ≠ j0 := fun h => hx_nin (h ▸ hmem')
        rw [hother x hne]
        have htail := ih hxs_nd hmem'
        cases b x <;> cases ha : xorList a xs <;> cases hb : xorList b xs <;>
          simp [ha, hb] at htail ⊢

private theorem extendEven_hamming_ge_two {m : Nat} {a b : Assignment m} (hne : a ≠ b) :
    ∃ i₁ i₂ : Fin (m + 1), i₁ ≠ i₂ ∧ extendEven m a i₁ ≠ extendEven m b i₁ ∧
      extendEven m a i₂ ≠ extendEven m b i₂ := by
  have hex : ∃ j : Fin m, a j ≠ b j := by
    by_contra h
    apply hne; funext j
    by_contra hj; exact h ⟨j, hj⟩
  obtain ⟨j1, hj1⟩ := hex
  by_cases hex2 : ∃ j2 : Fin m, j2 ≠ j1 ∧ a j2 ≠ b j2
  · obtain ⟨j2, hne12, hj2⟩ := hex2
    exact ⟨j1.succ, j2.succ, fun h => hne12 (Fin.succ_injective _ h).symm, hj1, hj2⟩
  · have hother : ∀ j : Fin m, j ≠ j1 → a j = b j := fun j hne' => by
      by_contra hdiff; exact hex2 ⟨j, hne', hdiff⟩
    have hxor := xorList_ne_of_single_diff hj1 hother
    exact ⟨0, j1.succ, (Fin.succ_ne_zero j1).symm, hxor, hj1⟩

private theorem sp_leaves_ge_two_pow_pred_of_halfFace {n : Nat} (hn : 2 ≤ n) {cnf : CNF n}
    (hHF : ∀ x : Fin n → ℚ, HalfFace 2 x → FracSol (cnfToPolySystem cnf) x)
    (π : StabbingPlanesProof cnf) :
    2 ^ (n - 1) ≤ spLeaves π ∧ 2 ^ n - 1 ≤ spSize π ∧ n - 1 ≤ spDepth π := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let S := (ChvatalGomoryRankBounds.allAssignments m).map (fun a => traceLeafPath π.tree (extendEven m a))
  have hS_nd : S.Nodup := by
    refine (allAssignments_nodup m).map ?_
    intro a b hpath
    by_contra hne
    obtain ⟨i₁, i₂, hne12, h1, h2⟩ := extendEven_hamming_ge_two hne
    have hhf := assignMidpoint_halfFace_two hne12 h1 h2
    exact sp_no_same_leaf_of_midpoint_fracSol π (hHF _ hhf) hpath
  have hS_sub : ∀ p ∈ S, p ∈ allLeafPaths π.tree := by
    intro p hp
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hp
    exact traceLeafPath_mem_allLeafPaths (extendEven m a) π.tree
  have hleaves : 2 ^ m ≤ π.tree.leaves := by
    have hle := nodup_length_le_of_subset _ _ hS_nd hS_sub
    rw [List.length_map, allAssignments_length, allLeafPaths_length] at hle
    exact hle
  have hsz : 2 ^ (m + 1) - 1 ≤ spSize π := by
    have hnc := π.tree.nodeCount_eq_two_leaves_sub_one
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ, Nat.mul_comm]
    dsimp only [spSize]; omega
  have hdp : m ≤ spDepth π := by
    have hbd := π.tree.leaves_le_two_pow_depth
    have hle : 2 ^ m ≤ 2 ^ spDepth π := Nat.le_trans hleaves hbd
    by_contra hlt
    have hlt' : spDepth π < m := by omega
    have hstrict := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt'
    omega
  exact ⟨by dsimp only [spLeaves]; simpa using hleaves, hsz, by simpa using hdp⟩

/-- **Unconditional Exponential Size & Tight Depth Lower Bound on `allCubeCNF n`:**
For every `n ≥ 2` and every unrestricted arbitrary-coefficient Stabbing Planes refutation `π` of
`allCubeCNF n`: `2 ^ (n - 1) ≤ spLeaves π`, `2 ^ n - 1 ≤ spSize π`, and `n - 1 ≤ spDepth π`. -/
theorem sp_allCube_exp_size_and_depth_lb {n : Nat} (hn : 2 ≤ n)
    (π : StabbingPlanesProof (allCubeCNF n)) :
    2 ^ (n - 1) ≤ spLeaves π ∧ 2 ^ n - 1 ≤ spSize π ∧ n - 1 ≤ spDepth π :=
  sp_leaves_ge_two_pow_pred_of_halfFace hn (fun _ hx => halfFace_two_fracSol_allCubeCNF hx) π

/-- **Unconditional Exponential Size & Tight Depth Lower Bound on `unsatParityCNF n`:**
For every `n ≥ 2` and every unrestricted arbitrary-coefficient Stabbing Planes refutation `π` of
`unsatParityCNF n`: `2 ^ (n - 1) ≤ spLeaves π`, `2 ^ n - 1 ≤ spSize π`, and `n - 1 ≤ spDepth π`. -/
theorem sp_unsatParity_exp_size_and_depth_lb {n : Nat} (hn : 2 ≤ n)
    (π : StabbingPlanesProof (unsatParityCNF n)) :
    2 ^ (n - 1) ≤ spLeaves π ∧ 2 ^ n - 1 ≤ spSize π ∧ n - 1 ≤ spDepth π := by
  refine sp_leaves_ge_two_pow_pred_of_halfFace hn (fun x hx => ?_) π
  refine ⟨halfIntegral_inUnitCube hx.1, ?_⟩
  intro l hl
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
  have hvars : c.map Lit.var = List.finRange n := by
    dsimp only [unsatParityCNF] at hc
    have hmap : ∀ (vs : List (Fin n)) (b : Bool) (c' : Clause n),
        c' ∈ parityClausesAux vs b → c'.map Lit.var = vs := by
      intro vs
      induction vs with
      | nil =>
          intro b c' hc'
          cases b <;> simp [parityClausesAux] at hc'
          subst hc'; rfl
      | cons v vs ih =>
          intro b c' hc'
          dsimp only [parityClausesAux] at hc'
          rcases List.mem_append.mp hc' with h1 | h2
          · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h1
            simp only [List.map_cons, ih (!b) d hd]
          · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h2
            simp only [List.map_cons, ih b d hd]
    rcases List.mem_append.mp hc with h1 | h2
    · exact hmap _ true c h1
    · exact hmap _ false c h2
  refine clause_holdsQ_of_two_halves c (halfIntegral_inUnitCube hx.1) ?_
  have hlen_eq : (c.filter (fun l => decide (x l.var = (1 : ℚ) / 2))).length =
      ((c.map Lit.var).filter (fun i => decide (x i = (1 : ℚ) / 2))).length := by
    rw [List.filter_map, List.length_map]; rfl
  rw [hlen_eq, hvars]
  exact hx.2

/-- **Theorem (`sp_depth_lower_bound`):**
Unconditional linear `n - 1` Stabbing Planes depth lower bound (and `2 ^ (n - 1)` leaf /
`2 ^ n - 1` node lower bound) for arbitrary-coefficient `SP` on both `allCubeCNF n` and
`unsatParityCNF n` (`n ≥ 2`). -/
theorem sp_depth_lower_bound {n : Nat} (hn : 2 ≤ n) :
    (∀ π : StabbingPlanesProof (allCubeCNF n),
      2 ^ (n - 1) ≤ spLeaves π ∧ 2 ^ n - 1 ≤ spSize π ∧ n - 1 ≤ spDepth π) ∧
    (∀ π : StabbingPlanesProof (unsatParityCNF n),
      2 ^ (n - 1) ≤ spLeaves π ∧ 2 ^ n - 1 ≤ spSize π ∧ n - 1 ≤ spDepth π) :=
  ⟨sp_allCube_exp_size_and_depth_lb hn, sp_unsatParity_exp_size_and_depth_lb hn⟩

/-- **Tightness (`sp_allCube_depth_tight`):**
For every `n ≥ 2`, `allCubeCNF n` admits an explicit Stabbing Planes refutation of depth
**exactly `n - 1`** (`2 ^ (n - 1)` leaves), matching `sp_allCube_exp_size_and_depth_lb` on the nose. -/
theorem sp_allCube_depth_tight {n : Nat} (hn : 2 ≤ n) :
    ∃ π : StabbingPlanesProof (allCubeCNF n),
      spDepth π = n - 1 ∧ spLeaves π = 2 ^ (n - 1) := by
  let last : Fin n := ⟨n - 1, by omega⟩
  have hrec : ∀ (k : Nat) (hk : k ≤ n - 1) (ctx : List (CPLineq n)) (a : Assignment n),
      (∀ i : Fin n, i.val < k →
        ∃ d : FarkasDeriv (allCubeCNF n) ctx
          ⟨fun v => if v == i then (if a i then 1 else -1) else 0, if a i then 1 else 0⟩, True) →
      ∃ t : StabbingPlanesTree n,
        t.isValid (allCubeCNF n) ctx = true ∧
        t.depth = (n - 1) - k ∧
        t.leaves = 2 ^ ((n - 1) - k) := by
    intro k
    induction hrem : (n - 1) - k generalizing k with
    | zero =>
        intro hk ctx a hfix
        -- All variables `0 .. n - 2` are fixed; add `fullClause aF` and `fullClause aT`!
        let aT : Assignment n := fun i => if i = last then true else a i
        let aF : Assignment n := fun i => if i = last then false else a i
        have hmemT : fullClause aT ∈ allCubeCNF n := List.mem_map_of_mem (mem_allAssignments aT)
        have hmemF : fullClause aF ∈ allCubeCNF n := List.mem_map_of_mem (mem_allAssignments aF)
        let dCl := (FarkasDeriv.clause ctx hmemT).add (FarkasDeriv.clause ctx hmemF)
        -- Sum of `2 * (x_i ≥ 1)` or `2 * (-x_i ≥ 0)` over `i = 0 .. n - 2` cancels `dCl`!
        have hsum_fix : ∀ (m : Nat) (hm : m ≤ n - 1),
            ∃ d : FarkasDeriv (allCubeCNF n) ctx
              ⟨fun v => if v.val < m then (if a v then 2 else -2) else 0,
               intSum ((List.finRange n).filter fun v => decide (v.val < m))
                 (fun v => if a v then 2 else 0)⟩, True := by
          intro m
          induction m with
          | zero =>
              intro _
              refine ⟨(FarkasDeriv.zero (allCubeCNF n) ctx).cast (by
                apply cplineq_ext
                · intro v; simp [CPLineq.zero]
                · have hnil : ((List.finRange n).filter fun v => decide (v.val < 0)) = [] := by
                    rw [List.filter_eq_nil_iff]; intro v _; simp
                  rw [hnil, intSum_nil]; rfl), trivial⟩
          | succ m' ihm =>
              intro hm
              obtain ⟨dPrev, _⟩ := ihm (by omega)
              let idx : Fin n := ⟨m', by omega⟩
              obtain ⟨dIdx, _⟩ := hfix idx (by dsimp only [idx]; omega)
              let dComb := dPrev.add (dIdx.scale 2)
              refine ⟨dComb.cast (by
                apply cplineq_ext
                · intro v
                  dsimp only [CPLineq.add, CPLineq.scale, idx]
                  by_cases hlt : v.val < m'
                  · have hne : v ≠ ⟨m', by omega⟩ := fun h => by
                      have := congrArg Fin.val h; dsimp only at this; omega
                    have hlt1 : v.val < m' + 1 := by omega
                    simp [hlt, hlt1, beq_false_of_ne hne]
                  · by_cases heq : v.val = m'
                    · have hv : v = ⟨m', by omega⟩ := Fin.ext heq
                      rw [hv]
                      simp only [Nat.lt_irrefl, Nat.lt_succ_self, ↓reduceIte, beq_self_eq_true,
                        Int.zero_add]
                      cases a ⟨m', by omega⟩ <;> decide
                    · have hne : v ≠ ⟨m', by omega⟩ := fun h => heq (congrArg Fin.val h)
                      have hn1 : ¬ v.val < m' + 1 := by omega
                      simp [hlt, hn1, beq_false_of_ne hne]
                · dsimp only [CPLineq.add, CPLineq.scale]
                  have hfilt : ∀ xs : List (Fin n),
                      intSum (xs.filter fun v => decide (v.val < m' + 1)) (fun v => if a v then (2 : Int) else 0) =
                      intSum (xs.filter fun v => decide (v.val < m')) (fun v => if a v then (2 : Int) else 0) +
                      intSum (xs.filter fun v => decide (v.val = m')) (fun v => if a v then (2 : Int) else 0) := by
                    intro xs
                    induction xs with
                    | nil => simp [intSum_nil]
                    | cons x xs ihx =>
                        rw [List.filter_cons, List.filter_cons, List.filter_cons]
                        by_cases h1 : x.val < m'
                        · have h2 : x.val < m' + 1 := by omega
                          have h3 : x.val ≠ m' := by omega
                          simp only [decide_eq_true h1, decide_eq_true h2, decide_eq_false h3,
                            Bool.false_eq_true, ↓reduceIte, intSum_cons, ihx]; omega
                        · by_cases h2 : x.val = m'
                          · have h3 : x.val < m' + 1 := by omega
                            simp only [decide_eq_false h1, decide_eq_true h2, decide_eq_true h3,
                              Bool.false_eq_true, ↓reduceIte, intSum_cons, ihx]; omega
                          · have h3 : ¬ x.val < m' + 1 := by omega
                            simp only [decide_eq_false h1, decide_eq_false h2, decide_eq_false h3,
                              Bool.false_eq_true, ↓reduceIte, ihx]
                  rw [hfilt (List.finRange n)]
                  have hsing : ((List.finRange n).filter fun v => decide (v.val = m')) = [idx] := by
                    suffices ∀ (xs : List (Fin n)), xs.Nodup → idx ∈ xs →
                        (xs.filter fun v => decide (v.val = m')) = [idx] from
                      this (List.finRange n) (List.nodup_finRange n) (List.mem_finRange idx)
                    intro xs hnd hmem
                    induction xs with
                    | nil => cases hmem
                    | cons x xs ihx =>
                        obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
                        rw [List.filter_cons]
                        rcases List.mem_cons.mp hmem with hxi | hmem'
                        · subst hxi
                          have hnil : (xs.filter fun v => decide (v.val = m')) = [] := by
                            rw [List.filter_eq_nil_iff]; intro v hv hdec
                            have hne : v ≠ idx := fun h => hx_nin (h ▸ hv)
                            exact hne (Fin.ext (of_decide_eq_true hdec))
                          simp [idx, hnil]
                        · have hne : x.val ≠ m' := fun h =>
                            hx_nin ((Fin.ext (show x.val = idx.val from h)) ▸ hmem')
                          simp [decide_eq_false hne, ihx hxs_nd hmem']
                  rw [hsing, intSum_cons, intSum_nil]
                  cases a idx <;> simp), trivial⟩
        obtain ⟨dFix, _⟩ := hsum_fix (n - 1) (Nat.le_refl _)
        let dBot := dCl.add dFix
        have hfull_coeff : ∀ (b : Assignment n) (v : Fin n),
            (clauseToCPLineq (fullClause b)).coeffs v = if b v then -1 else 1 := fun b v => by
          dsimp only [clauseToCPLineq, fullClause]
          rw [intSum_map]
          suffices ∀ (xs : List (Fin n)), xs.Nodup → v ∈ xs →
              intSum xs (fun w => if w == v then (if (!b w) then (1 : Int) else -1) else 0) =
                if b v then -1 else 1 from
            this (List.finRange n) (List.nodup_finRange n) (List.mem_finRange v)
          intro xs hnd hmem
          induction xs with
          | nil => cases hmem
          | cons x xs ihx =>
              obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
              rw [intSum_cons]
              rcases List.mem_cons.mp hmem with hxv | hmem'
              · subst hxv
                have h0 : intSum xs (fun w => if w == v then (if (!b w) then (1 : Int) else -1) else 0) = 0 := by
                  have := intSum_const xs (0 : Int); rw [Int.mul_zero] at this
                  exact (intSum_congr fun w hw => by
                    have hne : w ≠ v := fun h => hx_nin (h ▸ hw)
                    simp [beq_false_of_ne hne]).trans this
                rw [h0, Int.add_zero, beq_self_eq_true]
                cases b v <;> rfl
              · have hne : x ≠ v := fun h => hx_nin (h ▸ hmem')
                simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte, Int.zero_add]
                exact ihx hxs_nd hmem'
        have hfull_rhs : ∀ b : Assignment n,
            (clauseToCPLineq (fullClause b)).rhs =
              1 - intSum (List.finRange n) (fun v => if b v then 1 else 0) := fun b => by
          dsimp only [clauseToCPLineq, fullClause]
          rw [intSum_map]
          congr 1; exact intSum_congr fun v _ => by cases b v <;> rfl
        have hcon : (((clauseToCPLineq (fullClause aT)).add (clauseToCPLineq (fullClause aF))).add
            ⟨fun v => if v.val < n - 1 then (if a v then 2 else -2) else 0,
             intSum ((List.finRange n).filter fun v => decide (v.val < n - 1))
               (fun v => if a v then 2 else 0)⟩).isContradiction = true := by
          dsimp only [CPLineq.isContradiction, CPLineq.add]
          rw [Bool.and_eq_true]
          refine ⟨List.all_eq_true.mpr fun v _ => beq_iff_eq.mpr ?_, decide_eq_true ?_⟩
          · rw [hfull_coeff aT v, hfull_coeff aF v]
            by_cases hlast : v = last
            · subst hlast
              have hnl : ¬ last.val < n - 1 := by dsimp only [last]; omega
              simp [aT, aF, hnl]
            · have hlt : v.val < n - 1 := by
                have := v.isLt; have : v.val ≠ n - 1 := fun h => hlast (Fin.ext h); omega
              simp only [aT, aF, hlast, ↓reduceIte, hlt]
              cases a v <;> decide
          · rw [hfull_rhs aT, hfull_rhs aF]
            have hsum_eq :
                intSum (List.finRange n) (fun v => if aT v then (1 : Int) else 0) +
                intSum (List.finRange n) (fun v => if aF v then (1 : Int) else 0) =
                1 + intSum ((List.finRange n).filter fun v => decide (v.val < n - 1))
                  (fun v => if a v then (2 : Int) else 0) := by
              rw [← intSum_add]
              suffices ∀ (xs : List (Fin n)), xs.Nodup → last ∈ xs →
                  intSum xs (fun v => (if aT v then (1 : Int) else 0) + (if aF v then (1 : Int) else 0)) =
                  1 + intSum (xs.filter fun v => decide (v.val < n - 1))
                    (fun v => if a v then (2 : Int) else 0) from
                this (List.finRange n) (List.nodup_finRange n) (List.mem_finRange last)
              intro xs hnd hmem
              induction xs with
              | nil => cases hmem
              | cons x xs ihx =>
                  obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
                  rw [intSum_cons, List.filter_cons]
                  rcases List.mem_cons.mp hmem with hxl | hmem'
                  · subst hxl
                    have hnl : ¬ last.val < n - 1 := by dsimp only [last]; omega
                    simp only [aT, aF, ↓reduceIte, decide_eq_false hnl, Bool.false_eq_true]
                    have hrest : intSum xs (fun v => (if (if v = last then true else a v) then (1 : Int) else 0) +
                        (if (if v = last then false else a v) then (1 : Int) else 0)) =
                        intSum (xs.filter fun v => decide (v.val < n - 1))
                          (fun v => if a v then (2 : Int) else 0) := by
                      clear ihx hxs_nd hnd hmem
                      induction xs with
                      | nil => simp [intSum_nil]
                      | cons y ys ihy =>
                          have hne : y ≠ last := fun h => hx_nin (h ▸ List.mem_cons_self)
                          have hlt : y.val < n - 1 := by
                            have := y.isLt; have : y.val ≠ n - 1 := fun h => hne (Fin.ext h); omega
                          have hnin' : last ∉ ys := fun h => hx_nin (List.mem_cons_of_mem _ h)
                          rw [intSum_cons, List.filter_cons, decide_eq_true hlt]
                          simp only [↓reduceIte, intSum_cons, hne, ihy hnin']
                          cases hy : a y <;> simp only [hy, Bool.false_eq_true, ↓reduceIte] <;> omega
                    rw [hrest]; omega
                  · have hne : x ≠ last := fun h => hx_nin (h ▸ hmem')
                    have hlt : x.val < n - 1 := by
                      have := x.isLt; have : x.val ≠ n - 1 := fun h => hne (Fin.ext h); omega
                    simp only [aT, aF, hne, ↓reduceIte, decide_eq_true hlt, intSum_cons]
                    have hsub := ihx hxs_nd hmem'
                    dsimp only [aT, aF] at hsub
                    cases hx : a x <;> simp only [hx, Bool.false_eq_true, ↓reduceIte] <;> omega
            omega
        exact ⟨dBot.toLeaf, dBot.toLeaf_valid hcon, rfl, rfl⟩
    | succ rem ih =>
        intro hk ctx a hfix
        let v : Fin n := ⟨k, by omega⟩
        let q : CPLineq n := ⟨fun w => if w == v then 1 else 0, 1⟩
        let aL : Assignment n := fun i => if i = v then true else a i
        let aR : Assignment n := fun i => if i = v then false else a i
        have hfixL : ∀ i : Fin n, i.val < k + 1 →
            ∃ d : FarkasDeriv (allCubeCNF n) (ctx ++ [q])
              ⟨fun w => if w == i then (if aL i then 1 else -1) else 0, if aL i then 1 else 0⟩, True := by
          intro i hi
          by_cases hik : i.val < k
          · have hne : i ≠ v := fun h => by have := congrArg Fin.val h; dsimp only [v] at this; omega
            obtain ⟨d, _⟩ := hfix i hik
            exact ⟨(d.weaken [q]).cast (by
              apply cplineq_ext
              · intro w; simp [aL, hne]
              · simp [aL, hne]), trivial⟩
          · have hiv : i = v := Fin.ext (by dsimp only [v]; omega)
            subst hiv
            exact ⟨(FarkasDeriv.pathLast (allCubeCNF n) ctx q).cast (by
              apply cplineq_ext
              · intro w; simp [aL, q]
              · simp [aL, q]), trivial⟩
        have hfixR : ∀ i : Fin n, i.val < k + 1 →
            ∃ d : FarkasDeriv (allCubeCNF n) (ctx ++ [negSlab q])
              ⟨fun w => if w == i then (if aR i then 1 else -1) else 0, if aR i then 1 else 0⟩, True := by
          intro i hi
          by_cases hik : i.val < k
          · have hne : i ≠ v := fun h => by have := congrArg Fin.val h; dsimp only [v] at this; omega
            obtain ⟨d, _⟩ := hfix i hik
            exact ⟨(d.weaken [negSlab q]).cast (by
              apply cplineq_ext
              · intro w; simp [aR, hne]
              · simp [aR, hne]), trivial⟩
          · have hiv : i = v := Fin.ext (by dsimp only [v]; omega)
            subst hiv
            exact ⟨(FarkasDeriv.pathLast (allCubeCNF n) ctx (negSlab q)).cast (by
              apply cplineq_ext
              · intro w; dsimp only [negSlab, q, aR]; simp only [↓reduceIte, Bool.false_eq_true]
                cases (w == v) <;> rfl
              · simp [negSlab, q, aR]), trivial⟩
        obtain ⟨tL, hvL, hdL, hlL⟩ := ih (k + 1) (by omega) (by omega) (ctx ++ [q]) aL hfixL
        obtain ⟨tR, hvR, hdR, hlR⟩ := ih (k + 1) (by omega) (by omega) (ctx ++ [negSlab q]) aR hfixR
        refine ⟨.branch q tL tR, by dsimp only [StabbingPlanesTree.isValid]; rw [hvL, hvR]; rfl, ?_, ?_⟩
        · dsimp only [StabbingPlanesTree.depth]; rw [hdL, hdR]; omega
        · dsimp only [StabbingPlanesTree.leaves]; rw [hlL, hlR, Nat.pow_succ, Nat.mul_two]
  obtain ⟨t, hv, hdp, hlv⟩ := hrec 0 (Nat.zero_le _) [] (fun _ => false) (fun _ h => by omega)
  exact ⟨⟨t, hv⟩, by dsimp only [spDepth]; omega, by dsimp only [spLeaves]; simpa using hlv⟩

private theorem completeGraph_numE_le (n : Nat) : (completeGraph n).numE ≤ n * n := by
  dsimp only [completeGraph, completeEdgeList]
  have hrow : ∀ u : Fin n, (((List.finRange n).filter fun v => decide (u.val < v.val)).map
      fun v => (u, v)).length ≤ n := fun u => by
    rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_finRange])
  suffices ∀ us : List (Fin n),
      (us.flatMap fun u => ((List.finRange n).filter fun v => decide (u.val < v.val)).map
        fun v => (u, v)).length ≤ us.length * n by
    have h := this (List.finRange n); rwa [List.length_finRange] at h
  intro us
  induction us with
  | nil => simp
  | cons u us ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have := hrow u; omega

private theorem completeGraph_deg_le (n : Nat) (v : Fin (completeGraph n).numV) :
    (incEdges (completeGraph n) v).length ≤ n := by
  have hmap_nodup : ((incEdges (completeGraph n) v).map fun e =>
      if ((completeGraph n).endpoints e).1 = v then ((completeGraph n).endpoints e).2
      else ((completeGraph n).endpoints e).1).Nodup := by
    have hnd_e : (incEdges (completeGraph n) v).Nodup := (List.nodup_finRange _).filter _
    have hnd_list : (completeEdgeList n).Nodup := by
      dsimp only [completeEdgeList]
      rw [List.nodup_flatMap]
      refine ⟨fun u _ => ((List.nodup_finRange n).filter _).map (fun x y h => (Prod.mk.inj h).2), ?_⟩
      refine (List.nodup_finRange n).imp fun {u₁ u₂} hne => ?_
      intro p hp1 hp2
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp1
      obtain ⟨_, _, h2⟩ := List.mem_map.mp hp2
      exact hne (Prod.mk.inj h2).1.symm
    have hget_inj : ∀ e₁ e₂ : Fin (completeGraph n).numE,
        (completeGraph n).endpoints e₁ = (completeGraph n).endpoints e₂ → e₁ = e₂ := by
      intro e₁ e₂ h
      dsimp only [completeGraph] at h
      exact (List.nodup_iff_injective_get.mp hnd_list) h
    have hord : ∀ e : Fin (completeGraph n).numE,
        ((completeGraph n).endpoints e).1.val < ((completeGraph n).endpoints e).2.val := fun e => by
      have hm : (completeEdgeList n).get e ∈ completeEdgeList n := List.get_mem _ _
      have hall : ∀ p ∈ completeEdgeList n, p.1.val < p.2.val := by
        intro p hp
        dsimp only [completeEdgeList] at hp
        obtain ⟨u, _, hp2⟩ := List.mem_flatMap.mp hp
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp2
        exact of_decide_eq_true (List.mem_filter.mp hw).2
      exact hall _ hm
    rw [List.nodup_map_iff_inj_on hnd_e]
    intro e₁ he₁ e₂ he₂ heq
    have hc1 := of_decide_eq_true (List.mem_filter.mp he₁).2
    have hc2 := of_decide_eq_true (List.mem_filter.mp he₂).2
    have hlt1 := hord e₁; have hlt2 := hord e₂
    apply hget_inj
    by_cases h1 : ((completeGraph n).endpoints e₁).1 = v <;>
    by_cases h2 : ((completeGraph n).endpoints e₂).1 = v
    · simp only [h1, h2, ↓reduceIte] at heq
      exact Prod.ext (h1.trans h2.symm) heq
    · simp only [h1, h2, ↓reduceIte] at heq
      have h2' : ((completeGraph n).endpoints e₂).2 = v := by
        rcases Bool.or_eq_true _ _ |>.mp hc2 with ha | hb
        · exact False.elim (h2 (of_decide_eq_true ha))
        · exact of_decide_eq_true hb
      rw [h1] at hlt1; rw [← heq, h2'] at hlt2; omega
    · simp only [h1, h2, ↓reduceIte] at heq
      have h1' : ((completeGraph n).endpoints e₁).2 = v := by
        rcases Bool.or_eq_true _ _ |>.mp hc1 with ha | hb
        · exact False.elim (h1 (of_decide_eq_true ha))
        · exact of_decide_eq_true hb
      rw [h2] at hlt2; rw [heq, h1'] at hlt1; omega
    · simp only [h1, h2, ↓reduceIte] at heq
      have h1' : ((completeGraph n).endpoints e₁).2 = v := by
        rcases Bool.or_eq_true _ _ |>.mp hc1 with ha | hb
        · exact False.elim (h1 (of_decide_eq_true ha))
        · exact of_decide_eq_true hb
      have h2' : ((completeGraph n).endpoints e₂).2 = v := by
        rcases Bool.or_eq_true _ _ |>.mp hc2 with ha | hb
        · exact False.elim (h2 (of_decide_eq_true ha))
        · exact of_decide_eq_true hb
      exact Prod.ext heq (h1'.trans h2'.symm)
  have hle := nodup_length_le_of_subset _ (List.finRange (completeGraph n).numV) hmap_nodup
    (fun u _ => List.mem_finRange u)
  rw [List.length_map, List.length_finRange] at hle
  exact hle

/-- **Theorem (`sp_vs_cg_rank_separation`):**
Stabbing Planes depth is strictly and unboundedly smaller than Chvátal–Gomory (`CG`) rank
(and Cutting Planes division depth):
1. **General Expander Form:** On any `(r, 2 + p/q)`-edge-expander `G` of max degree `≤ D` with
   odd total charge, `CG`-rank exceeds `m` whenever `q * m < p * r`, whereas `SP` refutes it in
   depth `O(log |V| · log |E| + D)`.
2. **Concrete Unbounded-Ratio Separation on `completeGraph n`:** `completeGraph n` Tseitin has
   `CG`-rank `≥ (n / 2 - 2) * (n / 2) = Ω(n ^ 2)`, whereas `SP` refutes it in depth
   `≤ (Nat.log 2 (n + 1) + 2) * (Nat.log 2 (2 * n * n + 1) + 1) + n = O(n)`; hence for every
   multiplicative gap `C : Nat`, there exists `n ≥ 6` and an `SP` refutation `π_sp` with
   `C * spDepth π_sp < (n / 2 - 2) * (n / 2)`. -/
theorem sp_vs_cg_rank_separation :
    (∀ (G : TseitinGraph) (charge : Fin G.numV → Bool) (_hodd : totalCharge G charge = true)
      (D : Nat) (_hdeg : ∀ v, (incEdges G v).length ≤ D)
      {r p q m : Nat} (_hr : 1 ≤ r) (_hexp : EdgeExpander G r p q) (_hm : q * m < p * r),
      CGRankAtLeast (m + 1) (cnfToPolySystem (tseitinCNF G charge)) ∧
      (∀ π_cp : CPProof (tseitinCNF G charge), m < cpDivisionDepth π_cp) ∧
      ∃ π_sp : StabbingPlanesProof (tseitinCNF G charge),
        spDepth π_sp ≤ (Nat.log 2 (G.numV + 1) + 2) * (Nat.log 2 (2 * G.numE + 1) + 1) + D) ∧
    (∀ C : Nat, ∃ n : Nat, 6 ≤ n ∧
      CGRankAtLeast ((n / 2 - 2) * (n / 2))
        (cnfToPolySystem (tseitinCNF (completeGraph n) (completeOddCharge n))) ∧
      (∀ π_cp : CPProof (tseitinCNF (completeGraph n) (completeOddCharge n)),
        (n / 2 - 2) * (n / 2) ≤ cpDivisionDepth π_cp) ∧
      ∃ π_sp : StabbingPlanesProof (tseitinCNF (completeGraph n) (completeOddCharge n)),
        C * spDepth π_sp < (n / 2 - 2) * (n / 2)) := by
  constructor
  · intro G charge hodd D hdeg r p q m hr hexp hm
    obtain ⟨_, hcg, hcp⟩ := tseitin_cgRank_ge_expansion G charge hr hexp hm
    obtain ⟨π_sp, hdp, _, _, _⟩ := sp_refutes_tseitin_quasipoly G charge hodd D hdeg
    exact ⟨hcg, hcp, ⟨π_sp, hdp⟩⟩
  · intro C
    obtain ⟨t, ht2, hbeat⟩ := exp_dominates_poly 2 (C * 100 + 20)
    let n := 2 ^ (t + 4)
    have hn6 : 6 ≤ n := by
      have : 2 ^ 6 ≤ 2 ^ (t + 4) := Nat.pow_le_pow_right (by decide) (by omega)
      dsimp only [n]; omega
    obtain ⟨_, hcg, hcp⟩ := completeGraphTseitin_cgRank_lower_bound hn6
    obtain ⟨π_sp, hdp, _, _, _⟩ := sp_refutes_tseitin_quasipoly (completeGraph n)
      (completeOddCharge n) (completeOddCharge_total (by omega)) n (completeGraph_deg_le n)
    refine ⟨n, hn6, hcg, hcp, π_sp, ?_⟩
    have hE_le : (completeGraph n).numE ≤ n * n := completeGraph_numE_le n
    have hlogV : Nat.log 2 (n + 1) + 2 ≤ t + 7 := by
      have hlt : n + 1 ≤ 2 ^ (t + 5) := by
        dsimp only [n]
        have h2 : 2 ^ (t + 5) = 2 ^ (t + 4) + 2 ^ (t + 4) := by
          rw [show t + 5 = (t + 4) + 1 by omega, Nat.pow_succ, Nat.mul_two]
        have : 1 ≤ 2 ^ (t + 4) := Nat.one_le_two_pow; omega
      have h1 := Nat.log_mono_right (b := 2) hlt
      rw [Nat.log_pow (by decide : 1 < 2)] at h1; omega
    have hlogE : Nat.log 2 (2 * (completeGraph n).numE + 1) + 1 ≤ 2 * t + 11 := by
      have hsq : n * n = 2 ^ (2 * t + 8) := by
        dsimp only [n]; rw [← Nat.pow_add]; congr 1; omega
      have hle : 2 * (completeGraph n).numE + 1 ≤ 2 ^ (2 * t + 10) := by
        have hpos : 1 ≤ 2 ^ (2 * t + 8) := Nat.one_le_two_pow
        have h4 : 2 ^ (2 * t + 10) = 4 * 2 ^ (2 * t + 8) := by
          have : 4 = 2 ^ 2 := rfl; rw [this, ← Nat.pow_add]; congr 1; omega
        omega
      have h1 := Nat.log_mono_right (b := 2) hle
      rw [Nat.log_pow (by decide : 1 < 2)] at h1; omega
    have hdp_le : spDepth π_sp ≤ (t + 7) * (2 * t + 11) + n := by
      have hmul := Nat.mul_le_mul hlogV hlogE
      have hV_eq : (completeGraph n).numV = n := rfl
      rw [hV_eq] at hdp; omega
    have hquad_le_n : (t + 7) * (2 * t + 11) ≤ n := by
      have h1 : (t + 7) * (2 * t + 11) ≤ 18 * (t + 2) ^ 2 := by
        have hsq : (t + 2) ^ 2 = t * t + 4 * t + 4 := by
          rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
        have hp : (t + 7) * (2 * t + 11) = 2 * (t * t) + 25 * t + 77 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
          have : t * (2 * t) = 2 * (t * t) := Nat.mul_left_comm t 2 t
          omega
        rw [hsq, hp]; omega
      have h2 : 18 * (t + 2) ^ 2 ≤ (C * 100 + 20) * (t + 2) ^ 2 :=
        Nat.mul_le_mul_right _ (by omega)
      have h3 : 2 ^ t ≤ n := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hdp_2n : spDepth π_sp ≤ 2 * n := by omega
    -- Now `n / 2 = 2 ^ (t + 3)` and `(n / 2 - 2) * (n / 2) ≥ n * 2 ^ (t + 1)`
    have hn_half : n / 2 = 2 ^ (t + 3) := by
      dsimp only [n]
      have h : 2 ^ (t + 4) = 2 ^ (t + 3) * 2 := Nat.pow_succ 2 (t + 3)
      rw [h, Nat.mul_div_cancel _ (by decide : 0 < 2)]
    have hcg_ge : n * 2 ^ (t + 1) ≤ (n / 2 - 2) * (n / 2) := by
      rw [hn_half]
      have hhalf_ge : 2 ^ (t + 2) ≤ 2 ^ (t + 3) - 2 := by
        have : 2 ^ (t + 3) = 2 * 2 ^ (t + 2) := by rw [Nat.pow_succ, Nat.mul_comm]
        have : 4 ≤ 2 ^ (t + 2) :=
          Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 2 ≤ t + 2 by omega)
        omega
      have hmul := Nat.mul_le_mul_right (2 ^ (t + 3)) hhalf_ge
      have heq : 2 ^ (t + 2) * 2 ^ (t + 3) = n * 2 ^ (t + 1) := by
        dsimp only [n]; rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
      rwa [heq] at hmul
    have hC_lt : 2 * C < 2 ^ (t + 1) := by
      have hge4 : 1 ≤ (t + 2) ^ 2 := Nat.pow_pos (show 0 < t + 2 by omega)
      have h1 : 2 * C < (C * 100 + 20) * (t + 2) ^ 2 := by
        have := Nat.le_mul_of_pos_right (C * 100 + 20) hge4; omega
      have h2 : 2 ^ t ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hstrict : C * spDepth π_sp < n * 2 ^ (t + 1) := by
      have h1 : C * spDepth π_sp ≤ (2 * C) * n := by
        have := Nat.mul_le_mul_left C hdp_2n
        calc C * spDepth π_sp ≤ C * (2 * n) := this
          _ = (2 * C) * n := by rw [← Nat.mul_assoc, Nat.mul_comm C 2]
      have h2 : (2 * C) * n < 2 ^ (t + 1) * n :=
        Nat.mul_lt_mul_of_pos_right hC_lt (by omega)
      rw [Nat.mul_comm (2 ^ (t + 1)) n] at h2
      omega
    omega

/-! ## Section 4: Grand Geometric Proof-Complexity Atlas (`stabbing_planes_grand_atlas`) -/

/-- **Master Theorem (`stabbing_planes_grand_atlas`):**
Unified geometric proof-complexity atlas synthesizing the complete Stabbing Planes (`SP`)
simulation hierarchy, unconditional separations, short balanced refutations of `PHP_n` and
`Tseitin`, real communication extraction, split-monotone `Clique–Coloring` lower bounds,
unconditional tight `n - 1` depth lower bounds, and unbounded `SP`-depth vs `CG`-rank separation:

1. `DAG-CP ≤_p SP` and `DAGRes ≤_p SP` (`sp_p_simulates_dagCP`, `sp_p_simulates_dagRes`),
2. Exact polynomial equivalence `SP ≡_p Tree-Like R(CP)` (`sp_equiv_treeRCP`),
3. `Unary-SP ≤_p TC⁰-Frege` (`d ≥ 1`) and `Unary-SP ≤_p Frege` (`tc0Frege_p_simulates_unarySP`,
   `frege_p_simulates_unarySP`) — while arbitrary-weight `SP` vs `TC⁰`-Frege remains open,
4. Unconditional strict separations `TreeRes ⊊_p SP` and `DAGRes ⊊_p SP` (`DAGRes ≰_p Unary-SP`),
5. Short balanced `SP` refutations of `PHP_n` (`O(n ^ 3)` size, `O(log n)` depth), arbitrary
   odd-charged `Tseitin` (`2 ^ O(log^2 n)` size, `O(log^2 n)` depth), and bounded-cutwidth / cycle
   `Tseitin` (`O(n ^ 4)` size, `O(log n)` depth),
6. Real communication extraction (`sp_extracts_realProtocol` & `sp_extracts_clause_search_realProtocol`),
7. Exponential `2 ^ Ω(n ^ (1/8))` split-monotone `SP` lower bound on `Clique–Coloring`,
8. Unconditional exact `n - 1` `SP` depth & `2 ^ (n - 1)` leaf lower bound on `allCubeCNF n` and
   `unsatParityCNF n` (`n ≥ 2`), with matching depth-`(n - 1)` tightness, and
9. Unbounded superlinear separation of `SP` depth below `CG`-rank / `CP` division depth on
   `completeGraph n` Tseitin (`Ω(n ^ 2)` vs `O(n)`). -/
theorem stabbing_planes_grand_atlas :
    PSimulates spSystem cuttingPlanesSystem ∧
    (PSimulates spSystem treeRCPSystem ∧ PSimulates treeRCPSystem spSystem) ∧
    (∀ d : Nat, 1 ≤ d → PSimulates (tc0PKFregeSystem d) unarySPSystem) ∧
    PSimulates pkFregeSystem unarySPSystem ∧
    (PSimulates spSystem treeResSystem ∧ ¬ PSimulates treeResSystem spSystem) ∧
    (PSimulates spSystem dagResSystem ∧ ¬ PSimulates dagResSystem spSystem ∧
      ¬ PSimulates dagResSystem unarySPSystem) ∧
    (∀ n : Nat, ∃ π : StabbingPlanesProof (phpCNF n),
      spSize π ≤ 2 * (n + 1) ^ 3 ∧ spProofSize π ≤ 16 * (n + 1) ^ 4 ∧
      spDepth π ≤ 3 * Nat.log 2 (n + 1) + 5) ∧
    (∀ (n : Nat) (hn : 3 ≤ n),
      ∃ π : StabbingPlanesProof (tseitinCNF (cycleGraph n hn) (cycleOddCharge n hn)),
        spDepth π ≤ 4 * Nat.log 2 (n + 1) + 6 ∧ spSize π ≤ 128 * (n + 1) ^ 4) ∧
    (∀ {t n : Nat} (_ht : 2 ≤ t) (_hn : 2048 * t ^ 8 ≤ n)
      (π : StabbingPlanesProof (cliqueColoringSplitCNF n (t ^ 2 + 1)).toCNF),
      IsSplitSeparatedTree ((t ^ 2 + 1) * n) (n * ((t ^ 2 + 1) - 1)) (n * n) π.tree →
      2 ^ t ≤ 4 * spProofSize π) ∧
    (∀ {n : Nat} (_hn : 2 ≤ n),
      (∀ π : StabbingPlanesProof (allCubeCNF n),
        2 ^ (n - 1) ≤ spLeaves π ∧ 2 ^ n - 1 ≤ spSize π ∧ n - 1 ≤ spDepth π) ∧
      (∃ π : StabbingPlanesProof (allCubeCNF n),
        spDepth π = n - 1 ∧ spLeaves π = 2 ^ (n - 1))) ∧
    (∀ C : Nat, ∃ n : Nat, 6 ≤ n ∧
      CGRankAtLeast ((n / 2 - 2) * (n / 2))
        (cnfToPolySystem (tseitinCNF (completeGraph n) (completeOddCharge n))) ∧
      ∃ π_sp : StabbingPlanesProof (tseitinCNF (completeGraph n) (completeOddCharge n)),
        C * spDepth π_sp < (n / 2 - 2) * (n / 2)) := by
  refine ⟨sp_p_simulates_dagCP, sp_equiv_treeRCP, fun d hd => tc0Frege_p_simulates_unarySP hd,
    frege_p_simulates_unarySP, treeRes_strictly_p_dominated_by_sp,
    dagRes_strictly_p_dominated_by_sp, sp_refutes_php_poly, sp_refutes_cycle_tseitin_poly,
    fun ht hn π hsep => sp_split_clique_coloring_lb ht hn π hsep,
    fun hn => ⟨sp_allCube_exp_size_and_depth_lb hn, sp_allCube_depth_tight hn⟩,
    fun C => ?_⟩
  obtain ⟨n, hn6, hcg, _, π_sp, hlt⟩ := sp_vs_cg_rank_separation.2 C
  exact ⟨n, hn6, hcg, π_sp, hlt⟩

end PNP.StabbingPlanes
