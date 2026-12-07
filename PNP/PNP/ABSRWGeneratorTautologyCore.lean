/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.Card
import PNP.ABSRWBoundaryExpansion
import PNP.BoundaryExpanderKCNFCore
import PNP.AlgebraicProofCore

/-!
# ABSRW Nisan–Wigderson Generator Tautology Core (`tauCNF` & `tauPolySys`)

Formalizes the bipartite Nisan–Wigderson generator graphs, propositional CNF encodings `tauCNF`,
polynomial-system encodings `tauPolySys`, unique-neighbor boundary expansion, predicate sensitivity
and `k`-immunity/resilience, and local consistency (peeling) theorems from Alekhnovich, Ben-Sasson,
Razborov, and Wigderson (*FOCS* 2000; *SIAM J. Comput.* 2004).

## Main Components

1. **Bipartite Generator Graphs (`BipartiteGenGraph m n d`, `Section 1`):**
   - Represents a `d`-regular bipartite design graph mapping `n` seed bits to `m` output bits,
     where each output `i : Fin m` depends on `d` distinct seed coordinates `G.nbr i : Fin d → Fin n`.
   - Connects bijectively with exact-weight `F2Matrix m n` (`toF2Matrix`, `ofExactRowWeightMatrix`)
     and instantiates `explicitNWGenGraph n hn : BipartiteGenGraph (2 * n) n 8` from
     `explicitExpanderMat n`.
   - Defines `nwRowEval`, `nwEval`, `InNWRange`, and proves pigeonhole non-surjectivity
     (`exists_nonOutput_of_lt`) whenever `n < m`.

2. **CNF & Polynomial-System Generator Tautologies (`tauCNF`, `tauPolySys`, `Section 2`):**
   - Expands each local constraint `f_i(x|_{N(i)}) = b_i` into `≤ 2 ^ d` duplicate-free width-`d`
     forbidding clauses (`tauRowClauses`, `tauCNF`), proving exact Boolean semantics
     (`tauCNF_eval_iff`, `tauCNF_unsat_iff`) and size/width bounds.
   - Defines the polynomial-system encoding `tauPolySys F G f b` over any commutative ring `F`
     (together with the direct multilinear indicator polynomial `localEqPoly F G f b i`), proving
     exact Boolean vanishing (`tauPolySys_zero_iff`, `tauPolySys_no_bool_sol_iff`) and degree
     bound `≤ d` (`tauPolySys_deg_le`).

3. **Boundary Expansion, Sensitivity, & `k`-Immune Predicates (`Section 3`):**
   - Defines `uniqueBoundary`, `HasBoundaryExpansion G r c`, `IsSensitiveAt`, `IsFullSensitive`,
     and `IsKImmunePred` (non-constancy under any partial restriction fixing `< k` inputs).
   - Instantiates `xorPred d` (`d`-ary XOR: full-sensitive and `d`-immune) and the non-linear
     resilient predicate family `xorAndPred d hd` (`v 0 ⊕ (v 1 ∧ v 2) ⊕ ⨁_{j ≥ 3} v j`, including
     `xorAnd3Pred` = `x₀ ⊕ (x₁ ∧ x₂)`), proving `(d - 1)`-immunity and non-`𝔽₂`-affinity.

4. **Local Satisfiability & Existential Consistency Strategy (`Section 4`):**
   - Proves `tauCNF_locally_sat_of_expansion`: under `(r, 1)`-boundary expansion and full-sensitive
     predicates, every subsystem `I ⊆ Fin m` of size `≤ r` is satisfiable via Hall-type peeling of
     unique neighbors.
   - Proves `tauCNF_locally_sat_of_kImmune_expansion`: under `(r, c)`-boundary expansion and
     `k`-immune predicates with `d < c + k`, every `≤ r`-row subsystem is satisfiable by peeling a
     row with at least `c > d - k` unique neighbors.
   - Packages both into an explicit `r`-consistency strategy (`LocalConsistencyStrategy`).

## References

- Michael Alekhnovich, Eli Ben-Sasson, Alexander A. Razborov, and Avi Wigderson (2004),
  *"Pseudorandom generators in propositional proof complexity"*, SIAM J. Comput. 34(1):67–88,
  `doi:10.1137/s0097539701389944` (preliminary version in *FOCS* 2000, pp. 43–53,
  `doi:10.1109/sfcs.2000.892064`).
-/

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ABSRWGeneratorTautologyCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.ExtendedFregeTFNPWitnessing (F2Matrix f2Dot f2MatVec)
open PNP.AC02FregeWRPBarrier (rowSupport)
open PNP.ABSRWGenerator hiding Word
open PNP.BoundaryExpanderKCNFCore
open PNP.AlgebraicProofCore

/-! ## Section 1: Bipartite Generator Graphs and Nisan–Wigderson Evaluation -/

/-- A `d`-regular bipartite generator graph mapping `n` seed bits (`Fin n`) to `m` output bits
(`Fin m`), where each output `i : Fin m` depends on `d` distinct seed inputs `nbr i pos`. -/
structure BipartiteGenGraph (m n d : Nat) where
  -- Ordered `d`-tuple of seed variable indices feeding output `i`.
  nbr : Fin m → Fin d → Fin n
  -- The `d` seed inputs feeding each output `i` are pairwise distinct.
  nbr_inj : ∀ i : Fin m, Function.Injective (nbr i)

/-- The incidence matrix `F2Matrix m n` of a `BipartiteGenGraph m n d`: entry `(i, j)` is `true`
iff seed `j` appears among the `d` neighbors of output `i`. -/
def BipartiteGenGraph.toF2Matrix {m n d : Nat} (G : BipartiteGenGraph m n d) : F2Matrix m n :=
  fun i j => decide (∃ pos : Fin d, G.nbr i pos = j)

/-- Exact membership characterization for `G.toF2Matrix i j = true`. -/
@[simp] theorem BipartiteGenGraph.toF2Matrix_eq_true_iff {m n d : Nat}
    (G : BipartiteGenGraph m n d) (i : Fin m) (j : Fin n) :
    G.toF2Matrix i j = true ↔ ∃ pos : Fin d, G.nbr i pos = j := by
  simp [BipartiteGenGraph.toF2Matrix]

/-- The list of `d` distinct seed neighbors of output `i` in `G`. -/
def BipartiteGenGraph.nbrList {m n d : Nat} (G : BipartiteGenGraph m n d) (i : Fin m) :
    List (Fin n) :=
  (List.finRange d).map (G.nbr i)

/-- `G.nbrList i` has length `d`. -/
@[simp] theorem BipartiteGenGraph.nbrList_length {m n d : Nat}
    (G : BipartiteGenGraph m n d) (i : Fin m) :
    (G.nbrList i).length = d := by
  simp [BipartiteGenGraph.nbrList]

/-- `G.nbrList i` is duplicate-free by injectivity of `G.nbr i`. -/
theorem BipartiteGenGraph.nbrList_nodup {m n d : Nat}
    (G : BipartiteGenGraph m n d) (i : Fin m) :
    (G.nbrList i).Nodup :=
  (List.nodup_finRange d).map (G.nbr_inj i)

/-- Membership in `G.nbrList i` coincides with `G.toF2Matrix i j = true`. -/
@[simp] theorem BipartiteGenGraph.mem_nbrList_iff {m n d : Nat}
    (G : BipartiteGenGraph m n d) (i : Fin m) (j : Fin n) :
    j ∈ G.nbrList i ↔ G.toF2Matrix i j = true := by
  simp [BipartiteGenGraph.nbrList, BipartiteGenGraph.toF2Matrix]

/-- Every row of `G.toF2Matrix` has exact Hamming weight `d`. -/
theorem BipartiteGenGraph.toF2Matrix_hasExactRowWeight {m n d : Nat}
    (G : BipartiteGenGraph m n d) :
    HasExactRowWeight G.toF2Matrix d := by
  intro i
  have h1 : (rowSupport G.toF2Matrix i).length ≤ (G.nbrList i).length :=
    PNP.PigeonholeTreeResolution.nodup_length_le_of_subset _ _
      (rowSupport_nodup G.toF2Matrix i)
      (fun j hj => (G.mem_nbrList_iff i j).mpr ((mem_rowSupport_iff G.toF2Matrix i j).mp hj))
  have h2 : (G.nbrList i).length ≤ (rowSupport G.toF2Matrix i).length :=
    PNP.PigeonholeTreeResolution.nodup_length_le_of_subset _ _
      (G.nbrList_nodup i)
      (fun j hj => (mem_rowSupport_iff G.toF2Matrix i j).mpr ((G.mem_nbrList_iff i j).mp hj))
  rw [G.nbrList_length i] at h1 h2
  omega

/-- Every row of `G.toF2Matrix` has bounded weight `≤ d`. -/
theorem BipartiteGenGraph.toF2Matrix_hasBoundedRowWeight {m n d : Nat}
    (G : BipartiteGenGraph m n d) :
    HasBoundedRowWeight G.toF2Matrix d := fun i =>
  Nat.le_of_eq (G.toF2Matrix_hasExactRowWeight i)

/-- Construct a `BipartiteGenGraph m n d` from any `F2Matrix m n` of exact row weight `d`. -/
def ofExactRowWeightMatrix {m n d : Nat} (A : F2Matrix m n) (hwt : HasExactRowWeight A d) :
    BipartiteGenGraph m n d where
  nbr i pos := (rowSupport A i).get ⟨pos.val, by rw [hwt i]; exact pos.isLt⟩
  nbr_inj i := by
    intro p₁ p₂ heq
    have hnd := rowSupport_nodup A i
    have hval := (List.Nodup.getElem_inj_iff hnd).mp (by simpa using heq)
    exact Fin.ext hval

/-- Round-trip: converting an exact-weight matrix `A` to a `BipartiteGenGraph` and back recovers
`A` identically. -/
@[simp] theorem ofExactRowWeightMatrix_toF2Matrix {m n d : Nat} (A : F2Matrix m n)
    (hwt : HasExactRowWeight A d) :
    (ofExactRowWeightMatrix A hwt).toF2Matrix = A := by
  funext i j
  apply Bool.eq_iff_iff.mpr
  rw [BipartiteGenGraph.toF2Matrix_eq_true_iff, ← mem_rowSupport_iff A i j]
  constructor
  · rintro ⟨pos, rfl⟩
    exact List.get_mem _ _
  · intro hj
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hj
    exact ⟨⟨k, by rw [← hwt i]; exact hk⟩, by simpa [ofExactRowWeightMatrix] using hget⟩

/-- Explicit constant-degree (`d = 8`) stretching (`m = 2 * n`) bipartite NW generator graph
built from the choice-free boundary-expanding matrix `explicitExpanderMat n` for `8 ≤ n`. -/
def explicitNWGenGraph (n : Nat) (hn : 8 ≤ n) : BipartiteGenGraph (2 * n) n 8 :=
  ofExactRowWeightMatrix (explicitExpanderMat n) (explicitExpanderMat_exactRowWeight n hn)

/-- The incidence matrix of `explicitNWGenGraph n hn` is `explicitExpanderMat n`. -/
@[simp] theorem explicitNWGenGraph_toF2Matrix (n : Nat) (hn : 8 ≤ n) :
    (explicitNWGenGraph n hn).toF2Matrix = explicitExpanderMat n :=
  ofExactRowWeightMatrix_toF2Matrix (explicitExpanderMat n)
    (explicitExpanderMat_exactRowWeight n hn)

/-- Evaluate the `i`-th output bit of the Nisan–Wigderson generator `(G, f)` on seed `x`. -/
def nwRowEval {m n d : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (x : Fin n → Bool) (i : Fin m) : Bool :=
  f i (fun pos => x (G.nbr i pos))

/-- Evaluate the full `m`-bit Nisan–Wigderson generator `NW_{G, f} : {0, 1}^n → {0, 1}^m`. -/
def nwEval {m n d : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (x : Fin n → Bool) : Fin m → Bool :=
  nwRowEval G f x

/-- Membership of a target string `b : Fin m → Bool` in the range of `NW_{G, f}`. -/
def InNWRange {m n d : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) : Prop :=
  ∃ x : Fin n → Bool, nwEval G f x = b

/-- **Pigeonhole Non-Surjectivity (`exists_nonOutput_of_lt`):**
whenever `n < m`, any generator `NW_{G, f} : {0, 1}^n → {0, 1}^m` misses at least one target string
`b ∉ range(NW_{G, f})`. -/
theorem exists_nonOutput_of_lt {m n d : Nat} (hnm : n < m)
    (G : BipartiteGenGraph m n d) (f : Fin m → (Fin d → Bool) → Bool) :
    ∃ b : Fin m → Bool, ¬ InNWRange G f b := by
  by_contra hall
  push Not at hall
  have hsurj : Function.Surjective (nwEval G f) := fun b => hall b
  have hle : Fintype.card (Fin m → Bool) ≤ Fintype.card (Fin n → Bool) :=
    Fintype.card_le_of_surjective (nwEval G f) hsurj
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
  have hlt : 2 ^ n < 2 ^ m := Nat.pow_lt_pow_right (by decide : 1 < 2) hnm
  omega

/-! ## Section 2: Generator Tautology CNF (`tauCNF`) and Polynomial System (`tauPolySys`) -/

/-- Canonical duplicate-free enumeration of all `2 ^ d` Boolean tuples `Fin d → Bool`. -/
def allBoolTuples : (d : Nat) → List (Fin d → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | d + 1 =>
      (allBoolTuples d).map (fun v => Fin.cons false v) ++
      (allBoolTuples d).map (fun v => Fin.cons true v)

/-- `allBoolTuples d` has length `2 ^ d`. -/
@[simp] theorem allBoolTuples_length : ∀ d : Nat, (allBoolTuples d).length = 2 ^ d
  | 0 => rfl
  | d + 1 => by
      simp only [allBoolTuples, List.length_append, List.length_map, allBoolTuples_length d]
      rw [Nat.pow_succ]
      omega

/-- Every Boolean tuple `v : Fin d → Bool` belongs to `allBoolTuples d`. -/
theorem mem_allBoolTuples : ∀ {d : Nat} (v : Fin d → Bool), v ∈ allBoolTuples d
  | 0, v => by
      simp only [allBoolTuples, List.mem_singleton]
      funext i; exact Fin.elim0 i
  | d + 1, v => by
      have hdecomp : v = Fin.cons (v 0) (fun i : Fin d => v i.succ) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;> rfl
      rw [hdecomp]
      dsimp only [allBoolTuples]
      cases hv0 : v 0 with
      | false =>
          exact List.mem_append_left _ (List.mem_map.mpr ⟨_, mem_allBoolTuples _, rfl⟩)
      | true =>
          exact List.mem_append_right _ (List.mem_map.mpr ⟨_, mem_allBoolTuples _, rfl⟩)

/-- `allBoolTuples d` is duplicate-free. -/
theorem allBoolTuples_nodup : ∀ d : Nat, (allBoolTuples d).Nodup
  | 0 => List.nodup_singleton _
  | d + 1 => by
      dsimp only [allBoolTuples]
      have hnd := allBoolTuples_nodup d
      have hinj : ∀ b : Bool,
          Function.Injective (fun v : Fin d → Bool => (Fin.cons b v : Fin (d + 1) → Bool)) := by
        intro b v₁ v₂ h
        funext i
        have := congrFun h i.succ
        simpa using this
      rw [List.nodup_append]
      refine ⟨hnd.map (hinj false), hnd.map (hinj true), ?_⟩
      intro u₁ hu₁ u₂ hu₂ heq
      obtain ⟨v₁, _, rfl⟩ := List.mem_map.mp hu₁
      obtain ⟨v₂, _, rfl⟩ := List.mem_map.mp hu₂
      have h0 := congrFun heq 0
      simp at h0

/-- The width-`d` clause forbidding the local input tuple `v : Fin d → Bool` on the `d` seed
variables `nbr : Fin d → Fin n`: satisfied by `x` iff `(fun pos => x (nbr pos)) ≠ v`. -/
def forbidLocalClause {n d : Nat} (nbr : Fin d → Fin n) (v : Fin d → Bool) : Clause n :=
  (List.finRange d).map fun pos => ⟨nbr pos, !(v pos)⟩

/-- `forbidLocalClause nbr v` has length `d`. -/
@[simp] theorem forbidLocalClause_length {n d : Nat} (nbr : Fin d → Fin n) (v : Fin d → Bool) :
    (forbidLocalClause nbr v).length = d := by
  simp [forbidLocalClause]

/-- `forbidLocalClause nbr v` is duplicate-free whenever `nbr` is injective. -/
theorem forbidLocalClause_nodup {n d : Nat} {nbr : Fin d → Fin n}
    (hinj : Function.Injective nbr) (v : Fin d → Bool) :
    (forbidLocalClause nbr v).Nodup := by
  dsimp only [forbidLocalClause]
  refine (List.nodup_finRange d).map ?_
  intro p₁ p₂ heq
  exact hinj (congrArg Lit.var heq)

/-- Exact evaluation of `forbidLocalClause nbr v`: evaluates to `true` iff `x ∘ nbr ≠ v`. -/
theorem forbidLocalClause_eval_iff {n d : Nat} (nbr : Fin d → Fin n) (v : Fin d → Bool)
    (x : Assignment n) :
    Clause.eval (forbidLocalClause nbr v) x = true ↔ (fun pos => x (nbr pos)) ≠ v := by
  rw [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l, hl, hle⟩ heq
    obtain ⟨pos, _, rfl⟩ := List.mem_map.mp hl
    have hxpos : x (nbr pos) = v pos := congrFun heq pos
    simp only [Lit.eval, hxpos] at hle
    cases hvp : v pos <;> simp [hvp] at hle
  · intro hne
    have hex : ∃ pos : Fin d, x (nbr pos) ≠ v pos := by
      by_contra hall
      apply hne
      funext pos
      by_contra hdiff
      exact hall ⟨pos, hdiff⟩
    obtain ⟨pos, hpos⟩ := hex
    refine ⟨⟨nbr pos, !(v pos)⟩, List.mem_map.mpr ⟨pos, List.mem_finRange pos, rfl⟩, ?_⟩
    simp only [Lit.eval]
    cases hx : x (nbr pos) <;> cases hv : v pos <;> simp_all

/-- All forbidding clauses for output constraint `i`: one width-`d` clause for each local input
tuple `v : Fin d → Bool` with `f i v ≠ b i`. -/
def tauRowClauses {m n d : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) (i : Fin m) : CNF n :=
  ((allBoolTuples d).filter fun v => decide (f i v ≠ b i)).map (forbidLocalClause (G.nbr i))

/-- Number of clauses in `tauRowClauses G f b i` is at most `2 ^ d`. -/
theorem tauRowClauses_length_le {m n d : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) (i : Fin m) :
    (tauRowClauses G f b i).length ≤ 2 ^ d := by
  dsimp only [tauRowClauses]
  rw [List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

/-- Exact evaluation of `tauRowClauses G f b i`: satisfied by `x` iff `nwRowEval G f x i = b i`. -/
theorem tauRowClauses_eval_iff {m n d : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) (i : Fin m) (x : Assignment n) :
    CNF.eval (tauRowClauses G f b i) x = true ↔ nwRowEval G f x i = b i := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro hall
    by_contra hne
    let v : Fin d → Bool := fun pos => x (G.nbr i pos)
    have hmem : forbidLocalClause (G.nbr i) v ∈ tauRowClauses G f b i := by
      dsimp only [tauRowClauses]
      exact List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨mem_allBoolTuples v, decide_eq_true hne⟩, rfl⟩
    have hsat := (forbidLocalClause_eval_iff (G.nbr i) v x).mp (hall _ hmem)
    exact hsat rfl
  · intro heq c hc
    dsimp only [tauRowClauses] at hc
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
    have hne : f i v ≠ b i := of_decide_eq_true (List.mem_filter.mp hv).2
    rw [forbidLocalClause_eval_iff]
    intro hvx
    apply hne
    rw [← hvx]
    exact heq

/-- **Generator Tautology CNF (`tauCNF G f b`):**
propositional `d`-CNF encoding `∀ i : Fin m, f_i(x|_{N(i)}) = b_i`, unsatisfiable iff
`b ∉ range(NW_{G, f})`. -/
def tauCNF {m n d : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) : CNF n :=
  (List.finRange m).flatMap (tauRowClauses G f b)

/-- Total clause count of `tauCNF G f b` is at most `m * 2 ^ d`. -/
theorem tauCNF_length_le {m n d : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) :
    (tauCNF G f b).length ≤ m * 2 ^ d := by
  dsimp only [tauCNF]
  have hgen : ∀ (l : List (Fin m)),
      (l.flatMap (tauRowClauses G f b)).length ≤ l.length * 2 ^ d := by
    intro l
    induction l with
    | nil => simp
    | cons i is ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
        have hi := tauRowClauses_length_le G f b i
        omega
  simpa using hgen (List.finRange m)

/-- Every clause of `tauCNF G f b` is duplicate-free. -/
theorem tauCNF_nodup {m n d : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) :
    ∀ c ∈ tauCNF G f b, c.Nodup := by
  intro c hc
  obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hc
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hci
  exact forbidLocalClause_nodup (G.nbr_inj i) v

/-- Every clause of `tauCNF G f b` has exact length `d`. -/
theorem tauCNF_clause_len {m n d : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) :
    ∀ c ∈ tauCNF G f b, c.length = d := by
  intro c hc
  obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hc
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hci
  exact forbidLocalClause_length (G.nbr i) v

/-- The deduplicated clause width of `tauCNF G f b` is at most `d`. -/
theorem tauCNF_cnfWidth_le {m n d : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) :
    cnfWidth (tauCNF G f b) ≤ d := by
  have hfold : ∀ (cs : CNF n) (acc : Nat),
      acc ≤ d → (∀ c ∈ cs, c.length ≤ d) →
      cs.foldl (fun m c => max m (clauseWidth c)) acc ≤ d := by
    intro cs
    induction cs with
    | nil => intro acc hacc _; exact hacc
    | cons c cs ih =>
        intro acc hacc hall
        apply ih
        · have hc : clauseWidth c ≤ d :=
            Nat.le_trans (length_dedupLits_le c) (hall c (List.mem_cons_self ..))
          exact Nat.max_le.mpr ⟨hacc, hc⟩
        · intro c' hc'
          exact hall c' (List.mem_cons_of_mem c hc')
  exact hfold (tauCNF G f b) 0 (Nat.zero_le d)
    (fun c hc => Nat.le_of_eq (tauCNF_clause_len G f b c hc))

/-- Exact evaluation equivalence: `tauCNF G f b` is satisfied by `x` iff `nwEval G f x = b`. -/
theorem tauCNF_eval_iff {m n d : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) (x : Assignment n) :
    CNF.eval (tauCNF G f b) x = true ↔ nwEval G f x = b := by
  rw [CNF.eval_eq_true_iff]
  constructor
  · intro hall
    funext i
    exact (tauRowClauses_eval_iff G f b i x).mp
      ((CNF.eval_eq_true_iff _ x).mpr fun c hc =>
        hall c (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hc⟩))
  · intro heq c hc
    obtain ⟨i, _, hci⟩ := List.mem_flatMap.mp hc
    have hrow : CNF.eval (tauRowClauses G f b i) x = true :=
      (tauRowClauses_eval_iff G f b i x).mpr (congrFun heq i)
    exact (CNF.eval_eq_true_iff _ x).mp hrow c hci

/-- **Exact Unsatisfiability Criterion (`tauCNF_unsat_iff`):**
`tauCNF G f b` is unsatisfiable if and only if `b ∉ range(NW_{G, f})`. -/
theorem tauCNF_unsat_iff {m n d : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) :
    (tauCNF G f b).Unsatisfiable ↔ ¬ InNWRange G f b := by
  constructor
  · rintro hunsat ⟨x, hx⟩
    have htrue := (tauCNF_eval_iff G f b x).mpr hx
    have hfalse := hunsat x
    rw [htrue] at hfalse
    cases hfalse
  · intro hnot x
    cases hev : CNF.eval (tauCNF G f b) x with
    | false => rfl
    | true =>
        exact False.elim (hnot ⟨x, (tauCNF_eval_iff G f b x).mp hev⟩)

/-- **Polynomial-System Encoding (`tauPolySys F G f b`):**
algebraic clause-polynomial system over any commutative ring `F` corresponding to `tauCNF G f b`. -/
noncomputable def tauPolySys (F : Type) [CommRing F] {m n d : Nat}
    (G : BipartiteGenGraph m n d) (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) :
    List (MvPolynomial (Fin n) F) :=
  (tauCNF G f b).map (clausePoly F)

/-- Every polynomial in `tauPolySys F G f b` has total degree at most `d`. -/
theorem tauPolySys_deg_le (F : Type) [CommRing F] {m n d : Nat}
    (G : BipartiteGenGraph m n d) (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) :
    ∀ p ∈ tauPolySys F G f b, polyDeg p ≤ d := by
  intro p hp
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
  exact Nat.le_trans (polyDeg_clausePoly_le F c) (Nat.le_of_eq (tauCNF_clause_len G f b c hc))

/-- Exact Boolean vanishing of `tauPolySys F G f b`: over any nontrivial commutative ring `F`,
`boolAssign F x` annihilates every polynomial in `tauPolySys F G f b` iff `nwEval G f x = b`. -/
theorem tauPolySys_zero_iff (F : Type) [CommRing F] [Nontrivial F] {m n d : Nat}
    (G : BipartiteGenGraph m n d) (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool)
    (x : Fin n → Bool) :
    (∀ p ∈ tauPolySys F G f b, MvPolynomial.eval (boolAssign F x) p = 0) ↔
      nwEval G f x = b := by
  rw [← tauCNF_eval_iff G f b x, CNF.eval_eq_true_iff]
  constructor
  · intro hall c hc
    have h0 := hall (clausePoly F c) (List.mem_map.mpr ⟨c, hc, rfl⟩)
    rw [eval_clausePoly] at h0
    cases hce : c.eval x with
    | true => rfl
    | false =>
        simp [hce] at h0
  · intro hall p hp
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
    rw [eval_clausePoly, hall c hc]
    rfl

/-- `tauPolySys F G f b` has no Boolean solution iff `b ∉ range(NW_{G, f})`. -/
theorem tauPolySys_no_bool_sol_iff (F : Type) [CommRing F] [Nontrivial F] {m n d : Nat}
    (G : BipartiteGenGraph m n d) (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) :
    (∀ x : Fin n → Bool, ¬ ∀ p ∈ tauPolySys F G f b, MvPolynomial.eval (boolAssign F x) p = 0) ↔
      ¬ InNWRange G f b := by
  constructor
  · rintro hno ⟨x, hx⟩
    exact hno x ((tauPolySys_zero_iff F G f b x).mpr hx)
  · intro hnot x hall
    exact hnot ⟨x, (tauPolySys_zero_iff F G f b x).mp hall⟩

/-- Direct multilinear error-indicator polynomial `localEqPoly F G f b i`: the sum of clause
polynomials in `tauRowClauses G f b i`, vanishing on Boolean `x` iff `nwRowEval G f x i = b i`. -/
noncomputable def localEqPoly (F : Type) [CommRing F] {m n d : Nat}
    (G : BipartiteGenGraph m n d) (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool)
    (i : Fin m) : MvPolynomial (Fin n) F :=
  ((tauRowClauses G f b i).map (clausePoly F)).sum

/-- Degree of `localEqPoly F G f b i` is at most `d`. -/
theorem localEqPoly_deg_le (F : Type) [CommRing F] {m n d : Nat}
    (G : BipartiteGenGraph m n d) (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool)
    (i : Fin m) :
    polyDeg (localEqPoly F G f b i) ≤ d := by
  dsimp only [localEqPoly]
  have hgen : ∀ (cs : CNF n), (∀ c ∈ cs, c.length = d) →
      polyDeg (cs.map (clausePoly F)).sum ≤ d := by
    intro cs
    induction cs with
    | nil =>
        intro _
        simp only [List.map_nil, List.sum_nil]
        change MvPolynomial.totalDegree (0 : MvPolynomial (Fin n) F) ≤ d
        simp
    | cons c cs ih =>
        intro hall
        rw [List.map_cons, List.sum_cons]
        have hc : polyDeg (clausePoly F c) ≤ d :=
          Nat.le_trans (polyDeg_clausePoly_le F c) (Nat.le_of_eq (hall c (List.mem_cons_self ..)))
        have hcs := ih (fun c' hc' => hall c' (List.mem_cons_of_mem c hc'))
        exact Nat.le_trans (MvPolynomial.totalDegree_add _ _) (Nat.max_le.mpr ⟨hc, hcs⟩)
  exact hgen (tauRowClauses G f b i) fun c hc =>
    tauCNF_clause_len G f b c (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hc⟩)

/-- Exact Boolean evaluation of `localEqPoly F G f b i`: equals `0` when `nwRowEval G f x i = b i`
and `1` otherwise. -/
theorem localEqPoly_eval (F : Type) [CommRing F] {m n d : Nat}
    (G : BipartiteGenGraph m n d) (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool)
    (i : Fin m) (x : Fin n → Bool) :
    MvPolynomial.eval (boolAssign F x) (localEqPoly F G f b i) =
      if nwRowEval G f x i = b i then 0 else 1 := by
  let vx : Fin d → Bool := fun pos => x (G.nbr i pos)
  let L := (allBoolTuples d).filter fun v => decide (f i v ≠ b i)
  have hnd : L.Nodup := (allBoolTuples_nodup d).filter _
  have heval_sum : ∀ l : List (Fin d → Bool),
      MvPolynomial.eval (boolAssign F x)
        ((l.map fun v => clausePoly F (forbidLocalClause (G.nbr i) v)).sum) =
      (l.map fun v => if vx = v then (1 : F) else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons v vs ih =>
        rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, map_add, ih,
          eval_clausePoly]
        congr 1
        by_cases hveq : vx = v
        · have hcf : Clause.eval (forbidLocalClause (G.nbr i) v) x = false := by
            cases hce : Clause.eval (forbidLocalClause (G.nbr i) v) x with
            | false => rfl
            | true =>
                exact False.elim (((forbidLocalClause_eval_iff (G.nbr i) v x).mp hce) hveq)
          simp [hveq, hcf]
        · have hct : Clause.eval (forbidLocalClause (G.nbr i) v) x = true :=
            (forbidLocalClause_eval_iff (G.nbr i) v x).mpr hveq
          simp [hveq, hct]
  have hmap_eq : (tauRowClauses G f b i).map (clausePoly F) =
      L.map fun v => clausePoly F (forbidLocalClause (G.nbr i) v) := by
    dsimp only [tauRowClauses, L]
    rw [List.map_map]
    rfl
  dsimp only [localEqPoly]
  rw [hmap_eq, heval_sum]
  have hsum_ind : ∀ l : List (Fin d → Bool), l.Nodup →
      (l.map fun v => if vx = v then (1 : F) else 0).sum =
      if vx ∈ l then 1 else 0 := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons v vs ih =>
        intro hnd_l
        obtain ⟨hnotmem, hnd_vs⟩ := List.nodup_cons.mp hnd_l
        rw [List.map_cons, List.sum_cons, ih hnd_vs]
        by_cases heqv : vx = v
        · subst heqv
          simp [hnotmem]
        · simp [heqv]
  rw [hsum_ind L hnd]
  have hmem_iff : vx ∈ L ↔ nwRowEval G f x i ≠ b i := by
    dsimp only [L, vx, nwRowEval]
    simp [mem_allBoolTuples]
  by_cases hsat : nwRowEval G f x i = b i
  · have hnm : vx ∉ L := fun hm => (hmem_iff.mp hm) hsat
    simp [hsat, hnm]
  · have hm : vx ∈ L := hmem_iff.mpr hsat
    simp [hsat, hm]

/-! ## Section 3: Boundary Expansion, Sensitivity, and `k`-Immune Predicates -/

/-- The unique-neighbor boundary `∂₁(I)` of an output subset `I ⊆ Fin m` in `G`: seed variables
appearing in the neighborhood of exactly one output `i ∈ I`. -/
def uniqueBoundary {m n d : Nat} (G : BipartiteGenGraph m n d) (I : List (Fin m)) :
    List (Fin n) :=
  uniqueNeighbors G.toF2Matrix I

/-- **Unique-Neighbor / Boundary Expansion (`HasBoundaryExpansion G r c`):**
every duplicate-free subset `I ⊆ Fin m` of size `|I| ≤ r` has at least `c * |I|` unique-neighbor
seed variables in `∂₁(I)`. -/
def HasBoundaryExpansion {m n d : Nat} (G : BipartiteGenGraph m n d) (r c : Nat) : Prop :=
  IsBoundaryExpander G.toF2Matrix r c

/-- The explicit degree-`8` stretching generator graph `explicitNWGenGraph n hn` is an
`(n / 604, 2)`-boundary expander. -/
theorem explicitNWGenGraph_boundary_expansion (n : Nat) (hn : 8 ≤ n) :
    HasBoundaryExpansion (explicitNWGenGraph n hn) (n / 604) 2 := by
  dsimp only [HasBoundaryExpansion]
  rw [explicitNWGenGraph_toF2Matrix]
  exact explicitExpanderMat_boundary_expander n hn

/-- Predicate `f : (Fin d → Bool) → Bool` is `1`-sensitive at coordinate `pos`: flipping `pos`
always flips the value of `f`. -/
def IsSensitiveAt {d : Nat} (f : (Fin d → Bool) → Bool) (pos : Fin d) : Prop :=
  ∀ v : Fin d → Bool, f (Function.update v pos (!v pos)) = !f v

/-- Predicate `f : (Fin d → Bool) → Bool` is full-sensitive: flipping any single input coordinate
flips the output of `f`. -/
def IsFullSensitive {d : Nat} (f : (Fin d → Bool) → Bool) : Prop :=
  ∀ pos : Fin d, IsSensitiveAt f pos

/-- **`k`-Immunity / `(k - 1)`-Resilience of a Boolean Predicate (`IsKImmunePred f k`):**
for every subset of coordinates `S` with `S.card < k`, every partial assignment on `S`, and every
target bit `t : Bool`, there exists a full input `v : Fin d → Bool` agreeing with the partial
assignment on `S` such that `f v = t`. (Equivalently, no restriction fixing `< k` variables makes
`f` constant.) -/
def IsKImmunePred {d : Nat} (f : (Fin d → Bool) → Bool) (k : Nat) : Prop :=
  ∀ (S : Finset (Fin d)), S.card < k →
    ∀ (ρ : Fin d → Bool) (t : Bool),
      ∃ v : Fin d → Bool, (∀ p ∈ S, v p = ρ p) ∧ f v = t

/-- Monotonicity of `IsKImmunePred` in `k`. -/
theorem IsKImmunePred.mono {d k₁ k₂ : Nat} {f : (Fin d → Bool) → Bool}
    (hk : k₁ ≤ k₂) (hf : IsKImmunePred f k₂) :
    IsKImmunePred f k₁ :=
  fun S hS => hf S (Nat.lt_of_lt_of_le hS hk)

/-- Any full-sensitive predicate `f` on `d` inputs is `d`-immune (fixing any `< d` variables leaves
at least one sensitive variable free, which can be flipped to achieve either target bit). -/
theorem IsFullSensitive.toKImmunePred {d : Nat} {f : (Fin d → Bool) → Bool}
    (hf : IsFullSensitive f) : IsKImmunePred f d := by
  intro S hS ρ t
  have hex : ∃ pos : Fin d, pos ∉ S := by
    by_contra hall
    push Not at hall
    have hsub : Finset.univ ⊆ S := fun p _ => hall p
    have hcard : d ≤ S.card := by
      simpa using Finset.card_le_card hsub
    omega
  obtain ⟨pos, hpos⟩ := hex
  by_cases hmatch : f ρ = t
  · exact ⟨ρ, fun _ _ => rfl, hmatch⟩
  · refine ⟨Function.update ρ pos (!ρ pos), ?_, ?_⟩
    · intro p hp
      have hne : p ≠ pos := fun h => hpos (h ▸ hp)
      simp [Function.update, hne]
    · rw [hf pos ρ]
      cases hfr : f ρ <;> cases t <;> simp_all

/-- Canonical `d`-ary XOR (`MOD_2`) predicate `v ↦ ⨁_{p : Fin d} v p`. -/
def xorPred (d : Nat) (v : Fin d → Bool) : Bool :=
  (List.finRange d).foldl (fun acc p => xor acc (v p)) false

private theorem foldl_xor_init {α : Type} (g : α → Bool) :
    ∀ (l : List α) (init : Bool),
      l.foldl (fun acc a => xor acc (g a)) init =
        xor init (l.foldl (fun acc a => xor acc (g a)) false)
  | [], init => by simp
  | a :: as, init => by
      simp only [List.foldl_cons, Bool.false_xor]
      rw [foldl_xor_init g as (xor init (g a)), foldl_xor_init g as (g a), Bool.xor_assoc]

private theorem foldl_xor_congr {α : Type} (g₁ g₂ : α → Bool) :
    ∀ (l : List α), (∀ a ∈ l, g₁ a = g₂ a) →
      l.foldl (fun acc a => xor acc (g₁ a)) false =
        l.foldl (fun acc a => xor acc (g₂ a)) false
  | [], _ => rfl
  | a :: as, h => by
      simp only [List.foldl_cons, Bool.false_xor]
      rw [foldl_xor_init g₁ as, foldl_xor_init g₂ as,
        h a (List.mem_cons_self ..),
        foldl_xor_congr g₁ g₂ as (fun x hx => h x (List.mem_cons_of_mem a hx))]

private theorem foldl_xor_update_mem {d : Nat} :
    ∀ (l : List (Fin d)) (pos : Fin d),
      l.Nodup → pos ∈ l → ∀ (v : Fin d → Bool),
        l.foldl (fun acc p => xor acc (Function.update v pos (!v pos) p)) false =
          !(l.foldl (fun acc p => xor acc (v p)) false)
  | [], _, _, hmem, _ => by cases hmem
  | p :: ps, pos, hnd, hmem, v => by
      obtain ⟨hnotmem, hnd_ps⟩ := List.nodup_cons.mp hnd
      simp only [List.foldl_cons, Bool.false_xor]
      rw [foldl_xor_init (fun q => Function.update v pos (!v pos) q) ps,
          foldl_xor_init v ps]
      rcases List.mem_cons.mp hmem with rfl | hmem_ps
      · have heq_ps : ps.foldl (fun acc q => xor acc (Function.update v pos (!v pos) q)) false =
            ps.foldl (fun acc q => xor acc (v q)) false :=
          foldl_xor_congr _ _ ps fun q hq => by
            have hne : q ≠ pos := fun h => hnotmem (h ▸ hq)
            simp [Function.update, hne]
        rw [Function.update_self, heq_ps]
        cases v pos <;> cases ps.foldl (fun acc q => xor acc (v q)) false <;> rfl
      · have hne : p ≠ pos := fun h => hnotmem (h ▸ hmem_ps)
        rw [Function.update_of_ne hne, foldl_xor_update_mem ps pos hnd_ps hmem_ps v]
        cases v p <;> cases ps.foldl (fun acc q => xor acc (v q)) false <;> rfl

/-- `xorPred d` is full-sensitive: flipping any input bit flips `xorPred d`. -/
theorem xorPred_fullSensitive (d : Nat) : IsFullSensitive (xorPred d) := by
  intro pos v
  exact foldl_xor_update_mem (List.finRange d) pos (List.nodup_finRange d)
    (List.mem_finRange pos) v

/-- `xorPred d` is `d`-immune. -/
theorem xorPred_kImmune (d : Nat) : IsKImmunePred (xorPred d) d :=
  (xorPred_fullSensitive d).toKImmunePred

/-- Evaluation of `nwRowEval G (fun _ => xorPred d) x i` agrees with `f2MatVec G.toF2Matrix x i`. -/
theorem nwRowEval_xorPred_eq_f2MatVec {m n d : Nat} (G : BipartiteGenGraph m n d)
    (x : Fin n → Bool) (i : Fin m) :
    nwRowEval G (fun _ => xorPred d) x i = f2MatVec G.toF2Matrix x i := by
  have hfold_perm : ∀ {α : Type} (l₁ l₂ : List α) (g : α → Bool),
      l₁.Perm l₂ →
      l₁.foldl (fun acc a => xor acc (g a)) false =
        l₂.foldl (fun acc a => xor acc (g a)) false := by
    intro α l₁ l₂ g hp
    induction hp with
    | nil => rfl
    | cons a _ ih =>
        simp only [List.foldl_cons, Bool.false_xor]
        rw [foldl_xor_init g _ (g a), foldl_xor_init g _ (g a), ih]
    | swap a b l =>
        simp only [List.foldl_cons, Bool.false_xor]
        rw [foldl_xor_init g l (xor (g b) (g a)), foldl_xor_init g l (xor (g a) (g b)),
          Bool.xor_comm (g b) (g a)]
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hperm : (G.nbrList i).Perm (rowSupport G.toF2Matrix i) := by
    refine (List.perm_ext_iff_of_nodup (G.nbrList_nodup i)
      (rowSupport_nodup G.toF2Matrix i)).mpr ?_
    intro j
    rw [G.mem_nbrList_iff, mem_rowSupport_iff]
  have hmap_fold : ∀ (l : List (Fin d)),
      l.foldl (fun acc p => xor acc (x (G.nbr i p))) false =
        (l.map (G.nbr i)).foldl (fun acc j => xor acc (x j)) false := by
    intro l
    induction l with
    | nil => rfl
    | cons p ps ih =>
        simp only [List.map_cons, List.foldl_cons, Bool.false_xor]
        rw [foldl_xor_init (fun p => x (G.nbr i p)) ps, foldl_xor_init x (ps.map (G.nbr i)), ih]
  have hfilt : ∀ (l : List (Fin n)),
      (l.filter fun j => G.toF2Matrix i j).foldl (fun acc j => xor acc (x j)) false =
        l.foldl (fun acc j => xor acc (G.toF2Matrix i j && x j)) false := by
    intro l
    induction l with
    | nil => rfl
    | cons j js ih =>
        rw [List.filter_cons]
        cases hM : G.toF2Matrix i j with
        | false =>
            simp only [hM, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              List.foldl_cons, Bool.false_xor]
            exact ih
        | true =>
            simp only [hM, Bool.true_and, ↓reduceIte, List.foldl_cons, Bool.false_xor]
            rw [foldl_xor_init x _ (x j),
              foldl_xor_init (fun k => G.toF2Matrix i k && x k) js (x j), ih]
  dsimp only [nwRowEval, xorPred, f2MatVec, f2Dot]
  rw [hmap_fold (List.finRange d)]
  change (G.nbrList i).foldl (fun acc j => xor acc (x j)) false = _
  rw [hfold_perm _ _ x hperm]
  exact hfilt (List.finRange n)

/-- **Non-Linear Resilient Base Predicate (`xorAndPred d hd`):**
for `3 ≤ d`, computes `v 0 ⊕ (v 1 && v 2) ⊕ ⨁_{3 ≤ p < d} v p`, breaking `𝔽₂`-linearity while
retaining maximal non-linear immunity `k = d - 1` (resilient under fixing any `≤ d - 2` inputs). -/
def xorAndPred (d : Nat) (hd : 3 ≤ d) (v : Fin d → Bool) : Bool :=
  let tail := ((List.finRange d).filter fun p => decide (3 ≤ p.val)).foldl
    (fun acc p => xor acc (v p)) false
  xor (xor (v ⟨0, by omega⟩) (v ⟨1, by omega⟩ && v ⟨2, by omega⟩)) tail

/-- The canonical `3`-ary non-linear resilient predicate `x₀ ⊕ (x₁ ∧ x₂)`. -/
def xorAnd3Pred (v : Fin 3 → Bool) : Bool :=
  xorAndPred 3 (by decide) v

/-- `xorAnd3Pred v` simplifies directly to `xor (v 0) (v 1 && v 2)`. -/
@[simp] theorem xorAnd3Pred_eq (v : Fin 3 → Bool) :
    xorAnd3Pred v = xor (v ⟨0, by decide⟩) (v ⟨1, by decide⟩ && v ⟨2, by decide⟩) := by
  have hfilt : ((List.finRange 3).filter fun p : Fin 3 => decide (3 ≤ p.val)) = [] := by decide
  dsimp only [xorAnd3Pred, xorAndPred]
  rw [hfilt]
  simp

/-- Predicate `f` is `𝔽₂`-affine if `f v = c ⊕ ⨁_p (w p && v p)` for some constant `c` and mask `w`. -/
def IsF2AffinePred {d : Nat} (f : (Fin d → Bool) → Bool) : Prop :=
  ∃ (c : Bool) (w : Fin d → Bool), ∀ v : Fin d → Bool,
    f v = xor c ((List.finRange d).foldl (fun acc p => xor acc (w p && v p)) false)

/-- `xorAndPred d hd` is NOT `𝔽₂`-affine (for every `3 ≤ d`). -/
theorem xorAndPred_not_f2_affine (d : Nat) (hd : 3 ≤ d) :
    ¬ IsF2AffinePred (xorAndPred d hd) := by
  rintro ⟨c, w, haff⟩
  -- Evaluate the discrete second derivative along coordinates `1` and `2` on the zero basepoint:
  -- an affine function satisfies `f(0) ⊕ f(e₁) ⊕ f(e₂) ⊕ f(e₁ + e₂) = false`, whereas `xorAndPred`
  -- gives `false ⊕ false ⊕ false ⊕ true = true`.
  let v0 : Fin d → Bool := fun _ => false
  let v1 : Fin d → Bool := fun p => decide (p.val = 1)
  let v2 : Fin d → Bool := fun p => decide (p.val = 2)
  let v12 : Fin d → Bool := fun p => decide (p.val = 1 ∨ p.val = 2)
  have htail_zero : ∀ v : Fin d → Bool, (∀ p : Fin d, 3 ≤ p.val → v p = false) →
      ((List.finRange d).filter fun p => decide (3 ≤ p.val)).foldl
        (fun acc p => xor acc (v p)) false = false := by
    intro v hv
    have hgen : ∀ l : List (Fin d), (∀ p ∈ l, v p = false) →
        l.foldl (fun acc p => xor acc (v p)) false = false := by
      intro l
      induction l with
      | nil => intro _; rfl
      | cons p ps ih =>
          intro hall
          simp only [List.foldl_cons, hall p (List.mem_cons_self ..), Bool.xor_false]
          exact ih (fun q hq => hall q (List.mem_cons_of_mem p hq))
    exact hgen _ fun p hp => hv p (of_decide_eq_true (List.mem_filter.mp hp).2)
  have h0 : xorAndPred d hd v0 = false := by
    dsimp only [xorAndPred]
    rw [htail_zero v0 (fun _ _ => rfl)]
    simp [v0]
  have h1 : xorAndPred d hd v1 = false := by
    dsimp only [xorAndPred]
    rw [htail_zero v1 (fun p hp => by dsimp only [v1]; exact decide_eq_false (by omega))]
    simp [v1]
  have h2 : xorAndPred d hd v2 = false := by
    dsimp only [xorAndPred]
    rw [htail_zero v2 (fun p hp => by dsimp only [v2]; exact decide_eq_false (by omega))]
    simp [v2]
  have h12 : xorAndPred d hd v12 = true := by
    dsimp only [xorAndPred]
    rw [htail_zero v12 (fun p hp => by dsimp only [v12]; exact decide_eq_false (by omega))]
    simp [v12]
  -- For any linear functional `L(v) = ⨁_p (w p && v p)`, `L(v0) ⊕ L(v1) ⊕ L(v2) ⊕ L(v12) = false`.
  have hlin_cancel : ∀ l : List (Fin d),
      xor (xor (l.foldl (fun acc p => xor acc (w p && v0 p)) false)
               (l.foldl (fun acc p => xor acc (w p && v1 p)) false))
          (xor (l.foldl (fun acc p => xor acc (w p && v2 p)) false)
               (l.foldl (fun acc p => xor acc (w p && v12 p)) false)) = false := by
    intro l
    induction l with
    | nil => rfl
    | cons p ps ih =>
        simp only [List.foldl_cons, Bool.false_xor]
        rw [foldl_xor_init (fun q => w q && v0 q) ps,
            foldl_xor_init (fun q => w q && v1 q) ps,
            foldl_xor_init (fun q => w q && v2 q) ps,
            foldl_xor_init (fun q => w q && v12 q) ps]
        have hp_xor : xor (xor (w p && v0 p) (w p && v1 p))
            (xor (w p && v2 p) (w p && v12 p)) = false := by
          dsimp only [v0, v1, v2, v12]
          by_cases h1p : p.val = 1
          · simp [h1p]
          · by_cases h2p : p.val = 2
            · simp [h1p, h2p]
            · simp [h1p, h2p]
        have hxor8 : ∀ a0 a1 a2 a3 b0 b1 b2 b3 : Bool,
            xor (xor a0 a1) (xor a2 a3) = false →
            xor (xor b0 b1) (xor b2 b3) = false →
            xor (xor (xor a0 b0) (xor a1 b1)) (xor (xor a2 b2) (xor a3 b3)) = false := by decide
        exact hxor8 _ _ _ _ _ _ _ _ hp_xor ih
  have hcomb : xor (xor (xorAndPred d hd v0) (xorAndPred d hd v1))
      (xor (xorAndPred d hd v2) (xorAndPred d hd v12)) = true := by
    rw [h0, h1, h2, h12]; rfl
  rw [haff v0, haff v1, haff v2, haff v12] at hcomb
  have hcancel := hlin_cancel (List.finRange d)
  have hxor5 : ∀ c t0 t1 t2 t12 : Bool,
      xor (xor t0 t1) (xor t2 t12) = false →
      xor (xor (xor c t0) (xor c t1)) (xor (xor c t2) (xor c t12)) ≠ true := by decide
  exact hxor5 c _ _ _ _ hcancel hcomb

/-- `xorAnd3Pred` is NOT `𝔽₂`-affine. -/
theorem xorAnd3Pred_not_f2_affine : ¬ IsF2AffinePred xorAnd3Pred :=
  xorAndPred_not_f2_affine 3 (by decide)

/-- `xorAndPred d hd` is sensitive at coordinate `0` and at every coordinate `p` with `3 ≤ p.val`. -/
theorem xorAndPred_sensitive_linear {d : Nat} (hd : 3 ≤ d) (pos : Fin d)
    (hpos : pos.val = 0 ∨ 3 ≤ pos.val) :
    IsSensitiveAt (xorAndPred d hd) pos := by
  intro v
  let tailL := (List.finRange d).filter fun p => decide (3 ≤ p.val)
  rcases hpos with h0 | h3
  · have hpos0 : pos = ⟨0, by omega⟩ := Fin.ext h0
    rw [hpos0]
    have htail_eq : tailL.foldl
        (fun acc p => xor acc (Function.update v ⟨0, by omega⟩ (!v ⟨0, by omega⟩) p)) false =
        tailL.foldl (fun acc p => xor acc (v p)) false :=
      foldl_xor_congr _ _ tailL fun p hp => by
        have hp3 : 3 ≤ p.val := of_decide_eq_true (List.mem_filter.mp hp).2
        have hne : p ≠ ⟨0, by omega⟩ := fun h => by rw [h] at hp3; omega
        simp [Function.update, hne]
    have h1 : Function.update v ⟨0, by omega⟩ (!v ⟨0, by omega⟩) ⟨1, by omega⟩ = v ⟨1, by omega⟩ := by
      simp [Function.update]
    have h2 : Function.update v ⟨0, by omega⟩ (!v ⟨0, by omega⟩) ⟨2, by omega⟩ = v ⟨2, by omega⟩ := by
      simp [Function.update]
    dsimp only [xorAndPred]
    change xor (xor (Function.update v ⟨0, by omega⟩ (!v ⟨0, by omega⟩) ⟨0, by omega⟩)
        (Function.update v ⟨0, by omega⟩ (!v ⟨0, by omega⟩) ⟨1, by omega⟩ &&
         Function.update v ⟨0, by omega⟩ (!v ⟨0, by omega⟩) ⟨2, by omega⟩)) _ = _
    rw [Function.update_self, h1, h2, htail_eq]
    cases v ⟨0, by omega⟩ <;> cases (v ⟨1, by omega⟩ && v ⟨2, by omega⟩) <;>
      cases tailL.foldl (fun acc p => xor acc (v p)) false <;> rfl
  · have hmem : pos ∈ tailL :=
      List.mem_filter.mpr ⟨List.mem_finRange pos, decide_eq_true h3⟩
    have hnd : tailL.Nodup := (List.nodup_finRange d).filter _
    have htail_flip := foldl_xor_update_mem tailL pos hnd hmem v
    have hne0 : (⟨0, by omega⟩ : Fin d) ≠ pos := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have hne1 : (⟨1, by omega⟩ : Fin d) ≠ pos := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    have hne2 : (⟨2, by omega⟩ : Fin d) ≠ pos := fun h => by
      have := congrArg Fin.val h; dsimp at this; omega
    dsimp only [xorAndPred]
    change xor (xor (Function.update v pos (!v pos) ⟨0, by omega⟩)
        (Function.update v pos (!v pos) ⟨1, by omega⟩ &&
         Function.update v pos (!v pos) ⟨2, by omega⟩)) _ = _
    rw [Function.update_of_ne hne0, Function.update_of_ne hne1, Function.update_of_ne hne2,
      htail_flip]
    cases v ⟨0, by omega⟩ <;> cases (v ⟨1, by omega⟩ && v ⟨2, by omega⟩) <;>
      cases tailL.foldl (fun acc p => xor acc (v p)) false <;> rfl

/-- **`(d - 1)`-Immunity of `xorAndPred d hd` (`xorAndPred_kImmune`):**
fixing any `≤ d - 2` coordinates leaves `xorAndPred d hd` non-constant (both `false` and `true`
remain achievable on the remaining coordinates). -/
theorem xorAndPred_kImmune (d : Nat) (hd : 3 ≤ d) :
    IsKImmunePred (xorAndPred d hd) (d - 1) := by
  intro S hS ρ t
  -- Case 1: some linear coordinate (`0` or `≥ 3`) lies outside `S`.
  by_cases hlin : ∃ pos : Fin d, pos ∉ S ∧ (pos.val = 0 ∨ 3 ≤ pos.val)
  · obtain ⟨pos, hpos, hlinp⟩ := hlin
    by_cases hmatch : xorAndPred d hd ρ = t
    · exact ⟨ρ, fun _ _ => rfl, hmatch⟩
    · refine ⟨Function.update ρ pos (!ρ pos), ?_, ?_⟩
      · intro p hp
        have hne : p ≠ pos := fun h => hpos (h ▸ hp)
        simp [Function.update, hne]
      · rw [xorAndPred_sensitive_linear hd pos hlinp ρ]
        cases hfr : xorAndPred d hd ρ <;> cases t <;> simp_all
  · -- Case 2: all `d - 2` linear coordinates belong to `S`. Since `|S| < d - 1`, neither `1` nor
    -- `2` can belong to `S`! So we can set `(v 1, v 2) = (false, false)` (making `v 1 && v 2 = false`)
    -- or `(true, true)` (making `v 1 && v 2 = true`), achieving both output bits.
    push Not at hlin
    let p1 : Fin d := ⟨1, by omega⟩
    let p2 : Fin d := ⟨2, by omega⟩
    have hlin_in : ∀ p : Fin d, p ≠ p1 → p ≠ p2 → p ∈ S := by
      intro p hp1 hp2
      by_contra hnm
      have hbad := hlin p hnm
      have hne1 : p.val ≠ 1 := fun h => hp1 (Fin.ext h)
      have hne2 : p.val ≠ 2 := fun h => hp2 (Fin.ext h)
      omega
    have hp1_not : p1 ∉ S := by
      intro hp1
      have hsub : (Finset.univ.erase p2) ⊆ S := by
        intro p hp
        have hne2 : p ≠ p2 := (Finset.mem_erase.mp hp).1
        by_cases h1 : p = p1
        · exact h1 ▸ hp1
        · exact hlin_in p h1 hne2
      have hcard : d - 1 ≤ S.card := by
        have h := Finset.card_le_card hsub
        simpa [Finset.card_erase_of_mem (Finset.mem_univ p2)] using h
      omega
    have hp2_not : p2 ∉ S := by
      intro hp2
      have hsub : (Finset.univ.erase p1) ⊆ S := by
        intro p hp
        have hne1 : p ≠ p1 := (Finset.mem_erase.mp hp).1
        by_cases h2 : p = p2
        · exact h2 ▸ hp2
        · exact hlin_in p hne1 h2
      have hcard : d - 1 ≤ S.card := by
        have h := Finset.card_le_card hsub
        simpa [Finset.card_erase_of_mem (Finset.mem_univ p1)] using h
      omega
    let vF : Fin d → Bool := fun p => if p = p1 ∨ p = p2 then false else ρ p
    let vT : Fin d → Bool := fun p => if p = p1 ∨ p = p2 then true else ρ p
    have htail_same : ∀ (u : Fin d → Bool),
        (∀ p : Fin d, 3 ≤ p.val → u p = ρ p) →
        ((List.finRange d).filter fun p => decide (3 ≤ p.val)).foldl
          (fun acc p => xor acc (u p)) false =
        ((List.finRange d).filter fun p => decide (3 ≤ p.val)).foldl
          (fun acc p => xor acc (ρ p)) false := fun u hu =>
      foldl_xor_congr u ρ _ fun p hp =>
        hu p (of_decide_eq_true (List.mem_filter.mp hp).2)
    have hvF_eq : xorAndPred d hd vF =
        xor (ρ ⟨0, by omega⟩)
          (((List.finRange d).filter fun p => decide (3 ≤ p.val)).foldl
            (fun acc p => xor acc (ρ p)) false) := by
      dsimp only [xorAndPred]
      rw [htail_same vF (fun p hp => by
        dsimp only [vF]
        have hne1 : p ≠ p1 := fun h => by rw [h] at hp; dsimp [p1] at hp; omega
        have hne2 : p ≠ p2 := fun h => by rw [h] at hp; dsimp [p2] at hp; omega
        simp [hne1, hne2])]
      have h0 : vF ⟨0, by omega⟩ = ρ ⟨0, by omega⟩ := by
        dsimp only [vF, p1, p2]; simp
      have h1 : vF ⟨1, by omega⟩ = false := by
        change vF p1 = false; dsimp only [vF]; simp
      have h2 : vF ⟨2, by omega⟩ = false := by
        change vF p2 = false; dsimp only [vF]; simp
      rw [h0, h1, h2]
      simp
    have hvT_eq : xorAndPred d hd vT = !(xorAndPred d hd vF) := by
      rw [hvF_eq]
      dsimp only [xorAndPred]
      rw [htail_same vT (fun p hp => by
        dsimp only [vT]
        have hne1 : p ≠ p1 := fun h => by rw [h] at hp; dsimp [p1] at hp; omega
        have hne2 : p ≠ p2 := fun h => by rw [h] at hp; dsimp [p2] at hp; omega
        simp [hne1, hne2])]
      have h0 : vT ⟨0, by omega⟩ = ρ ⟨0, by omega⟩ := by
        dsimp only [vT, p1, p2]; simp
      have h1 : vT ⟨1, by omega⟩ = true := by
        change vT p1 = true; dsimp only [vT]; simp
      have h2 : vT ⟨2, by omega⟩ = true := by
        change vT p2 = true; dsimp only [vT]; simp
      rw [h0, h1, h2]
      cases ρ ⟨0, by omega⟩ <;>
        cases ((List.finRange d).filter fun p => decide (3 ≤ p.val)).foldl
          (fun acc p => xor acc (ρ p)) false <;> rfl
    by_cases hmF : xorAndPred d hd vF = t
    · refine ⟨vF, ?_, hmF⟩
      intro p hp
      have hne1 : p ≠ p1 := fun h => hp1_not (h ▸ hp)
      have hne2 : p ≠ p2 := fun h => hp2_not (h ▸ hp)
      simp [vF, hne1, hne2]
    · refine ⟨vT, ?_, ?_⟩
      · intro p hp
        have hne1 : p ≠ p1 := fun h => hp1_not (h ▸ hp)
        have hne2 : p ≠ p2 := fun h => hp2_not (h ▸ hp)
        simp [vT, hne1, hne2]
      · rw [hvT_eq]
        cases hfv : xorAndPred d hd vF <;> cases t <;> simp_all

/-! ## Section 4: Unique-Neighbor Peeling, Local Satisfiability, & Consistency Strategy -/

/-- Count of unique neighbors of row `i` inside `I` for graph `G`. -/
def rowUniqueDeg {m n d : Nat} (G : BipartiteGenGraph m n d) (I : List (Fin m)) (i : Fin m) :
    Nat :=
  ((uniqueBoundary G I).filter fun j => G.toF2Matrix i j).length

/-- Double-counting lemma: the sum of `rowUniqueDeg G I i` over `i ∈ I` equals
`(uniqueBoundary G I).length` for any duplicate-free `I`. -/
theorem sum_rowUniqueDeg_eq_uniqueBoundary {m n d : Nat} (G : BipartiteGenGraph m n d)
    {I : List (Fin m)} (hnd : I.Nodup) :
    (I.map (rowUniqueDeg G I)).sum = (uniqueBoundary G I).length := by
  have hgen : ∀ U : List (Fin n),
      (∀ j ∈ U, ∃ i₀ ∈ I, G.toF2Matrix i₀ j = true ∧
        ∀ i ∈ I, i ≠ i₀ → G.toF2Matrix i j = false) →
      (I.map fun i => (U.filter fun j => G.toF2Matrix i j).length).sum = U.length := by
    intro U
    induction U with
    | nil =>
        intro _
        have hz : ∀ l : List (Fin m), (l.map fun _ => (0 : Nat)).sum = 0 := by
          intro l; induction l with
          | nil => rfl
          | cons _ ls ih => simp [ih]
        simp [hz]
    | cons j js ih =>
        intro hU
        obtain ⟨i₀, hi₀, hA0, huniq⟩ := hU j (List.mem_cons_self ..)
        have hjs := ih (fun k hk => hU k (List.mem_cons_of_mem j hk))
        have hstep' : ∀ l : List (Fin m), l.Nodup → (∀ i ∈ l, i ∈ I) →
            (l.map fun i => ((j :: js).filter fun k => G.toF2Matrix i k).length).sum =
            (l.map fun i => (js.filter fun k => G.toF2Matrix i k).length).sum +
              if i₀ ∈ l then 1 else 0 := by
          intro l
          induction l with
          | nil => intro _ _; simp
          | cons i ls ih_l =>
              intro hnd_l hsub
              obtain ⟨hnm, hnd_ls⟩ := List.nodup_cons.mp hnd_l
              rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
                ih_l hnd_ls (fun k hk => hsub k (List.mem_cons_of_mem i hk))]
              rw [List.filter_cons]
              by_cases hieq : i = i₀
              · subst hieq
                simp [hA0, hnm]
                omega
              · have hne := huniq i (hsub i (List.mem_cons_self ..)) hieq
                have hne_sym : i₀ ≠ i := fun h => hieq h.symm
                simp [hne, hne_sym]
                omega
        rw [hstep' I hnd (fun _ h => h), hjs]
        simp [hi₀]
  exact hgen (uniqueBoundary G I) fun j hj => by
    obtain ⟨i₀, hi₀, hA0, huniq, _⟩ := uniqueNeighbor_unique_row G.toF2Matrix hj
    exact ⟨i₀, hi₀, hA0, huniq⟩

/-- Averaging lemma: if `c * I.length ≤ (uniqueBoundary G I).length` and `I` is non-empty and
duplicate-free, then some row `i₀ ∈ I` has at least `c` unique neighbors in `uniqueBoundary G I`. -/
theorem exists_row_with_many_uniqueNeighbors {m n d c : Nat} (G : BipartiteGenGraph m n d)
    {I : List (Fin m)} (hnd : I.Nodup) (hne : I ≠ [])
    (hexp : c * I.length ≤ (uniqueBoundary G I).length) :
    ∃ i₀ ∈ I, c ≤ rowUniqueDeg G I i₀ := by
  by_contra hno
  push Not at hno
  have hsum_le : ∀ l : List (Fin m), (∀ i ∈ l, rowUniqueDeg G I i + 1 ≤ c) →
      (l.map (rowUniqueDeg G I)).sum + l.length ≤ c * l.length := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons i ls ih =>
        intro hall
        have hi := hall i (List.mem_cons_self ..)
        have hls := ih (fun k hk => hall k (List.mem_cons_of_mem i hk))
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        rw [Nat.mul_succ]
        omega
  have hlt_all : ∀ i ∈ I, rowUniqueDeg G I i + 1 ≤ c := fun i hi => hno i hi
  have hbound := hsum_le I hlt_all
  rw [sum_rowUniqueDeg_eq_uniqueBoundary G hnd] at hbound
  have hpos : 0 < I.length := List.length_pos_of_ne_nil hne
  omega

/-- Single-row repair using `k`-immunity: if row `i₀ ∈ I` has strictly more than `d - k` unique
neighbors in `I` (equivalently `d < rowUniqueDeg G I i₀ + k`) and `f i₀` is `k`-immune, then any
assignment `x` satisfying all rows `i ∈ I \ {i₀}` can be modified ONLY on unique neighbors of `i₀`
to satisfy all of `I`. -/
theorem kImmune_unique_repair {m n d k : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool)
    {I : List (Fin m)} {i₀ : Fin m} (hi₀ : i₀ ∈ I)
    (hdeg : d < rowUniqueDeg G I i₀ + k)
    (himm : IsKImmunePred (f i₀) k)
    (x : Assignment n) (hx : ∀ i ∈ I, i ≠ i₀ → nwRowEval G f x i = b i) :
    ∃ x' : Assignment n,
      (∀ i ∈ I, nwRowEval G f x' i = b i) ∧
      (∀ j : Fin n, x j ≠ x' j → j ∈ uniqueBoundary G I ∧ G.toF2Matrix i₀ j = true) := by
  let U0 := (uniqueBoundary G I).filter fun j => G.toF2Matrix i₀ j
  let S : Finset (Fin d) := Finset.univ.filter fun pos => G.nbr i₀ pos ∉ U0
  let Upos : Finset (Fin d) := Finset.univ.filter fun pos => G.nbr i₀ pos ∈ U0
  have hdisj : Disjoint S Upos := by
    rw [Finset.disjoint_left]
    intro p hpS hpU
    exact (Finset.mem_filter.mp hpS).2 (Finset.mem_filter.mp hpU).2
  have hunion : S ∪ Upos = Finset.univ := by
    ext p
    simp only [S, Upos, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact (em _).symm
  have hcard_sum : S.card + Upos.card = d := by
    have h := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at h
    omega
  have hU0_le : U0.length ≤ Upos.card := by
    have hU0_nd : U0.Nodup := (uniqueNeighbors_nodup G.toF2Matrix I).filter _
    have hsub : ∀ j ∈ U0, j ∈ (Upos.toList.map (G.nbr i₀)) := by
      intro j hj
      have hj_mat : G.toF2Matrix i₀ j = true := (List.mem_filter.mp hj).2
      obtain ⟨pos, hpos_eq⟩ := (G.toF2Matrix_eq_true_iff i₀ j).mp hj_mat
      refine List.mem_map.mpr ⟨pos, ?_, hpos_eq⟩
      rw [Finset.mem_toList]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ pos, hpos_eq ▸ hj⟩
    have h1 := PNP.PigeonholeTreeResolution.nodup_length_le_of_subset _ _ hU0_nd hsub
    simpa [List.length_map, Finset.length_toList] using h1
  have hScard : S.card < k := by
    change d < U0.length + k at hdeg
    omega
  let ρ : Fin d → Bool := fun pos => x (G.nbr i₀ pos)
  obtain ⟨v, hvS, hfv⟩ := himm S hScard ρ (b i₀)
  let x' : Assignment n := fun j =>
    if h : ∃ pos : Fin d, G.nbr i₀ pos = j then v (Classical.choose h) else x j
  have hx'_nbr : ∀ pos : Fin d, x' (G.nbr i₀ pos) = v pos := by
    intro pos
    have hex : ∃ p : Fin d, G.nbr i₀ p = G.nbr i₀ pos := ⟨pos, rfl⟩
    dsimp only [x']
    simp only [hex, ↓reduceDIte]
    have hch : Classical.choose hex = pos := G.nbr_inj i₀ (Classical.choose_spec hex)
    rw [hch]
  have hx'_diff : ∀ j : Fin n, x j ≠ x' j → j ∈ uniqueBoundary G I ∧ G.toF2Matrix i₀ j = true := by
    intro j hne
    by_cases hex : ∃ pos : Fin d, G.nbr i₀ pos = j
    · obtain ⟨pos, hpos⟩ := hex
      have hx'j : x' j = v pos := by rw [← hpos]; exact hx'_nbr pos
      have hj_in_U0 : j ∈ U0 := by
        by_contra hnm
        have hpS : pos ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ pos, hpos ▸ hnm⟩
        have heq := hvS pos hpS
        dsimp only [ρ] at heq
        rw [hpos] at heq
        exact hne (by rw [hx'j, heq])
      exact List.mem_filter.mp hj_in_U0
    · exfalso
      apply hne
      dsimp only [x']
      simp only [hex, ↓reduceDIte]
  refine ⟨x', ?_, hx'_diff⟩
  intro i hi
  by_cases hieq : i = i₀
  · subst hieq
    dsimp only [nwRowEval]
    have hfun : (fun pos => x' (G.nbr i pos)) = v := funext hx'_nbr
    rw [hfun]
    exact hfv
  · have hsame : (fun pos => x' (G.nbr i pos)) = (fun pos => x (G.nbr i pos)) := by
      funext pos
      by_contra hdiff
      obtain ⟨huniq_mem, _⟩ := hx'_diff (G.nbr i pos) (Ne.symm hdiff)
      obtain ⟨i₁, _, _, huniq, _⟩ := uniqueNeighbor_unique_row G.toF2Matrix huniq_mem
      have hi_mat : G.toF2Matrix i (G.nbr i pos) = true :=
        (G.toF2Matrix_eq_true_iff i _).mpr ⟨pos, rfl⟩
      have hi₀_mat : G.toF2Matrix i₀ (G.nbr i pos) = true :=
        (hx'_diff (G.nbr i pos) (Ne.symm hdiff)).2
      have heq1 : i = i₁ := by
        by_contra hne1
        have hf := huniq i hi hne1
        rw [hi_mat] at hf; cases hf
      have heq2 : i₀ = i₁ := by
        by_contra hne2
        have hf := huniq i₀ hi₀ hne2
        rw [hi₀_mat] at hf; cases hf
      exact hieq (heq1.trans heq2.symm)
    dsimp only [nwRowEval]
    rw [hsame]
    exact hx i hi hieq

/-- **Local Satisfiability for `k`-Immune Predicates (`tauCNF_locally_sat_of_kImmune_expansion`):**
if `G` has `(r, c)`-boundary expansion, every `f i` is `k`-immune, and `d < c + k`, then every
duplicate-free subsystem `I ⊆ Fin m` of size `|I| ≤ r` is simultaneously satisfiable (all clauses
of `I.flatMap (tauRowClauses G f b)` are satisfied by some `x : Assignment n`). -/
theorem tauCNF_locally_sat_of_kImmune_expansion {m n d r c k : Nat}
    (G : BipartiteGenGraph m n d) (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool)
    (hexp : HasBoundaryExpansion G r c)
    (himm : ∀ i : Fin m, IsKImmunePred (f i) k)
    (hgap : d < c + k) :
    ∀ I : List (Fin m), I.Nodup → I.length ≤ r →
      ∃ x : Assignment n,
        (∀ i ∈ I, nwRowEval G f x i = b i) ∧
        CNF.eval (I.flatMap (tauRowClauses G f b)) x = true := by
  have hpeel : ∀ t : Nat, ∀ I : List (Fin m), I.length = t → I.Nodup → I.length ≤ r →
      ∃ x : Assignment n, ∀ i ∈ I, nwRowEval G f x i = b i := by
    intro t
    induction t with
    | zero =>
        intro I hlen _ _
        refine ⟨fun _ => false, fun i hi => ?_⟩
        cases I with
        | nil => cases hi
        | cons _ _ => simp at hlen
    | succ t ih =>
        intro I hlen hnd hle
        have hne : I ≠ [] := by intro h; rw [h] at hlen; simp at hlen
        have hbd : c * I.length ≤ (uniqueBoundary G I).length := hexp I hnd hle
        obtain ⟨i₀, hi₀, hdeg_i₀⟩ := exists_row_with_many_uniqueNeighbors G hnd hne hbd
        let I' := I.filter fun i => decide (i ≠ i₀)
        have hnd' : I'.Nodup := hnd.filter _
        have hlen' : I'.length = t := by
          have hcount : ∀ l : List (Fin m), l.Nodup → i₀ ∈ l →
              (l.filter fun i => decide (i ≠ i₀)).length + 1 = l.length := by
            intro l
            induction l with
            | nil => intro _ hm; cases hm
            | cons a as ihl =>
                intro hnda hma
                obtain ⟨hnm, hndas⟩ := List.nodup_cons.mp hnda
                rw [List.filter_cons]
                rcases List.mem_cons.mp hma with rfl | hmas
                · have hfilt_eq : as.filter (fun i => decide (i ≠ i₀)) = as := by
                    refine List.filter_eq_self.mpr fun j hj => decide_eq_true ?_
                    intro hja; exact hnm (hja ▸ hj)
                  have hda : decide (i₀ ≠ i₀) = false := by simp
                  rw [hda]
                  simp only [Bool.false_eq_true, ↓reduceIte, hfilt_eq, List.length_cons]
                · have hne_a : a ≠ i₀ := fun h => hnm (h ▸ hmas)
                  have hda : decide (a ≠ i₀) = true := decide_eq_true hne_a
                  rw [hda]
                  simp only [↓reduceIte, List.length_cons]
                  have := ihl hndas hmas
                  omega
          have h1 := hcount I hnd hi₀
          dsimp only [I']
          omega
        obtain ⟨x, hx⟩ := ih I' hlen' hnd' (by omega)
        have hx_other : ∀ i ∈ I, i ≠ i₀ → nwRowEval G f x i = b i := fun i hi hne =>
          hx i (List.mem_filter.mpr ⟨hi, decide_eq_true hne⟩)
        obtain ⟨x', hx', _⟩ :=
          kImmune_unique_repair G f b hi₀ (by omega) (himm i₀) x hx_other
        exact ⟨x', hx'⟩
  intro I hnd hle
  obtain ⟨x, hx⟩ := hpeel I.length I rfl hnd hle
  refine ⟨x, hx, (CNF.eval_eq_true_iff _ x).mpr ?_⟩
  intro cl hcl
  obtain ⟨i, hi, hcli⟩ := List.mem_flatMap.mp hcl
  exact (CNF.eval_eq_true_iff _ x).mp ((tauRowClauses_eval_iff G f b i x).mpr (hx i hi)) cl hcli

/-- **Local Satisfiability Theorem (`tauCNF_locally_sat_of_expansion`):**
whenever `G` has `(r, 1)`-boundary expansion and every base predicate `f i` is full-sensitive,
every subsystem `I ⊆ Fin m` of size `≤ r` is simultaneously satisfiable via Hall-type peeling of
unique neighbors. -/
theorem tauCNF_locally_sat_of_expansion {m n d r : Nat}
    (G : BipartiteGenGraph m n d) (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool)
    (hexp : HasBoundaryExpansion G r 1)
    (hsens : ∀ i : Fin m, IsFullSensitive (f i)) :
    ∀ I : List (Fin m), I.Nodup → I.length ≤ r →
      ∃ x : Assignment n,
        (∀ i ∈ I, nwRowEval G f x i = b i) ∧
        CNF.eval (I.flatMap (tauRowClauses G f b)) x = true :=
  tauCNF_locally_sat_of_kImmune_expansion G f b hexp
    (fun i => (hsens i).toKImmunePred) (by omega)

/-- **Existential `r`-Consistency Strategy (`LocalConsistencyStrategy G f b r`):**
assigns a consistent witness assignment `witness I` to every duplicate-free subsystem `I ⊆ Fin m`
of size `≤ r`, satisfying every constraint and every clause of `tauCNF G f b` over `I`. -/
structure LocalConsistencyStrategy {m n d : Nat} (G : BipartiteGenGraph m n d)
    (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool) (r : Nat) where
  -- Local satisfying assignment for any subsystem `I` of size `≤ r`.
  witness : ∀ I : List (Fin m), I.Nodup → I.length ≤ r → Assignment n
  -- Every constraint in `I` is satisfied by `witness I`.
  witness_sat : ∀ (I : List (Fin m)) (hnd : I.Nodup) (hle : I.length ≤ r),
    ∀ i ∈ I, nwRowEval G f (witness I hnd hle) i = b i
  -- Every clause of `tauCNF G f b` belonging to rows in `I` is satisfied by `witness I`.
  witness_cnf_sat : ∀ (I : List (Fin m)) (hnd : I.Nodup) (hle : I.length ≤ r),
    CNF.eval (I.flatMap (tauRowClauses G f b)) (witness I hnd hle) = true

/-- Existence of a `LocalConsistencyStrategy` from `(r, c)`-boundary expansion and `k`-immunity
with `d < c + k`. -/
theorem exists_localConsistencyStrategy_of_kImmune_expansion {m n d r c k : Nat}
    (G : BipartiteGenGraph m n d) (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool)
    (hexp : HasBoundaryExpansion G r c)
    (himm : ∀ i : Fin m, IsKImmunePred (f i) k)
    (hgap : d < c + k) :
    Nonempty (LocalConsistencyStrategy G f b r) := by
  classical
  have hsat := tauCNF_locally_sat_of_kImmune_expansion G f b hexp himm hgap
  exact ⟨{
    witness := fun I hnd hle => Classical.choose (hsat I hnd hle)
    witness_sat := fun I hnd hle => (Classical.choose_spec (hsat I hnd hle)).1
    witness_cnf_sat := fun I hnd hle => (Classical.choose_spec (hsat I hnd hle)).2
  }⟩

/-- Existence of a `LocalConsistencyStrategy` from `(r, 1)`-boundary expansion and full-sensitive
predicates. -/
theorem exists_localConsistencyStrategy_of_expansion {m n d r : Nat}
    (G : BipartiteGenGraph m n d) (f : Fin m → (Fin d → Bool) → Bool) (b : Fin m → Bool)
    (hexp : HasBoundaryExpansion G r 1)
    (hsens : ∀ i : Fin m, IsFullSensitive (f i)) :
    Nonempty (LocalConsistencyStrategy G f b r) :=
  exists_localConsistencyStrategy_of_kImmune_expansion G f b hexp
    (fun i => (hsens i).toKImmunePred) (by omega)

end PNP.ABSRWGeneratorTautologyCore
