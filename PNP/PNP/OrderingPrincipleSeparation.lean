/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RegularResAndROBP

/-!
# Total Ordering Principle `GT_n` and Exponential Separation `TreeRes ⊊_p RegularRes`

Formalizes Stålmarck (1996) and Bonet–Esteban–Galesi–Johannsen (2001, *SIAM J. Comput.*) on the
propositional Total Ordering Principle `GT_n`, proving unconditionally that Regular Resolution
strictly `p`-dominates Tree-Like Resolution (`TreeRes ⊊_p RegularRes`), with `0` custom axioms
and `100%` computable definitions (`gtCNF_regularRes_poly_refutation` strictly `[propext, Quot.sound]`).

Prior-art acknowledgement: builds on `PNP.RegularResAndROBP`, `PNP.PigeonholeTreeResolution`, and
`PNP.DAGResolutionWidthSize`; complements `cslib-frontier` (`Logics/Propositional/Resolution/*` and
`Computability/BranchingProgram/ReadOnce.lean`), which does not formalize `GT_n`, Regular
Resolution, or the `TreeRes ⊊_p RegularRes` separation.

## Main Components

1. **Ordering Principle `GT_n` (`gtCNF n`):**
   - Encodes binary order variables `x_{i,j}` (`gtVar n i j : Fin (n * n)`) and the three clause
     families asserting that `<` on `Fin n` is asymmetric (`gtAsymClause`), transitive
     (`gtTransClause`), and has no maximal element (`gtNoMaxClause`).

2. **Polynomial `O(n^3)` Regular Resolution Upper Bound (`gtCNF_regularRes_poly_refutation`):**
   - Constructs a layered running-maximum `SearchROBP (gtCNF n)` of size `≤ 3 * n ^ 3 + n` using a
     composable `ROBPBuilder`, querying variables in strictly increasing order of `max(row, col)`
     so syntactic read-once holds globally.
   - Compiles the `SearchROBP` via `searchROBP_to_regularRes` into a certified `O(n^3)`
     `RegularResProof (gtCNF n)`, also deriving `gtCNF_unsat` constructively.

3. **Exponential `2 ^ (n - 1)` Tree-Resolution Lower Bound & Strict Separation:**
   - Instantiates `PigeonholeTreeResolution.prover_delayer_dpll_lower_bound` with an explicit
     partial-linear-order Delayer strategy (`gtDelayer n`) maintaining a settled prefix `ord`
     below all unsettled elements, proving every `TreeResProof (gtCNF n)` has at least
     `2 ^ (n - 1)` leaves (and hence size `≥ 2 ^ (n - 1) ≥ 2 ^ (n - 2)`).
   - Concludes `treeRes_strictly_p_dominated_by_regularRes`: `TreeRes ≤_p RegularRes` while no
     polynomial simulation of `RegularRes` by `TreeRes` exists.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.OrderingPrincipleSeparation

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.OptimalProofSystems
open PNP.RegularResAndROBP

/-! ## Section 1: List Position Helpers & `GT_n` Formula Family -/

/-- First occurrence index of `x` in `l`, or `l.length` when `x ∉ l`. -/
def posInList {α : Type} [DecidableEq α] (x : α) : List α → Nat
  | [] => 0
  | y :: ys => if x = y then 0 else posInList x ys + 1

/-- If `x ∈ l`, then `posInList x l < l.length`. -/
theorem posInList_lt_length {α : Type} [DecidableEq α] {x : α} :
    ∀ {l : List α}, x ∈ l → posInList x l < l.length
  | [], h => by cases h
  | y :: ys, h => by
      dsimp only [posInList]
      by_cases hxy : x = y
      · simp only [hxy, ↓reduceIte, List.length_cons]; omega
      · simp only [hxy, ↓reduceIte, List.length_cons]
        rcases List.mem_cons.mp h with rfl | hys
        · exact False.elim (hxy rfl)
        · have := posInList_lt_length hys; omega

/-- If `x ∉ l`, then `posInList x l = l.length`. -/
theorem posInList_eq_length_of_not_mem {α : Type} [DecidableEq α] {x : α} :
    ∀ {l : List α}, x ∉ l → posInList x l = l.length
  | [], _ => rfl
  | y :: ys, h => by
      dsimp only [posInList]
      have hne : x ≠ y := fun heq => h (heq ▸ List.mem_cons_self)
      simp only [hne, ↓reduceIte, List.length_cons]
      have hnin : x ∉ ys := fun hm => h (List.mem_cons_of_mem y hm)
      rw [posInList_eq_length_of_not_mem hnin]

/-- On any list, equal positions among members force equality of elements. -/
theorem eq_of_posInList_eq {α : Type} [DecidableEq α] {x y : α} :
    ∀ {l : List α}, x ∈ l → y ∈ l → posInList x l = posInList y l → x = y
  | [], hx, _, _ => by cases hx
  | z :: zs, hx, hy, hpos => by
      dsimp only [posInList] at hpos
      by_cases hxz : x = z
      · by_cases hyz : y = z
        · exact hxz.trans hyz.symm
        · simp only [hxz, hyz, ↓reduceIte] at hpos; omega
      · by_cases hyz : y = z
        · simp only [hxz, hyz, ↓reduceIte] at hpos; omega
        · simp only [hxz, hyz, ↓reduceIte] at hpos
          have hx' : x ∈ zs := (List.mem_cons.mp hx).resolve_left hxz
          have hy' : y ∈ zs := (List.mem_cons.mp hy).resolve_left hyz
          exact eq_of_posInList_eq hx' hy' (by omega)

/-- Appending elements to the right does not change `posInList` for elements already in the prefix. -/
theorem posInList_append_left {α : Type} [DecidableEq α] {x : α} {l₁ l₂ : List α}
    (hx : x ∈ l₁) : posInList x (l₁ ++ l₂) = posInList x l₁ := by
  induction l₁ with
  | nil => cases hx
  | cons y ys ih =>
      simp only [List.cons_append, posInList]
      by_cases hxy : x = y
      · simp only [hxy, ↓reduceIte]
      · simp only [hxy, ↓reduceIte]
        rw [ih ((List.mem_cons.mp hx).resolve_left hxy)]

/-- For `x ∉ l₁`, `posInList x (l₁ ++ l₂) = l₁.length + posInList x l₂`. -/
theorem posInList_append_right {α : Type} [DecidableEq α] {x : α} {l₁ l₂ : List α}
    (hx : x ∉ l₁) : posInList x (l₁ ++ l₂) = l₁.length + posInList x l₂ := by
  induction l₁ with
  | nil => simp only [List.nil_append, List.length_nil, Nat.zero_add]
  | cons y ys ih =>
      have hne : x ≠ y := fun heq => hx (heq ▸ List.mem_cons_self)
      have hnin : x ∉ ys := fun hm => hx (List.mem_cons_of_mem y hm)
      simp only [List.cons_append, posInList, hne, ↓reduceIte, List.length_cons, ih hnin]
      omega

/-- Appending a single fresh element `x ∉ l` places it at position `l.length`. -/
theorem posInList_append_singleton {α : Type} [DecidableEq α] {x : α} {l : List α}
    (hx : x ∉ l) : posInList x (l ++ [x]) = l.length := by
  rw [posInList_append_right hx]
  simp only [posInList, ↓reduceIte, Nat.add_zero]

/-- Prepending a fresh element `z` shifts `posInList x` by `+1` for every `x ≠ z`. -/
theorem posInList_cons_ne {α : Type} [DecidableEq α] {x z : α} (l : List α) (hne : x ≠ z) :
    posInList x (z :: l) = posInList x l + 1 := by
  simp only [posInList, hne, ↓reduceIte]

/-- Variable encoding `x_{i, j}` ("`i < j`") inside `Fin (n * n)`. -/
def gtVar (n : Nat) (i j : Fin n) : Fin (n * n) :=
  ⟨i.val * n + j.val, by
    have hi : i.val + 1 ≤ n := i.isLt
    have h1 : (i.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n hi
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega⟩

private theorem div_lt_of_lt_mul_cf {a b c : Nat} (h : a < b * c) : a / b < c := by
  by_cases hlt : a / b < c
  · exact hlt
  · exfalso
    have hge : c ≤ a / b := Nat.le_of_not_lt hlt
    have hmul : b * c ≤ b * (a / b) := Nat.mul_le_mul_left b hge
    have hdm : b * (a / b) + a % b = a := Nat.div_add_mod a b
    omega

/-- Decode a variable `v : Fin (n * n)` into its `(row, col)` pair `(i, j) : Fin n × Fin n`. -/
def decodeGtVar (n : Nat) (v : Fin (n * n)) : Fin n × Fin n :=
  have hn : 0 < n := by
    cases n with
    | zero => exfalso; exact Nat.not_lt_zero _ v.isLt
    | succ k => exact Nat.succ_pos k
  (⟨v.val / n, div_lt_of_lt_mul_cf v.isLt⟩,
   ⟨v.val % n, Nat.mod_lt v.val hn⟩)

/-- Decoding `gtVar n i j` recovers `(i, j)`. -/
@[simp] theorem decodeGtVar_gtVar (n : Nat) (i j : Fin n) :
    decodeGtVar n (gtVar n i j) = (i, j) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  dsimp only [decodeGtVar, gtVar]
  ext
  · dsimp only
    rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
  · dsimp only
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]

/-- Re-encoding `decodeGtVar n v` recovers `v`. -/
@[simp] theorem gtVar_decodeGtVar (n : Nat) (v : Fin (n * n)) :
    gtVar n (decodeGtVar n v).1 (decodeGtVar n v).2 = v := by
  dsimp only [gtVar, decodeGtVar]
  ext
  dsimp only
  rw [Nat.mul_comm]
  exact Nat.div_add_mod v.val n

/-- Injectivity of `gtVar n` in both coordinates. -/
theorem gtVar_injective {n : Nat} {i₁ j₁ i₂ j₂ : Fin n}
    (h : gtVar n i₁ j₁ = gtVar n i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hd := congrArg (decodeGtVar n) h
  rw [decodeGtVar_gtVar, decodeGtVar_gtVar] at hd
  exact Prod.mk.inj hd

/-- Asymmetry clause `¬x_{i, j} ∨ ¬x_{j, i}` for `i ≠ j`. -/
def gtAsymClause (n : Nat) (i j : Fin n) : Clause (n * n) :=
  [⟨gtVar n i j, false⟩, ⟨gtVar n j i, false⟩]

/-- Transitivity clause `¬x_{i, j} ∨ ¬x_{j, k} ∨ x_{i, k}` for distinct `i, j, k`. -/
def gtTransClause (n : Nat) (i j k : Fin n) : Clause (n * n) :=
  [⟨gtVar n i j, false⟩, ⟨gtVar n j k, false⟩, ⟨gtVar n i k, true⟩]

/-- No-maximum (successor) clause `⋁_{j ≠ i} x_{i, j}` asserting element `i` is not maximal. -/
def gtNoMaxClause (n : Nat) (i : Fin n) : Clause (n * n) :=
  ((List.finRange n).filter (fun j => decide (j ≠ i))).map (fun j => ⟨gtVar n i j, true⟩)

/-- All asymmetry clauses of `GT_n`. -/
def gtAsymClauses (n : Nat) : CNF (n * n) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter (fun j => decide (j ≠ i))).map fun j => gtAsymClause n i j

/-- All transitivity clauses of `GT_n`. -/
def gtTransClauses (n : Nat) : CNF (n * n) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter (fun j => decide (j ≠ i))).flatMap fun j =>
      ((List.finRange n).filter (fun k => decide (k ≠ i) && decide (k ≠ j))).map fun k =>
        gtTransClause n i j k

/-- All no-maximum clauses of `GT_n`. -/
def gtNoMaxClauses (n : Nat) : CNF (n * n) :=
  (List.finRange n).map fun i => gtNoMaxClause n i

/-- The Total / Dense Linear Ordering Principle `GT_n` over `n * n` Boolean variables. -/
def gtCNF (n : Nat) : CNF (n * n) :=
  gtAsymClauses n ++ gtTransClauses n ++ gtNoMaxClauses n

/-- Compiled `FiniteSearch.Formula` of `GT_n`. -/
def gtFormula (n : Nat) : Formula (n * n) :=
  (gtCNF n).toFormula

/-- Membership of an asymmetry clause `gtAsymClause n i j` (`i ≠ j`) in `gtCNF n`. -/
theorem gtAsymClause_mem_gtCNF {n : Nat} {i j : Fin n} (hne : i ≠ j) :
    gtAsymClause n i j ∈ gtCNF n := by
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
  refine List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hne.symm⟩, rfl⟩

/-- Membership of a transitivity clause `gtTransClause n i j k` (distinct `i, j, k`) in `gtCNF n`. -/
theorem gtTransClause_mem_gtCNF {n : Nat} {i j k : Fin n}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) :
    gtTransClause n i j k ∈ gtCNF n := by
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
  refine List.mem_flatMap.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hij.symm⟩, ?_⟩
  refine List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_finRange k, ?_⟩, rfl⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hik.symm, hjk.symm⟩

/-- Membership of a no-maximum clause `gtNoMaxClause n i` in `gtCNF n`. -/
theorem gtNoMaxClause_mem_gtCNF {n : Nat} (i : Fin n) :
    gtNoMaxClause n i ∈ gtCNF n :=
  List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

/-! ## Section 2: `ROBPBuilder` and `O(n^3)` Running-Maximum Regular Resolution Refutation of `GT_n` -/

/-- Incremental builder for constructing valid `SearchROBP` DAGs bottom-up with prefix invariance. -/
structure ROBPBuilder {n : Nat} (cnf : CNF n) where
  nodes : List (ROBPNode n)
  valid : robpNodesValid cnf [] nodes = true

/-- Empty `ROBPBuilder`. -/
def ROBPBuilder.empty {n : Nat} (cnf : CNF n) : ROBPBuilder cnf where
  nodes := []
  valid := rfl

/-- Append a valid sink node `c ∈ cnf` to an `ROBPBuilder`, returning the new builder and its index. -/
def ROBPBuilder.pushSink {n : Nat} {cnf : CNF n} (b : ROBPBuilder cnf)
    (c : Clause n) (hc : c ∈ cnf) : ROBPBuilder cnf × Nat :=
  let b' : ROBPBuilder cnf :=
    { nodes := b.nodes ++ [.sink c]
      valid := by
        rw [robpNodesValid_append, b.valid, Bool.true_and]
        simp only [robpNodesValid, robpNodeValid, decide_eq_true hc, Bool.and_true] }
  (b', b.nodes.length)

/-- Append a valid read-once branch node to an `ROBPBuilder`, returning the new builder and its index. -/
def ROBPBuilder.pushBranch {n : Nat} {cnf : CNF n} (b : ROBPBuilder cnf)
    (v : Fin n) (iF iT : Nat)
    (hF : iF < b.nodes.length) (hT : iT < b.nodes.length)
    (hninF : v ∉ robpQueriedAt b.nodes iF) (hninT : v ∉ robpQueriedAt b.nodes iT) :
    ROBPBuilder cnf × Nat :=
  have hrlen : (robpQueriedRun [] b.nodes).length = b.nodes.length := by
    rw [robpQueriedRun_length, List.length_nil, Nat.zero_add]
  let b' : ROBPBuilder cnf :=
    { nodes := b.nodes ++ [.branch v iF iT]
      valid := by
        rw [robpNodesValid_append, b.valid, Bool.true_and]
        simp only [robpNodesValid, robpNodeValid, Bool.and_true, Bool.and_eq_true,
          decide_eq_true_eq, Bool.not_eq_true']
        rw [hrlen]
        have hF' : memBool v ((robpQueriedRun [] b.nodes).getD iF []) = false := by
          cases hm : memBool v ((robpQueriedRun [] b.nodes).getD iF []) with
          | false => rfl
          | true =>
              exfalso
              have hmem : v ∈ robpQueriedAt b.nodes iF := by
                dsimp only [robpQueriedAt]
                have := List.any_eq_true.mp hm
                rcases this with ⟨u, hu, heq⟩
                exact (of_decide_eq_true heq) ▸ hu
              exact hninF hmem
        have hT' : memBool v ((robpQueriedRun [] b.nodes).getD iT []) = false := by
          cases hm : memBool v ((robpQueriedRun [] b.nodes).getD iT []) with
          | false => rfl
          | true =>
              exfalso
              have hmem : v ∈ robpQueriedAt b.nodes iT := by
                dsimp only [robpQueriedAt]
                have := List.any_eq_true.mp hm
                rcases this with ⟨u, hu, heq⟩
                exact (of_decide_eq_true heq) ▸ hu
              exact hninT hmem
        exact ⟨⟨⟨hF, hT⟩, hF'⟩, hT'⟩ }
  (b', b.nodes.length)

private theorem robpBuilder_append_preserves {n : Nat} {cnf : CNF n}
    {b₁ b₂ : ROBPBuilder cnf} (extra : List (ROBPNode n))
    (heq : b₂.nodes = b₁.nodes ++ extra) :
    (∀ i < b₁.nodes.length, robpQueriedAt b₂.nodes i = robpQueriedAt b₁.nodes i) ∧
    (∀ i < b₁.nodes.length, ∀ a : Assignment n,
      robpEvalAt b₂.nodes a i = robpEvalAt b₁.nodes a i) := by
  refine ⟨fun i hi => ?_, fun i hi a => ?_⟩
  · dsimp only [robpQueriedAt]
    rw [heq, robpQueriedRun_append,
      robpQueriedRun_getD_prefix _ _ i (by rw [robpQueriedRun_length, List.length_nil, Nat.zero_add]; exact hi)]
  · have htake : b₂.nodes.take b₁.nodes.length = b₁.nodes := by
      rw [heq, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
    have hlt2 : i < b₂.nodes.length := by rw [heq, List.length_append]; omega
    have h1 := robpEvalAt_take b₂.valid a b₁.nodes.length i hi hlt2
    rw [htake] at h1
    exact h1.symm

private theorem pushSink_spec {n : Nat} {cnf : CNF n} (b : ROBPBuilder cnf)
    (c : Clause n) (hc : c ∈ cnf) :
    let res := b.pushSink c hc
    res.2 = b.nodes.length ∧
    res.1.nodes.length = b.nodes.length + 1 ∧
    robpQueriedAt res.1.nodes res.2 = [] ∧
    (∀ a : Assignment n, robpEvalAt res.1.nodes a res.2 = c) ∧
    (∀ i < b.nodes.length, robpQueriedAt res.1.nodes i = robpQueriedAt b.nodes i) ∧
    (∀ i < b.nodes.length, ∀ a : Assignment n,
      robpEvalAt res.1.nodes a i = robpEvalAt b.nodes a i) := by
  have hpres := robpBuilder_append_preserves (b₁ := b) (b₂ := (b.pushSink c hc).1) [.sink c] rfl
  refine ⟨rfl, by simp only [ROBPBuilder.pushSink, List.length_append, List.length_singleton], ?_, ?_,
    hpres.1, hpres.2⟩
  · dsimp only [ROBPBuilder.pushSink, robpQueriedAt]
    rw [robpQueriedRun_append]
    dsimp only [robpQueriedRun, robpNodeQueriedVars]
    have hrlen : (robpQueriedRun [] b.nodes).length = b.nodes.length := by
      rw [robpQueriedRun_length, List.length_nil, Nat.zero_add]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hrlen, Nat.sub_self]
    rfl
  · intro a
    let nds1 := (b.pushSink c hc).1.nodes
    have hget : nds1[b.nodes.length]? = some (ROBPNode.sink c) := by
      dsimp only [nds1, ROBPBuilder.pushSink]
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    exact robpEvalAt_sink hget a

private theorem pushBranch_spec {n : Nat} {cnf : CNF n} (b : ROBPBuilder cnf)
    (v : Fin n) (iF iT : Nat)
    (hF : iF < b.nodes.length) (hT : iT < b.nodes.length)
    (hninF : v ∉ robpQueriedAt b.nodes iF) (hninT : v ∉ robpQueriedAt b.nodes iT) :
    let res := b.pushBranch v iF iT hF hT hninF hninT
    res.2 = b.nodes.length ∧
    res.1.nodes.length = b.nodes.length + 1 ∧
    robpQueriedAt res.1.nodes res.2 =
      v :: (robpQueriedAt b.nodes iF ++ robpQueriedAt b.nodes iT) ∧
    (∀ a : Assignment n, robpEvalAt res.1.nodes a res.2 =
      if a v then robpEvalAt b.nodes a iT else robpEvalAt b.nodes a iF) ∧
    (∀ i < b.nodes.length, robpQueriedAt res.1.nodes i = robpQueriedAt b.nodes i) ∧
    (∀ i < b.nodes.length, ∀ a : Assignment n,
      robpEvalAt res.1.nodes a i = robpEvalAt b.nodes a i) := by
  let res := b.pushBranch v iF iT hF hT hninF hninT
  have hpres := robpBuilder_append_preserves (b₁ := b) (b₂ := res.1) [.branch v iF iT] rfl
  refine ⟨rfl, by simp only [res, ROBPBuilder.pushBranch, List.length_append, List.length_singleton],
    ?_, ?_, hpres.1, hpres.2⟩
  · dsimp only [res, ROBPBuilder.pushBranch, robpQueriedAt]
    rw [robpQueriedRun_append]
    dsimp only [robpQueriedRun, robpNodeQueriedVars]
    have hrlen : (robpQueriedRun [] b.nodes).length = b.nodes.length := by
      rw [robpQueriedRun_length, List.length_nil, Nat.zero_add]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hrlen, Nat.sub_self]
    rfl
  · intro a
    have hget : res.1.nodes[b.nodes.length]? = some (ROBPNode.branch v iF iT) := by
      dsimp only [res, ROBPBuilder.pushBranch]
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    change robpEvalAt res.1.nodes a b.nodes.length = _
    rw [robpEvalAt_branch res.1.valid hget a]
    cases hav : a v
    · simp only [hav, Bool.false_eq_true, ↓reduceIte]; exact hpres.2 iF hF a
    · simp only [hav, ↓reduceIte]; exact hpres.2 iT hT a

/-- Maximal coordinate `max(row, col)` of an ordering variable `u : Fin (n * n)`. -/
def gtVarMaxCoord (n : Nat) (u : Fin (n * n)) : Nat :=
  max (decodeGtVar n u).1.val (decodeGtVar n u).2.val

private theorem gtVarMaxCoord_gtVar (n : Nat) (i j : Fin n) :
    gtVarMaxCoord n (gtVar n i j) = max i.val j.val := by
  dsimp only [gtVarMaxCoord]
  rw [decodeGtVar_gtVar]

/-- Bundle representing a completed stage `t` (`1 ≤ t ≤ n`) of the running-maximum `SearchROBP`
for `gtCNF n`: every `m < t` maps to a valid node index `stateIdx m` whose queried variables
all satisfy `max(row, col) ≥ t`, and which falsifies a clause whenever `m` beats all `< t`. -/
private structure GtStageState (n t : Nat) where
  builder : ROBPBuilder (gtCNF n)
  stateIdx : Fin n → Nat
  idx_lt : ∀ m : Fin n, m.val < t → stateIdx m < builder.nodes.length
  queried_ge : ∀ m : Fin n, m.val < t →
    ∀ u ∈ robpQueriedAt builder.nodes (stateIdx m), t ≤ gtVarMaxCoord n u
  sem_ok : ∀ m : Fin n, m.val < t → ∀ a : Assignment (n * n),
    (∀ j : Fin n, j.val < t → j ≠ m → a (gtVar n m j) = false) →
    Clause.eval (robpEvalAt builder.nodes a (stateIdx m)) a = false

/-- Build the base stage `t = n` by pushing one no-maximum sink per element `m < n`. -/
private def buildGtBaseAux (n : Nat) :
    ∀ (k : Nat), k ≤ n →
      { st : ROBPBuilder (gtCNF n) × (Fin n → Nat) //
        st.1.nodes.length = k ∧
        (∀ m : Fin n, m.val < k → st.2 m < st.1.nodes.length) ∧
        (∀ m : Fin n, m.val < k → robpQueriedAt st.1.nodes (st.2 m) = []) ∧
        (∀ m : Fin n, m.val < k → ∀ a : Assignment (n * n),
          robpEvalAt st.1.nodes a (st.2 m) = gtNoMaxClause n m) }
  | 0, _ =>
      ⟨(ROBPBuilder.empty (gtCNF n), fun _ => 0), rfl,
        fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩
  | k + 1, hk =>
      let prev := buildGtBaseAux n k (by omega)
      let b := prev.val.1
      let f := prev.val.2
      let kFin : Fin n := ⟨k, hk⟩
      let pushed := b.pushSink (gtNoMaxClause n kFin) (gtNoMaxClause_mem_gtCNF kFin)
      let f' : Fin n → Nat := fun m => if m = kFin then pushed.2 else f m
      have hsp := pushSink_spec b (gtNoMaxClause n kFin) (gtNoMaxClause_mem_gtCNF kFin)
      ⟨(pushed.1, f'),
        by rw [hsp.2.1, prev.property.1],
        fun m hm => by
          dsimp only [f']
          by_cases hmk : m = kFin
          · rw [ite_eq_left_iff.mpr fun hn => absurd hmk hn, hsp.1, hsp.2.1]; omega
          · rw [ite_eq_right_iff.mpr fun hp => absurd hp hmk, hsp.2.1]
            have hlt : m.val < k := by
              have hne : m.val ≠ k := fun heq => hmk (Fin.ext heq)
              omega
            have h1 : f m < b.nodes.length := prev.property.2.1 m hlt
            omega,
        fun m hm => by
          dsimp only [f']
          by_cases hmk : m = kFin
          · rw [ite_eq_left_iff.mpr fun hn => absurd hmk hn]; exact hsp.2.2.1
          · rw [ite_eq_right_iff.mpr fun hp => absurd hp hmk]
            have hlt : m.val < k := by
              have hne : m.val ≠ k := fun heq => hmk (Fin.ext heq)
              omega
            rw [hsp.2.2.2.2.1 (f m) (prev.property.2.1 m hlt)]
            exact prev.property.2.2.1 m hlt,
        fun m hm a => by
          dsimp only [f']
          by_cases hmk : m = kFin
          · subst hmk
            rw [ite_eq_left_iff.mpr fun hn => absurd rfl hn]
            exact hsp.2.2.2.1 a
          · rw [ite_eq_right_iff.mpr fun hp => absurd hp hmk]
            have hlt : m.val < k := by
              have hne : m.val ≠ k := fun heq => hmk (Fin.ext heq)
              omega
            rw [hsp.2.2.2.2.2 (f m) (prev.property.2.1 m hlt) a]
            exact prev.property.2.2.2 m hlt a⟩

private def buildGtBaseStage (n : Nat) :
    { S : GtStageState n n // S.builder.nodes.length = n } :=
  let base := buildGtBaseAux n n (Nat.le_refl n)
  ⟨{ builder := base.val.1
     stateIdx := base.val.2
     idx_lt := base.property.2.1
     queried_ge := fun m hm u hu => by
       rw [base.property.2.2.1 m hm] at hu; cases hu
     sem_ok := fun m hm a hall => by
       rw [base.property.2.2.2 m hm a]
       cases hce : Clause.eval (gtNoMaxClause n m) a with
       | false => rfl
       | true =>
           exfalso
           obtain ⟨l, hl, hlev⟩ := (Clause.eval_eq_true_iff _ a).mp hce
           dsimp only [gtNoMaxClause] at hl
           obtain ⟨j, hjf, rfl⟩ := List.mem_map.mp hl
           have hjne : j ≠ m := of_decide_eq_true (List.mem_filter.mp hjf).2
           have hfal := hall j j.isLt hjne
           dsimp only [Lit.eval] at hlev
           rw [hfal] at hlev
           cases hlev },
   base.property.1⟩

/-- Result bundle for the inner check chain `buildGtCheckChain`. -/
private structure GtCheckRes (n t rem : Nat) (ht : t < n) (m : Fin n) (b0 : ROBPBuilder (gtCNF n)) where
  builder : ROBPBuilder (gtCNF n)
  idx : Nat
  len_eq : builder.nodes.length = b0.nodes.length + 2 * rem
  pres_q : ∀ i < b0.nodes.length, robpQueriedAt builder.nodes i = robpQueriedAt b0.nodes i
  pres_eval : ∀ i < b0.nodes.length, ∀ a : Assignment (n * n),
    robpEvalAt builder.nodes a i = robpEvalAt b0.nodes a i
  idx_lt : idx < builder.nodes.length
  queried_ok : ∀ u ∈ robpQueriedAt builder.nodes idx,
    t + 1 ≤ gtVarMaxCoord n u ∨
    ((decodeGtVar n u).1.val = t ∧ t - rem ≤ (decodeGtVar n u).2.val ∧ (decodeGtVar n u).2.val < t)
  sem_ok : ∀ a : Assignment (n * n),
    a (gtVar n m ⟨t, ht⟩) = true →
    (∀ k : Fin n, k.val < t → k ≠ m → a (gtVar n m k) = false) →
    (∀ k : Fin n, k.val < t - rem → a (gtVar n ⟨t, ht⟩ k) = false) →
    Clause.eval (robpEvalAt builder.nodes a idx) a = false

/-- Build the check chain `check(t, m, j)` for `j` descending from `t` down to `t - rem`, verifying
`x_{t, j} = false` for every `j < t` when transferring the running maximum from `m` to `t`. -/
private def buildGtCheckChain (n t : Nat) (ht : t < n) (m : Fin n) (hm : m.val < t)
    (b0 : ROBPBuilder (gtCNF n)) (nextTIdx : Nat)
    (hnextLt : nextTIdx < b0.nodes.length)
    (hnextQ : ∀ u ∈ robpQueriedAt b0.nodes nextTIdx, t + 1 ≤ gtVarMaxCoord n u)
    (hnextSem : ∀ a : Assignment (n * n),
      (∀ k : Fin n, k.val < t → a (gtVar n ⟨t, ht⟩ k) = false) →
      Clause.eval (robpEvalAt b0.nodes a nextTIdx) a = false) :
    ∀ (rem : Nat), rem ≤ t → GtCheckRes n t rem ht m b0
  | 0, _ =>
      { builder := b0
        idx := nextTIdx
        len_eq := by simp only [Nat.mul_zero, Nat.add_zero]
        pres_q := fun _ _ => rfl
        pres_eval := fun _ _ _ => rfl
        idx_lt := hnextLt
        queried_ok := fun u hu => Or.inl (hnextQ u hu)
        sem_ok := fun a _ _ hlt => hnextSem a fun k hk => hlt k (by omega) }
  | rem + 1, hrem =>
      let prev := buildGtCheckChain n t ht m hm b0 nextTIdx hnextLt hnextQ hnextSem rem (by omega)
      let b := prev.builder
      let prevIdx := prev.idx
      let jVal := t - (rem + 1)
      have hjlt : jVal < t := by omega
      let jFin : Fin n := ⟨jVal, by omega⟩
      let tFin : Fin n := ⟨t, ht⟩
      let sinkClause : Clause (n * n) :=
        if jFin = m then gtAsymClause n m tFin else gtTransClause n m tFin jFin
      have hsinkMem : sinkClause ∈ gtCNF n := by
        dsimp only [sinkClause]
        by_cases hjm : jFin = m
        · rw [ite_eq_left_iff.mpr fun hn => absurd hjm hn]
          exact gtAsymClause_mem_gtCNF (fun heq => by have := congrArg Fin.val heq; dsimp only [tFin] at this; omega)
        · rw [ite_eq_right_iff.mpr fun hp => absurd hp hjm]
          exact gtTransClause_mem_gtCNF
            (fun heq => by have := congrArg Fin.val heq; dsimp only [tFin] at this; omega)
            (fun heq => by have := congrArg Fin.val heq; dsimp only [tFin, jFin] at this; omega)
            (fun heq => hjm heq.symm)
      let p1 := b.pushSink sinkClause hsinkMem
      have hsp1 := pushSink_spec b sinkClause hsinkMem
      have hprevLtB : prevIdx < b.nodes.length := prev.idx_lt
      have hprevLt1 : prevIdx < p1.1.nodes.length := by rw [hsp1.2.1]; omega
      have hsinkLt1 : p1.2 < p1.1.nodes.length := by rw [hsp1.1, hsp1.2.1]; omega
      have hninPrev : gtVar n tFin jFin ∉ robpQueriedAt p1.1.nodes prevIdx := by
        rw [hsp1.2.2.2.2.1 prevIdx hprevLtB]
        intro hmem
        rcases prev.queried_ok _ hmem with hgt | ⟨_, hge, _⟩
        · rw [gtVarMaxCoord_gtVar] at hgt
          dsimp only [tFin, jFin] at hgt
          omega
        · rw [decodeGtVar_gtVar] at hge
          dsimp only [jFin] at hge
          omega
      have hninSink : gtVar n tFin jFin ∉ robpQueriedAt p1.1.nodes p1.2 := by
        rw [hsp1.2.2.1]; intro h; cases h
      let p2 := p1.1.pushBranch (gtVar n tFin jFin) prevIdx p1.2 hprevLt1 hsinkLt1 hninPrev hninSink
      have hsp2 := pushBranch_spec p1.1 (gtVar n tFin jFin) prevIdx p1.2 hprevLt1 hsinkLt1 hninPrev hninSink
      have hlenB : b.nodes.length = b0.nodes.length + 2 * rem := prev.len_eq
      { builder := p2.1
        idx := p2.2
        len_eq := by rw [hsp2.2.1, hsp1.2.1, hlenB]; omega
        pres_q := fun i hi => by
          have hiB : i < b.nodes.length := by omega
          have hi1 : i < p1.1.nodes.length := by rw [hsp1.2.1]; omega
          rw [hsp2.2.2.2.2.1 i hi1, hsp1.2.2.2.2.1 i hiB]
          exact prev.pres_q i hi
        pres_eval := fun i hi a => by
          have hiB : i < b.nodes.length := by omega
          have hi1 : i < p1.1.nodes.length := by rw [hsp1.2.1]; omega
          rw [hsp2.2.2.2.2.2 i hi1 a, hsp1.2.2.2.2.2 i hiB a]
          exact prev.pres_eval i hi a
        idx_lt := by rw [hsp2.1, hsp2.2.1]; omega
        queried_ok := fun u hu => by
          rw [hsp2.2.2.1] at hu
          rcases List.mem_cons.mp hu with rfl | hlr
          · refine Or.inr ?_
            rw [decodeGtVar_gtVar]
            exact ⟨rfl, Nat.le_refl _, hjlt⟩
          · rcases List.mem_append.mp hlr with hl | hr
            · rw [hsp1.2.2.2.2.1 prevIdx hprevLtB] at hl
              rcases prev.queried_ok u hl with hgt | ⟨hr1, hr2, hr3⟩
              · exact Or.inl hgt
              · exact Or.inr ⟨hr1, by omega, hr3⟩
            · rw [hsp1.2.2.1] at hr; cases hr
        sem_ok := fun a hmt hmless hjless => by
          rw [hsp2.2.2.2.1 a]
          cases htj : a (gtVar n tFin jFin) with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hsp1.2.2.2.2.2 prevIdx hprevLtB a]
              refine prev.sem_ok a hmt hmless fun k hk => ?_
              by_cases hkj : k.val < jVal
              · exact hjless k hkj
              · have heq : k = jFin := Fin.ext (by dsimp only [jFin]; omega)
                subst heq; exact htj
          | true =>
              simp only [↓reduceIte]
              rw [hsp1.2.2.2.1 a]
              dsimp only [sinkClause]
              by_cases hjm : jFin = m
              · rw [ite_eq_left_iff.mpr fun hn => absurd hjm hn]
                rw [hjm] at htj
                dsimp only [tFin] at htj ⊢
                simp only [gtAsymClause, Clause.eval, List.any_cons, List.any_nil, Lit.eval,
                  hmt, htj, Bool.or_false]
                rfl
              · rw [ite_eq_right_iff.mpr fun hp => absurd hp hjm]
                have hmj : a (gtVar n m jFin) = false := hmless jFin hjlt hjm
                dsimp only [tFin] at htj ⊢
                simp only [gtTransClause, Clause.eval, List.any_cons, List.any_nil, Lit.eval,
                  hmt, htj, hmj, Bool.or_false]
                rfl }

/-- Result bundle for the stage-`t` loop over `m < k`. -/
private structure GtStageLoopRes (n t k : Nat) (nextS : GtStageState n (t + 1)) where
  builder : ROBPBuilder (gtCNF n)
  stateIdx : Fin n → Nat
  len_eq : builder.nodes.length = nextS.builder.nodes.length + k * (2 * t + 1)
  pres_q : ∀ i < nextS.builder.nodes.length,
    robpQueriedAt builder.nodes i = robpQueriedAt nextS.builder.nodes i
  pres_eval : ∀ i < nextS.builder.nodes.length, ∀ a : Assignment (n * n),
    robpEvalAt builder.nodes a i = robpEvalAt nextS.builder.nodes a i
  idx_lt : ∀ m : Fin n, m.val < k → stateIdx m < builder.nodes.length
  queried_ge : ∀ m : Fin n, m.val < k →
    ∀ u ∈ robpQueriedAt builder.nodes (stateIdx m), t ≤ gtVarMaxCoord n u
  sem_ok : ∀ m : Fin n, m.val < k → ∀ a : Assignment (n * n),
    (∀ j : Fin n, j.val < t → j ≠ m → a (gtVar n m j) = false) →
    Clause.eval (robpEvalAt builder.nodes a (stateIdx m)) a = false

/-- Single step adding `m = k` to `GtStageLoopRes n t k nextS`. -/
private def buildGtStageStep (n t : Nat) (ht : t < n) (nextS : GtStageState n (t + 1))
    (k : Nat) (hk : k + 1 ≤ t) (prev : GtStageLoopRes n t k nextS) :
    GtStageLoopRes n t (k + 1) nextS :=
  let b := prev.builder
  let f := prev.stateIdx
  let mFin : Fin n := ⟨k, by omega⟩
  let tFin : Fin n := ⟨t, ht⟩
  have hnextTLt0 : nextS.stateIdx tFin < nextS.builder.nodes.length :=
    nextS.idx_lt tFin (by dsimp only [tFin]; omega)
  have hlenB0 : b.nodes.length = nextS.builder.nodes.length + k * (2 * t + 1) := prev.len_eq
  have hnextTLt : nextS.stateIdx tFin < b.nodes.length := by omega
  have hnextTQ : ∀ u ∈ robpQueriedAt b.nodes (nextS.stateIdx tFin), t + 1 ≤ gtVarMaxCoord n u := by
    intro u hu
    rw [prev.pres_q _ hnextTLt0] at hu
    exact nextS.queried_ge tFin (by dsimp only [tFin]; omega) u hu
  have hnextTSem : ∀ a : Assignment (n * n),
      (∀ j : Fin n, j.val < t → a (gtVar n tFin j) = false) →
      Clause.eval (robpEvalAt b.nodes a (nextS.stateIdx tFin)) a = false := by
    intro a hall
    rw [prev.pres_eval _ hnextTLt0 a]
    refine nextS.sem_ok tFin (by dsimp only [tFin]; omega) a fun j hj hne => ?_
    have hlt : j.val < t := by
      have hneV : j.val ≠ t := fun heq => hne (Fin.ext heq)
      omega
    exact hall j hlt
  let chain := buildGtCheckChain n t ht mFin (by dsimp only [mFin]; omega)
    b (nextS.stateIdx tFin) hnextTLt hnextTQ hnextTSem t (Nat.le_refl t)
  let b1 := chain.builder
  let chkIdx := chain.idx
  have hlen10 : b1.nodes.length = b.nodes.length + 2 * t := chain.len_eq
  have hnextMLt0 : nextS.stateIdx mFin < nextS.builder.nodes.length :=
    nextS.idx_lt mFin (by dsimp only [mFin]; omega)
  have hnextMLtB : nextS.stateIdx mFin < b.nodes.length := by omega
  have hnextMLt1 : nextS.stateIdx mFin < b1.nodes.length := by omega
  have hninM : gtVar n mFin tFin ∉ robpQueriedAt b1.nodes (nextS.stateIdx mFin) := by
    rw [chain.pres_q _ hnextMLtB, prev.pres_q _ hnextMLt0]
    intro hmem
    have hge := nextS.queried_ge mFin (by dsimp only [mFin]; omega) _ hmem
    rw [gtVarMaxCoord_gtVar] at hge
    dsimp only [mFin, tFin] at hge
    omega
  have hninChk : gtVar n mFin tFin ∉ robpQueriedAt b1.nodes chkIdx := by
    intro hmem
    rcases chain.queried_ok _ hmem with hgt | ⟨hr1, _, _⟩
    · rw [gtVarMaxCoord_gtVar] at hgt
      dsimp only [mFin, tFin] at hgt
      omega
    · rw [decodeGtVar_gtVar] at hr1
      dsimp only [mFin] at hr1
      omega
  let pushed := b1.pushBranch (gtVar n mFin tFin) (nextS.stateIdx mFin) chkIdx
    hnextMLt1 chain.idx_lt hninM hninChk
  have hsp := pushBranch_spec b1 (gtVar n mFin tFin) (nextS.stateIdx mFin) chkIdx
    hnextMLt1 chain.idx_lt hninM hninChk
  let f' : Fin n → Nat := fun m => if m = mFin then pushed.2 else f m
  { builder := pushed.1
    stateIdx := f'
    len_eq := by
      have h1 : pushed.1.nodes.length = b1.nodes.length + 1 := hsp.2.1
      have h2 : b1.nodes.length = b.nodes.length + 2 * t := chain.len_eq
      have h3 : b.nodes.length = nextS.builder.nodes.length + k * (2 * t + 1) := prev.len_eq
      have h4 : (k + 1) * (2 * t + 1) = k * (2 * t + 1) + (2 * t + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega
    pres_q := fun i hi => by
      have h3 : b.nodes.length = nextS.builder.nodes.length + k * (2 * t + 1) := prev.len_eq
      have h2 : b1.nodes.length = b.nodes.length + 2 * t := chain.len_eq
      have hiB : i < b.nodes.length := by omega
      have hi1 : i < b1.nodes.length := by omega
      rw [hsp.2.2.2.2.1 i hi1, chain.pres_q i hiB]
      exact prev.pres_q i hi
    pres_eval := fun i hi a => by
      have h3 : b.nodes.length = nextS.builder.nodes.length + k * (2 * t + 1) := prev.len_eq
      have h2 : b1.nodes.length = b.nodes.length + 2 * t := chain.len_eq
      have hiB : i < b.nodes.length := by omega
      have hi1 : i < b1.nodes.length := by omega
      rw [hsp.2.2.2.2.2 i hi1 a, chain.pres_eval i hiB a]
      exact prev.pres_eval i hi a
    idx_lt := fun m hm => by
      dsimp only [f']
      by_cases hmm : m = mFin
      · rw [ite_eq_left_iff.mpr fun hn => absurd hmm hn, hsp.1, hsp.2.1]; omega
      · rw [ite_eq_right_iff.mpr fun hp => absurd hp hmm]
        have hlt : m.val < k := by
          have hne : m.val ≠ k := fun heq => hmm (Fin.ext heq)
          omega
        have hltB : f m < b.nodes.length := prev.idx_lt m hlt
        have hlen1 : b1.nodes.length = b.nodes.length + 2 * t := chain.len_eq
        have hlenP : pushed.1.nodes.length = b1.nodes.length + 1 := hsp.2.1
        omega
    queried_ge := fun m hm u hu => by
      dsimp only [f'] at hu
      by_cases hmm : m = mFin
      · rw [ite_eq_left_iff.mpr fun hn => absurd hmm hn] at hu
        rw [hsp.2.2.1] at hu
        rcases List.mem_cons.mp hu with rfl | hlr
        · rw [gtVarMaxCoord_gtVar]; dsimp only [mFin, tFin]; omega
        · rcases List.mem_append.mp hlr with hl | hr
          · rw [chain.pres_q _ hnextMLtB, prev.pres_q _ hnextMLt0] at hl
            have := nextS.queried_ge mFin (by dsimp only [mFin]; omega) u hl; omega
          · rcases chain.queried_ok u hr with hgt | ⟨hr1, _, _⟩
            · omega
            · dsimp only [gtVarMaxCoord]; omega
      · rw [ite_eq_right_iff.mpr fun hp => absurd hp hmm] at hu
        have hlt : m.val < k := by
          have hne : m.val ≠ k := fun heq => hmm (Fin.ext heq)
          omega
        have hltB : f m < b.nodes.length := prev.idx_lt m hlt
        have hlen1 : b1.nodes.length = b.nodes.length + 2 * t := chain.len_eq
        have hlt1 : f m < b1.nodes.length := by omega
        rw [hsp.2.2.2.2.1 (f m) hlt1, chain.pres_q (f m) hltB] at hu
        exact prev.queried_ge m hlt u hu
    sem_ok := fun m hm a hall => by
      dsimp only [f']
      by_cases hmm : m = mFin
      · rw [ite_eq_left_iff.mpr fun hn => absurd hmm hn, hsp.2.2.2.1 a]
        rw [hmm] at hall
        cases hmt : a (gtVar n mFin tFin) with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [chain.pres_eval _ hnextMLtB a, prev.pres_eval _ hnextMLt0 a]
            refine nextS.sem_ok mFin (by dsimp only [mFin]; omega) a fun j hj hne => ?_
            by_cases hjt : j.val < t
            · exact hall j hjt hne
            · have heqt : j = tFin := Fin.ext (by dsimp only [tFin]; omega)
              rw [heqt]; exact hmt
        | true =>
            simp only [↓reduceIte]
            exact chain.sem_ok a hmt hall (fun _ hk => by omega)
      · rw [ite_eq_right_iff.mpr fun hp => absurd hp hmm]
        have hlt : m.val < k := by
          have hne : m.val ≠ k := fun heq => hmm (Fin.ext heq)
          omega
        have hltB : f m < b.nodes.length := prev.idx_lt m hlt
        have hlen1 : b1.nodes.length = b.nodes.length + 2 * t := chain.len_eq
        have hlt1 : f m < b1.nodes.length := by omega
        rw [hsp.2.2.2.2.2 (f m) hlt1 a, chain.pres_eval (f m) hltB a]
        exact prev.sem_ok m hlt a hall }

/-- Inner loop building all `m < t` states at stage `t` from stage `t + 1`. -/
private def buildGtStageLoop (n t : Nat) (ht : t < n) (nextS : GtStageState n (t + 1)) :
    ∀ (k : Nat), k ≤ t → GtStageLoopRes n t k nextS
  | 0, _ =>
      { builder := nextS.builder
        stateIdx := fun _ => 0
        len_eq := by simp only [Nat.zero_mul, Nat.add_zero]
        pres_q := fun _ _ => rfl
        pres_eval := fun _ _ _ => rfl
        idx_lt := fun _ h => by omega
        queried_ge := fun _ h => by omega
        sem_ok := fun _ h => by omega }
  | k + 1, hk =>
      buildGtStageStep n t ht nextS k hk (buildGtStageLoop n t ht nextS k (by omega))

private def castGtStage {n t₁ t₂ : Nat} (h : t₁ = t₂) (S : GtStageState n t₁) :
    GtStageState n t₂ where
  builder := S.builder
  stateIdx := S.stateIdx
  idx_lt m hm := S.idx_lt m (h ▸ hm)
  queried_ge m hm u hu := h ▸ S.queried_ge m (h ▸ hm) u hu
  sem_ok m hm a hall := S.sem_ok m (h ▸ hm) a fun j hj hne => hall j (h ▸ hj) hne

/-- Backward stage induction from `t = n` down to `t = n - rem` (`rem < n`). -/
private def buildGtStages (n : Nat) :
    ∀ (rem : Nat), rem < n →
      { S : GtStageState n (n - rem) //
        S.builder.nodes.length ≤ n + rem * n * (2 * n + 1) }
  | 0, _ =>
      let b0 := buildGtBaseStage n
      ⟨castGtStage (Nat.sub_zero n).symm b0.val,
        by simp only [castGtStage, Nat.zero_mul, Nat.add_zero]; exact Nat.le_of_eq b0.property⟩
  | rem + 1, hrem =>
      let prev := buildGtStages n rem (by omega)
      let t := n - (rem + 1)
      have ht : t < n := by omega
      have hsucc : n - rem = t + 1 := by omega
      let nextS : GtStageState n (t + 1) := castGtStage hsucc prev.val
      have hprevLen : nextS.builder.nodes.length ≤ n + rem * n * (2 * n + 1) := prev.property
      let loop := buildGtStageLoop n t ht nextS t (Nat.le_refl t)
      ⟨{ builder := loop.builder
         stateIdx := loop.stateIdx
         idx_lt := loop.idx_lt
         queried_ge := loop.queried_ge
         sem_ok := loop.sem_ok },
        by
          have h1 : loop.builder.nodes.length = nextS.builder.nodes.length + t * (2 * t + 1) :=
            loop.len_eq
          have h2 : t * (2 * t + 1) ≤ n * (2 * n + 1) :=
            Nat.mul_le_mul (Nat.le_of_lt ht) (by omega)
          have h3 : (rem + 1) * n * (2 * n + 1) = rem * n * (2 * n + 1) + n * (2 * n + 1) := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
          dsimp only at h1 ⊢
          omega⟩

/-- Explicit running-maximum `SearchROBP (gtCNF n)` for every `n ≥ 1`. -/
def gtSearchROBP (n : Nat) (hn : 1 ≤ n) : SearchROBP (gtCNF n) :=
  let st := buildGtStages n (n - 1) (by omega)
  let S : GtStageState n 1 := castGtStage (by omega : n - (n - 1) = 1) st.val
  let rootIdx := S.stateIdx ⟨0, hn⟩
  have hrootLt : rootIdx < S.builder.nodes.length := S.idx_lt ⟨0, hn⟩ Nat.zero_lt_one
  let trimmed := S.builder.nodes.take (rootIdx + 1)
  have htrimLen : trimmed.length = rootIdx + 1 := by
    dsimp only [trimmed]; rw [List.length_take]; omega
  { nodes := trimmed
    valid := robpNodesValid_take S.builder.valid (rootIdx + 1)
    nonempty := by intro h; rw [h] at htrimLen; cases htrimLen
    correct := fun a => by
      rw [htrimLen, Nat.add_sub_cancel]
      rw [robpEvalAt_take S.builder.valid a (rootIdx + 1) rootIdx (Nat.lt_succ_self _) hrootLt]
      exact S.sem_ok ⟨0, hn⟩ Nat.zero_lt_one a (fun j hj hne => by
        exfalso
        have hj0 : j = ⟨0, hn⟩ := Fin.ext (Nat.lt_one_iff.mp hj)
        exact hne hj0) }

/-- Size upper bound on `gtSearchROBP n hn`: at most `3 * n ^ 3 + n` nodes. -/
theorem gtSearchROBP_size_le (n : Nat) (hn : 1 ≤ n) :
    (gtSearchROBP n hn).size ≤ 3 * n ^ 3 + n := by
  dsimp only [gtSearchROBP, SearchROBP.size, castGtStage]
  have htake : ((buildGtStages n (n - 1) (by omega)).val.builder.nodes.take
      ((buildGtStages n (n - 1) (by omega)).val.stateIdx ⟨0, hn⟩ + 1)).length ≤
      (buildGtStages n (n - 1) (by omega)).val.builder.nodes.length := by
    rw [List.length_take]
    exact Nat.min_le_right _ _
  have hst : (buildGtStages n (n - 1) (by omega)).val.builder.nodes.length ≤
      n + (n - 1) * n * (2 * n + 1) := (buildGtStages n (n - 1) (by omega)).property
  have hcub : (n - 1) * n * (2 * n + 1) ≤ 3 * n ^ 3 := by
    have hle1 : (n - 1) * n ≤ n * n := Nat.mul_le_mul_right n (Nat.sub_le n 1)
    have hle2 : (n - 1) * n * (2 * n + 1) ≤ n * n * (3 * n) :=
      Nat.mul_le_mul hle1 (by omega)
    have hpow : n * n * (3 * n) = 3 * n ^ 3 := by
      rw [Nat.pow_succ, Nat.pow_two]
      have hcomm : n * n * (3 * n) = 3 * (n * n * n) := by
        rw [Nat.mul_comm 3 n, ← Nat.mul_assoc, Nat.mul_comm (n * n * n) 3]
      exact hcomm
    omega
  exact Nat.le_trans htake (Nat.le_trans hst (by omega))

/-- **Stålmarck (1996) / Bonet–Esteban–Galesi–Johannsen (2001) Upper Bound:**
For every `n ≥ 1`, `gtCNF n` admits a certified Regular Resolution refutation of size
`≤ 3 * n ^ 3 + n` (compiled directly from the `O(n^3)` running-maximum `SearchROBP`). -/
theorem gtCNF_regularRes_poly_refutation (n : Nat) (hn : 1 ≤ n) :
    ∃ π : RegularResProof (gtCNF n), π.size ≤ 3 * n ^ 3 + n := by
  obtain ⟨π, hsz⟩ := searchROBP_to_regularRes (gtSearchROBP n hn)
  exact ⟨π, hsz ▸ gtSearchROBP_size_le n hn⟩

/-- **Constructive Unsatisfiability of `GT_n`:**
For every `n ≥ 1`, `gtCNF n` is unsatisfiable and `unSatWord (encodeFormula (gtFormula n)) = true`. -/
theorem gtCNF_unsat (n : Nat) (hn : 1 ≤ n) :
    (gtCNF n).Unsatisfiable ∧
    OptimalProofSystems.unSatWord (SATCertificate.encodeFormula (gtFormula n)) = true := by
  obtain ⟨π, _⟩ := gtCNF_regularRes_poly_refutation n hn
  exact ⟨regularRes_sound π, regularRes_sound_unSatWord π⟩

/-! ## Section 3: Exponential `2 ^ (n - 1)` Tree-Resolution Lower Bound on `GT_n` -/

/-- State of the Pudlák–Impagliazzo Delayer on `gtCNF n`: the current partial assignment plus a
duplicate-free linear order `ord` of settled elements placed strictly below all unsettled elements. -/
structure GTDelayerState (n : Nat) where
  assign : PartialAssign (n * n)
  ord : List (Fin n)

/-- Delayer invariant for `GT_n`: `ord` is duplicate-free, every `true` comparison `i < j` has
either `pos(i) < pos(j)` inside `ord` or `i ∈ ord ∧ j ∉ ord`, and every `false` comparison `¬(i < j)`
has either `pos(j) < pos(i)` inside `ord` or `i ∉ ord ∧ j ∈ ord`. -/
def gtDelayerInv {n : Nat} (s : GTDelayerState n) : Prop :=
  s.ord.Nodup ∧
  (∀ i j : Fin n, i ≠ j → s.assign (gtVar n i j) = some true →
    (i ∈ s.ord ∧ j ∈ s.ord ∧ posInList i s.ord < posInList j s.ord) ∨
    (i ∈ s.ord ∧ j ∉ s.ord)) ∧
  (∀ i j : Fin n, i ≠ j → s.assign (gtVar n i j) = some false →
    (i ∈ s.ord ∧ j ∈ s.ord ∧ posInList j s.ord < posInList i s.ord) ∨
    (i ∉ s.ord ∧ j ∈ s.ord))

private theorem memBool_eq_true_local {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    memBool x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => exact Iff.intro (fun h => by cases h) (fun h => by cases h)
  | cons y ys ih =>
      dsimp only [memBool, List.any_cons]
      constructor
      · intro h
        rcases (Bool.or_eq_true _ _).mp h with hxy | hys
        · exact (of_decide_eq_true hxy) ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem y (ih.mp hys)
      · intro h
        rcases List.mem_cons.mp h with rfl | hys
        · exact (Bool.or_eq_true _ _).mpr (Or.inl (decide_eq_true rfl))
        · exact (Bool.or_eq_true _ _).mpr (Or.inr (ih.mpr hys))

private theorem exists_unsettled_ne {n : Nat} (ord : List (Fin n)) (i : Fin n)
    (hlen : ord.length + 2 ≤ n) : ∃ u : Fin n, u ∉ ord ∧ u ≠ i := by
  let cands := (List.finRange n).filter (fun x => !memBool x ord && decide (x ≠ i))
  cases hc : cands with
  | cons u _ =>
      have hmem : u ∈ cands := hc ▸ List.mem_cons_self
      have hf := (List.mem_filter.mp hmem).2
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hf
      refine ⟨u, fun hu => ?_, hf.2⟩
      have ht := memBool_eq_true_local.mpr hu
      rw [hf.1] at ht; cases ht
  | nil =>
      exfalso
      have hsub : ∀ x ∈ List.finRange n, x ∈ i :: ord := fun x hx => by
        by_cases hxi : x = i
        · exact hxi ▸ List.mem_cons_self
        · by_cases hxo : x ∈ ord
          · exact List.mem_cons_of_mem i hxo
          · exfalso
            have hmf : memBool x ord = false := by
              cases hm : memBool x ord with
              | false => rfl
              | true => exact False.elim (hxo (memBool_eq_true_local.mp hm))
            have hin : x ∈ cands := List.mem_filter.mpr ⟨hx, by
              simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
              exact ⟨hmf, hxi⟩⟩
            rw [hc] at hin; cases hin
      have hle := nodup_length_le_of_subset (List.finRange n) (i :: ord) (List.nodup_finRange n) hsub
      simp only [List.length_finRange, List.length_cons] at hle
      omega

/-- As long as `s.ord.length + 2 ≤ n`, no clause of `gtCNF n` is falsified by `s.assign`. -/
theorem gtDelayer_no_falsified (n : Nat) (s : GTDelayerState n) (hs : gtDelayerInv s)
    (hlt : s.ord.length + 2 ≤ n) : (gtCNF n).hasFalsifiedClause s.assign = false := by
  obtain ⟨_, hT, hF⟩ := hs
  let rest := (List.finRange n).filter (fun x => !memBool x s.ord)
  let full := s.ord ++ rest
  have hmemFull : ∀ x : Fin n, x ∈ full := fun x => by
    cases hm : memBool x s.ord with
    | true => exact List.mem_append_left _ (memBool_eq_true_local.mp hm)
    | false =>
        refine List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_finRange x, ?_⟩)
        rw [hm]; rfl
  have hpos_ord_lt_rest : ∀ u v : Fin n, u ∈ s.ord → v ∉ s.ord →
      posInList u full < posInList v full := fun u v hu hv => by
    rw [posInList_append_left hu, posInList_append_right hv]
    have := posInList_lt_length hu; omega
  let aFull : Assignment (n * n) := fun v =>
    let ij := decodeGtVar n v
    decide (posInList ij.1 full < posInList ij.2 full)
  have haFull_gtVar : ∀ i j : Fin n,
      aFull (gtVar n i j) = decide (posInList i full < posInList j full) := fun i j => by
    dsimp only [aFull]; rw [decodeGtVar_gtVar]
  have hagree : ∀ i j : Fin n, i ≠ j → ∀ b : Bool,
      s.assign (gtVar n i j) = some b → aFull (gtVar n i j) = b := by
    intro i j hij b hb
    rw [haFull_gtVar]
    cases b with
    | true =>
        apply decide_eq_true
        rcases hT i j hij hb with ⟨hi, hj, hltP⟩ | ⟨hi, hj⟩
        · rw [posInList_append_left hi, posInList_append_left hj]; exact hltP
        · exact hpos_ord_lt_rest i j hi hj
    | false =>
        apply decide_eq_false
        rcases hF i j hij hb with ⟨hi, hj, hltP⟩ | ⟨hi, hj⟩
        · rw [posInList_append_left hi, posInList_append_left hj]; omega
        · have := hpos_ord_lt_rest j i hj hi; omega
  cases hhas : (gtCNF n).hasFalsifiedClause s.assign with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨c, hc_mem, hc_fal⟩ := List.any_eq_true.mp hhas
      dsimp only [gtCNF] at hc_mem
      rcases List.mem_append.mp hc_mem with hc12 | hcNM
      · rcases List.mem_append.mp hc12 with hcAsym | hcTrans
        · dsimp only [gtAsymClauses] at hcAsym
          obtain ⟨i, _, hj_mem⟩ := List.mem_flatMap.mp hcAsym
          obtain ⟨j, hjf, rfl⟩ := List.mem_map.mp hj_mem
          have hij : i ≠ j := (of_decide_eq_true (List.mem_filter.mp hjf).2).symm
          have hf := (Clause.falsifiedBy_iff s.assign _).mp hc_fal
          have h1 := hf ⟨gtVar n i j, false⟩ List.mem_cons_self
          have h2 := hf ⟨gtVar n j i, false⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
          simp only [Bool.not_false] at h1 h2
          have ha1 := hagree i j hij true h1
          have ha2 := hagree j i hij.symm true h2
          rw [haFull_gtVar] at ha1 ha2
          have hp1 := of_decide_eq_true ha1
          have hp2 := of_decide_eq_true ha2
          omega
        · dsimp only [gtTransClauses] at hcTrans
          obtain ⟨i, _, hj_mem⟩ := List.mem_flatMap.mp hcTrans
          obtain ⟨j, hjf, hk_mem⟩ := List.mem_flatMap.mp hj_mem
          obtain ⟨k, hkf, rfl⟩ := List.mem_map.mp hk_mem
          have hij : i ≠ j := (of_decide_eq_true (List.mem_filter.mp hjf).2).symm
          have hkf2 := (List.mem_filter.mp hkf).2
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hkf2
          have hik : i ≠ k := hkf2.1.symm
          have hjk : j ≠ k := hkf2.2.symm
          have hf := (Clause.falsifiedBy_iff s.assign _).mp hc_fal
          have h1 := hf ⟨gtVar n i j, false⟩ List.mem_cons_self
          have h2 := hf ⟨gtVar n j k, false⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
          have h3 := hf ⟨gtVar n i k, true⟩
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          simp only [Bool.not_false, Bool.not_true] at h1 h2 h3
          have ha1 := hagree i j hij true h1
          have ha2 := hagree j k hjk true h2
          have ha3 := hagree i k hik false h3
          rw [haFull_gtVar] at ha1 ha2 ha3
          have hp1 := of_decide_eq_true ha1
          have hp2 := of_decide_eq_true ha2
          have hp3 : ¬(posInList i full < posInList k full) := fun hlt3 => by
            have := decide_eq_true hlt3; rw [ha3] at this; cases this
          omega
      · dsimp only [gtNoMaxClauses] at hcNM
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hcNM
        obtain ⟨u, hu_nin, hu_ne⟩ := exists_unsettled_ne s.ord i hlt
        have hlitMem : ⟨gtVar n i u, true⟩ ∈ gtNoMaxClause n i :=
          List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨List.mem_finRange u, decide_eq_true hu_ne⟩, rfl⟩
        have hfal := (Clause.falsifiedBy_iff s.assign _).mp hc_fal _ hlitMem
        simp only [Bool.not_true] at hfal
        rcases hF i u hu_ne.symm hfal with ⟨_, hu_in, _⟩ | ⟨_, hu_in⟩
        · exact hu_nin hu_in
        · exact hu_nin hu_in

private theorem gtDelayerInv_set_same_ord {n : Nat} {s : GTDelayerState n} (hs : gtDelayerInv s)
    {v : Fin n × Fin n} {b : Bool}
    (hnew : v.1 ≠ v.2 →
      match b with
      | true => (v.1 ∈ s.ord ∧ v.2 ∈ s.ord ∧ posInList v.1 s.ord < posInList v.2 s.ord) ∨
                (v.1 ∈ s.ord ∧ v.2 ∉ s.ord)
      | false => (v.1 ∈ s.ord ∧ v.2 ∈ s.ord ∧ posInList v.2 s.ord < posInList v.1 s.ord) ∨
                 (v.1 ∉ s.ord ∧ v.2 ∈ s.ord)) :
    gtDelayerInv ⟨assignSet s.assign (gtVar n v.1 v.2) b, s.ord⟩ := by
  obtain ⟨hnd, hT, hF⟩ := hs
  refine ⟨hnd, fun i j hij heq => ?_, fun i j hij heq => ?_⟩
  · dsimp only at heq
    by_cases hvar : gtVar n i j = gtVar n v.1 v.2
    · obtain ⟨rfl, rfl⟩ := gtVar_injective hvar
      rw [assignSet_self] at heq
      have hb : b = true := Option.some.inj heq
      subst hb
      exact hnew hij
    · rw [assignSet_ne s.assign hvar] at heq
      exact hT i j hij heq
  · dsimp only at heq
    by_cases hvar : gtVar n i j = gtVar n v.1 v.2
    · obtain ⟨rfl, rfl⟩ := gtVar_injective hvar
      rw [assignSet_self] at heq
      have hb : b = false := Option.some.inj heq
      subst hb
      exact hnew hij
    · rw [assignSet_ne s.assign hvar] at heq
      exact hF i j hij heq

private theorem gtDelayerInv_append {n : Nat} {s : GTDelayerState n} (hs : gtDelayerInv s)
    {i j w : Fin n} (hij : i ≠ j) (hwnin : w ∉ s.ord) {b : Bool}
    (hnew :
      match b with
      | true => (i ∈ s.ord ++ [w] ∧ j ∈ s.ord ++ [w] ∧
                  posInList i (s.ord ++ [w]) < posInList j (s.ord ++ [w])) ∨
                (i ∈ s.ord ++ [w] ∧ j ∉ s.ord ++ [w])
      | false => (i ∈ s.ord ++ [w] ∧ j ∈ s.ord ++ [w] ∧
                   posInList j (s.ord ++ [w]) < posInList i (s.ord ++ [w])) ∨
                 (i ∉ s.ord ++ [w] ∧ j ∈ s.ord ++ [w])) :
    gtDelayerInv ⟨assignSet s.assign (gtVar n i j) b, s.ord ++ [w]⟩ := by
  obtain ⟨hnd, hT, hF⟩ := hs
  have hnd' : (s.ord ++ [w]).Nodup := by
    refine List.nodup_append.mpr ⟨hnd, List.nodup_singleton w, fun a ha b' hb' heq => ?_⟩
    rw [List.mem_singleton] at hb'
    subst hb'; subst heq
    exact hwnin ha
  refine ⟨hnd', fun u v huv heq => ?_, fun u v huv heq => ?_⟩
  · dsimp only at heq
    by_cases hvar : gtVar n u v = gtVar n i j
    · obtain ⟨rfl, rfl⟩ := gtVar_injective hvar
      rw [assignSet_self] at heq
      have hb : b = true := Option.some.inj heq
      subst hb; exact hnew
    · rw [assignSet_ne s.assign hvar] at heq
      rcases hT u v huv heq with ⟨hu, hv, hltP⟩ | ⟨hu, hv⟩
      · refine Or.inl ⟨List.mem_append_left _ hu, List.mem_append_left _ hv, ?_⟩
        rw [posInList_append_left hu, posInList_append_left hv]; exact hltP
      · by_cases hvw : v = w
        · subst hvw
          refine Or.inl ⟨List.mem_append_left _ hu, List.mem_append_right _ List.mem_cons_self, ?_⟩
          rw [posInList_append_left hu, posInList_append_singleton hwnin]
          exact posInList_lt_length hu
        · refine Or.inr ⟨List.mem_append_left _ hu, fun hm => ?_⟩
          rcases List.mem_append.mp hm with h1 | h2
          · exact hv h1
          · exact hvw (List.mem_singleton.mp h2)
  · dsimp only at heq
    by_cases hvar : gtVar n u v = gtVar n i j
    · obtain ⟨rfl, rfl⟩ := gtVar_injective hvar
      rw [assignSet_self] at heq
      have hb : b = false := Option.some.inj heq
      subst hb; exact hnew
    · rw [assignSet_ne s.assign hvar] at heq
      rcases hF u v huv heq with ⟨hu, hv, hltP⟩ | ⟨hu, hv⟩
      · refine Or.inl ⟨List.mem_append_left _ hu, List.mem_append_left _ hv, ?_⟩
        rw [posInList_append_left hu, posInList_append_left hv]; exact hltP
      · by_cases huw : u = w
        · subst huw
          refine Or.inl ⟨List.mem_append_right _ List.mem_cons_self, List.mem_append_left _ hv, ?_⟩
          rw [posInList_append_left hv, posInList_append_singleton hwnin]
          exact posInList_lt_length hv
        · refine Or.inr ⟨fun hm => ?_, List.mem_append_left _ hv⟩
          rcases List.mem_append.mp hm with h1 | h2
          · exact hu h1
          · exact huw (List.mem_singleton.mp h2)

/-- Concrete Pudlák–Impagliazzo `DelayerStrategy` for `gtCNF n` with potential `(n - 1) - s.ord.length`. -/
def gtDelayer (n : Nat) : DelayerStrategy (gtCNF n) where
  State := GTDelayerState n
  assignOf := GTDelayerState.assign
  pot s := (n - 1) - s.ord.length
  Inv := gtDelayerInv
  no_falsified s hs hpos := gtDelayer_no_falsified n s hs (by omega)
  move s hs _ v hv := by
    let ij := decodeGtVar n v
    let i := ij.1
    let j := ij.2
    have hv_eq : gtVar n i j = v := gtVar_decodeGtVar n v
    rw [← hv_eq] at hv ⊢
    by_cases hij : i = j
    · refine Or.inl ⟨⟨assignSet s.assign (gtVar n i j) false, s.ord⟩, ?_, rfl, Nat.le_refl _⟩
      exact gtDelayerInv_set_same_ord hs (fun hne => False.elim (hne hij))
    · cases hmi : memBool i s.ord with
      | true =>
        have hi : i ∈ s.ord := memBool_eq_true_local.mp hmi
        cases hmj : memBool j s.ord with
        | true =>
          have hj : j ∈ s.ord := memBool_eq_true_local.mp hmj
          by_cases hlt : posInList i s.ord < posInList j s.ord
          · refine Or.inr (Or.inl ⟨⟨assignSet s.assign (gtVar n i j) true, s.ord⟩, ?_, rfl, Nat.le_refl _⟩)
            exact gtDelayerInv_set_same_ord hs (fun _ => Or.inl ⟨hi, hj, hlt⟩)
          · refine Or.inl ⟨⟨assignSet s.assign (gtVar n i j) false, s.ord⟩, ?_, rfl, Nat.le_refl _⟩
            have hnePos : posInList i s.ord ≠ posInList j s.ord := fun heq =>
              hij (eq_of_posInList_eq hi hj heq)
            have hgt : posInList j s.ord < posInList i s.ord := by omega
            exact gtDelayerInv_set_same_ord (v := (i, j)) hs (fun _ => Or.inl ⟨hi, hj, hgt⟩)
        | false =>
          have hj : j ∉ s.ord := fun hm => by rw [memBool_eq_true_local.mpr hm] at hmj; cases hmj
          refine Or.inr (Or.inl ⟨⟨assignSet s.assign (gtVar n i j) true, s.ord⟩, ?_, rfl, Nat.le_refl _⟩)
          exact gtDelayerInv_set_same_ord hs (fun _ => Or.inr ⟨hi, hj⟩)
      | false =>
        have hi : i ∉ s.ord := fun hm => by rw [memBool_eq_true_local.mpr hm] at hmi; cases hmi
        cases hmj : memBool j s.ord with
        | true =>
          have hj : j ∈ s.ord := memBool_eq_true_local.mp hmj
          refine Or.inl ⟨⟨assignSet s.assign (gtVar n i j) false, s.ord⟩, ?_, rfl, Nat.le_refl _⟩
          exact gtDelayerInv_set_same_ord hs (fun _ => Or.inr ⟨hi, hj⟩)
        | false =>
          have hj : j ∉ s.ord := fun hm => by rw [memBool_eq_true_local.mpr hm] at hmj; cases hmj
          refine Or.inr (Or.inr
            ⟨⟨assignSet s.assign (gtVar n i j) false, s.ord ++ [j]⟩,
             ⟨assignSet s.assign (gtVar n i j) true, s.ord ++ [i]⟩,
             ?_, ?_, rfl, rfl, ?_, ?_⟩)
          · refine gtDelayerInv_append hs hij hj ?_
            refine Or.inr ⟨fun hm => ?_, List.mem_append_right _ List.mem_cons_self⟩
            rcases List.mem_append.mp hm with h1 | h2
            · exact hi h1
            · exact hij (List.mem_singleton.mp h2)
          · refine gtDelayerInv_append hs hij hi ?_
            refine Or.inr ⟨List.mem_append_right _ List.mem_cons_self, fun hm => ?_⟩
            rcases List.mem_append.mp hm with h1 | h2
            · exact hj h1
            · exact hij (List.mem_singleton.mp h2).symm
          · simp only [List.length_append, List.length_singleton]; omega
          · simp only [List.length_append, List.length_singleton]; omega

/-- **Bonet–Esteban–Galesi–Johannsen (2001) Exponential `GT_n` Tree-Resolution Lower Bound:**
Every `TreeResProof (gtCNF n)` has at least `2 ^ (n - 1)` leaves and size `≥ 2 ^ (n - 1) ≥ 2 ^ (n - 2)`. -/
theorem gtCNF_treeRes_exp_lower_bound (n : Nat) (t : TreeResProof (gtCNF n)) :
    2 ^ (n - 1) ≤ t.tree.leaves ∧ 2 ^ (n - 1) ≤ t.tree.size ∧ 2 ^ (n - 2) ≤ t.tree.size := by
  let d := t.toDPLL
  let s₀ : GTDelayerState n := ⟨emptyAssign (n * n), []⟩
  have hs₀ : gtDelayerInv s₀ :=
    ⟨List.nodup_nil, (fun _ _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  have hlb := prover_delayer_dpll_lower_bound (gtDelayer n) d.tree s₀ hs₀ d.valid
  have hpot : (gtDelayer n).pot s₀ = n - 1 := by
    dsimp only [gtDelayer, s₀, List.length_nil]; omega
  rw [hpot] at hlb
  have hd_le : d.tree.leaves ≤ t.tree.leaves := treeResToDPLL_leaves_le t.tree (emptyAssign (n * n))
  have hl_le : t.tree.leaves ≤ t.tree.size := t.tree.leaves_le_size
  have hpow : 2 ^ (n - 2) ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
  exact ⟨Nat.le_trans hlb hd_le, Nat.le_trans (Nat.le_trans hlb hd_le) hl_le,
    Nat.le_trans hpow (Nat.le_trans (Nat.le_trans hlb hd_le) hl_le)⟩

/-! ## Section 4: Strict Polynomial-Simulation Separation `TreeRes ⊊_p RegularRes` -/

private theorem two_pow_gt_poly_base : ∀ r : Nat, 4 ≤ r → r ^ 2 ≤ 2 ^ r
  | 0, h | 1, h | 2, h | 3, h => by omega
  | 4, _ => by decide
  | r + 5, _ => by
      have ih := two_pow_gt_poly_base (r + 4) (by omega)
      have hsq1 : (r + 5) ^ 2 = (r + 4) ^ 2 + 2 * (r + 4) + 1 := by
        have heq : r + 5 = (r + 4) + 1 := by omega
        rw [heq, Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
      have hsq2 : 2 * (r + 4) + 1 ≤ (r + 4) ^ 2 := by
        rw [Nat.pow_two]
        have := Nat.mul_le_mul_right (r + 4) (by omega : 4 ≤ r + 4)
        omega
      rw [Nat.pow_succ 2 (r + 4)]
      omega

private theorem lt_two_pow_self : ∀ m : Nat, m < 2 ^ m
  | 0 => by decide
  | m + 1 => by
      have ih := lt_two_pow_self m
      rw [Nat.pow_succ]; omega

/-- **Strict Separation `TreeRes ⊊_p RegularRes` (`0` custom axioms):**
1. Every `TreeResProof` simulates linearly inside `RegularResProof` (`≤ 2 * t.tree.size`).
2. Conversely, no polynomial `(c, k)` bounds `TreeResProof` size in terms of `RegularResProof`
   size: on `gtCNF n`, `RegularResProof` has size `≤ 3 * n ^ 3 + n` while every `TreeResProof`
   requires size `≥ 2 ^ (n - 1) > c * (3 * n ^ 3 + n + 1) ^ k`. -/
theorem treeRes_strictly_p_dominated_by_regularRes :
    (∀ {n : Nat} {cnf : CNF n} (t : TreeResProof cnf),
      ∃ π : RegularResProof cnf, π.size ≤ 2 * t.tree.size) ∧
    (∀ c k : Nat, ∃ n : Nat, 2 ≤ n ∧
      (gtCNF n).Unsatisfiable ∧
      OptimalProofSystems.unSatWord (SATCertificate.encodeFormula (gtFormula n)) = true ∧
      (∃ π : RegularResProof (gtCNF n), π.size ≤ 3 * n ^ 3 + n) ∧
      (∀ t : TreeResProof (gtCNF n), c * (3 * n ^ 3 + n + 1) ^ k < t.tree.size)) := by
  refine ⟨fun t => let ⟨π, _, hsz⟩ := treeRes_to_regularRes t; ⟨π, hsz⟩, fun c k => ?_⟩
  let r := max 4 (c + 3 * k + 5 * k + 3)
  let n := 2 ^ r + 1
  have hr4 : 4 ≤ r := Nat.le_max_left _ _
  have h2r : 16 ≤ 2 ^ r := by
    calc 16 = 2 ^ 4 := rfl
      _ ≤ 2 ^ r := Nat.pow_le_pow_right Nat.zero_lt_two hr4
  have hn2 : 2 ≤ n := by omega
  have huns := gtCNF_unsat n (by omega)
  refine ⟨n, hn2, huns.1, huns.2, gtCNF_regularRes_poly_refutation n (by omega), fun t => ?_⟩
  have hlb : 2 ^ (2 ^ r) ≤ t.tree.size := by
    have h1 := (gtCNF_treeRes_exp_lower_bound n t).2.1
    have hsub : n - 1 = 2 ^ r := by dsimp only [n]; omega
    rwa [hsub] at h1
  have hbase : 3 * n ^ 3 + n + 1 ≤ 2 ^ (3 * r + 5) := by
    have hn_le : n ≤ 2 ^ (r + 1) := by
      dsimp only [n]; rw [Nat.pow_succ]; omega
    have hcub : n ^ 3 ≤ (2 ^ (r + 1)) ^ 3 := Nat.pow_le_pow_left hn_le 3
    have hpow3 : (2 ^ (r + 1)) ^ 3 = 2 ^ (3 * r + 3) := by
      rw [← Nat.pow_mul]; congr 1; omega
    have h1 : 3 * n ^ 3 + n + 1 ≤ 4 * n ^ 3 := by
      have hge1 : n + 1 ≤ n ^ 3 := by
        have hsq : n * n ≥ 2 * n := Nat.mul_le_mul_right n hn2
        have hcb : n ^ 3 = n * n * n := by rw [Nat.pow_succ, Nat.pow_two]
        have hge2 : n * n * n ≥ 2 * n * 2 := Nat.mul_le_mul hsq hn2
        omega
      omega
    have h2 : 4 * n ^ 3 ≤ 4 * 2 ^ (3 * r + 3) := Nat.mul_le_mul_left 4 (hpow3 ▸ hcub)
    have h3 : 4 * 2 ^ (3 * r + 3) = 2 ^ (3 * r + 5) := by
      have h4 : (4 : Nat) = 2 ^ 2 := rfl
      rw [h4, ← Nat.pow_add]; congr 1; omega
    omega
  have hpoly : c * (3 * n ^ 3 + n + 1) ^ k < 2 ^ (c + (3 * r + 5) * k) := by
    have h1 : (3 * n ^ 3 + n + 1) ^ k ≤ (2 ^ (3 * r + 5)) ^ k := Nat.pow_le_pow_left hbase k
    have h2 : (2 ^ (3 * r + 5)) ^ k = 2 ^ ((3 * r + 5) * k) := by rw [← Nat.pow_mul]
    have hc_lt : c < 2 ^ c := lt_two_pow_self c
    have hpos : 0 < 2 ^ ((3 * r + 5) * k) := Nat.pow_pos Nat.zero_lt_two
    calc c * (3 * n ^ 3 + n + 1) ^ k
        ≤ c * 2 ^ ((3 * r + 5) * k) := Nat.mul_le_mul_left c (h2 ▸ h1)
      _ < 2 ^ c * 2 ^ ((3 * r + 5) * k) := Nat.mul_lt_mul_of_pos_right hc_lt hpos
      _ = 2 ^ (c + (3 * r + 5) * k) := by rw [← Nat.pow_add]
  have hexp : c + (3 * r + 5) * k ≤ 2 ^ r := by
    have hsq : r ^ 2 ≤ 2 ^ r := two_pow_gt_poly_base r hr4
    have hge : c + 3 * k + 5 * k + 3 ≤ r := Nat.le_max_right _ _
    have h1 : (3 * r + 5) * k = r * (3 * k) + 5 * k := by
      rw [Nat.add_mul, Nat.mul_comm 3 r, Nat.mul_assoc]
    have h2 : r * (3 * k) + r ≤ r * r := by
      have hle1 : 3 * k + 1 ≤ r := by omega
      calc r * (3 * k) + r = r * (3 * k + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ r * r := Nat.mul_le_mul_left r hle1
    have hr2 : r ^ 2 = r * r := Nat.pow_two r
    omega
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hpoly (Nat.pow_le_pow_right Nat.zero_lt_two hexp)) hlb

end PNP.OrderingPrincipleSeparation
