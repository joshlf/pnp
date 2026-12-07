/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AsymmetricProverDelayerCore
import PNP.OrderingPrincipleSeparation

/-!
# Propositional Least Number Principle `LNP_n` and `O(n^3)` Regular/DAG vs. `2^(n-1)` Tree-Resolution

Formalizes the propositional Least Number Principle `lnpCNF n` (`n ≥ 1`), a pure `∀∃`
relational first-order principle without totality from Søren Riis (*Ann. Pure Appl. Logic*
110(1–3):3–47, 2001) and Stefan S. Dantchev & Søren Riis (*FOCS* 2001 / *J. Comput. System Sci.*
67(4):691–712, 2003), establishing both an `O(n^3)` Regular/DAG Resolution upper bound and an
exponential `2 ^ (n - 1)` Tree-Like Resolution lower bound via `NatMassDelayer`.

Prior-art acknowledgement: builds on `PNP.AsymmetricProverDelayerCore`,
`PNP.OrderingPrincipleSeparation`, `PNP.RegularResAndROBP`, `PNP.DAGResolutionWidthSize`, and
`PNP.PigeonholeTreeResolution`; complements `FormalizedFormalLogic/Foundation`
(`FirstOrder/Arithmetic/LeastNumber/Basic.lean` for first-order arithmetic LNP) and
`cslib-frontier` (`Logics/Propositional/Resolution/*`), neither of which formalizes propositional
`lnpCNF`, its `O(n^3)` Regular/DAG refutation, or its `2 ^ (n - 1)` `TreeRes` lower bound.

## Main Components

1. **Propositional Least Number Principle (`lnpCNF n`):**
   - Over binary edge variables `e_{i, j}` (`lnpVar n i j := gtVar n i j`), asserts irreflexivity
     (`¬e_{i, i}`), transitivity (`¬e_{i, j} ∨ ¬e_{j, k} ∨ e_{i, k}` for `i ≠ j, j ≠ k`), and
     absence of a minimal element (`⋁_j e_{j, i}` for every `i : Fin n`).
   - Unlike `gtCNF n`, `lnpCNF n` omits totality (`e_{i, j} ∨ e_{j, i}`), placing it directly
     inside the pure relational `∀∃` Horn-free fragment studied by Riis and Dantchev–Riis.

2. **`O(n^3)` Regular & General DAG Resolution Upper Bound (`lnpCNF_poly_regularRes_refutation`):**
   - Constructs a layered running-minimal `SearchROBP (lnpCNF n)` (`lnpSearchROBP`) of size
     `≤ 3 * n ^ 3 + 3 * n` using `ROBPBuilder`, eliminating elements `n - 1, ..., 1` and checking
     diagonal irreflexivity `e_{i, i}` at the root.
   - Compiles via `searchROBP_to_regularRes` and `regularRes_to_dagRes` into certified `O(n^3)`
     `RegularResProof (lnpCNF n)` and `DAGResProof (lnpCNF n)` refutations, deriving constructive
     unsatisfiability `lnpCNF_unsat` directly (`[propext, Quot.sound]`).

3. **Exponential `2 ^ (n - 1)` Tree-Resolution Lower Bound & Strict Separation:**
   - Constructs an explicit `NatMassDelayer (lnpCNF n) 1` (`lnpNatMassDelayer n`) maintaining a
     partial strict order `ord` embedded above all unsettled elements in `(ℕ, >)`, yielding
     `lnpCNF_exp_treeRes_lower_bound` (`2 ^ (n - 1) ≤ t.tree.leaves ≤ t.tree.size`) and the
     unconditional separation `treeRes_strictly_p_dominated_by_regularRes_on_lnp`
     (`TreeRes ⊊_p RegularRes ≤_p DAGRes`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.LeastNumberPrincipleSeparations

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.OptimalProofSystems
open PNP.RegularResAndROBP
open PNP.OrderingPrincipleSeparation
open PNP.AsymmetricProverDelayerCore

/-! ## Section 1: Propositional Least Number Principle `lnpCNF n` -/

/-- Variable encoding `e_{i, j}` ("`i` precedes `j`") inside `Fin (n * n)`. -/
abbrev lnpVar (n : Nat) (i j : Fin n) : Fin (n * n) :=
  gtVar n i j

/-- Irreflexivity clause `¬e_{i, i}` for `i : Fin n`. -/
def lnpIrreflClause (n : Nat) (i : Fin n) : Clause (n * n) :=
  [⟨lnpVar n i i, false⟩]

/-- Transitivity clause `¬e_{i, j} ∨ ¬e_{j, k} ∨ e_{i, k}` for `i, j, k : Fin n`. -/
def lnpTransClause (n : Nat) (i j k : Fin n) : Clause (n * n) :=
  [⟨lnpVar n i j, false⟩, ⟨lnpVar n j k, false⟩, ⟨lnpVar n i k, true⟩]

/-- No-minimal-element clause `⋁_{j < n} e_{j, i}` asserting element `i` has a predecessor. -/
def lnpNoMinClause (n : Nat) (i : Fin n) : Clause (n * n) :=
  (List.finRange n).map (fun j => ⟨lnpVar n j i, true⟩)

/-- All irreflexivity clauses of `LNP_n`. -/
def lnpIrreflClauses (n : Nat) : CNF (n * n) :=
  (List.finRange n).map (lnpIrreflClause n)

/-- All transitivity clauses of `LNP_n` (`i ≠ j` and `j ≠ k`, including `i = k`). -/
def lnpTransClauses (n : Nat) : CNF (n * n) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter (fun j => decide (j ≠ i))).flatMap fun j =>
      ((List.finRange n).filter (fun k => decide (k ≠ j))).map fun k =>
        lnpTransClause n i j k

/-- All no-minimal-element clauses of `LNP_n`. -/
def lnpNoMinClauses (n : Nat) : CNF (n * n) :=
  (List.finRange n).map (lnpNoMinClause n)

/-- Full propositional Least Number Principle `LNP_n` over `n * n` Boolean variables. -/
def lnpCNF (n : Nat) : CNF (n * n) :=
  lnpIrreflClauses n ++ lnpTransClauses n ++ lnpNoMinClauses n

/-- Compiled `FiniteSearch.Formula` of `LNP_n`. -/
def lnpFormula (n : Nat) : Formula (n * n) :=
  (lnpCNF n).toFormula

/-- Membership of `lnpIrreflClause n i` in `lnpCNF n`. -/
theorem lnpIrreflClause_mem_lnpCNF {n : Nat} (i : Fin n) :
    lnpIrreflClause n i ∈ lnpCNF n :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))

/-- Membership of `lnpTransClause n i j k` (`i ≠ j`, `j ≠ k`) in `lnpCNF n`. -/
theorem lnpTransClause_mem_lnpCNF {n : Nat} {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) :
    lnpTransClause n i j k ∈ lnpCNF n := by
  refine List.mem_append_left _ (List.mem_append_right _ ?_)
  refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
  refine List.mem_flatMap.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hij.symm⟩, ?_⟩
  exact List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_finRange k, decide_eq_true hjk.symm⟩, rfl⟩

/-- Membership of `lnpNoMinClause n i` in `lnpCNF n`. -/
theorem lnpNoMinClause_mem_lnpCNF {n : Nat} (i : Fin n) :
    lnpNoMinClause n i ∈ lnpCNF n :=
  List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

/-! ## Section 2: `O(n^3)` Running-Minimal `SearchROBP`, Regular & DAG Resolution Refutation -/

private theorem robpPushSink_spec {n : Nat} {cnf : CNF n} (b : ROBPBuilder cnf)
    (c : Clause n) (hc : c ∈ cnf) :
    let res := b.pushSink c hc
    res.2 = b.nodes.length ∧
    res.1.nodes.length = b.nodes.length + 1 ∧
    robpQueriedAt res.1.nodes res.2 = [] ∧
    (∀ a : Assignment n, robpEvalAt res.1.nodes a res.2 = c) ∧
    (∀ i < b.nodes.length, robpQueriedAt res.1.nodes i = robpQueriedAt b.nodes i) ∧
    (∀ i < b.nodes.length, ∀ a : Assignment n,
      robpEvalAt res.1.nodes a i = robpEvalAt b.nodes a i) := by
  let res := b.pushSink c hc
  have htake : res.1.nodes.take b.nodes.length = b.nodes := by
    simp only [res, ROBPBuilder.pushSink, List.take_append_of_le_length (Nat.le_refl _),
      List.take_length]
  have hpresQ : ∀ i < b.nodes.length, robpQueriedAt res.1.nodes i = robpQueriedAt b.nodes i := by
    intro i hi
    dsimp only [robpQueriedAt, res, ROBPBuilder.pushSink]
    rw [robpQueriedRun_append,
      robpQueriedRun_getD_prefix _ _ i
        (by rw [robpQueriedRun_length, List.length_nil, Nat.zero_add]; exact hi)]
  have hpresE : ∀ i < b.nodes.length, ∀ a : Assignment n,
      robpEvalAt res.1.nodes a i = robpEvalAt b.nodes a i := by
    intro i hi a
    have hlt : i < res.1.nodes.length := by
      simp only [res, ROBPBuilder.pushSink, List.length_append, List.length_singleton]; omega
    have h1 := robpEvalAt_take res.1.valid a b.nodes.length i hi hlt
    rw [htake] at h1
    exact h1.symm
  refine ⟨rfl, by simp only [res, ROBPBuilder.pushSink, List.length_append, List.length_singleton],
    ?_, ?_, hpresQ, hpresE⟩
  · dsimp only [res, ROBPBuilder.pushSink, robpQueriedAt]
    rw [robpQueriedRun_append]
    dsimp only [robpQueriedRun, robpNodeQueriedVars]
    have hrlen : (robpQueriedRun [] b.nodes).length = b.nodes.length := by
      rw [robpQueriedRun_length, List.length_nil, Nat.zero_add]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hrlen, Nat.sub_self]
    rfl
  · intro a
    have hget : res.1.nodes[b.nodes.length]? = some (ROBPNode.sink c) := by
      dsimp only [res, ROBPBuilder.pushSink]
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    exact robpEvalAt_sink hget a

private theorem robpPushBranch_spec {n : Nat} {cnf : CNF n} (b : ROBPBuilder cnf)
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
  have htake : res.1.nodes.take b.nodes.length = b.nodes := by
    simp only [res, ROBPBuilder.pushBranch, List.take_append_of_le_length (Nat.le_refl _),
      List.take_length]
  have hpresQ : ∀ i < b.nodes.length, robpQueriedAt res.1.nodes i = robpQueriedAt b.nodes i := by
    intro i hi
    dsimp only [robpQueriedAt, res, ROBPBuilder.pushBranch]
    rw [robpQueriedRun_append,
      robpQueriedRun_getD_prefix _ _ i
        (by rw [robpQueriedRun_length, List.length_nil, Nat.zero_add]; exact hi)]
  have hpresE : ∀ i < b.nodes.length, ∀ a : Assignment n,
      robpEvalAt res.1.nodes a i = robpEvalAt b.nodes a i := by
    intro i hi a
    have hlt : i < res.1.nodes.length := by
      simp only [res, ROBPBuilder.pushBranch, List.length_append, List.length_singleton]; omega
    have h1 := robpEvalAt_take res.1.valid a b.nodes.length i hi hlt
    rw [htake] at h1
    exact h1.symm
  refine ⟨rfl, by simp only [res, ROBPBuilder.pushBranch, List.length_append, List.length_singleton],
    ?_, ?_, hpresQ, hpresE⟩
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
    · simp only [hav, Bool.false_eq_true, ↓reduceIte]; exact hpresE iF hF a
    · simp only [hav, ↓reduceIte]; exact hpresE iT hT a

private structure LnpStageState (n t : Nat) where
  builder : ROBPBuilder (lnpCNF n)
  stateIdx : Fin n → Nat
  idx_lt : ∀ m : Fin n, m.val < t → stateIdx m < builder.nodes.length
  queried_ok : ∀ m : Fin n, m.val < t →
    ∀ u ∈ robpQueriedAt builder.nodes (stateIdx m),
      t ≤ gtVarMaxCoord n u ∧ (decodeGtVar n u).1 ≠ (decodeGtVar n u).2
  sem_ok : ∀ m : Fin n, m.val < t → ∀ a : Assignment (n * n),
    (∀ i : Fin n, a (lnpVar n i i) = false) →
    (∀ j : Fin n, j.val < t → j ≠ m → a (lnpVar n j m) = false) →
    Clause.eval (robpEvalAt builder.nodes a (stateIdx m)) a = false

private def buildLnpBaseAux (n : Nat) :
    ∀ (k : Nat), k ≤ n →
      { st : ROBPBuilder (lnpCNF n) × (Fin n → Nat) //
        st.1.nodes.length = k ∧
        (∀ m : Fin n, m.val < k → st.2 m < st.1.nodes.length) ∧
        (∀ m : Fin n, m.val < k → robpQueriedAt st.1.nodes (st.2 m) = []) ∧
        (∀ m : Fin n, m.val < k → ∀ a : Assignment (n * n),
          robpEvalAt st.1.nodes a (st.2 m) = lnpNoMinClause n m) }
  | 0, _ =>
      ⟨(ROBPBuilder.empty (lnpCNF n), fun _ => 0), rfl,
        fun _ h => by omega, fun _ h => by omega, fun _ h => by omega⟩
  | k + 1, hk =>
      let prev := buildLnpBaseAux n k (by omega)
      let b := prev.val.1
      let f := prev.val.2
      let kFin : Fin n := ⟨k, hk⟩
      let pushed := b.pushSink (lnpNoMinClause n kFin) (lnpNoMinClause_mem_lnpCNF kFin)
      let f' : Fin n → Nat := fun m => if m = kFin then pushed.2 else f m
      have hsp := robpPushSink_spec b (lnpNoMinClause n kFin) (lnpNoMinClause_mem_lnpCNF kFin)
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
            exact Nat.lt_succ_of_lt (prev.property.2.1 m hlt),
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
          · rw [ite_eq_left_iff.mpr fun hn => absurd hmk hn, hmk]; exact hsp.2.2.2.1 a
          · rw [ite_eq_right_iff.mpr fun hp => absurd hp hmk]
            have hlt : m.val < k := by
              have hne : m.val ≠ k := fun heq => hmk (Fin.ext heq)
              omega
            rw [hsp.2.2.2.2.2 (f m) (prev.property.2.1 m hlt) a]
            exact prev.property.2.2.2 m hlt a⟩

private def buildLnpBaseStage (n : Nat) :
    { S : LnpStageState n n // S.builder.nodes.length = n } :=
  let res := buildLnpBaseAux n n (Nat.le_refl n)
  ⟨{ builder := res.val.1
     stateIdx := res.val.2
     idx_lt := fun m _ => res.property.2.1 m m.isLt
     queried_ok := fun m _ u hu => by
       rw [res.property.2.2.1 m m.isLt] at hu
       cases hu
     sem_ok := fun m _ a hirr hless => by
       rw [res.property.2.2.2 m m.isLt a]
       cases hce : Clause.eval (lnpNoMinClause n m) a with
       | false => rfl
       | true =>
           exfalso
           obtain ⟨l, hl, hj⟩ := (Clause.eval_eq_true_iff _ a).mp hce
           obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl
           have heq : a (lnpVar n j m) = true := beq_iff_eq.mp hj
           by_cases hjm : j = m
           · subst hjm; rw [hirr j] at heq; cases heq
           · rw [hless j j.isLt hjm] at heq; cases heq },
   res.property.1⟩

private structure LnpCheckRes (n t rem : Nat) (ht : t < n) (m : Fin n) (b0 : ROBPBuilder (lnpCNF n)) where
  builder : ROBPBuilder (lnpCNF n)
  idx : Nat
  len_eq : builder.nodes.length = b0.nodes.length + 2 * rem
  pres_q : ∀ i < b0.nodes.length, robpQueriedAt builder.nodes i = robpQueriedAt b0.nodes i
  pres_eval : ∀ i < b0.nodes.length, ∀ a : Assignment (n * n),
    robpEvalAt builder.nodes a i = robpEvalAt b0.nodes a i
  idx_lt : idx < builder.nodes.length
  queried_ok : ∀ u ∈ robpQueriedAt builder.nodes idx,
    (t + 1 ≤ gtVarMaxCoord n u ∧ (decodeGtVar n u).1 ≠ (decodeGtVar n u).2) ∨
    ((decodeGtVar n u).2.val = t ∧ t - rem ≤ (decodeGtVar n u).1.val ∧
      (decodeGtVar n u).1.val < t)
  sem_ok : ∀ a : Assignment (n * n),
    (∀ i : Fin n, a (lnpVar n i i) = false) →
    a (lnpVar n ⟨t, ht⟩ m) = true →
    (∀ k : Fin n, k.val < t → k ≠ m → a (lnpVar n k m) = false) →
    (∀ k : Fin n, k.val < t - rem → a (lnpVar n k ⟨t, ht⟩) = false) →
    Clause.eval (robpEvalAt builder.nodes a idx) a = false

private def buildLnpCheckChain (n t : Nat) (ht : t < n) (m : Fin n) (hm : m.val < t)
    (b0 : ROBPBuilder (lnpCNF n)) (nextTIdx : Nat)
    (hnextLt : nextTIdx < b0.nodes.length)
    (hnextQ : ∀ u ∈ robpQueriedAt b0.nodes nextTIdx,
      t + 1 ≤ gtVarMaxCoord n u ∧ (decodeGtVar n u).1 ≠ (decodeGtVar n u).2)
    (hnextSem : ∀ a : Assignment (n * n),
      (∀ i : Fin n, a (lnpVar n i i) = false) →
      (∀ k : Fin n, k.val < t → a (lnpVar n k ⟨t, ht⟩) = false) →
      Clause.eval (robpEvalAt b0.nodes a nextTIdx) a = false) :
    ∀ (rem : Nat), rem ≤ t → LnpCheckRes n t rem ht m b0
  | 0, _ =>
      { builder := b0
        idx := nextTIdx
        len_eq := by simp only [Nat.mul_zero, Nat.add_zero]
        pres_q := fun _ _ => rfl
        pres_eval := fun _ _ _ => rfl
        idx_lt := hnextLt
        queried_ok := fun u hu => Or.inl (hnextQ u hu)
        sem_ok := fun a hirr _ _ hlt =>
          hnextSem a hirr fun k hk => hlt k (by omega) }
  | rem + 1, hrem =>
      let prev := buildLnpCheckChain n t ht m hm b0 nextTIdx hnextLt hnextQ hnextSem rem (by omega)
      let b := prev.builder
      let prevIdx := prev.idx
      let jVal := t - (rem + 1)
      have hjlt : jVal < t := by omega
      let jFin : Fin n := ⟨jVal, by omega⟩
      let tFin : Fin n := ⟨t, ht⟩
      let sinkClause : Clause (n * n) := lnpTransClause n jFin tFin m
      have hjt : jFin ≠ tFin := fun h => by
        have := congrArg Fin.val h; dsimp only [jFin, tFin] at this; omega
      have htm : tFin ≠ m := fun h => by
        have := congrArg Fin.val h; dsimp only [tFin] at this; omega
      have hsinkMem : sinkClause ∈ lnpCNF n := lnpTransClause_mem_lnpCNF hjt htm
      let p1 := b.pushSink sinkClause hsinkMem
      have hsp1 := robpPushSink_spec b sinkClause hsinkMem
      have hprevLtB : prevIdx < b.nodes.length := prev.idx_lt
      have hprevLt1 : prevIdx < p1.1.nodes.length := by rw [hsp1.2.1]; omega
      have hsinkLt1 : p1.2 < p1.1.nodes.length := by rw [hsp1.1, hsp1.2.1]; omega
      have hninPrev : lnpVar n jFin tFin ∉ robpQueriedAt p1.1.nodes prevIdx := by
        rw [hsp1.2.2.2.2.1 prevIdx hprevLtB]
        intro hmem
        rcases prev.queried_ok _ hmem with ⟨hgt, _⟩ | ⟨_, hge, _⟩
        · rw [gtVarMaxCoord, decodeGtVar_gtVar] at hgt
          dsimp only [jFin, tFin] at hgt; omega
        · rw [decodeGtVar_gtVar] at hge
          dsimp only [jFin] at hge; omega
      have hninSink : lnpVar n jFin tFin ∉ robpQueriedAt p1.1.nodes p1.2 := by
        rw [hsp1.2.2.1]; intro h; cases h
      let p2 := p1.1.pushBranch (lnpVar n jFin tFin) prevIdx p1.2 hprevLt1 hsinkLt1 hninPrev hninSink
      have hsp2 := robpPushBranch_spec p1.1 (lnpVar n jFin tFin) prevIdx p1.2
        hprevLt1 hsinkLt1 hninPrev hninSink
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
        sem_ok := fun a hirr htm_val hless hjless => by
          rw [hsp2.2.2.2.1 a]
          cases hjt_val : a (lnpVar n jFin tFin) with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hsp1.2.2.2.2.2 prevIdx hprevLtB a]
              refine prev.sem_ok a hirr htm_val hless fun k hk => ?_
              by_cases hkj : k.val < jVal
              · exact hjless k hkj
              · have heq : k = jFin := Fin.ext (by dsimp only [jFin]; omega)
                subst heq; exact hjt_val
          | true =>
              simp only [↓reduceIte]
              rw [hsp1.2.2.2.1 a]
              have hjm_false : a (lnpVar n jFin m) = false := by
                by_cases hjm : jFin = m
                · rw [hjm]; exact hirr m
                · exact hless jFin hjlt hjm
              dsimp only [sinkClause, tFin] at hjt_val htm_val hjm_false ⊢
              simp only [lnpTransClause, Clause.eval, List.any_cons, List.any_nil, Lit.eval,
                hjt_val, htm_val, hjm_false, Bool.or_false]
              rfl }

private structure LnpStageLoopRes (n t k : Nat) (nextS : LnpStageState n (t + 1)) where
  builder : ROBPBuilder (lnpCNF n)
  stateIdx : Fin n → Nat
  len_eq : builder.nodes.length = nextS.builder.nodes.length + k * (2 * t + 1)
  pres_q : ∀ i < nextS.builder.nodes.length,
    robpQueriedAt builder.nodes i = robpQueriedAt nextS.builder.nodes i
  pres_eval : ∀ i < nextS.builder.nodes.length, ∀ a : Assignment (n * n),
    robpEvalAt builder.nodes a i = robpEvalAt nextS.builder.nodes a i
  idx_lt : ∀ m : Fin n, m.val < k → stateIdx m < builder.nodes.length
  queried_ok : ∀ m : Fin n, m.val < k →
    ∀ u ∈ robpQueriedAt builder.nodes (stateIdx m),
      t ≤ gtVarMaxCoord n u ∧ (decodeGtVar n u).1 ≠ (decodeGtVar n u).2
  sem_ok : ∀ m : Fin n, m.val < k → ∀ a : Assignment (n * n),
    (∀ i : Fin n, a (lnpVar n i i) = false) →
    (∀ j : Fin n, j.val < t → j ≠ m → a (lnpVar n j m) = false) →
    Clause.eval (robpEvalAt builder.nodes a (stateIdx m)) a = false

private def buildLnpStageStep (n t : Nat) (ht : t < n) (nextS : LnpStageState n (t + 1))
    (k : Nat) (hk : k + 1 ≤ t) (prev : LnpStageLoopRes n t k nextS) :
    LnpStageLoopRes n t (k + 1) nextS :=
  let b := prev.builder
  let f := prev.stateIdx
  let mFin : Fin n := ⟨k, by omega⟩
  let tFin : Fin n := ⟨t, ht⟩
  have hnextTLt0 : nextS.stateIdx tFin < nextS.builder.nodes.length :=
    nextS.idx_lt tFin (by dsimp only [tFin]; omega)
  have hlenB0 : b.nodes.length = nextS.builder.nodes.length + k * (2 * t + 1) := prev.len_eq
  have hnextTLt : nextS.stateIdx tFin < b.nodes.length := by omega
  have hnextTQ : ∀ u ∈ robpQueriedAt b.nodes (nextS.stateIdx tFin),
      t + 1 ≤ gtVarMaxCoord n u ∧ (decodeGtVar n u).1 ≠ (decodeGtVar n u).2 := by
    intro u hu
    rw [prev.pres_q _ hnextTLt0] at hu
    exact nextS.queried_ok tFin (by dsimp only [tFin]; omega) u hu
  have hnextTSem : ∀ a : Assignment (n * n),
      (∀ i : Fin n, a (lnpVar n i i) = false) →
      (∀ j : Fin n, j.val < t → a (lnpVar n j tFin) = false) →
      Clause.eval (robpEvalAt b.nodes a (nextS.stateIdx tFin)) a = false := by
    intro a hirr hall
    rw [prev.pres_eval _ hnextTLt0 a]
    refine nextS.sem_ok tFin (by dsimp only [tFin]; omega) a hirr fun j hj hne => ?_
    have hlt : j.val < t := by
      have hneV : j.val ≠ t := fun heq => hne (Fin.ext heq)
      omega
    exact hall j hlt
  let chain := buildLnpCheckChain n t ht mFin (by dsimp only [mFin]; omega)
    b (nextS.stateIdx tFin) hnextTLt hnextTQ hnextTSem t (Nat.le_refl t)
  let b1 := chain.builder
  let chkIdx := chain.idx
  have hlen10 : b1.nodes.length = b.nodes.length + 2 * t := chain.len_eq
  have hnextMLt0 : nextS.stateIdx mFin < nextS.builder.nodes.length :=
    nextS.idx_lt mFin (by dsimp only [mFin]; omega)
  have hnextMLtB : nextS.stateIdx mFin < b.nodes.length := by omega
  have hnextMLt1 : nextS.stateIdx mFin < b1.nodes.length := by omega
  have hninM : lnpVar n tFin mFin ∉ robpQueriedAt b1.nodes (nextS.stateIdx mFin) := by
    rw [chain.pres_q _ hnextMLtB, prev.pres_q _ hnextMLt0]
    intro hmem
    have hge := (nextS.queried_ok mFin (by dsimp only [mFin]; omega) _ hmem).1
    rw [gtVarMaxCoord, decodeGtVar_gtVar] at hge
    dsimp only [mFin, tFin] at hge
    omega
  have hninChk : lnpVar n tFin mFin ∉ robpQueriedAt b1.nodes chkIdx := by
    intro hmem
    rcases chain.queried_ok _ hmem with ⟨hgt, _⟩ | ⟨hr2, _, _⟩
    · rw [gtVarMaxCoord, decodeGtVar_gtVar] at hgt
      dsimp only [mFin, tFin] at hgt
      omega
    · rw [decodeGtVar_gtVar] at hr2
      dsimp only [mFin] at hr2
      omega
  let pushed := b1.pushBranch (lnpVar n tFin mFin) (nextS.stateIdx mFin) chkIdx
    hnextMLt1 chain.idx_lt hninM hninChk
  have hsp := robpPushBranch_spec b1 (lnpVar n tFin mFin) (nextS.stateIdx mFin) chkIdx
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
    queried_ok := fun m hm u hu => by
      dsimp only [f'] at hu
      by_cases hmm : m = mFin
      · rw [ite_eq_left_iff.mpr fun hn => absurd hmm hn] at hu
        rw [hsp.2.2.1] at hu
        rcases List.mem_cons.mp hu with rfl | hlr
        · refine ⟨?_, ?_⟩
          · rw [gtVarMaxCoord, decodeGtVar_gtVar]; dsimp only [mFin, tFin]; omega
          · rw [decodeGtVar_gtVar]; intro heq
            have := congrArg Fin.val heq; dsimp only [mFin, tFin] at this; omega
        · rcases List.mem_append.mp hlr with hl | hr
          · rw [chain.pres_q _ hnextMLtB, prev.pres_q _ hnextMLt0] at hl
            have hq := nextS.queried_ok mFin (by dsimp only [mFin]; omega) u hl
            exact ⟨by omega, hq.2⟩
          · rcases chain.queried_ok u hr with ⟨hgt, hne⟩ | ⟨hr2, _, hr1⟩
            · exact ⟨by omega, hne⟩
            · refine ⟨by dsimp only [gtVarMaxCoord]; omega, fun heq => by
                have := congrArg Fin.val heq; omega⟩
      · rw [ite_eq_right_iff.mpr fun hp => absurd hp hmm] at hu
        have hlt : m.val < k := by
          have hne : m.val ≠ k := fun heq => hmm (Fin.ext heq)
          omega
        have hltB : f m < b.nodes.length := prev.idx_lt m hlt
        have hlen1 : b1.nodes.length = b.nodes.length + 2 * t := chain.len_eq
        have hlt1 : f m < b1.nodes.length := by omega
        rw [hsp.2.2.2.2.1 (f m) hlt1, chain.pres_q (f m) hltB] at hu
        exact prev.queried_ok m hlt u hu
    sem_ok := fun m hm a hirr hall => by
      dsimp only [f']
      by_cases hmm : m = mFin
      · rw [ite_eq_left_iff.mpr fun hn => absurd hmm hn, hsp.2.2.2.1 a]
        rw [hmm] at hall
        cases htm_val : a (lnpVar n tFin mFin) with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [chain.pres_eval _ hnextMLtB a, prev.pres_eval _ hnextMLt0 a]
            refine nextS.sem_ok mFin (by dsimp only [mFin]; omega) a hirr fun j hj hne => ?_
            by_cases hjt : j.val < t
            · exact hall j hjt hne
            · have heqt : j = tFin := Fin.ext (by dsimp only [tFin]; omega)
              rw [heqt]; exact htm_val
        | true =>
            simp only [↓reduceIte]
            exact chain.sem_ok a hirr htm_val hall (fun _ hk => by omega)
      · rw [ite_eq_right_iff.mpr fun hp => absurd hp hmm]
        have hlt : m.val < k := by
          have hne : m.val ≠ k := fun heq => hmm (Fin.ext heq)
          omega
        have hltB : f m < b.nodes.length := prev.idx_lt m hlt
        have hlen1 : b1.nodes.length = b.nodes.length + 2 * t := chain.len_eq
        have hlt1 : f m < b1.nodes.length := by omega
        rw [hsp.2.2.2.2.2 (f m) hlt1 a, chain.pres_eval (f m) hltB a]
        exact prev.sem_ok m hlt a hirr hall }

private def buildLnpStageLoop (n t : Nat) (ht : t < n) (nextS : LnpStageState n (t + 1)) :
    ∀ (k : Nat), k ≤ t → LnpStageLoopRes n t k nextS
  | 0, _ =>
      { builder := nextS.builder
        stateIdx := fun _ => 0
        len_eq := by simp only [Nat.zero_mul, Nat.add_zero]
        pres_q := fun _ _ => rfl
        pres_eval := fun _ _ _ => rfl
        idx_lt := fun _ h => by omega
        queried_ok := fun _ h => by omega
        sem_ok := fun _ h => by omega }
  | k + 1, hk =>
      buildLnpStageStep n t ht nextS k hk (buildLnpStageLoop n t ht nextS k (by omega))

private def castLnpStage {n t₁ t₂ : Nat} (h : t₁ = t₂) (S : LnpStageState n t₁) :
    LnpStageState n t₂ where
  builder := S.builder
  stateIdx := S.stateIdx
  idx_lt m hm := S.idx_lt m (h ▸ hm)
  queried_ok m hm u hu := h ▸ S.queried_ok m (h ▸ hm) u hu
  sem_ok m hm a hirr hall := S.sem_ok m (h ▸ hm) a hirr fun j hj hne => hall j (h ▸ hj) hne

private def buildLnpStages (n : Nat) :
    ∀ (rem : Nat), rem < n →
      { S : LnpStageState n (n - rem) //
        S.builder.nodes.length ≤ n + rem * n * (2 * n + 1) }
  | 0, _ =>
      let b0 := buildLnpBaseStage n
      ⟨castLnpStage (Nat.sub_zero n).symm b0.val,
        by simp only [castLnpStage, Nat.zero_mul, Nat.add_zero]; exact Nat.le_of_eq b0.property⟩
  | rem + 1, hrem =>
      let prev := buildLnpStages n rem (by omega)
      let t := n - (rem + 1)
      have ht : t < n := by omega
      have hsucc : n - rem = t + 1 := by omega
      let nextS : LnpStageState n (t + 1) := castLnpStage hsucc prev.val
      have hprevLen : nextS.builder.nodes.length ≤ n + rem * n * (2 * n + 1) := prev.property
      let loop := buildLnpStageLoop n t ht nextS t (Nat.le_refl t)
      ⟨{ builder := loop.builder
         stateIdx := loop.stateIdx
         idx_lt := loop.idx_lt
         queried_ok := loop.queried_ok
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

private structure LnpRootRes (n rem : Nat) (b0 : ROBPBuilder (lnpCNF n)) where
  builder : ROBPBuilder (lnpCNF n)
  idx : Nat
  len_eq : builder.nodes.length = b0.nodes.length + 2 * rem
  idx_lt : idx < builder.nodes.length
  queried_ok : ∀ u ∈ robpQueriedAt builder.nodes idx,
    (decodeGtVar n u).1 ≠ (decodeGtVar n u).2 ∨ n - rem ≤ (decodeGtVar n u).1.val
  sem_ok : ∀ a : Assignment (n * n),
    (∀ i : Fin n, i.val < n - rem → a (lnpVar n i i) = false) →
    Clause.eval (robpEvalAt builder.nodes a idx) a = false

private def buildLnpIrreflRoot (n : Nat) (b0 : ROBPBuilder (lnpCNF n)) (baseIdx : Nat)
    (hbaseLt : baseIdx < b0.nodes.length)
    (hbaseQ : ∀ u ∈ robpQueriedAt b0.nodes baseIdx, (decodeGtVar n u).1 ≠ (decodeGtVar n u).2)
    (hbaseSem : ∀ a : Assignment (n * n),
      (∀ i : Fin n, a (lnpVar n i i) = false) →
      Clause.eval (robpEvalAt b0.nodes a baseIdx) a = false) :
    ∀ (rem : Nat), rem ≤ n → LnpRootRes n rem b0
  | 0, _ =>
      { builder := b0
        idx := baseIdx
        len_eq := by simp only [Nat.mul_zero, Nat.add_zero]
        idx_lt := hbaseLt
        queried_ok := fun u hu => Or.inl (hbaseQ u hu)
        sem_ok := fun a hall => hbaseSem a fun i => hall i i.isLt }
  | rem + 1, hrem =>
      let prev := buildLnpIrreflRoot n b0 baseIdx hbaseLt hbaseQ hbaseSem rem (by omega)
      let b := prev.builder
      let prevIdx := prev.idx
      let kVal := n - (rem + 1)
      let kFin : Fin n := ⟨kVal, by omega⟩
      let sinkClause : Clause (n * n) := lnpIrreflClause n kFin
      have hsinkMem : sinkClause ∈ lnpCNF n := lnpIrreflClause_mem_lnpCNF kFin
      let p1 := b.pushSink sinkClause hsinkMem
      have hsp1 := robpPushSink_spec b sinkClause hsinkMem
      have hprevLtB : prevIdx < b.nodes.length := prev.idx_lt
      have hprevLt1 : prevIdx < p1.1.nodes.length := by rw [hsp1.2.1]; omega
      have hsinkLt1 : p1.2 < p1.1.nodes.length := by rw [hsp1.1, hsp1.2.1]; omega
      have hninPrev : lnpVar n kFin kFin ∉ robpQueriedAt p1.1.nodes prevIdx := by
        rw [hsp1.2.2.2.2.1 prevIdx hprevLtB]
        intro hmem
        rcases prev.queried_ok _ hmem with hne | hge
        · rw [decodeGtVar_gtVar] at hne; exact hne rfl
        · rw [decodeGtVar_gtVar] at hge; dsimp only [kFin, kVal] at hge; omega
      have hninSink : lnpVar n kFin kFin ∉ robpQueriedAt p1.1.nodes p1.2 := by
        rw [hsp1.2.2.1]; intro h; cases h
      let p2 := p1.1.pushBranch (lnpVar n kFin kFin) prevIdx p1.2 hprevLt1 hsinkLt1 hninPrev hninSink
      have hsp2 := robpPushBranch_spec p1.1 (lnpVar n kFin kFin) prevIdx p1.2
        hprevLt1 hsinkLt1 hninPrev hninSink
      { builder := p2.1
        idx := p2.2
        len_eq := by rw [hsp2.2.1, hsp1.2.1, prev.len_eq]; omega
        idx_lt := by rw [hsp2.1, hsp2.2.1]; omega
        queried_ok := fun u hu => by
          rw [hsp2.2.2.1] at hu
          rcases List.mem_cons.mp hu with rfl | hlr
          · refine Or.inr ?_
            rw [decodeGtVar_gtVar]
          · rcases List.mem_append.mp hlr with hl | hr
            · rw [hsp1.2.2.2.2.1 prevIdx hprevLtB] at hl
              rcases prev.queried_ok u hl with hne | hge
              · exact Or.inl hne
              · exact Or.inr (by omega)
            · rw [hsp1.2.2.1] at hr; cases hr
        sem_ok := fun a hirr => by
          rw [hsp2.2.2.2.1 a]
          cases hkk : a (lnpVar n kFin kFin) with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hsp1.2.2.2.2.2 prevIdx hprevLtB a]
              refine prev.sem_ok a fun i hi => ?_
              by_cases hik : i.val < kVal
              · exact hirr i hik
              · have heq : i = kFin := Fin.ext (by dsimp only [kFin, kVal] at *; omega)
                subst heq; exact hkk
          | true =>
              simp only [↓reduceIte]
              rw [hsp1.2.2.2.1 a]
              simp only [sinkClause, lnpIrreflClause, Clause.eval, List.any_cons, List.any_nil,
                Lit.eval, hkk, Bool.or_false]
              rfl }

/-- Explicit running-minimal `SearchROBP (lnpCNF n)` for every `n ≥ 1`. -/
def lnpSearchROBP (n : Nat) (hn : 1 ≤ n) : SearchROBP (lnpCNF n) :=
  let st := buildLnpStages n (n - 1) (by omega)
  let S : LnpStageState n 1 := castLnpStage (by omega : n - (n - 1) = 1) st.val
  let baseIdx := S.stateIdx ⟨0, hn⟩
  have hbaseLt : baseIdx < S.builder.nodes.length := S.idx_lt ⟨0, hn⟩ Nat.zero_lt_one
  have hbaseQ : ∀ u ∈ robpQueriedAt S.builder.nodes baseIdx,
      (decodeGtVar n u).1 ≠ (decodeGtVar n u).2 := fun u hu =>
    (S.queried_ok ⟨0, hn⟩ Nat.zero_lt_one u hu).2
  have hbaseSem : ∀ a : Assignment (n * n),
      (∀ i : Fin n, a (lnpVar n i i) = false) →
      Clause.eval (robpEvalAt S.builder.nodes a baseIdx) a = false := fun a hirr =>
    S.sem_ok ⟨0, hn⟩ Nat.zero_lt_one a hirr fun j hj hne => by
      exfalso
      have hj0 : j = ⟨0, hn⟩ := Fin.ext (Nat.lt_one_iff.mp hj)
      exact hne hj0
  let root := buildLnpIrreflRoot n S.builder baseIdx hbaseLt hbaseQ hbaseSem n (Nat.le_refl n)
  let trimmed := root.builder.nodes.take (root.idx + 1)
  have htrimLen : trimmed.length = root.idx + 1 := by
    dsimp only [trimmed]; rw [List.length_take]; exact Nat.min_eq_left root.idx_lt
  { nodes := trimmed
    valid := robpNodesValid_take root.builder.valid (root.idx + 1)
    nonempty := by intro h; rw [h] at htrimLen; cases htrimLen
    correct := fun a => by
      rw [htrimLen, Nat.add_sub_cancel]
      rw [robpEvalAt_take root.builder.valid a (root.idx + 1) root.idx (Nat.lt_succ_self _) root.idx_lt]
      exact root.sem_ok a fun _ h => by simp only [Nat.sub_self] at h; omega }

/-- Size upper bound on `lnpSearchROBP n hn`: at most `3 * n ^ 3 + 3 * n` nodes. -/
theorem lnpSearchROBP_size_le (n : Nat) (hn : 1 ≤ n) :
    (lnpSearchROBP n hn).size ≤ 3 * n ^ 3 + 3 * n := by
  dsimp only [lnpSearchROBP, SearchROBP.size]
  let st := buildLnpStages n (n - 1) (by omega)
  let S : LnpStageState n 1 := castLnpStage (by omega : n - (n - 1) = 1) st.val
  let root := buildLnpIrreflRoot n S.builder (S.stateIdx ⟨0, hn⟩)
    (S.idx_lt ⟨0, hn⟩ Nat.zero_lt_one)
    (fun u hu => (S.queried_ok ⟨0, hn⟩ Nat.zero_lt_one u hu).2)
    (fun a hirr => S.sem_ok ⟨0, hn⟩ Nat.zero_lt_one a hirr fun j hj hne => by
      exfalso; exact hne (Fin.ext (Nat.lt_one_iff.mp hj)))
    n (Nat.le_refl n)
  have htake : (root.builder.nodes.take (root.idx + 1)).length ≤ root.builder.nodes.length := by
    rw [List.length_take]; exact Nat.min_le_right _ _
  have hlenR : root.builder.nodes.length = S.builder.nodes.length + 2 * n := root.len_eq
  have hst : S.builder.nodes.length ≤ n + (n - 1) * n * (2 * n + 1) := st.property
  have hcub : (n - 1) * n * (2 * n + 1) ≤ 3 * n ^ 3 := by
    have hle1 : (n - 1) * n ≤ n * n := Nat.mul_le_mul_right n (Nat.sub_le n 1)
    have hle2 : (n - 1) * n * (2 * n + 1) ≤ n * n * (3 * n) :=
      Nat.mul_le_mul hle1 (by omega)
    have hpow : n * n * (3 * n) = 3 * n ^ 3 := by
      rw [Nat.pow_succ, Nat.pow_two, Nat.mul_comm 3 n, ← Nat.mul_assoc, Nat.mul_comm (n * n * n) 3]
    omega
  change (root.builder.nodes.take (root.idx + 1)).length ≤ 3 * n ^ 3 + 3 * n
  omega

/-- **Polynomial `O(n^3)` Regular Resolution Upper Bound for `LNP_n`:**
For every `n ≥ 1`, `lnpCNF n` admits a certified `RegularResProof (lnpCNF n)` of size
`≤ 3 * n ^ 3 + 3 * n`. -/
theorem lnpCNF_poly_regularRes_refutation (n : Nat) (hn : 1 ≤ n) :
    ∃ π : RegularResProof (lnpCNF n), π.size ≤ 3 * n ^ 3 + 3 * n := by
  obtain ⟨π, hsz⟩ := searchROBP_to_regularRes (lnpSearchROBP n hn)
  exact ⟨π, hsz ▸ lnpSearchROBP_size_le n hn⟩

/-- **Polynomial `O(n^3)` General DAG Resolution Upper Bound for `LNP_n`:**
For every `n ≥ 1`, `lnpCNF n` admits a certified `DAGResProof (lnpCNF n)` of size
`≤ 3 * n ^ 3 + 3 * n`. -/
theorem lnpCNF_poly_dagRes_refutation (n : Nat) (hn : 1 ≤ n) :
    ∃ δ : DAGResProof (lnpCNF n), δ.size ≤ 3 * n ^ 3 + 3 * n := by
  obtain ⟨π, hsz⟩ := lnpCNF_poly_regularRes_refutation n hn
  exact ⟨regularRes_to_dagRes π, (regularRes_to_dagRes_size π).symm ▸ hsz⟩

/-- **Constructive Unsatisfiability of `LNP_n` (`[propext, Quot.sound]`):**
For every `n ≥ 1`, `lnpCNF n` is unsatisfiable and `unSatWord (encodeFormula (lnpFormula n)) = true`. -/
theorem lnpCNF_unsat (n : Nat) (hn : 1 ≤ n) :
    (lnpCNF n).Unsatisfiable ∧
    OptimalProofSystems.unSatWord (SATCertificate.encodeFormula (lnpFormula n)) = true := by
  obtain ⟨π, _⟩ := lnpCNF_poly_regularRes_refutation n hn
  exact ⟨regularRes_sound π, regularRes_sound_unSatWord π⟩

/-! ## Section 3: Exponential `2 ^ (n - 1)` Tree-Resolution Lower Bound on `LNP_n` -/

/-- State of the `NatMassDelayer` on `lnpCNF n`: partial assignment plus a duplicate-free list
`ord` of top elements ordered strictly above all unsettled elements in `(ℕ, >)`. -/
structure LnpDelayerState (n : Nat) where
  assign : PartialAssign (n * n)
  ord : List (Fin n)

/-- Delayer invariant for `lnpCNF n`: `ord` is duplicate-free, every `true` edge `e_{i, j}` has
either `pos(j) < pos(i)` inside `ord` or `i ∉ ord ∧ j ∈ ord`, and every `false` edge `e_{i, j}`
with `i ≠ j` has either `pos(i) < pos(j)` inside `ord` or `i ∈ ord ∧ j ∉ ord`. -/
def lnpDelayerInv {n : Nat} (s : LnpDelayerState n) : Prop :=
  s.ord.Nodup ∧
  (∀ i j : Fin n, s.assign (lnpVar n i j) = some true →
    i ≠ j ∧
    ((i ∈ s.ord ∧ j ∈ s.ord ∧ posInList j s.ord < posInList i s.ord) ∨
     (i ∉ s.ord ∧ j ∈ s.ord))) ∧
  (∀ i j : Fin n, i ≠ j → s.assign (lnpVar n i j) = some false →
    (i ∈ s.ord ∧ j ∈ s.ord ∧ posInList i s.ord < posInList j s.ord) ∨
    (i ∈ s.ord ∧ j ∉ s.ord))

private theorem lnp_exists_unsettled_ne {n : Nat} (ord : List (Fin n)) (i : Fin n)
    (hlen : ord.length + 2 ≤ n) : ∃ u : Fin n, u ∉ ord ∧ u ≠ i := by
  let cands := (List.finRange n).filter (fun x => !memBool x ord && decide (x ≠ i))
  cases hc : cands with
  | cons u _ =>
      have hmem : u ∈ cands := hc ▸ List.mem_cons_self
      have hf := (List.mem_filter.mp hmem).2
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hf
      refine ⟨u, fun hu => ?_, hf.2⟩
      have ht := memBool_eq_true_iff.mpr hu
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
              | true => exact False.elim (hxo (memBool_eq_true_iff.mp hm))
            have hin : x ∈ cands := List.mem_filter.mpr ⟨hx, by
              simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
              exact ⟨hmf, hxi⟩⟩
            rw [hc] at hin; cases hin
      have hle := PigeonholeTreeResolution.nodup_length_le_of_subset
        (List.finRange n) (i :: ord) (List.nodup_finRange n) hsub
      simp only [List.length_finRange, List.length_cons] at hle
      omega

/-- As long as `s.ord.length + 2 ≤ n`, no clause of `lnpCNF n` is falsified by `s.assign`. -/
theorem lnpDelayer_no_falsified (n : Nat) (s : LnpDelayerState n) (hs : lnpDelayerInv s)
    (hlt : s.ord.length + 2 ≤ n) : (lnpCNF n).hasFalsifiedClause s.assign = false := by
  obtain ⟨hnd, hT, hF⟩ := hs
  let rest := (List.finRange n).filter (fun x => !memBool x s.ord)
  let full := s.ord ++ rest
  have hmemFull : ∀ x : Fin n, x ∈ full := fun x => by
    cases hm : memBool x s.ord with
    | true => exact List.mem_append_left _ (memBool_eq_true_iff.mp hm)
    | false =>
        refine List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_finRange x, ?_⟩)
        rw [hm]; rfl
  have hpos_ord_lt_rest : ∀ u v : Fin n, u ∈ s.ord → v ∉ s.ord →
      posInList u full < posInList v full := fun u v hu hv => by
    rw [posInList_append_left hu, posInList_append_right hv]
    have := posInList_lt_length hu; omega
  let aFull : Assignment (n * n) := fun v =>
    let ij := decodeGtVar n v
    decide (posInList ij.2 full < posInList ij.1 full)
  have haFull_lnpVar : ∀ i j : Fin n,
      aFull (lnpVar n i j) = decide (posInList j full < posInList i full) := fun i j => by
    dsimp only [aFull]; rw [decodeGtVar_gtVar]
  have hagree : ∀ (v : Fin (n * n)) (b : Bool), s.assign v = some b → aFull v = b := by
    intro v b hvb
    let ij := decodeGtVar n v
    have hv_eq : lnpVar n ij.1 ij.2 = v := gtVar_decodeGtVar n v
    rw [← hv_eq] at hvb ⊢
    rw [haFull_lnpVar]
    cases hb : b
    · subst hb
      by_cases hij : ij.1 = ij.2
      · rw [hij, decide_eq_false (Nat.lt_irrefl _)]
      · rcases hF ij.1 ij.2 hij hvb with ⟨hi, hj, hltPos⟩ | ⟨hi, hj⟩
        · rw [posInList_append_left hi, posInList_append_left hj]
          exact decide_eq_false (by omega)
        · have := hpos_ord_lt_rest ij.1 ij.2 hi hj
          exact decide_eq_false (by omega)
    · subst hb
      obtain ⟨hij, hcov⟩ := hT ij.1 ij.2 hvb
      rcases hcov with ⟨hi, hj, hltPos⟩ | ⟨hi, hj⟩
      · rw [posInList_append_left hi, posInList_append_left hj]
        exact decide_eq_true hltPos
      · exact decide_eq_true (hpos_ord_lt_rest ij.2 ij.1 hj hi)
  cases hhas : (lnpCNF n).hasFalsifiedClause s.assign with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨c, hc_mem, hc_fal⟩ := List.any_eq_true.mp hhas
      have hagree_clause : Clause.eval c aFull = false := by
        cases hce : Clause.eval c aFull with
        | false => rfl
        | true =>
            obtain ⟨l, hl, hlev⟩ := (Clause.eval_eq_true_iff c aFull).mp hce
            have hf := (Clause.falsifiedBy_iff s.assign c).mp hc_fal l hl
            have ha := hagree l.var (!l.sign) hf
            dsimp only [Lit.eval] at hlev; rw [ha] at hlev
            cases ls : l.sign <;> simp only [ls, Bool.not_true, Bool.not_false] at hlev <;> cases hlev
      simp only [lnpCNF, List.mem_append] at hc_mem
      rcases hc_mem with (hcIrr | hcTrans) | hcNoMin
      · simp only [lnpIrreflClauses, List.mem_map] at hcIrr
        obtain ⟨i, _, rfl⟩ := hcIrr
        simp only [lnpIrreflClause, Clause.eval, List.any_cons, List.any_nil, Lit.eval,
          haFull_lnpVar, Nat.lt_irrefl, decide_false, Bool.or_false] at hagree_clause
        cases hagree_clause
      · simp only [lnpTransClauses, List.mem_flatMap, List.mem_filter, decide_eq_true_eq,
          List.mem_map] at hcTrans
        obtain ⟨i, _, j, ⟨_, _⟩, k, ⟨_, _⟩, rfl⟩ := hcTrans
        by_cases hij : posInList j full < posInList i full
        · by_cases hjk : posInList k full < posInList j full
          · have hik : posInList k full < posInList i full := Nat.lt_trans hjk hij
            have htr : Clause.eval (lnpTransClause n i j k) aFull = true :=
              (Clause.eval_eq_true_iff (lnpTransClause n i j k) aFull).mpr
                ⟨⟨lnpVar n i k, true⟩,
                  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
                  by simp only [Lit.eval, haFull_lnpVar, decide_eq_true hik]; rfl⟩
            rw [htr] at hagree_clause; cases hagree_clause
          · have htr : Clause.eval (lnpTransClause n i j k) aFull = true :=
              (Clause.eval_eq_true_iff (lnpTransClause n i j k) aFull).mpr
                ⟨⟨lnpVar n j k, false⟩, List.mem_cons_of_mem _ List.mem_cons_self,
                  by simp only [Lit.eval, haFull_lnpVar, decide_eq_false hjk]; rfl⟩
            rw [htr] at hagree_clause; cases hagree_clause
        · have htr : Clause.eval (lnpTransClause n i j k) aFull = true :=
            (Clause.eval_eq_true_iff (lnpTransClause n i j k) aFull).mpr
              ⟨⟨lnpVar n i j, false⟩, List.mem_cons_self,
                by simp only [Lit.eval, haFull_lnpVar, decide_eq_false hij]; rfl⟩
          rw [htr] at hagree_clause; cases hagree_clause
      · simp only [lnpNoMinClauses, List.mem_map] at hcNoMin
        obtain ⟨i, _, rfl⟩ := hcNoMin
        obtain ⟨u, hunin, hune⟩ := lnp_exists_unsettled_ne s.ord i hlt
        have hu_mem : (⟨lnpVar n u i, true⟩ : Lit (n * n)) ∈ lnpNoMinClause n i :=
          List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩
        have hu_fal := (Clause.falsifiedBy_iff s.assign _).mp hc_fal ⟨lnpVar n u i, true⟩ hu_mem
        dsimp only at hu_fal
        by_cases hi : i ∈ s.ord
        · have hagree_u := hagree (lnpVar n u i) false hu_fal
          rw [haFull_lnpVar] at hagree_u
          have hpos := hpos_ord_lt_rest i u hi hunin
          rw [decide_eq_true hpos] at hagree_u
          cases hagree_u
        · have hfalse_u : s.assign (lnpVar n u i) = some false := hu_fal
          rcases hF u i hune hfalse_u with ⟨_, hi', _⟩ | ⟨hu', _⟩
          · exact hi hi'
          · exact hunin hu'

private theorem lnpDelayerInv_set_same_ord {n : Nat} {s : LnpDelayerState n} (hs : lnpDelayerInv s)
    {u : Fin n × Fin n} {b : Bool}
    (hnew : match b with
      | false => u.1 ≠ u.2 →
          (u.1 ∈ s.ord ∧ u.2 ∈ s.ord ∧ posInList u.1 s.ord < posInList u.2 s.ord) ∨
          (u.1 ∈ s.ord ∧ u.2 ∉ s.ord)
      | true => u.1 ≠ u.2 ∧
          ((u.1 ∈ s.ord ∧ u.2 ∈ s.ord ∧ posInList u.2 s.ord < posInList u.1 s.ord) ∨
           (u.1 ∉ s.ord ∧ u.2 ∈ s.ord))) :
    lnpDelayerInv ⟨assignSet s.assign (lnpVar n u.1 u.2) b, s.ord⟩ := by
  obtain ⟨hnd, hT, hF⟩ := hs
  refine ⟨hnd, ?_, ?_⟩
  · intro i j hij
    dsimp only at hij
    by_cases e : lnpVar n i j = lnpVar n u.1 u.2
    · obtain ⟨rfl, rfl⟩ := gtVar_injective e
      rw [assignSet_self] at hij
      cases b
      · cases hij
      · exact hnew
    · rw [assignSet_ne _ e] at hij
      exact hT i j hij
  · intro i j hne hij
    dsimp only at hij
    by_cases e : lnpVar n i j = lnpVar n u.1 u.2
    · obtain ⟨rfl, rfl⟩ := gtVar_injective e
      rw [assignSet_self] at hij
      cases b
      · exact hnew hne
      · cases hij
    · rw [assignSet_ne _ e] at hij
      exact hF i j hne hij

private theorem lnpDelayerInv_append {n : Nat} {s : LnpDelayerState n} (hs : lnpDelayerInv s)
    {u : Fin n × Fin n} {w : Fin n} {b : Bool} (hne : u.1 ≠ u.2) (hwnin : w ∉ s.ord)
    (hnew : match b with
      | false =>
          (u.1 ∈ s.ord ++ [w] ∧ u.2 ∈ s.ord ++ [w] ∧
            posInList u.1 (s.ord ++ [w]) < posInList u.2 (s.ord ++ [w])) ∨
          (u.1 ∈ s.ord ++ [w] ∧ u.2 ∉ s.ord ++ [w])
      | true =>
          (u.1 ∈ s.ord ++ [w] ∧ u.2 ∈ s.ord ++ [w] ∧
            posInList u.2 (s.ord ++ [w]) < posInList u.1 (s.ord ++ [w])) ∨
          (u.1 ∉ s.ord ++ [w] ∧ u.2 ∈ s.ord ++ [w])) :
    lnpDelayerInv ⟨assignSet s.assign (lnpVar n u.1 u.2) b, s.ord ++ [w]⟩ := by
  obtain ⟨hnd, hT, hF⟩ := hs
  refine ⟨List.nodup_append.mpr ⟨hnd, List.nodup_singleton w, fun a ha b hb heq => by
    obtain rfl := List.mem_singleton.mp hb; exact hwnin (heq ▸ ha)⟩, ?_, ?_⟩
  · intro i j hij
    dsimp only at hij
    by_cases e : lnpVar n i j = lnpVar n u.1 u.2
    · obtain ⟨rfl, rfl⟩ := gtVar_injective e
      rw [assignSet_self] at hij
      cases b
      · cases hij
      · exact ⟨hne, hnew⟩
    · rw [assignSet_ne _ e] at hij
      obtain ⟨hne', hcov⟩ := hT i j hij
      refine ⟨hne', ?_⟩
      rcases hcov with ⟨hi, hj, hlt⟩ | ⟨hi, hj⟩
      · refine Or.inl ⟨List.mem_append_left _ hi, List.mem_append_left _ hj, ?_⟩
        rw [posInList_append_left hi, posInList_append_left hj]; exact hlt
      · by_cases hiw : i = w
        · subst hiw
          refine Or.inl ⟨List.mem_append_right _ List.mem_cons_self, List.mem_append_left _ hj, ?_⟩
          rw [posInList_append_left hj, posInList_append_singleton hwnin]
          exact posInList_lt_length hj
        · refine Or.inr ⟨fun hm => ?_, List.mem_append_left _ hj⟩
          rcases List.mem_append.mp hm with h1 | h2
          · exact hi h1
          · exact hiw (List.mem_singleton.mp h2)
  · intro i j hne_ij hij
    dsimp only at hij
    by_cases e : lnpVar n i j = lnpVar n u.1 u.2
    · obtain ⟨rfl, rfl⟩ := gtVar_injective e
      rw [assignSet_self] at hij
      cases b
      · exact hnew
      · cases hij
    · rw [assignSet_ne _ e] at hij
      rcases hF i j hne_ij hij with ⟨hi, hj, hlt⟩ | ⟨hi, hj⟩
      · refine Or.inl ⟨List.mem_append_left _ hi, List.mem_append_left _ hj, ?_⟩
        rw [posInList_append_left hi, posInList_append_left hj]; exact hlt
      · by_cases hjw : j = w
        · subst hjw
          refine Or.inl ⟨List.mem_append_left _ hi, List.mem_append_right _ List.mem_cons_self, ?_⟩
          rw [posInList_append_left hi, posInList_append_singleton hwnin]
          exact posInList_lt_length hi
        · refine Or.inr ⟨List.mem_append_left _ hi, fun hm => ?_⟩
          rcases List.mem_append.mp hm with h1 | h2
          · exact hj h1
          · exact hjw (List.mem_singleton.mp h2)

/-- Concrete `NatMassDelayer` for `lnpCNF n` with scale `1` and mass `2 ^ ((n - 1) - s.ord.length)`,
keeping a partial strict order `s.ord` placed above all unsettled elements in `(ℕ, >)`. -/
def lnpNatMassDelayer (n : Nat) : NatMassDelayer (lnpCNF n) 1 where
  State := LnpDelayerState n
  assignOf := LnpDelayerState.assign
  mass s := 2 ^ ((n - 1) - s.ord.length)
  Inv := lnpDelayerInv
  scale_pos := Nat.zero_lt_one
  no_falsified s hs hgt := by
    have hpos : 0 < (n - 1) - s.ord.length := by
      cases hp : (n - 1) - s.ord.length with
      | zero => rw [hp, Nat.pow_zero] at hgt; exact absurd hgt (Nat.lt_irrefl 1)
      | succ k => exact Nat.succ_pos k
    exact lnpDelayer_no_falsified n s hs (by omega)
  move s hs hgt v hv := by
    have hpos : 0 < (n - 1) - s.ord.length := by
      cases hp : (n - 1) - s.ord.length with
      | zero => rw [hp, Nat.pow_zero] at hgt; exact absurd hgt (Nat.lt_irrefl 1)
      | succ k => exact Nat.succ_pos k
    let ij := decodeGtVar n v
    let i := ij.1
    let j := ij.2
    have hv_eq : lnpVar n i j = v := gtVar_decodeGtVar n v
    rw [← hv_eq] at hv ⊢
    by_cases hij : i = j
    · refine Or.inl ⟨⟨assignSet s.assign (lnpVar n i j) false, s.ord⟩, ?_, rfl, Nat.le_refl _⟩
      exact lnpDelayerInv_set_same_ord hs (fun hne => False.elim (hne hij))
    · cases hmi : memBool i s.ord with
      | true =>
          have hi : i ∈ s.ord := memBool_eq_true_iff.mp hmi
          cases hmj : memBool j s.ord with
          | true =>
              have hj : j ∈ s.ord := memBool_eq_true_iff.mp hmj
              by_cases hlt : posInList i s.ord < posInList j s.ord
              · refine Or.inl ⟨⟨assignSet s.assign (lnpVar n i j) false, s.ord⟩,
                  ?_, rfl, Nat.le_refl _⟩
                exact lnpDelayerInv_set_same_ord hs (fun _ => Or.inl ⟨hi, hj, hlt⟩)
              · refine Or.inr (Or.inl ⟨⟨assignSet s.assign (lnpVar n i j) true, s.ord⟩,
                  ?_, rfl, Nat.le_refl _⟩)
                have hnePos : posInList i s.ord ≠ posInList j s.ord := fun heq =>
                  hij (eq_of_posInList_eq hi hj heq)
                have hgtPos : posInList j s.ord < posInList i s.ord := by omega
                exact lnpDelayerInv_set_same_ord (u := (i, j)) hs ⟨hij, Or.inl ⟨hi, hj, hgtPos⟩⟩
          | false =>
              have hj : j ∉ s.ord := fun hm => by rw [memBool_eq_true_iff.mpr hm] at hmj; cases hmj
              refine Or.inl ⟨⟨assignSet s.assign (lnpVar n i j) false, s.ord⟩,
                ?_, rfl, Nat.le_refl _⟩
              exact lnpDelayerInv_set_same_ord hs (fun _ => Or.inr ⟨hi, hj⟩)
      | false =>
          have hi : i ∉ s.ord := fun hm => by rw [memBool_eq_true_iff.mpr hm] at hmi; cases hmi
          cases hmj : memBool j s.ord with
          | true =>
              have hj : j ∈ s.ord := memBool_eq_true_iff.mp hmj
              refine Or.inr (Or.inl ⟨⟨assignSet s.assign (lnpVar n i j) true, s.ord⟩,
                ?_, rfl, Nat.le_refl _⟩)
              exact lnpDelayerInv_set_same_ord hs ⟨hij, Or.inr ⟨hi, hj⟩⟩
          | false =>
              have hj : j ∉ s.ord := fun hm => by rw [memBool_eq_true_iff.mpr hm] at hmj; cases hmj
              refine Or.inr (Or.inr
                ⟨⟨assignSet s.assign (lnpVar n i j) false, s.ord ++ [i]⟩,
                 ⟨assignSet s.assign (lnpVar n i j) true, s.ord ++ [j]⟩,
                 ?_, ?_, rfl, rfl, ?_⟩)
              · refine lnpDelayerInv_append hs hij hi ?_
                refine Or.inr ⟨List.mem_append_right _ List.mem_cons_self, fun hm => ?_⟩
                rcases List.mem_append.mp hm with h1 | h2
                · exact hj h1
                · exact hij (List.mem_singleton.mp h2).symm
              · refine lnpDelayerInv_append hs hij hj ?_
                refine Or.inr ⟨fun hm => ?_, List.mem_append_right _ List.mem_cons_self⟩
                rcases List.mem_append.mp hm with h1 | h2
                · exact hi h1
                · exact hij (List.mem_singleton.mp h2)
              · simp only [List.length_append, List.length_singleton]
                have hp : (n - 1) - s.ord.length = ((n - 1) - (s.ord.length + 1)) + 1 := by omega
                rw [hp, Nat.pow_succ]
                omega

/-- **Exponential `2 ^ (n - 1)` Tree-Resolution Lower Bound on `LNP_n`:**
Every `TreeResProof (lnpCNF n)` has at least `2 ^ (n - 1)` leaves and size `≥ 2 ^ (n - 1)`
(`100%` constructive within `[propext, Quot.sound]`). -/
theorem lnpCNF_exp_treeRes_lower_bound (n : Nat) (t : TreeResProof (lnpCNF n)) :
    2 ^ (n - 1) ≤ t.tree.leaves ∧ 2 ^ (n - 1) ≤ t.tree.size := by
  let s₀ : LnpDelayerState n := ⟨emptyAssign (n * n), []⟩
  have hs₀ : (lnpNatMassDelayer n).Inv s₀ :=
    ⟨List.nodup_nil, (fun _ _ h => by cases h), (fun _ _ _ h => by cases h)⟩
  have hmass : 2 ^ (n - 1) * 1 ≤ (lnpNatMassDelayer n).mass s₀ := by
    dsimp only [lnpNatMassDelayer, s₀, List.length_nil]
    rw [Nat.sub_zero, Nat.mul_one]
  exact natMassDelayer_treeRes_lower_bound (lnpNatMassDelayer n) t s₀ (2 ^ (n - 1)) hs₀ rfl hmass

/-- **Unconditional Separation `TreeRes ⊊_p RegularRes ≤_p DAGRes` Witnessed on `lnpCNF`:**
1. Every `TreeResProof` simulates linearly in `RegularResProof` (`≤ 2 * t.tree.size`) and every
   `RegularResProof` embeds with exact size into `DAGResProof`.
2. On `lnpCNF n`, both `RegularResProof` and `DAGResProof` refute `lnpCNF n` in size
   `≤ 3 * n ^ 3 + 3 * n`, whereas every `TreeResProof (lnpCNF n)` exceeds any polynomial `(c, k)`
   of `3 * n ^ 3 + 3 * n + 1`. -/
theorem treeRes_strictly_p_dominated_by_regularRes_on_lnp :
    (∀ {n : Nat} {cnf : CNF n} (t : TreeResProof cnf),
      ∃ π : RegularResProof cnf, π.size ≤ 2 * t.tree.size) ∧
    (∀ {n : Nat} {cnf : CNF n} (π : RegularResProof cnf),
      ∃ δ : DAGResProof cnf, δ.size = π.size) ∧
    (∀ c k : Nat, ∃ n : Nat, 2 ≤ n ∧
      (lnpCNF n).Unsatisfiable ∧
      OptimalProofSystems.unSatWord (SATCertificate.encodeFormula (lnpFormula n)) = true ∧
      (∃ π : RegularResProof (lnpCNF n), π.size ≤ 3 * n ^ 3 + 3 * n) ∧
      (∃ δ : DAGResProof (lnpCNF n), δ.size ≤ 3 * n ^ 3 + 3 * n) ∧
      (∀ t : TreeResProof (lnpCNF n), c * (3 * n ^ 3 + 3 * n + 1) ^ k < t.tree.size)) := by
  have two_pow_ge_sq : ∀ r : Nat, 4 ≤ r → r ^ 2 ≤ 2 ^ r := by
    intro r hr
    induction r with
    | zero => omega
    | succ r ih =>
        by_cases hr4 : r < 4
        · have : r + 1 = 4 := by omega
          rw [this]; decide
        · have ih' := ih (by omega)
          have hsq1 : (r + 1) ^ 2 = r ^ 2 + 2 * r + 1 := by
            rw [Nat.pow_two, Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
            omega
          have hsq2 : 2 * r + 1 ≤ r ^ 2 := by
            rw [Nat.pow_two]
            have := Nat.mul_le_mul_right r (by omega : 4 ≤ r)
            omega
          rw [Nat.pow_succ 2 r]
          omega
  have lt_two_pow_self : ∀ m : Nat, m < 2 ^ m := by
    intro m
    induction m with
    | zero => decide
    | succ m ih => rw [Nat.pow_succ]; omega
  refine ⟨fun t => let ⟨π, _, hsz⟩ := treeRes_to_regularRes t; ⟨π, hsz⟩,
    fun π => ⟨regularRes_to_dagRes π, rfl⟩, fun c k => ?_⟩
  let r := max 4 (c + 3 * k + 6 * k + 3)
  let n := 2 ^ r + 1
  have hr4 : 4 ≤ r := Nat.le_max_left _ _
  have h2r : 16 ≤ 2 ^ r := by
    calc 16 = 2 ^ 4 := rfl
      _ ≤ 2 ^ r := Nat.pow_le_pow_right Nat.zero_lt_two hr4
  have hn2 : 2 ≤ n := by omega
  have huns := lnpCNF_unsat n (by omega)
  refine ⟨n, hn2, huns.1, huns.2, lnpCNF_poly_regularRes_refutation n (by omega),
    lnpCNF_poly_dagRes_refutation n (by omega), fun t => ?_⟩
  have hlb : 2 ^ (2 ^ r) ≤ t.tree.size := by
    have h1 := (lnpCNF_exp_treeRes_lower_bound n t).2
    have hsub : n - 1 = 2 ^ r := by dsimp only [n]; omega
    rwa [hsub] at h1
  have hbase : 3 * n ^ 3 + 3 * n + 1 ≤ 2 ^ (3 * r + 6) := by
    have hn_le : n ≤ 2 ^ (r + 1) := by
      dsimp only [n]; rw [Nat.pow_succ]; omega
    have hcub : n ^ 3 ≤ (2 ^ (r + 1)) ^ 3 := Nat.pow_le_pow_left hn_le 3
    have hpow3 : (2 ^ (r + 1)) ^ 3 = 2 ^ (3 * r + 3) := by
      rw [← Nat.pow_mul]; congr 1; omega
    have h1 : 3 * n ^ 3 + 3 * n + 1 ≤ 4 * n ^ 3 := by
      have hge1 : 3 * n + 1 ≤ n ^ 3 := by
        have hsq : 4 ≤ n * n := by
          have := Nat.mul_le_mul hn2 hn2; omega
        have hcb : n ^ 3 = n * n * n := by rw [Nat.pow_succ, Nat.pow_two]
        have hge2 : 4 * n ≤ n ^ 3 := by
          calc 4 * n ≤ (n * n) * n := Nat.mul_le_mul_right n hsq
            _ = n ^ 3 := hcb.symm
        omega
      omega
    have h2 : 4 * n ^ 3 ≤ 4 * 2 ^ (3 * r + 3) := Nat.mul_le_mul_left 4 (hpow3 ▸ hcub)
    have h3 : 4 * 2 ^ (3 * r + 3) = 2 ^ (3 * r + 5) := by
      have h4 : (4 : Nat) = 2 ^ 2 := rfl
      rw [h4, ← Nat.pow_add]; congr 1; omega
    have h4 : 2 ^ (3 * r + 5) ≤ 2 ^ (3 * r + 6) :=
      Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    omega
  have hpoly : c * (3 * n ^ 3 + 3 * n + 1) ^ k < 2 ^ (c + (3 * r + 6) * k) := by
    have h1 : (3 * n ^ 3 + 3 * n + 1) ^ k ≤ (2 ^ (3 * r + 6)) ^ k := Nat.pow_le_pow_left hbase k
    have h2 : (2 ^ (3 * r + 6)) ^ k = 2 ^ ((3 * r + 6) * k) := by rw [← Nat.pow_mul]
    have hc_lt : c < 2 ^ c := lt_two_pow_self c
    have hpos : 0 < 2 ^ ((3 * r + 6) * k) := Nat.pow_pos Nat.zero_lt_two
    calc c * (3 * n ^ 3 + 3 * n + 1) ^ k
        ≤ c * 2 ^ ((3 * r + 6) * k) := Nat.mul_le_mul_left c (h2 ▸ h1)
      _ < 2 ^ c * 2 ^ ((3 * r + 6) * k) := Nat.mul_lt_mul_of_pos_right hc_lt hpos
      _ = 2 ^ (c + (3 * r + 6) * k) := by rw [← Nat.pow_add]
  have hexp : c + (3 * r + 6) * k ≤ 2 ^ r := by
    have hsq : r ^ 2 ≤ 2 ^ r := two_pow_ge_sq r hr4
    have hge : c + 3 * k + 6 * k + 3 ≤ r := Nat.le_max_right _ _
    have h1 : (3 * r + 6) * k = r * (3 * k) + 6 * k := by
      rw [Nat.add_mul, Nat.mul_comm 3 r, Nat.mul_assoc]
    have h2 : r * (3 * k) + r ≤ r * r := by
      have hle1 : 3 * k + 1 ≤ r := by omega
      calc r * (3 * k) + r = r * (3 * k + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ r * r := Nat.mul_le_mul_left r hle1
    have hr2 : r ^ 2 = r * r := Nat.pow_two r
    omega
  exact Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hpoly (Nat.pow_le_pow_right Nat.zero_lt_two hexp)) hlb

end PNP.LeastNumberPrincipleSeparations
