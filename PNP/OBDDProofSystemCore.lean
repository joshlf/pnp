import PNP.DAGResolutionWidthSize
import PNP.BoundedDepthFregeAndInterpolation

/-!
# Ordered Binary Decision Diagram Proof Systems (`OBDD(∧)`, `OBDD(∧, ∃)`, `OBDD(∧, ∃, reorder)`)
Formalizes Ordered Binary Decision Diagrams (`OBDD`) over explicit linear variable orders
`π : Equiv.Perm (Fin n)` and the three canonical OBDD propositional refutation systems
introduced by Atserias–Kolaitis–Vardi (2004), Pan–Vardi (2005), Krajíček (2008), and
Buss–Itsykson–Knop–Sokolov (2018), strictly within `[propext, Quot.sound]`
(`100%` `Classical.choice`-free):
1. **Ordered Binary Decision Diagrams & Polynomial-Time Symbolic Operations:**
   - Bottom-up topological DAG representation `OBDD n` over nodes `falseSink`, `trueSink`,
     and `branch var lo hi`, equipped with syntactic node count `OBDD.size`, strict
     `π`-ordering invariant `WellOrderedOBDD π D`, total evaluation `evalOBDD D x`, and a
     general layered finite-automaton compiler `dfaToOBDD` producing `π`-OBDDs of exact size
     `(n + 1) * S`.
   - Linear-size negation `obddNot` and variable restriction `obddRestrict`, quadratic
     product `obddApply` (`obddAnd`, `obddOr`, `obddXor`, `obddIff`) of exact size
     `|D₁| * |D₂|`, existential variable projection `obddExists`, linear-time reachability
     unsatisfiability test `isAllFalse` (`isAllFalse_iff`), and polynomial-time semantic
     implication checkers `obddImplies`, `obddImpliesPair`, and `obddEquivSameOrder`.
2. **Adjacent Variable Transpositions & Constructive `O(n^2)` Bubble-Sort Reordering:**
   - Adjacent rank swap `swapAdjOrder π pos hpos`, polynomial-time cofactor equivalence test
     `checkAdjSwapEquiv` (`O(|D₁| · |D₂|)`), and explicit constructive bubble-sort swap chains
     `adjSwapChain ord₁ ord₂` of length `≤ 2 * n ^ 2`.
3. **Three Canonical OBDD Proof Systems & Unconditional Choice-Free Soundness:**
   - `OBDDConjProof π cnf` (`OBDD(∧)`), `OBDDProjProof π cnf` (`OBDD(∧, ∃)`), and
     `OBDDReorderProof cnf` (`OBDD(∧, ∃, reorder)`), with total OBDD node size `totalSize`,
     size-preserving embeddings, `CNFProofSystem` packaging, and choice-free soundness
     (`obddConj_sound`, `obddProj_sound`, `obddReorder_sound`).
4. **`p`-Simulation of General `DAGRes` & Polynomial-Size Tseitin / `𝔽₂` Parity Refutations:**
   - Every clause `c` compiles to a `2 * (n + 1)`-node `π`-OBDD `clauseOBDD π c` for every
     variable order `π`, yielding `obddConj_p_simulates_dagRes` and
     `obddProj_p_simulates_dagRes` (simulating resolution steps via existential projection
     `∃ x (D(C₁) ∧ D(C₂)) ⊨ D(Res)`).
   - Every linear `𝔽₂` parity equation `⨁_{v ∈ vs} x_v = rhs` compiles to a `2 * (n + 1)`-node
     `π`-OBDD `parityConstraintOBDD π vs rhs` for every order `π`, enabling polynomial-size
     `OBDD(∧)` and `OBDD(∧, ∃)` refutations of bounded-degree `ParityExtendedResProof` and
     `gridTseitinCNF` (`gridTseitin_obddProj_poly_refutation`), unconditionally separating
     `OBDD(∧)` and `OBDD(∧, ∃)` from general `DAGResProof` (`2 ^ (m ^ 2 / 4096)`).
-/
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace PNP.OBDDProofSystemCore
open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.OptimalProofSystems

local macro "dcases " h:Lean.binderIdent " : " p:term : tactic =>
  `(tactic| refine if $h : $p then ?_ else ?_)

/-! ## Section 1: Variable Orders, DAG OBDDs, Strict `π`-Ordering, & `dfaToOBDD` -/
/-- Single node in a bottom-up Ordered Binary Decision Diagram over `n` variables. -/
inductive OBDDNode (n : Nat) where
  | falseSink
  | trueSink
  | branch (var : Fin n) (lo hi : Nat)
  deriving DecidableEq, Repr
/-- Ordered Binary Decision Diagram over `n` Boolean variables, stored as a bottom-up
topological table of `OBDDNode n` together with a `root` node index. -/
structure OBDD (n : Nat) where
  nodes : List (OBDDNode n)
  root : Nat
  deriving DecidableEq, Repr
/-- Syntactic size (total DAG node count) of an `OBDD`. -/
def OBDD.size {n : Nat} (D : OBDD n) : Nat :=
  D.nodes.length
/-- Canonical `1`-node constant-`false` OBDD (`falseSink` at root `0`). -/
def OBDD.falseConst (n : Nat) : OBDD n :=
  { nodes := [.falseSink], root := 0 }
/-- Canonical `1`-node constant-`true` OBDD (`trueSink` at root `0`). -/
def OBDD.trueConst (n : Nat) : OBDD n :=
  { nodes := [.trueSink], root := 0 }
/-- `OBDD.falseConst n` has size `1`. -/
@[simp] theorem OBDD.size_falseConst (n : Nat) : (OBDD.falseConst n).size = 1 := rfl
/-- `OBDD.trueConst n` has size `1`. -/
@[simp] theorem OBDD.size_trueConst (n : Nat) : (OBDD.trueConst n).size = 1 := rfl
/-- Extended `π`-rank of an `OBDDNode`: internal `branch v _ _` nodes carry `(π.symm v).val < n`,
while terminal sinks carry rank `n`. -/
def nodeRank {n : Nat} (π : Equiv.Perm (Fin n)) : OBDDNode n → Nat
  | .falseSink => n
  | .trueSink => n
  | .branch v _ _ => (π.symm v).val
/-- For every node `nd`, `nodeRank π nd ≤ n`. -/
theorem nodeRank_le {n : Nat} (π : Equiv.Perm (Fin n)) (nd : OBDDNode n) :
    nodeRank π nd ≤ n := by
  cases nd with
  | falseSink => exact Nat.le_refl n
  | trueSink => exact Nat.le_refl n
  | branch v _ _ => exact Nat.le_of_lt (π.symm v).isLt
/-- Acyclic topological well-formedness of a single `OBDDNode` at table index `idx`. -/
def OBDDNode.wfAt {n : Nat} (idx : Nat) : OBDDNode n → Bool
  | .falseSink => true
  | .trueSink => true
  | .branch _ lo hi => decide (lo < idx) && decide (hi < idx)
/-- Decidable check that `D` is a non-empty topologically ordered DAG (`root < size` and every
branch node at index `i` points only to children `< i`). -/
def WellFormedOBDD {n : Nat} (D : OBDD n) : Bool :=
  decide (D.root < D.nodes.length) &&
  (List.range D.nodes.length).all fun i =>
    (D.nodes.getD i .falseSink).wfAt i
/-- Strict `π`-ordering check for a single `OBDDNode` at index `idx` inside `nodes`:
both children have index `< idx` and strictly larger `nodeRank π`. -/
def OBDDNode.orderedAt {n : Nat} (π : Equiv.Perm (Fin n)) (nodes : List (OBDDNode n))
    (idx : Nat) : OBDDNode n → Bool
  | .falseSink => true
  | .trueSink => true
  | .branch v lo hi =>
      decide (lo < idx) && decide (hi < idx) &&
      decide ((π.symm v).val < nodeRank π (nodes.getD lo .falseSink)) &&
      decide ((π.symm v).val < nodeRank π (nodes.getD hi .falseSink))
/-- Strict `π`-ordering invariant `WellOrderedOBDD π D`: `D.root < D.size`, every branch node
points strictly backwards in `D.nodes` (`lo < i`, `hi < i`), and along every edge `i → c`
the variable rank `(π.symm v).val` strictly increases (`< nodeRank π (D.nodes[c])`). -/
def WellOrderedOBDD {n : Nat} (π : Equiv.Perm (Fin n)) (D : OBDD n) : Bool :=
  decide (D.root < D.nodes.length) &&
  (List.range D.nodes.length).all fun i =>
    (D.nodes.getD i .falseSink).orderedAt π D.nodes i
/-- Unpack `WellOrderedOBDD π D = true` into root validity and per-node ordering invariants. -/
theorem wellOrderedOBDD_iff {n : Nat} {π : Equiv.Perm (Fin n)} {D : OBDD n} :
    WellOrderedOBDD π D = true ↔
      D.root < D.nodes.length ∧
      ∀ i : Nat, i < D.nodes.length →
        (D.nodes.getD i .falseSink).orderedAt π D.nodes i = true := by
  simp only [WellOrderedOBDD, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
/-- Every `WellOrderedOBDD` is topologically `WellFormedOBDD` and has `1 ≤ D.size`. -/
theorem WellOrderedOBDD.wellFormed {n : Nat} {π : Equiv.Perm (Fin n)} {D : OBDD n}
    (h : WellOrderedOBDD π D = true) : WellFormedOBDD D = true ∧ 1 ≤ D.size := by
  obtain ⟨hroot, hnodes⟩ := wellOrderedOBDD_iff.mp h
  refine ⟨?_, by dsimp only [OBDD.size]; omega⟩
  simp only [WellFormedOBDD, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  refine ⟨hroot, fun i hi => ?_⟩
  have ho := hnodes i hi
  rcases hnd : D.nodes.getD i .falseSink with _ | _ | ⟨v, lo, hi_c⟩
  · rfl
  · rfl
  · rw [hnd] at ho
    simp only [OBDDNode.orderedAt, OBDDNode.wfAt, Bool.and_eq_true] at ho ⊢
    exact ⟨ho.1.1.1, ho.1.1.2⟩
/-- `OBDD.falseConst n` satisfies `WellOrderedOBDD π` for every order `π`. -/
@[simp] theorem wellOrdered_falseConst {n : Nat} (π : Equiv.Perm (Fin n)) :
    WellOrderedOBDD π (OBDD.falseConst n) = true := by
  simp [WellOrderedOBDD, OBDD.falseConst, OBDDNode.orderedAt]
/-- `OBDD.trueConst n` satisfies `WellOrderedOBDD π` for every order `π`. -/
@[simp] theorem wellOrdered_trueConst {n : Nat} (π : Equiv.Perm (Fin n)) :
    WellOrderedOBDD π (OBDD.trueConst n) = true := by
  simp [WellOrderedOBDD, OBDD.trueConst, OBDDNode.orderedAt]
/-- Evaluate a single `OBDDNode` given variable assignment `x` and previously evaluated children `vals`. -/
def OBDDNode.evalStep {n : Nat} (x : Assignment n) (vals : List Bool) : OBDDNode n → Bool
  | .falseSink => false
  | .trueSink => true
  | .branch v lo hi => if x v then vals.getD hi false else vals.getD lo false
/-- Bottom-up evaluation of a list of `OBDDNode`s from initial accumulator `acc`. -/
def evalOBDDNodes {n : Nat} (x : Assignment n) (nodes : List (OBDDNode n))
    (acc : List Bool) : List Bool :=
  nodes.foldl (fun vals nd => vals ++ [nd.evalStep x vals]) acc
/-- Total Boolean evaluation of an `OBDD` on assignment `x : Assignment n`. -/
def evalOBDD {n : Nat} (D : OBDD n) (x : Assignment n) : Bool :=
  (evalOBDDNodes x D.nodes []).getD D.root false
/-- `evalOBDDNodes` distributes over list append. -/
theorem evalOBDDNodes_append {n : Nat} (x : Assignment n) (ns₁ ns₂ : List (OBDDNode n))
    (acc : List Bool) :
    evalOBDDNodes x (ns₁ ++ ns₂) acc = evalOBDDNodes x ns₂ (evalOBDDNodes x ns₁ acc) :=
  List.foldl_append
/-- Length of `evalOBDDNodes x ns acc` equals `acc.length + ns.length`. -/
theorem evalOBDDNodes_length {n : Nat} (x : Assignment n) (ns : List (OBDDNode n))
    (acc : List Bool) :
    (evalOBDDNodes x ns acc).length = acc.length + ns.length := by
  induction ns generalizing acc with
  | nil => exact (Nat.add_zero _).symm
  | cons nd ns ih =>
      simp only [evalOBDDNodes, List.foldl_cons] at ih ⊢
      rw [ih, List.length_append, List.length_singleton, List.length_cons]
      omega
/-- Prefix stability: appending further nodes never alters earlier evaluated entries `i < acc.length`. -/
theorem evalOBDDNodes_getElem?_prefix {n : Nat} (x : Assignment n) (ns : List (OBDDNode n))
    (acc : List Bool) {i : Nat} (hi : i < acc.length) :
    let res := evalOBDDNodes x ns acc
    res[i]? = acc[i]? := by
  induction ns generalizing acc with
  | nil => rfl
  | cons nd ns ih =>
      have hi' : i < (acc ++ [nd.evalStep x acc]).length := by
        rw [List.length_append, List.length_singleton]; omega
      simp only [evalOBDDNodes, List.foldl_cons] at ih ⊢
      rw [ih _ hi', List.getElem?_append_left hi]
/-- Prefix stability for `getD`: for `i < ns₁.length`, `(evalOBDDNodes x (ns₁ ++ ns₂) []).getD i false`
equals `(evalOBDDNodes x ns₁ []).getD i false`. -/
theorem evalOBDDNodes_getD_prefix {n : Nat} (x : Assignment n) (ns₁ ns₂ : List (OBDDNode n))
    {i : Nat} (hi : i < ns₁.length) :
    (evalOBDDNodes x (ns₁ ++ ns₂) []).getD i false =
      (evalOBDDNodes x ns₁ []).getD i false := by
  rw [evalOBDDNodes_append]
  have hlen : i < (evalOBDDNodes x ns₁ []).length := by
    rw [evalOBDDNodes_length, List.length_nil, Nat.zero_add]; exact hi
  simp only [List.getD_eq_getElem?_getD]
  rw [evalOBDDNodes_getElem?_prefix x ns₂ _ hlen]
/-- Exact single-step characterization at index `i < nodes.length`: entry `i` of
`evalOBDDNodes x nodes []` evaluates `nodes.getD i .falseSink` against `evalOBDDNodes x (nodes.take i) []`
(and against the full `evalOBDDNodes x nodes []` whenever node `i` is well-formed at `i`). -/
theorem evalOBDDNodes_getD_step {n : Nat} (x : Assignment n) (nodes : List (OBDDNode n))
    {i : Nat} (hi : i < nodes.length)
    (hwf : (nodes.getD i .falseSink).wfAt i = true) :
    (evalOBDDNodes x nodes []).getD i false =
      (nodes.getD i .falseSink).evalStep x (evalOBDDNodes x nodes []) := by
  have hsplit : nodes = nodes.take i ++ (nodes.getD i .falseSink :: nodes.drop (i + 1)) := by
    have h1 := (List.take_append_drop i nodes).symm
    have hdrop : nodes.drop i = nodes[i] :: nodes.drop (i + 1) := List.drop_eq_getElem_cons hi
    have hget : nodes.getD i .falseSink = nodes[i] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rw [hget, ← hdrop]
    exact h1
  have htake_len : (nodes.take i).length = i := List.length_take_of_le (Nat.le_of_lt hi)
  let pre := nodes.take i
  let nd := nodes.getD i .falseSink
  let suf := nodes.drop (i + 1)
  have hpre_i : (evalOBDDNodes x (pre ++ [nd]) []).getD i false =
      nd.evalStep x (evalOBDDNodes x pre []) := by
    rw [evalOBDDNodes_append]
    have h1 : evalOBDDNodes x [nd] (evalOBDDNodes x pre []) =
        evalOBDDNodes x pre [] ++ [nd.evalStep x (evalOBDDNodes x pre [])] := rfl
    rw [h1]
    have hlen : (evalOBDDNodes x pre []).length = i := by
      rw [evalOBDDNodes_length, List.length_nil, Nat.zero_add, htake_len]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq hlen),
      hlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  have hall_i : (evalOBDDNodes x nodes []).getD i false =
      (evalOBDDNodes x (pre ++ [nd]) []).getD i false := by
    conv_lhs => rw [hsplit]
    have hassoc : pre ++ (nd :: suf) = (pre ++ [nd]) ++ suf := by simp
    rw [hassoc]
    exact evalOBDDNodes_getD_prefix x (pre ++ [nd]) suf
      (by rw [List.length_append, htake_len, List.length_singleton]; exact Nat.lt_succ_self i)
  rw [hall_i, hpre_i]
  dsimp only [nd]
  rcases hnd : nodes.getD i .falseSink with _ | _ | ⟨v, lo, hi_c⟩
  · rfl
  · rfl
  · rw [hnd] at hwf
    simp only [OBDDNode.wfAt, Bool.and_eq_true, decide_eq_true_eq] at hwf
    dsimp only [OBDDNode.evalStep]
    have hlo : (evalOBDDNodes x nodes []).getD lo false =
        (evalOBDDNodes x pre []).getD lo false := by
      conv_lhs => rw [hsplit]
      exact evalOBDDNodes_getD_prefix x pre (nd :: suf) (htake_len.symm ▸ hwf.1)
    have hhi : (evalOBDDNodes x nodes []).getD hi_c false =
        (evalOBDDNodes x pre []).getD hi_c false := by
      conv_lhs => rw [hsplit]
      exact evalOBDDNodes_getD_prefix x pre (nd :: suf) (htake_len.symm ▸ hwf.2)
    rw [hlo, hhi]
/-- `OBDD.falseConst n` evaluates to `false` on every assignment. -/
@[simp] theorem evalOBDD_falseConst {n : Nat} (x : Assignment n) :
    evalOBDD (OBDD.falseConst n) x = false := rfl
/-- `OBDD.trueConst n` evaluates to `true` on every assignment. -/
@[simp] theorem evalOBDD_trueConst {n : Nat} (x : Assignment n) :
    evalOBDD (OBDD.trueConst n) x = true := rfl
/-- Bounded strong induction on `Nat` (`100%` `[propext, Quot.sound]`). -/
theorem nat_strong_ind {P : Nat → Prop}
    (ih : ∀ k, (∀ j, j < k → P j) → P k) : ∀ k, P k := by
  have hbound : ∀ bound k, k < bound → P k := by
    intro bound
    induction bound with
    | zero => intro k hk; exact False.elim (Nat.not_lt_zero k hk)
    | succ b ihb =>
        intro k hk
        exact ih k (fun j hj => ihb j (Nat.lt_of_lt_of_le hj (Nat.le_of_lt_succ hk)))
  exact fun k => hbound (k + 1) k (Nat.lt_succ_self k)
/-- **Rank-Locality Lemma:** In a `WellOrderedOBDD π D`, the truth value of node `i < D.size`
depends only on variables `w` whose `π`-rank satisfies `nodeRank π (D.nodes[i]) ≤ (π.symm w).val`. -/
theorem evalOBDDNodes_eq_of_agree_ge_rank {n : Nat} {π : Equiv.Perm (Fin n)} {D : OBDD n}
    (hord : WellOrderedOBDD π D = true) {x₁ x₂ : Assignment n} :
    ∀ i : Nat, i < D.nodes.length →
      (∀ w : Fin n, nodeRank π (D.nodes.getD i .falseSink) ≤ (π.symm w).val → x₁ w = x₂ w) →
      (evalOBDDNodes x₁ D.nodes []).getD i false =
        (evalOBDDNodes x₂ D.nodes []).getD i false := by
  obtain ⟨_, hnodes⟩ := wellOrderedOBDD_iff.mp hord
  have hwf_all := (WellOrderedOBDD.wellFormed hord).1
  simp only [WellFormedOBDD, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hwf_all
  refine nat_strong_ind fun i ih hi hagree => ?_
  rw [evalOBDDNodes_getD_step x₁ D.nodes hi (hwf_all.2 i hi),
    evalOBDDNodes_getD_step x₂ D.nodes hi (hwf_all.2 i hi)]
  have ho := hnodes i hi
  rcases hnd : D.nodes.getD i .falseSink with _ | _ | ⟨v, lo, hi_c⟩
  · rfl
  · rfl
  · rw [hnd] at ho hagree
    simp only [OBDDNode.orderedAt, Bool.and_eq_true, decide_eq_true_eq] at ho
    dsimp only [nodeRank] at hagree
    dsimp only [OBDDNode.evalStep]
    have hv : x₁ v = x₂ v := hagree v (Nat.le_refl _)
    have hlo_eq := ih lo ho.1.1.1 (Nat.lt_trans ho.1.1.1 hi) fun w hw =>
      hagree w (Nat.le_of_lt (Nat.lt_of_lt_of_le ho.1.2 hw))
    have hhi_eq := ih hi_c ho.1.1.2 (Nat.lt_trans ho.1.1.2 hi) fun w hw =>
      hagree w (Nat.le_of_lt (Nat.lt_of_lt_of_le ho.2 hw))
    rw [hv, hlo_eq, hhi_eq]
/-- Check whether variable `v` appears in any branching node of `D`. -/
def appearsInOBDD {n : Nat} (v : Fin n) (D : OBDD n) : Bool :=
  D.nodes.any fun nd =>
    match nd with
    | .branch w _ _ => decide (w = v)
    | _ => false
/-- If `appearsInOBDD v D = false` and `WellFormedOBDD D = true`, then `evalOBDD D` is
invariant under updating variable `v`. -/
theorem evalOBDD_update_of_not_appears {n : Nat} {D : OBDD n} {v : Fin n}
    (hwf : WellFormedOBDD D = true) (hnot : appearsInOBDD v D = false)
    (x : Assignment n) (b : Bool) :
    evalOBDD D (Function.update x v b) = evalOBDD D x := by
  simp only [WellFormedOBDD, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hwf
  suffices h : ∀ i : Nat, i < D.nodes.length →
      (evalOBDDNodes (Function.update x v b) D.nodes []).getD i false =
        (evalOBDDNodes x D.nodes []).getD i false from
    h D.root hwf.1
  refine nat_strong_ind fun i ih hi => ?_
  rw [evalOBDDNodes_getD_step _ D.nodes hi (hwf.2 i hi),
    evalOBDDNodes_getD_step _ D.nodes hi (hwf.2 i hi)]
  have hw_i := hwf.2 i hi
  rcases hnd : D.nodes.getD i .falseSink with _ | _ | ⟨w, lo, hi_c⟩
  · rfl
  · rfl
  · rw [hnd] at hw_i
    simp only [OBDDNode.wfAt, Bool.and_eq_true, decide_eq_true_eq] at hw_i
    have hmem : OBDDNode.branch w lo hi_c ∈ D.nodes := by
      have hget : D.nodes.getD i .falseSink = D.nodes[i] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rw [hget] at hnd
      exact hnd ▸ List.getElem_mem hi
    have hw_ne : w ≠ v := by
      intro heq
      have hany : appearsInOBDD v D = true := by
        simp only [appearsInOBDD, List.any_eq_true]
        exact ⟨.branch w lo hi_c, hmem, decide_eq_true heq⟩
      rw [hnot] at hany
      cases hany
    dsimp only [OBDDNode.evalStep]
    have hupd : Function.update x v b w = x w := Function.update_of_ne hw_ne b x
    rw [hupd, ih lo hw_i.1 (Nat.lt_trans hw_i.1 hi), ih hi_c hw_i.2 (Nat.lt_trans hw_i.2 hi)]

/-! ### Layered Finite-Automaton to `π`-OBDD Compiler (`dfaToOBDD`) -/
private def dfaSinkNodes (n S : Nat) (accept : Fin S → Bool) : List (OBDDNode n) :=
  (List.finRange S).map fun s => if accept s then .trueSink else .falseSink
private def dfaLayerNodes {n S : Nat} (π : Equiv.Perm (Fin n))
    (step : Fin n → Fin S → Bool → Fin S) (lvl : Fin n) (childBase : Nat) :
    List (OBDDNode n) :=
  (List.finRange S).map fun s =>
    .branch (π lvl) (childBase + (step lvl s false).val) (childBase + (step lvl s true).val)
private def dfaBuildLayers {n S : Nat} (π : Equiv.Perm (Fin n)) (accept : Fin S → Bool)
    (step : Fin n → Fin S → Bool → Fin S) : Nat → List (OBDDNode n)
  | 0 => dfaSinkNodes n S accept
  | r + 1 =>
      let prev := dfaBuildLayers π accept step r
      if hl : n - 1 - r < n then
        let childBase := r * S
        prev ++ dfaLayerNodes π step ⟨n - 1 - r, hl⟩ childBase
      else
        prev
/-- Compile a deterministic `S`-state layered finite automaton reading variables in order
`π 0, π 1, ..., π (n - 1)` into a `WellOrderedOBDD π` of exact size `(n + 1) * S`. -/
def dfaToOBDD {n : Nat} (π : Equiv.Perm (Fin n)) (S : Nat) (hS : 0 < S)
    (init : Fin S) (accept : Fin S → Bool) (step : Fin n → Fin S → Bool → Fin S) : OBDD n :=
  { nodes := dfaBuildLayers π accept step n
    root := n * S + init.val }
private theorem dfaBuildLayers_length {n S : Nat} (π : Equiv.Perm (Fin n))
    (accept : Fin S → Bool) (step : Fin n → Fin S → Bool → Fin S) :
    ∀ r : Nat, r ≤ n → (dfaBuildLayers π accept step r).length = (r + 1) * S
  | 0, _ => by
      simp [dfaBuildLayers, dfaSinkNodes, List.length_map, List.length_finRange]
  | r + 1, hr => by
      have hl : n - 1 - r < n := by omega
      simp only [dfaBuildLayers, hl, ↓reduceDIte, List.length_append,
        dfaBuildLayers_length π accept step r (by omega),
        dfaLayerNodes, List.length_map, List.length_finRange]
      exact (Nat.succ_mul (r + 1) S).symm
/-- Exact node count `(n + 1) * S` of `dfaToOBDD`. -/
@[simp] theorem dfaToOBDD_size {n : Nat} (π : Equiv.Perm (Fin n)) (S : Nat) (hS : 0 < S)
    (init : Fin S) (accept : Fin S → Bool) (step : Fin n → Fin S → Bool → Fin S) :
    (dfaToOBDD π S hS init accept step).size = (n + 1) * S :=
  dfaBuildLayers_length π accept step n (Nat.le_refl n)
private theorem dfaBuildLayers_getD_sink {n S : Nat} (π : Equiv.Perm (Fin n))
    (accept : Fin S → Bool) (step : Fin n → Fin S → Bool → Fin S) :
    ∀ (r : Nat), r ≤ n → ∀ (s : Fin S),
      (dfaBuildLayers π accept step r).getD s.val .falseSink =
        (if accept s then .trueSink else .falseSink)
  | 0, _, s => by
      have hlt : s.val < (List.finRange S).length := by rw [List.length_finRange]; exact s.isLt
      simp [dfaBuildLayers, dfaSinkNodes, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_eq_getElem hlt, List.getElem_finRange]
  | r + 1, hr, s => by
      have hl : n - 1 - r < n := by omega
      have hlen := dfaBuildLayers_length π accept step r (by omega)
      have hslt : s.val < (dfaBuildLayers π accept step r).length := by
        rw [hlen]; exact Nat.lt_of_lt_of_le s.isLt (Nat.le_mul_of_pos_left S (Nat.succ_pos r))
      simp only [dfaBuildLayers, hl, ↓reduceDIte, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hslt]
      simpa only [List.getD_eq_getElem?_getD] using
        dfaBuildLayers_getD_sink π accept step r (by omega) s
private theorem dfaBuildLayers_getD_layer {n S : Nat} (π : Equiv.Perm (Fin n))
    (accept : Fin S → Bool) (step : Fin n → Fin S → Bool → Fin S) :
    ∀ (r : Nat) (hr : r ≤ n) (k : Nat) (hk1 : 1 ≤ k) (hkr : k ≤ r) (s : Fin S),
      let hl : n - k < n := by omega
      (dfaBuildLayers π accept step r).getD (k * S + s.val) .falseSink =
        .branch (π ⟨n - k, hl⟩) ((k - 1) * S + (step ⟨n - k, hl⟩ s false).val)
          ((k - 1) * S + (step ⟨n - k, hl⟩ s true).val)
  | 0, _, _, hk1, hkr, _ => False.elim (by omega)
  | r + 1, hr, k, hk1, hkr, s => by
      have hl0 : n - 1 - r < n := by omega
      have hlen := dfaBuildLayers_length π accept step r (by omega)
      rcases Nat.lt_or_eq_of_le hkr with hklt | rfl
      · have hk_le : k ≤ r := Nat.le_of_lt_succ hklt
        have idx_lt : k * S + s.val < (dfaBuildLayers π accept step r).length := by
          rw [hlen]
          calc k * S + s.val < k * S + S := Nat.add_lt_add_left s.isLt _
            _ = (k + 1) * S := (Nat.succ_mul k S).symm
            _ ≤ (r + 1) * S := Nat.mul_le_mul_right S (Nat.succ_le_succ hk_le)
        simp only [dfaBuildLayers, hl0, ↓reduceDIte, List.getD_eq_getElem?_getD,
          List.getElem?_append_left idx_lt]
        simpa only [List.getD_eq_getElem?_getD] using
          dfaBuildLayers_getD_layer π accept step r (by omega) k hk1 hk_le s
      · have hge : (dfaBuildLayers π accept step r).length ≤ (r + 1) * S + s.val := by
          rw [hlen]; exact Nat.le_add_right _ _
        have hsub : (r + 1) * S + s.val - (dfaBuildLayers π accept step r).length = s.val := by
          rw [hlen, Nat.add_sub_cancel_left]
        have heq_lvl : n - (r + 1) = n - 1 - r := by omega
        have hlt_s : s.val < (List.finRange S).length := by rw [List.length_finRange]; exact s.isLt
        have hfin : (⟨n - 1 - r, hl0⟩ : Fin n) = ⟨n - (r + 1), by omega⟩ := Fin.ext heq_lvl.symm
        have hcast : Fin.cast (List.length_finRange) ⟨s.val, hlt_s⟩ = s := Fin.ext rfl
        simp only [dfaBuildLayers, hl0, ↓reduceDIte, List.getD_eq_getElem?_getD,
          List.getElem?_append_right hge, hsub, dfaLayerNodes, List.getElem?_map,
          List.getElem?_eq_getElem hlt_s, List.getElem_finRange, hcast, hfin,
          Option.map_some, Option.getD_some, Nat.add_sub_cancel]
/-- `dfaToOBDD` always satisfies the strict `π`-ordering invariant `WellOrderedOBDD π`. -/
theorem wellOrdered_dfaToOBDD {n : Nat} (π : Equiv.Perm (Fin n)) (S : Nat) (hS : 0 < S)
    (init : Fin S) (accept : Fin S → Bool) (step : Fin n → Fin S → Bool → Fin S) :
    WellOrderedOBDD π (dfaToOBDD π S hS init accept step) = true := by
  rw [wellOrderedOBDD_iff]
  have hlen := dfaBuildLayers_length π accept step n (Nat.le_refl n)
  refine ⟨by dsimp only [dfaToOBDD]; rw [hlen, Nat.succ_mul]; exact Nat.add_lt_add_left init.isLt _, ?_⟩
  intro i hi
  dsimp only [dfaToOBDD] at hi ⊢
  rw [hlen] at hi
  let k := i / S
  let rem := i % S
  have hrem_lt : rem < S := Nat.mod_lt i hS
  have hi_eq : k * S + rem = i := by
    dsimp only [k, rem]; rw [Nat.mul_comm, Nat.div_add_mod]
  have hk_lt : k < n + 1 := by
    dcases h : k < n + 1
    · exact h
    · exfalso
      have hge : (n + 1) * S ≤ k * S := Nat.mul_le_mul_right S (Nat.le_of_not_lt h)
      omega
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · have his : i = rem := by rw [hk0, Nat.zero_mul, Nat.zero_add] at hi_eq; exact hi_eq.symm
    rw [his]
    have hnd := dfaBuildLayers_getD_sink π accept step n (Nat.le_refl n) ⟨rem, hrem_lt⟩
    rw [hnd]
    cases accept ⟨rem, hrem_lt⟩ <;> rfl
  · have hk_le : k ≤ n := Nat.le_of_lt_succ hk_lt
    have hk_sub : (k - 1) + 1 = k := Nat.sub_add_cancel hkpos
    rw [← hi_eq]
    have hnd := dfaBuildLayers_getD_layer π accept step n (Nat.le_refl n) k hkpos hk_le ⟨rem, hrem_lt⟩
    rw [hnd]
    let lvl : Fin n := ⟨n - k, by omega⟩
    let s0 := step lvl ⟨rem, hrem_lt⟩ false
    let s1 := step lvl ⟨rem, hrem_lt⟩ true
    have hlo_lt : (k - 1) * S + s0.val < k * S + rem := by
      calc (k - 1) * S + s0.val < (k - 1) * S + S := Nat.add_lt_add_left s0.isLt _
        _ = ((k - 1) + 1) * S := (Nat.succ_mul (k - 1) S).symm
        _ = k * S := by rw [hk_sub]
        _ ≤ k * S + rem := Nat.le_add_right _ _
    have hhi_lt : (k - 1) * S + s1.val < k * S + rem := by
      calc (k - 1) * S + s1.val < (k - 1) * S + S := Nat.add_lt_add_left s1.isLt _
        _ = ((k - 1) + 1) * S := (Nat.succ_mul (k - 1) S).symm
        _ = k * S := by rw [hk_sub]
        _ ≤ k * S + rem := Nat.le_add_right _ _
    have hsymm : (π.symm (π lvl)).val = n - k := by rw [Equiv.symm_apply_apply]
    simp only [OBDDNode.orderedAt, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨hlo_lt, hhi_lt⟩, ?_⟩, ?_⟩
    · rcases Nat.eq_zero_or_pos (k - 1) with hk1 | hk1
      · simp only [hk1, Nat.zero_mul, Nat.zero_add]
        rw [dfaBuildLayers_getD_sink π accept step n (Nat.le_refl n) s0, hsymm]
        cases accept s0 <;> (simp only [Bool.false_eq_true, ↓reduceIte, nodeRank]; omega)
      · rw [dfaBuildLayers_getD_layer π accept step n (Nat.le_refl n) (k - 1) hk1 (by omega) s0,
          hsymm]
        dsimp only [nodeRank]
        rw [Equiv.symm_apply_apply]
        dsimp only [Fin.val_mk]
        omega
    · rcases Nat.eq_zero_or_pos (k - 1) with hk1 | hk1
      · simp only [hk1, Nat.zero_mul, Nat.zero_add]
        rw [dfaBuildLayers_getD_sink π accept step n (Nat.le_refl n) s1, hsymm]
        cases accept s1 <;> (simp only [Bool.false_eq_true, ↓reduceIte, nodeRank]; omega)
      · rw [dfaBuildLayers_getD_layer π accept step n (Nat.le_refl n) (k - 1) hk1 (by omega) s1,
          hsymm]
        dsimp only [nodeRank]
        rw [Equiv.symm_apply_apply]
        dsimp only [Fin.val_mk]
        omega
/-- Run a layered `S`-state DFA from level `n - k` up to `n - 1` on assignment `x`. -/
def dfaRunFrom {n S : Nat} (π : Equiv.Perm (Fin n)) (accept : Fin S → Bool)
    (step : Fin n → Fin S → Bool → Fin S) (x : Assignment n) : Nat → Fin S → Bool
  | 0, s => accept s
  | k + 1, s =>
      if hl : n - (k + 1) < n then
        dfaRunFrom π accept step x k (step ⟨n - (k + 1), hl⟩ s (x (π ⟨n - (k + 1), hl⟩)))
      else
        accept s
private theorem foldl_finRange_dfaRunFrom {n S : Nat} (π : Equiv.Perm (Fin n))
    (accept : Fin S → Bool) (step : Fin n → Fin S → Bool → Fin S) (x : Assignment n) :
    ∀ (k : Nat) (hk : k ≤ n) (s : Fin S),
      dfaRunFrom π accept step x k s =
        accept (((List.finRange n).drop (n - k)).foldl
          (fun st lvl => step lvl st (x (π lvl))) s)
  | 0, _, s => by
      simp [dfaRunFrom, Nat.sub_zero, List.drop_eq_nil_of_le (by simp : (List.finRange n).length ≤ n)]
  | k + 1, hk, s => by
      have hl : n - (k + 1) < n := by omega
      have hdrop : (List.finRange n).drop (n - (k + 1)) =
          ⟨n - (k + 1), hl⟩ :: (List.finRange n).drop (n - k) := by
        have hlen : n - (k + 1) < (List.finRange n).length := by rw [List.length_finRange]; exact hl
        have hd := List.drop_eq_getElem_cons hlen
        have hsub : n - (k + 1) + 1 = n - k := by omega
        rw [hsub] at hd
        simpa [List.getElem_finRange] using hd
      rw [hdrop, List.foldl_cons]
      simp only [dfaRunFrom, hl, ↓reduceDIte]
      exact foldl_finRange_dfaRunFrom π accept step x k (by omega) _
/-- **Exact Evaluation of `dfaToOBDD`:** `evalOBDD (dfaToOBDD π S hS init accept step) x` equals
the acceptance bit of running `step` across levels `0, 1, ..., n - 1` on `x (π lvl)`. -/
theorem evalOBDD_dfaToOBDD {n : Nat} (π : Equiv.Perm (Fin n)) (S : Nat) (hS : 0 < S)
    (init : Fin S) (accept : Fin S → Bool) (step : Fin n → Fin S → Bool → Fin S)
    (x : Assignment n) :
    evalOBDD (dfaToOBDD π S hS init accept step) x =
      accept ((List.finRange n).foldl (fun st lvl => step lvl st (x (π lvl))) init) := by
  let D := dfaToOBDD π S hS init accept step
  have hwf := (WellOrderedOBDD.wellFormed (wellOrdered_dfaToOBDD π S hS init accept step)).1
  simp only [WellFormedOBDD, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hwf
  have hlen := dfaBuildLayers_length π accept step n (Nat.le_refl n)
  have hlayer : ∀ (k : Nat) (hk : k ≤ n) (s : Fin S),
      (evalOBDDNodes x D.nodes []).getD (k * S + s.val) false =
        dfaRunFrom π accept step x k s := by
    intro k
    induction k with
    | zero =>
        intro _ s
        have hi : s.val < D.nodes.length := by
          dsimp only [D, dfaToOBDD]; rw [hlen]
          exact Nat.lt_of_lt_of_le s.isLt (Nat.le_mul_of_pos_left S (Nat.succ_pos n))
        simp only [Nat.zero_mul, Nat.zero_add, dfaRunFrom]
        rw [evalOBDDNodes_getD_step x D.nodes hi (hwf.2 s.val hi)]
        dsimp only [D, dfaToOBDD]
        rw [dfaBuildLayers_getD_sink π accept step n (Nat.le_refl n) s]
        cases accept s <;> rfl
    | succ k ih =>
        intro hk s
        have hi : (k + 1) * S + s.val < D.nodes.length := by
          dsimp only [D, dfaToOBDD]; rw [hlen]
          calc (k + 1) * S + s.val < (k + 1) * S + S := Nat.add_lt_add_left s.isLt _
            _ = (k + 2) * S := (Nat.succ_mul (k + 1) S).symm
            _ ≤ (n + 1) * S := Nat.mul_le_mul_right S (Nat.succ_le_succ hk)
        have hl : n - (k + 1) < n := by omega
        rw [evalOBDDNodes_getD_step x D.nodes hi (hwf.2 _ hi)]
        have hnd : D.nodes.getD ((k + 1) * S + s.val) .falseSink =
            .branch (π ⟨n - (k + 1), hl⟩) (k * S + (step ⟨n - (k + 1), hl⟩ s false).val)
              (k * S + (step ⟨n - (k + 1), hl⟩ s true).val) := by
          simpa only [D, dfaToOBDD, Nat.add_sub_cancel] using
            dfaBuildLayers_getD_layer π accept step n (Nat.le_refl n) (k + 1) (Nat.succ_pos k) hk s
        rw [hnd]
        dsimp only [OBDDNode.evalStep]
        simp only [dfaRunFrom, hl, ↓reduceDIte]
        cases hx : x (π ⟨n - (k + 1), hl⟩) <;>
          simp only [Bool.false_eq_true, ↓reduceIte] <;>
          exact ih (by omega) _
  have hroot := hlayer n (Nat.le_refl n) init
  rw [foldl_finRange_dfaRunFrom π accept step x n (Nat.le_refl n) init, Nat.sub_self,
    List.drop_zero] at hroot
  exact hroot

/-! ## Section 2: Negation, Restriction, Apply (`∧, ∨, ⊕, ↔`), Projection, & `isAllFalse` -/
/-- Flip terminal sinks `.falseSink ↔ .trueSink` in an `OBDDNode`. -/
def OBDDNode.flipSink {n : Nat} : OBDDNode n → OBDDNode n
  | .falseSink => .trueSink
  | .trueSink => .falseSink
  | .branch v lo hi => .branch v lo hi
/-- Linear-time OBDD negation `obddNot D`, flipping terminal sinks in place. -/
def obddNot {n : Nat} (D : OBDD n) : OBDD n :=
  { nodes := D.nodes.map OBDDNode.flipSink, root := D.root }
/-- `obddNot D` preserves exact node count `D.size`. -/
@[simp] theorem obddNot_size {n : Nat} (D : OBDD n) : (obddNot D).size = D.size := by
  simp [obddNot, OBDD.size]
private theorem nodeRank_flipSink {n : Nat} (π : Equiv.Perm (Fin n)) (nd : OBDDNode n) :
    nodeRank π nd.flipSink = nodeRank π nd := by
  cases nd <;> rfl
/-- `obddNot` preserves `WellOrderedOBDD π` for every variable order `π`. -/
theorem wellOrdered_obddNot {n : Nat} {π : Equiv.Perm (Fin n)} {D : OBDD n}
    (h : WellOrderedOBDD π D = true) : WellOrderedOBDD π (obddNot D) = true := by
  obtain ⟨hroot, hnodes⟩ := wellOrderedOBDD_iff.mp h
  rw [wellOrderedOBDD_iff]
  simp only [obddNot, List.length_map]
  refine ⟨hroot, fun i hi => ?_⟩
  have ho := hnodes i hi
  have hget : ∀ j < D.nodes.length,
      (D.nodes.map OBDDNode.flipSink).getD j .falseSink = (D.nodes.getD j .falseSink).flipSink := by
    intro j hj
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  rw [hget i hi]
  rcases hnd : D.nodes.getD i .falseSink with _ | _ | ⟨v, lo, hi_c⟩
  · rfl
  · rfl
  · rw [hnd] at ho
    simp only [OBDDNode.orderedAt, Bool.and_eq_true, decide_eq_true_eq] at ho
    dsimp only [OBDDNode.flipSink, OBDDNode.orderedAt]
    rw [hget lo (Nat.lt_trans ho.1.1.1 hi), hget hi_c (Nat.lt_trans ho.1.1.2 hi),
      nodeRank_flipSink, nodeRank_flipSink]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ho
/-- `obddNot D` evaluates to `!evalOBDD D x` on every assignment whenever `D` is well-formed. -/
theorem evalOBDD_obddNot {n : Nat} {D : OBDD n} (hwf : WellFormedOBDD D = true)
    (x : Assignment n) : evalOBDD (obddNot D) x = !evalOBDD D x := by
  have hwf_not : WellFormedOBDD (obddNot D) = true := by
    simp only [WellFormedOBDD, obddNot, List.length_map, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true, List.mem_range] at hwf ⊢
    refine ⟨hwf.1, fun i hi => ?_⟩
    have hget : (D.nodes.map OBDDNode.flipSink).getD i .falseSink =
        (D.nodes.getD i .falseSink).flipSink := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rw [hget]
    have hiw := hwf.2 i hi
    rcases hnd : D.nodes.getD i .falseSink with _ | _ | ⟨v, lo, hi_c⟩
    · rfl
    · rfl
    · rw [hnd] at hiw; exact hiw
  simp only [WellFormedOBDD, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hwf hwf_not
  suffices h : ∀ i : Nat, i < D.nodes.length →
      (evalOBDDNodes x (obddNot D).nodes []).getD i false =
        !(evalOBDDNodes x D.nodes []).getD i false from
    h D.root hwf.1
  refine nat_strong_ind fun i ih hi => ?_
  have hi_not : i < (obddNot D).nodes.length := by simp [obddNot, hi]
  rw [evalOBDDNodes_getD_step x (obddNot D).nodes hi_not (hwf_not.2 i hi_not),
    evalOBDDNodes_getD_step x D.nodes hi (hwf.2 i hi)]
  have hget : (obddNot D).nodes.getD i .falseSink = (D.nodes.getD i .falseSink).flipSink := by
    simp [obddNot, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rw [hget]
  have hw := hwf.2 i hi
  rcases hnd : D.nodes.getD i .falseSink with _ | _ | ⟨v, lo, hi_c⟩
  · rfl
  · rfl
  · rw [hnd] at hw
    simp only [OBDDNode.wfAt, Bool.and_eq_true, decide_eq_true_eq] at hw
    dsimp only [OBDDNode.flipSink, OBDDNode.evalStep]
    rw [ih lo hw.1 (Nat.lt_trans hw.1 hi), ih hi_c hw.2 (Nat.lt_trans hw.2 hi)]
    cases x v <;> rfl
/-- Bottom-up node-forwarding step restricting variable `v` to `b : Bool`. -/
def restrictNodesStep {n : Nat} (v : Fin n) (b : Bool) (acc : List (OBDDNode n))
    (nd : OBDDNode n) : List (OBDDNode n) :=
  let nd' := match nd with
    | .falseSink => .falseSink
    | .trueSink => .trueSink
    | .branch w lo hi =>
        if w = v then acc.getD (if b then hi else lo) .falseSink
        else .branch w lo hi
  acc ++ [nd']
/-- Restrict variable `v` to `b : Bool` in `D` (`D|_{v = b}`) in `O(|D|)` time, preserving
exact table indices and size `D.size`. -/
def obddRestrict {n : Nat} (v : Fin n) (b : Bool) (D : OBDD n) : OBDD n :=
  { nodes := D.nodes.foldl (restrictNodesStep v b) [], root := D.root }
private theorem foldl_restrict_length {n : Nat} (v : Fin n) (b : Bool)
    (ns : List (OBDDNode n)) (acc : List (OBDDNode n)) :
    (ns.foldl (restrictNodesStep v b) acc).length = acc.length + ns.length := by
  induction ns generalizing acc with
  | nil => exact (Nat.add_zero _).symm
  | cons nd ns ih =>
      simp only [List.foldl_cons, restrictNodesStep] at ih ⊢
      rw [ih, List.length_append, List.length_singleton, List.length_cons]
      omega
private theorem foldl_restrict_prefix {n : Nat} (v : Fin n) (b : Bool)
    (ns : List (OBDDNode n)) (acc : List (OBDDNode n)) {i : Nat} (hi : i < acc.length) :
    (ns.foldl (restrictNodesStep v b) acc).getD i .falseSink = acc.getD i .falseSink := by
  induction ns generalizing acc with
  | nil => rfl
  | cons nd ns ih =>
      have hi' : i < (restrictNodesStep v b acc nd).length := by
        dsimp only [restrictNodesStep]; rw [List.length_append, List.length_singleton]; omega
      simp only [List.foldl_cons] at ih ⊢
      rw [ih _ hi']
      dsimp only [restrictNodesStep]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
/-- `obddRestrict v b D` preserves exact node count `D.size`. -/
@[simp] theorem obddRestrict_size {n : Nat} (v : Fin n) (b : Bool) (D : OBDD n) :
    (obddRestrict v b D).size = D.size := by
  dsimp only [obddRestrict, OBDD.size]
  rw [foldl_restrict_length, List.length_nil, Nat.zero_add]
private theorem obddRestrict_getD {n : Nat} (v : Fin n) (b : Bool) (D : OBDD n)
    {i : Nat} (hi : i < D.nodes.length)
    (hwf_i : (D.nodes.getD i .falseSink).wfAt i = true) :
    (obddRestrict v b D).nodes.getD i .falseSink =
      match D.nodes.getD i .falseSink with
      | .falseSink => .falseSink
      | .trueSink => .trueSink
      | .branch w lo hi_c =>
          if w = v then (obddRestrict v b D).nodes.getD (if b then hi_c else lo) .falseSink
          else .branch w lo hi_c := by
  have hsplit : D.nodes = D.nodes.take i ++ (D.nodes.getD i .falseSink :: D.nodes.drop (i + 1)) := by
    have h1 := (List.take_append_drop i D.nodes).symm
    have hdrop : D.nodes.drop i = D.nodes[i] :: D.nodes.drop (i + 1) := List.drop_eq_getElem_cons hi
    have hget : D.nodes.getD i .falseSink = D.nodes[i] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rw [hget, ← hdrop]; exact h1
  let pre := D.nodes.take i
  let nd := D.nodes.getD i .falseSink
  let suf := D.nodes.drop (i + 1)
  have hpre_len : pre.length = i := List.length_take_of_le (Nat.le_of_lt hi)
  let accPre := pre.foldl (restrictNodesStep v b) []
  have haccPre_len : accPre.length = i := by
    rw [foldl_restrict_length, List.length_nil, Nat.zero_add, hpre_len]
  have hfull_eq : (obddRestrict v b D).nodes =
      suf.foldl (restrictNodesStep v b) (restrictNodesStep v b accPre nd) := by
    dsimp only [obddRestrict]
    conv_lhs => rw [hsplit]
    rw [List.foldl_append, List.foldl_cons]
  have hstep_i : (obddRestrict v b D).nodes.getD i .falseSink =
      (restrictNodesStep v b accPre nd).getD i .falseSink := by
    rw [hfull_eq]
    have hi_lt : i < (restrictNodesStep v b accPre nd).length := by
      dsimp only [restrictNodesStep]; rw [List.length_append, haccPre_len, List.length_singleton]
      exact Nat.lt_succ_self i
    exact foldl_restrict_prefix v b suf _ hi_lt
  rw [hstep_i]
  rcases hnd : D.nodes.getD i .falseSink with _ | _ | ⟨w, lo, hi_c⟩
  · dsimp only [nd, restrictNodesStep]
    rw [hnd]
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_of_eq haccPre_len),
      haccPre_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  · dsimp only [nd, restrictNodesStep]
    rw [hnd]
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_of_eq haccPre_len),
      haccPre_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  · rw [hnd] at hwf_i
    dsimp only [nd] at hfull_eq ⊢
    rw [hnd] at hfull_eq ⊢
    simp only [OBDDNode.wfAt, Bool.and_eq_true, decide_eq_true_eq] at hwf_i
    dcases hwv : w = v
    · subst hwv
      simp only [↓reduceIte]
      have hlhs : (restrictNodesStep w b accPre (.branch w lo hi_c)).getD i .falseSink =
          accPre.getD (if b then hi_c else lo) .falseSink := by
        dsimp only [restrictNodesStep]
        simp only [↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_of_eq haccPre_len),
          haccPre_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      rw [hlhs]
      have hc : (if b then hi_c else lo) < i := by cases b <;> [exact hwf_i.1; exact hwf_i.2]
      have hc_acc : (if b then hi_c else lo) < accPre.length := haccPre_len.symm ▸ hc
      rw [hfull_eq]
      have hc_step : (if b then hi_c else lo) <
          (restrictNodesStep w b accPre (.branch w lo hi_c)).length := by
        dsimp only [restrictNodesStep]; rw [List.length_append, List.length_singleton]; omega
      rw [foldl_restrict_prefix w b suf _ hc_step]
      dsimp only [restrictNodesStep]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hc_acc]
    · dsimp only [restrictNodesStep]
      simp only [hwv, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (Nat.le_of_eq haccPre_len),
        haccPre_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
private theorem obddRestrict_inv {n : Nat} {π : Equiv.Perm (Fin n)} {D : OBDD n}
    (hord : WellOrderedOBDD π D = true) (v : Fin n) (b : Bool) :
    ∀ i : Nat, i < D.nodes.length →
      let nd' := (obddRestrict v b D).nodes.getD i .falseSink
      nd'.orderedAt π (obddRestrict v b D).nodes i = true ∧
      nodeRank π (D.nodes.getD i .falseSink) ≤ nodeRank π nd' ∧
      (∀ w lo hi_c, nd' = .branch w lo hi_c → w ≠ v) := by
  obtain ⟨_, hnodes⟩ := wellOrderedOBDD_iff.mp hord
  have hwf := (WellOrderedOBDD.wellFormed hord).1
  simp only [WellFormedOBDD, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hwf
  refine nat_strong_ind fun i ih hi => ?_
  dsimp only
  rw [obddRestrict_getD v b D hi (hwf.2 i hi)]
  have ho := hnodes i hi
  rcases hnd : D.nodes.getD i .falseSink with _ | _ | ⟨w, lo, hi_c⟩
  · exact ⟨rfl, Nat.le_refl n, fun _ _ _ h => by cases h⟩
  · exact ⟨rfl, Nat.le_refl n, fun _ _ _ h => by cases h⟩
  · rw [hnd] at ho
    simp only [OBDDNode.orderedAt, Bool.and_eq_true, decide_eq_true_eq] at ho
    dcases hwv : w = v
    · subst hwv
      simp only [↓reduceIte]
      let c := if b then hi_c else lo
      have hc_lt : c < i := by dsimp only [c]; cases b <;> [exact ho.1.1.1; exact ho.1.1.2]
      have hc_rk : (π.symm w).val < nodeRank π (D.nodes.getD c .falseSink) := by
        dsimp only [c]; cases b <;> [exact ho.1.2; exact ho.2]
      obtain ⟨ih_ord, ih_rk, ih_nv⟩ := ih c hc_lt (Nat.lt_trans hc_lt hi)
      refine ⟨?_, ?_, ih_nv⟩
      · rcases hnd_c : (obddRestrict w b D).nodes.getD c .falseSink with _ | _ | ⟨u, lo', hi'⟩
        · rfl
        · rfl
        · rw [hnd_c] at ih_ord
          simp only [OBDDNode.orderedAt, Bool.and_eq_true, decide_eq_true_eq] at ih_ord ⊢
          exact ⟨⟨⟨Nat.lt_trans ih_ord.1.1.1 hc_lt, Nat.lt_trans ih_ord.1.1.2 hc_lt⟩,
            ih_ord.1.2⟩, ih_ord.2⟩
      · dsimp only [nodeRank]
        exact Nat.le_of_lt (Nat.lt_of_lt_of_le hc_rk ih_rk)
    · simp only [hwv, ↓reduceIte]
      obtain ⟨_, ih_rk_lo, _⟩ := ih lo ho.1.1.1 (Nat.lt_trans ho.1.1.1 hi)
      obtain ⟨_, ih_rk_hi, _⟩ := ih hi_c ho.1.1.2 (Nat.lt_trans ho.1.1.2 hi)
      refine ⟨?_, Nat.le_refl _, fun u _ _ heq => by injection heq with hu; exact hu ▸ hwv⟩
      simp only [OBDDNode.orderedAt, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨ho.1.1.1, ho.1.1.2⟩, Nat.lt_of_lt_of_le ho.1.2 ih_rk_lo⟩,
        Nat.lt_of_lt_of_le ho.2 ih_rk_hi⟩
/-- `obddRestrict v b D` preserves `WellOrderedOBDD π` and eliminates all `v`-branches. -/
theorem wellOrdered_obddRestrict {n : Nat} {π : Equiv.Perm (Fin n)} {D : OBDD n}
    (hord : WellOrderedOBDD π D = true) (v : Fin n) (b : Bool) :
    WellOrderedOBDD π (obddRestrict v b D) = true ∧
    appearsInOBDD v (obddRestrict v b D) = false := by
  obtain ⟨hroot, _⟩ := wellOrderedOBDD_iff.mp hord
  have hlen : (obddRestrict v b D).nodes.length = D.nodes.length := obddRestrict_size v b D
  have hinv := obddRestrict_inv hord v b
  refine ⟨wellOrderedOBDD_iff.mpr ⟨hlen.symm ▸ hroot, fun i hi => (hinv i (hlen ▸ hi)).1⟩, ?_⟩
  cases hany : appearsInOBDD v (obddRestrict v b D) with
  | false => rfl
  | true =>
      exfalso
      simp only [appearsInOBDD, List.any_eq_true] at hany
      obtain ⟨nd, hmem, hbr⟩ := hany
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
      have hget : (obddRestrict v b D).nodes[i] =
          (obddRestrict v b D).nodes.getD i .falseSink := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rw [hget] at hbr
      rcases hnd : (obddRestrict v b D).nodes.getD i .falseSink with _ | _ | ⟨w, lo, hi_c⟩
      · rw [hnd] at hbr; cases hbr
      · rw [hnd] at hbr; cases hbr
      · rw [hnd] at hbr
        exact (hinv i (hlen ▸ hi)).2.2 w lo hi_c hnd (of_decide_eq_true hbr)
/-- **Restriction Semantics:** Evaluating `obddRestrict v b D` on `x` equals evaluating `D`
on `Function.update x v b`. -/
theorem evalOBDD_obddRestrict {n : Nat} {π : Equiv.Perm (Fin n)} {D : OBDD n}
    (hord : WellOrderedOBDD π D = true) (v : Fin n) (b : Bool) (x : Assignment n) :
    evalOBDD (obddRestrict v b D) x = evalOBDD D (Function.update x v b) := by
  have hord_r := (wellOrdered_obddRestrict hord v b).1
  have hwf := (WellOrderedOBDD.wellFormed hord).1
  have hwf_r := (WellOrderedOBDD.wellFormed hord_r).1
  simp only [WellFormedOBDD, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hwf hwf_r
  have hlen : (obddRestrict v b D).nodes.length = D.nodes.length := obddRestrict_size v b D
  suffices h : ∀ i : Nat, i < D.nodes.length →
      (evalOBDDNodes x (obddRestrict v b D).nodes []).getD i false =
        (evalOBDDNodes (Function.update x v b) D.nodes []).getD i false from
    h D.root hwf.1
  refine nat_strong_ind fun i ih hi => ?_
  have hi_r : i < (obddRestrict v b D).nodes.length := hlen.symm ▸ hi
  rw [evalOBDDNodes_getD_step x _ hi_r (hwf_r.2 i hi_r),
    evalOBDDNodes_getD_step (Function.update x v b) D.nodes hi (hwf.2 i hi),
    obddRestrict_getD v b D hi (hwf.2 i hi)]
  have hw := hwf.2 i hi
  rcases hnd : D.nodes.getD i .falseSink with _ | _ | ⟨w, lo, hi_c⟩
  · rfl
  · rfl
  · rw [hnd] at hw
    simp only [OBDDNode.wfAt, Bool.and_eq_true, decide_eq_true_eq] at hw
    dcases hwv : w = v
    · subst hwv
      simp only [↓reduceIte]
      let c := if b then hi_c else lo
      have hc : c < i := by dsimp only [c]; cases b <;> [exact hw.1; exact hw.2]
      have hc_r : c < (obddRestrict w b D).nodes.length := hlen.symm ▸ (Nat.lt_trans hc hi)
      change OBDDNode.evalStep x (evalOBDDNodes x (obddRestrict w b D).nodes [])
        ((obddRestrict w b D).nodes.getD c .falseSink) = _
      rw [← evalOBDDNodes_getD_step x _ hc_r (hwf_r.2 c hc_r), ih c hc (Nat.lt_trans hc hi)]
      dsimp only [OBDDNode.evalStep, c]
      rw [Function.update_self]
      cases b <;> rfl
    · simp only [hwv, ↓reduceIte, OBDDNode.evalStep, Function.update_of_ne hwv]
      rw [ih lo hw.1 (Nat.lt_trans hw.1 hi), ih hi_c hw.2 (Nat.lt_trans hw.2 hi)]

/-! ### Bryant's Product / Apply Construction (`obddApply`: `∧, ∨, ⊕, ↔`) -/
/-- Terminal sink value (`some false` / `some true`) of an `OBDDNode`, or `none` if internal. -/
def OBDDNode.sinkVal? {n : Nat} : OBDDNode n → Option Bool
  | .falseSink => some false
  | .trueSink => some true
  | .branch _ _ _ => none
/-- Construct product node `(i, j)` at table slot `i * K + j` for `obddApply π op D₁ D₂`. -/
def mkApplyNode {n : Nat} (π : Equiv.Perm (Fin n)) (op : Bool → Bool → Bool)
    (D₁ D₂ : OBDD n) (K i j : Nat) : OBDDNode n :=
  let nd₁ := D₁.nodes.getD i .falseSink
  let nd₂ := D₂.nodes.getD j .falseSink
  match nd₁, nd₂ with
  | .falseSink, .falseSink => if op false false then .trueSink else .falseSink
  | .falseSink, .trueSink => if op false true then .trueSink else .falseSink
  | .trueSink, .falseSink => if op true false then .trueSink else .falseSink
  | .trueSink, .trueSink => if op true true then .trueSink else .falseSink
  | .branch v₁ lo₁ hi₁, .falseSink => .branch v₁ (lo₁ * K + j) (hi₁ * K + j)
  | .branch v₁ lo₁ hi₁, .trueSink => .branch v₁ (lo₁ * K + j) (hi₁ * K + j)
  | .falseSink, .branch v₂ lo₂ hi₂ => .branch v₂ (i * K + lo₂) (i * K + hi₂)
  | .trueSink, .branch v₂ lo₂ hi₂ => .branch v₂ (i * K + lo₂) (i * K + hi₂)
  | .branch v₁ lo₁ hi₁, .branch v₂ lo₂ hi₂ =>
      if (π.symm v₁).val < (π.symm v₂).val then
        .branch v₁ (lo₁ * K + j) (hi₁ * K + j)
      else if (π.symm v₂).val < (π.symm v₁).val then
        .branch v₂ (i * K + lo₂) (i * K + hi₂)
      else
        .branch v₁ (lo₁ * K + lo₂) (hi₁ * K + hi₂)
/-- Polynomial-time binary Apply (`obddApply π op D₁ D₂`) building the `|D₁| × |D₂|` product
`π`-OBDD in a single flat topological pass. -/
def obddApply {n : Nat} (π : Equiv.Perm (Fin n)) (op : Bool → Bool → Bool)
    (D₁ D₂ : OBDD n) : OBDD n :=
  let M := D₁.nodes.length
  let K := D₂.nodes.length
  if K = 0 then OBDD.falseConst n
  else
    { nodes := (List.range (M * K)).map fun p => mkApplyNode π op D₁ D₂ K (p / K) (p % K)
      root := D₁.root * K + D₂.root }
/-- Size of `obddApply π op D₁ D₂` equals `D₁.size * D₂.size` whenever `1 ≤ D₂.size`. -/
theorem obddApply_size {n : Nat} (π : Equiv.Perm (Fin n)) (op : Bool → Bool → Bool)
    {D₁ D₂ : OBDD n} (hK : 1 ≤ D₂.size) :
    (obddApply π op D₁ D₂).size = D₁.size * D₂.size := by
  have hne : D₂.nodes.length ≠ 0 := by dsimp only [OBDD.size] at hK; omega
  simp [obddApply, hne, OBDD.size]
private theorem nodeRank_mkApplyNode {n : Nat} (π : Equiv.Perm (Fin n))
    (op : Bool → Bool → Bool) (D₁ D₂ : OBDD n) (K i j : Nat) :
    nodeRank π (mkApplyNode π op D₁ D₂ K i j) =
      min (nodeRank π (D₁.nodes.getD i .falseSink))
        (nodeRank π (D₂.nodes.getD j .falseSink)) := by
  dsimp only [mkApplyNode]
  rcases h1 : D₁.nodes.getD i .falseSink with _ | _ | ⟨v₁, lo₁, hi₁⟩ <;>
    rcases h2 : D₂.nodes.getD j .falseSink with _ | _ | ⟨v₂, lo₂, hi₂⟩
  · cases op false false <;> simp [nodeRank]
  · cases op false true <;> simp [nodeRank]
  · simp only [nodeRank]; exact (Nat.min_eq_right (Nat.le_of_lt (π.symm v₂).isLt)).symm
  · cases op true false <;> simp [nodeRank]
  · cases op true true <;> simp [nodeRank]
  · simp only [nodeRank]; exact (Nat.min_eq_right (Nat.le_of_lt (π.symm v₂).isLt)).symm
  · simp only [nodeRank]; exact (Nat.min_eq_left (Nat.le_of_lt (π.symm v₁).isLt)).symm
  · simp only [nodeRank]; exact (Nat.min_eq_left (Nat.le_of_lt (π.symm v₁).isLt)).symm
  · dcases hlt1 : (π.symm v₁).val < (π.symm v₂).val
    · simp only [hlt1, ↓reduceIte, nodeRank]
      exact (Nat.min_eq_left (Nat.le_of_lt hlt1)).symm
    · dcases hlt2 : (π.symm v₂).val < (π.symm v₁).val
      · simp only [hlt1, hlt2, ↓reduceIte, nodeRank]
        exact (Nat.min_eq_right (Nat.le_of_lt hlt2)).symm
      · have heq : (π.symm v₁).val = (π.symm v₂).val := by omega
        simp only [hlt1, hlt2, ↓reduceIte, nodeRank]
        rw [heq, Nat.min_self]
private theorem pair_lt_of_left_lt {K i' i j' j : Nat} (hi : i' < i) (hj' : j' < K) :
    i' * K + j' < i * K + j := by
  calc i' * K + j' < i' * K + K := Nat.add_lt_add_left hj' _
    _ = (i' + 1) * K := (Nat.succ_mul i' K).symm
    _ ≤ i * K := Nat.mul_le_mul_right K hi
    _ ≤ i * K + j := Nat.le_add_right _ _
private theorem obddApply_getD {n : Nat} (π : Equiv.Perm (Fin n)) (op : Bool → Bool → Bool)
    (D₁ D₂ : OBDD n) {i j : Nat} (hi : i < D₁.nodes.length) (hj : j < D₂.nodes.length) :
    let K := D₂.nodes.length
    (obddApply π op D₁ D₂).nodes.getD (i * K + j) .falseSink =
      mkApplyNode π op D₁ D₂ K i j := by
  intro K
  have hKne : K ≠ 0 := by omega
  have hKpos : 0 < K := by omega
  have hp_lt : i * K + j < D₁.nodes.length * K := by
    calc i * K + j < i * K + K := Nat.add_lt_add_left hj _
      _ = (i + 1) * K := (Nat.succ_mul i K).symm
      _ ≤ D₁.nodes.length * K := Nat.mul_le_mul_right K hi
  have hdiv : (i * K + j) / K = i := by
    rw [Nat.mul_comm i K, Nat.mul_add_div hKpos, Nat.div_eq_of_lt hj, Nat.add_zero]
  have hmod : (i * K + j) % K = j := by
    rw [Nat.mul_comm i K, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  simp [obddApply, K, hKne, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hp_lt, hdiv, hmod]
/-- `obddApply` preserves the strict `π`-ordering invariant `WellOrderedOBDD π`. -/
theorem wellOrdered_obddApply {n : Nat} {π : Equiv.Perm (Fin n)} (op : Bool → Bool → Bool)
    {D₁ D₂ : OBDD n} (h₁ : WellOrderedOBDD π D₁ = true) (h₂ : WellOrderedOBDD π D₂ = true) :
    WellOrderedOBDD π (obddApply π op D₁ D₂) = true := by
  obtain ⟨hr₁, hn₁⟩ := wellOrderedOBDD_iff.mp h₁
  obtain ⟨hr₂, hn₂⟩ := wellOrderedOBDD_iff.mp h₂
  let M := D₁.nodes.length
  let K := D₂.nodes.length
  have hKne : K ≠ 0 := by omega
  have hKpos : 0 < K := by omega
  rw [wellOrderedOBDD_iff]
  have hlen : (obddApply π op D₁ D₂).nodes.length = M * K := by
    simp [obddApply, M, K, hKne]
  refine ⟨?_, fun p hp => ?_⟩
  · rw [hlen]
    have hrt : (obddApply π op D₁ D₂).root = D₁.root * K + D₂.root := by
      simp [obddApply, K, hKne]
    rw [hrt]
    calc D₁.root * K + D₂.root < D₁.root * K + K := Nat.add_lt_add_left hr₂ _
      _ = (D₁.root + 1) * K := (Nat.succ_mul _ K).symm
      _ ≤ M * K := Nat.mul_le_mul_right K hr₁
  · rw [hlen] at hp
    let i := p / K
    let j := p % K
    have hj : j < K := Nat.mod_lt p hKpos
    have hp_eq : i * K + j = p := by dsimp only [i, j]; rw [Nat.mul_comm, Nat.div_add_mod]
    have hi : i < M := by
      dcases h : i < M
      · exact h
      · exfalso
        have hge : M * K ≤ i * K := Nat.mul_le_mul_right K (Nat.le_of_not_lt h)
        omega
    rw [← hp_eq, obddApply_getD π op D₁ D₂ hi hj]
    have ho₁ := hn₁ i hi
    have ho₂ := hn₂ j hj
    dsimp only [mkApplyNode]
    rcases hnd₁ : D₁.nodes.getD i .falseSink with _ | _ | ⟨v₁, lo₁, hi₁⟩ <;>
      rcases hnd₂ : D₂.nodes.getD j .falseSink with _ | _ | ⟨v₂, lo₂, hi₂⟩
    · cases op false false <;> rfl
    · cases op false true <;> rfl
    · rw [hnd₂] at ho₂
      simp only [OBDDNode.orderedAt, Bool.and_eq_true, decide_eq_true_eq] at ho₂ ⊢
      rw [obddApply_getD π op D₁ D₂ hi (Nat.lt_trans ho₂.1.1.1 hj),
        obddApply_getD π op D₁ D₂ hi (Nat.lt_trans ho₂.1.1.2 hj),
        nodeRank_mkApplyNode, nodeRank_mkApplyNode, hnd₁]
      simp only [nodeRank, Nat.lt_min]
      exact ⟨⟨⟨Nat.add_lt_add_left ho₂.1.1.1 _, Nat.add_lt_add_left ho₂.1.1.2 _⟩,
        ⟨(π.symm v₂).isLt, ho₂.1.2⟩⟩, ⟨(π.symm v₂).isLt, ho₂.2⟩⟩
    · cases op true false <;> rfl
    · cases op true true <;> rfl
    · rw [hnd₂] at ho₂
      simp only [OBDDNode.orderedAt, Bool.and_eq_true, decide_eq_true_eq] at ho₂ ⊢
      rw [obddApply_getD π op D₁ D₂ hi (Nat.lt_trans ho₂.1.1.1 hj),
        obddApply_getD π op D₁ D₂ hi (Nat.lt_trans ho₂.1.1.2 hj),
        nodeRank_mkApplyNode, nodeRank_mkApplyNode, hnd₁]
      simp only [nodeRank, Nat.lt_min]
      exact ⟨⟨⟨Nat.add_lt_add_left ho₂.1.1.1 _, Nat.add_lt_add_left ho₂.1.1.2 _⟩,
        ⟨(π.symm v₂).isLt, ho₂.1.2⟩⟩, ⟨(π.symm v₂).isLt, ho₂.2⟩⟩
    · rw [hnd₁] at ho₁
      simp only [OBDDNode.orderedAt, Bool.and_eq_true, decide_eq_true_eq] at ho₁ ⊢
      rw [obddApply_getD π op D₁ D₂ (Nat.lt_trans ho₁.1.1.1 hi) hj,
        obddApply_getD π op D₁ D₂ (Nat.lt_trans ho₁.1.1.2 hi) hj,
        nodeRank_mkApplyNode, nodeRank_mkApplyNode, hnd₂]
      simp only [nodeRank, Nat.lt_min]
      exact ⟨⟨⟨pair_lt_of_left_lt ho₁.1.1.1 hj, pair_lt_of_left_lt ho₁.1.1.2 hj⟩,
        ⟨ho₁.1.2, (π.symm v₁).isLt⟩⟩, ⟨ho₁.2, (π.symm v₁).isLt⟩⟩
    · rw [hnd₁] at ho₁
      simp only [OBDDNode.orderedAt, Bool.and_eq_true, decide_eq_true_eq] at ho₁ ⊢
      rw [obddApply_getD π op D₁ D₂ (Nat.lt_trans ho₁.1.1.1 hi) hj,
        obddApply_getD π op D₁ D₂ (Nat.lt_trans ho₁.1.1.2 hi) hj,
        nodeRank_mkApplyNode, nodeRank_mkApplyNode, hnd₂]
      simp only [nodeRank, Nat.lt_min]
      exact ⟨⟨⟨pair_lt_of_left_lt ho₁.1.1.1 hj, pair_lt_of_left_lt ho₁.1.1.2 hj⟩,
        ⟨ho₁.1.2, (π.symm v₁).isLt⟩⟩, ⟨ho₁.2, (π.symm v₁).isLt⟩⟩
    · rw [hnd₁] at ho₁; rw [hnd₂] at ho₂
      simp only [OBDDNode.orderedAt, Bool.and_eq_true, decide_eq_true_eq] at ho₁ ho₂
      dcases hlt1 : (π.symm v₁).val < (π.symm v₂).val
      · simp only [hlt1, ↓reduceIte, OBDDNode.orderedAt, Bool.and_eq_true, decide_eq_true_eq]
        rw [obddApply_getD π op D₁ D₂ (Nat.lt_trans ho₁.1.1.1 hi) hj,
          obddApply_getD π op D₁ D₂ (Nat.lt_trans ho₁.1.1.2 hi) hj,
          nodeRank_mkApplyNode, nodeRank_mkApplyNode, hnd₂]
        simp only [nodeRank, Nat.lt_min]
        exact ⟨⟨⟨pair_lt_of_left_lt ho₁.1.1.1 hj, pair_lt_of_left_lt ho₁.1.1.2 hj⟩,
          ⟨ho₁.1.2, hlt1⟩⟩, ⟨ho₁.2, hlt1⟩⟩
      · dcases hlt2 : (π.symm v₂).val < (π.symm v₁).val
        · simp only [hlt1, hlt2, ↓reduceIte, OBDDNode.orderedAt, Bool.and_eq_true, decide_eq_true_eq]
          rw [obddApply_getD π op D₁ D₂ hi (Nat.lt_trans ho₂.1.1.1 hj),
            obddApply_getD π op D₁ D₂ hi (Nat.lt_trans ho₂.1.1.2 hj),
            nodeRank_mkApplyNode, nodeRank_mkApplyNode, hnd₁]
          simp only [nodeRank, Nat.lt_min]
          exact ⟨⟨⟨Nat.add_lt_add_left ho₂.1.1.1 _, Nat.add_lt_add_left ho₂.1.1.2 _⟩,
            ⟨hlt2, ho₂.1.2⟩⟩, ⟨hlt2, ho₂.2⟩⟩
        · have hrk_eq : (π.symm v₁).val = (π.symm v₂).val := by omega
          simp only [hlt1, hlt2, ↓reduceIte, OBDDNode.orderedAt, Bool.and_eq_true, decide_eq_true_eq]
          rw [obddApply_getD π op D₁ D₂ (Nat.lt_trans ho₁.1.1.1 hi) (Nat.lt_trans ho₂.1.1.1 hj),
            obddApply_getD π op D₁ D₂ (Nat.lt_trans ho₁.1.1.2 hi) (Nat.lt_trans ho₂.1.1.2 hj),
            nodeRank_mkApplyNode, nodeRank_mkApplyNode]
          simp only [Nat.lt_min]
          exact ⟨⟨⟨pair_lt_of_left_lt ho₁.1.1.1 (Nat.lt_trans ho₂.1.1.1 hj),
            pair_lt_of_left_lt ho₁.1.1.2 (Nat.lt_trans ho₂.1.1.2 hj)⟩,
            ⟨ho₁.1.2, hrk_eq ▸ ho₂.1.2⟩⟩, ⟨ho₁.2, hrk_eq ▸ ho₂.2⟩⟩
/-- **Exact Product Evaluation Theorem (`evalOBDD_obddApply`):** For any two `π`-ordered OBDDs
`D₁, D₂` and binary Boolean operator `op`, `evalOBDD (obddApply π op D₁ D₂) x` equals
`op (evalOBDD D₁ x) (evalOBDD D₂ x)`. -/
theorem evalOBDD_obddApply {n : Nat} {π : Equiv.Perm (Fin n)} (op : Bool → Bool → Bool)
    {D₁ D₂ : OBDD n} (h₁ : WellOrderedOBDD π D₁ = true) (h₂ : WellOrderedOBDD π D₂ = true)
    (x : Assignment n) :
    evalOBDD (obddApply π op D₁ D₂) x = op (evalOBDD D₁ x) (evalOBDD D₂ x) := by
  have hord_p := wellOrdered_obddApply op h₁ h₂
  have hwf₁ := (WellOrderedOBDD.wellFormed h₁).1
  have hwf₂ := (WellOrderedOBDD.wellFormed h₂).1
  have hwf_p := (WellOrderedOBDD.wellFormed hord_p).1
  simp only [WellFormedOBDD, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hwf₁ hwf₂ hwf_p
  let M := D₁.nodes.length
  let K := D₂.nodes.length
  have hKne : K ≠ 0 := by omega
  have hKpos : 0 < K := by omega
  have hlen : (obddApply π op D₁ D₂).nodes.length = M * K := by simp [obddApply, M, K, hKne]
  have hpair : ∀ p : Nat, p < M * K →
      (evalOBDDNodes x (obddApply π op D₁ D₂).nodes []).getD p false =
        op ((evalOBDDNodes x D₁.nodes []).getD (p / K) false)
          ((evalOBDDNodes x D₂.nodes []).getD (p % K) false) := by
    refine nat_strong_ind fun p ih hp => ?_
    let i := p / K
    let j := p % K
    have hj : j < K := Nat.mod_lt p hKpos
    have hp_eq : i * K + j = p := by dsimp only [i, j]; rw [Nat.mul_comm, Nat.div_add_mod]
    have hi : i < M := by
      dcases h : i < M
      · exact h
      · exfalso
        have hge : M * K ≤ i * K := Nat.mul_le_mul_right K (Nat.le_of_not_lt h)
        omega
    have hp_len : p < (obddApply π op D₁ D₂).nodes.length := hlen.symm ▸ hp
    rw [evalOBDDNodes_getD_step x _ hp_len (hwf_p.2 p hp_len),
      evalOBDDNodes_getD_step x D₁.nodes hi (hwf₁.2 i hi),
      evalOBDDNodes_getD_step x D₂.nodes hj (hwf₂.2 j hj)]
    change ((obddApply π op D₁ D₂).nodes.getD p .falseSink).evalStep x _ =
      op ((D₁.nodes.getD i .falseSink).evalStep x _) ((D₂.nodes.getD j .falseSink).evalStep x _)
    rw [← hp_eq, obddApply_getD π op D₁ D₂ hi hj]
    have hw₁ := hwf₁.2 i hi
    have hw₂ := hwf₂.2 j hj
    have ih_at : ∀ i' j', i' < M → j' < K → i' * K + j' < i * K + j →
        (evalOBDDNodes x (obddApply π op D₁ D₂).nodes []).getD (i' * K + j') false =
          op ((evalOBDDNodes x D₁.nodes []).getD i' false)
            ((evalOBDDNodes x D₂.nodes []).getD j' false) := by
      intro i' j' _ hj' hlt
      have hp' : i' * K + j' < M * K := Nat.lt_trans hlt (hp_eq.symm ▸ hp)
      have h := ih (i' * K + j') (hp_eq ▸ hlt) hp'
      have hd : (i' * K + j') / K = i' := by
        rw [Nat.mul_comm i' K, Nat.mul_add_div hKpos, Nat.div_eq_of_lt hj', Nat.add_zero]
      have hm : (i' * K + j') % K = j' := by
        rw [Nat.mul_comm i' K, Nat.mul_add_mod, Nat.mod_eq_of_lt hj']
      rw [hd, hm] at h
      exact h
    have hsink : ∀ (b : Bool) (vals : List Bool),
        (if b then (OBDDNode.trueSink : OBDDNode n) else .falseSink).evalStep x vals = b :=
      fun b _ => by cases b <;> rfl
    dsimp only [mkApplyNode]
    rcases hnd₁ : D₁.nodes.getD i .falseSink with _ | _ | ⟨v₁, lo₁, hi₁⟩ <;>
      rcases hnd₂ : D₂.nodes.getD j .falseSink with _ | _ | ⟨v₂, lo₂, hi₂⟩
    · exact hsink (op false false) _
    · exact hsink (op false true) _
    · rw [hnd₂] at hw₂
      simp only [OBDDNode.wfAt, Bool.and_eq_true, decide_eq_true_eq] at hw₂
      dsimp only [OBDDNode.evalStep]
      rw [ih_at i lo₂ hi (Nat.lt_trans hw₂.1 hj) (Nat.add_lt_add_left hw₂.1 _),
        ih_at i hi₂ hi (Nat.lt_trans hw₂.2 hj) (Nat.add_lt_add_left hw₂.2 _),
        evalOBDDNodes_getD_step x D₁.nodes hi (hwf₁.2 i hi), hnd₁]
      dsimp only [OBDDNode.evalStep]
      cases x v₂ <;> rfl
    · exact hsink (op true false) _
    · exact hsink (op true true) _
    · rw [hnd₂] at hw₂
      simp only [OBDDNode.wfAt, Bool.and_eq_true, decide_eq_true_eq] at hw₂
      dsimp only [OBDDNode.evalStep]
      rw [ih_at i lo₂ hi (Nat.lt_trans hw₂.1 hj) (Nat.add_lt_add_left hw₂.1 _),
        ih_at i hi₂ hi (Nat.lt_trans hw₂.2 hj) (Nat.add_lt_add_left hw₂.2 _),
        evalOBDDNodes_getD_step x D₁.nodes hi (hwf₁.2 i hi), hnd₁]
      dsimp only [OBDDNode.evalStep]
      cases x v₂ <;> rfl
    · rw [hnd₁] at hw₁
      simp only [OBDDNode.wfAt, Bool.and_eq_true, decide_eq_true_eq] at hw₁
      dsimp only [OBDDNode.evalStep]
      rw [ih_at lo₁ j (Nat.lt_trans hw₁.1 hi) hj (pair_lt_of_left_lt hw₁.1 hj),
        ih_at hi₁ j (Nat.lt_trans hw₁.2 hi) hj (pair_lt_of_left_lt hw₁.2 hj),
        evalOBDDNodes_getD_step x D₂.nodes hj (hwf₂.2 j hj), hnd₂]
      dsimp only [OBDDNode.evalStep]
      cases x v₁ <;> rfl
    · rw [hnd₁] at hw₁
      simp only [OBDDNode.wfAt, Bool.and_eq_true, decide_eq_true_eq] at hw₁
      dsimp only [OBDDNode.evalStep]
      rw [ih_at lo₁ j (Nat.lt_trans hw₁.1 hi) hj (pair_lt_of_left_lt hw₁.1 hj),
        ih_at hi₁ j (Nat.lt_trans hw₁.2 hi) hj (pair_lt_of_left_lt hw₁.2 hj),
        evalOBDDNodes_getD_step x D₂.nodes hj (hwf₂.2 j hj), hnd₂]
      dsimp only [OBDDNode.evalStep]
      cases x v₁ <;> rfl
    · rw [hnd₁] at hw₁; rw [hnd₂] at hw₂
      simp only [OBDDNode.wfAt, Bool.and_eq_true, decide_eq_true_eq] at hw₁ hw₂
      dcases hlt1 : (π.symm v₁).val < (π.symm v₂).val
      · simp only [hlt1, ↓reduceIte, OBDDNode.evalStep]
        rw [ih_at lo₁ j (Nat.lt_trans hw₁.1 hi) hj (pair_lt_of_left_lt hw₁.1 hj),
          ih_at hi₁ j (Nat.lt_trans hw₁.2 hi) hj (pair_lt_of_left_lt hw₁.2 hj),
          evalOBDDNodes_getD_step x D₂.nodes hj (hwf₂.2 j hj), hnd₂]
        dsimp only [OBDDNode.evalStep]
        cases x v₁ <;> rfl
      · dcases hlt2 : (π.symm v₂).val < (π.symm v₁).val
        · simp only [hlt1, hlt2, ↓reduceIte, OBDDNode.evalStep]
          rw [ih_at i lo₂ hi (Nat.lt_trans hw₂.1 hj) (Nat.add_lt_add_left hw₂.1 _),
            ih_at i hi₂ hi (Nat.lt_trans hw₂.2 hj) (Nat.add_lt_add_left hw₂.2 _),
            evalOBDDNodes_getD_step x D₁.nodes hi (hwf₁.2 i hi), hnd₁]
          dsimp only [OBDDNode.evalStep]
          cases x v₂ <;> rfl
        · simp only [hlt1, hlt2, ↓reduceIte]
          have hrk_eq : π.symm v₁ = π.symm v₂ := Fin.ext (by omega)
          have hv_eq : v₁ = v₂ := π.symm.injective hrk_eq
          subst hv_eq
          dsimp only [OBDDNode.evalStep]
          rw [ih_at lo₁ lo₂ (Nat.lt_trans hw₁.1 hi) (Nat.lt_trans hw₂.1 hj)
              (pair_lt_of_left_lt hw₁.1 (Nat.lt_trans hw₂.1 hj)),
            ih_at hi₁ hi₂ (Nat.lt_trans hw₁.2 hi) (Nat.lt_trans hw₂.2 hj)
              (pair_lt_of_left_lt hw₁.2 (Nat.lt_trans hw₂.2 hj))]
          cases x v₁ <;> rfl
  have hroot_lt : D₁.root * K + D₂.root < M * K := by
    calc D₁.root * K + D₂.root < D₁.root * K + K := Nat.add_lt_add_left hwf₂.1 _
      _ = (D₁.root + 1) * K := (Nat.succ_mul _ K).symm
      _ ≤ M * K := Nat.mul_le_mul_right K hwf₁.1
  have hr := hpair (D₁.root * K + D₂.root) hroot_lt
  have hd : (D₁.root * K + D₂.root) / K = D₁.root := by
    rw [Nat.mul_comm D₁.root K, Nat.mul_add_div hKpos, Nat.div_eq_of_lt hwf₂.1, Nat.add_zero]
  have hm : (D₁.root * K + D₂.root) % K = D₂.root := by
    rw [Nat.mul_comm D₁.root K, Nat.mul_add_mod, Nat.mod_eq_of_lt hwf₂.1]
  rw [hd, hm] at hr
  have hroot_eq : (obddApply π op D₁ D₂).root = D₁.root * K + D₂.root := by
    simp [obddApply, K, hKne]
  dsimp only [evalOBDD]
  rw [hroot_eq, hr]
/-- Polynomial-time OBDD conjunction (`size = |D₁| * |D₂|`). -/
def obddAnd {n : Nat} (π : Equiv.Perm (Fin n)) (D₁ D₂ : OBDD n) : OBDD n :=
  obddApply π and D₁ D₂
/-- Polynomial-time OBDD disjunction (`size = |D₁| * |D₂|`). -/
def obddOr {n : Nat} (π : Equiv.Perm (Fin n)) (D₁ D₂ : OBDD n) : OBDD n :=
  obddApply π or D₁ D₂
/-- Polynomial-time OBDD symmetric difference / XOR (`size = |D₁| * |D₂|`). -/
def obddXor {n : Nat} (π : Equiv.Perm (Fin n)) (D₁ D₂ : OBDD n) : OBDD n :=
  obddApply π xor D₁ D₂
/-- Polynomial-time OBDD bi-implication (`size = |D₁| * |D₂|`). -/
def obddIff {n : Nat} (π : Equiv.Perm (Fin n)) (D₁ D₂ : OBDD n) : OBDD n :=
  obddApply π (· == ·) D₁ D₂
/-- `obddAnd` preserves `WellOrderedOBDD π` and satisfies exact size `|D₁| * |D₂|`. -/
theorem obddAnd_spec {n : Nat} {π : Equiv.Perm (Fin n)} {D₁ D₂ : OBDD n}
    (h₁ : WellOrderedOBDD π D₁ = true) (h₂ : WellOrderedOBDD π D₂ = true) :
    WellOrderedOBDD π (obddAnd π D₁ D₂) = true ∧
    (obddAnd π D₁ D₂).size = D₁.size * D₂.size ∧
    ∀ x, evalOBDD (obddAnd π D₁ D₂) x = (evalOBDD D₁ x && evalOBDD D₂ x) :=
  ⟨wellOrdered_obddApply and h₁ h₂,
   obddApply_size π and (WellOrderedOBDD.wellFormed h₂).2,
   evalOBDD_obddApply and h₁ h₂⟩
/-- Specification of `obddOr`: preserves `WellOrderedOBDD π`, exact size `|D₁| * |D₂|`,
and evaluates to `evalOBDD D₁ x || evalOBDD D₂ x`. -/
theorem obddOr_spec {n : Nat} {π : Equiv.Perm (Fin n)} {D₁ D₂ : OBDD n}
    (h₁ : WellOrderedOBDD π D₁ = true) (h₂ : WellOrderedOBDD π D₂ = true) :
    WellOrderedOBDD π (obddOr π D₁ D₂) = true ∧
    (obddOr π D₁ D₂).size = D₁.size * D₂.size ∧
    ∀ x, evalOBDD (obddOr π D₁ D₂) x = (evalOBDD D₁ x || evalOBDD D₂ x) :=
  ⟨wellOrdered_obddApply or h₁ h₂,
   obddApply_size π or (WellOrderedOBDD.wellFormed h₂).2,
   evalOBDD_obddApply or h₁ h₂⟩
/-- Existential variable projection `obddExists π v D := obddOr π (D|_{v=0}) (D|_{v=1})`
of exact size `D.size * D.size`. -/
def obddExists {n : Nat} (π : Equiv.Perm (Fin n)) (v : Fin n) (D : OBDD n) : OBDD n :=
  obddOr π (obddRestrict v false D) (obddRestrict v true D)
/-- **Specification of `obddExists`:** Preserves `WellOrderedOBDD π`, has exact size `|D| * |D|`,
and evaluates to `evalOBDD D (update x v false) || evalOBDD D (update x v true)`. -/
theorem obddExists_spec {n : Nat} {π : Equiv.Perm (Fin n)} {D : OBDD n}
    (hord : WellOrderedOBDD π D = true) (v : Fin n) :
    WellOrderedOBDD π (obddExists π v D) = true ∧
    (obddExists π v D).size = D.size * D.size ∧
    ∀ x : Assignment n,
      evalOBDD (obddExists π v D) x =
        (evalOBDD D (Function.update x v false) || evalOBDD D (Function.update x v true)) := by
  have hr0 := (wellOrdered_obddRestrict hord v false).1
  have hr1 := (wellOrdered_obddRestrict hord v true).1
  obtain ⟨hw, hsz, hev⟩ := obddOr_spec hr0 hr1
  refine ⟨hw, ?_, fun x => ?_⟩
  · dsimp only [obddExists]; rw [hsz, obddRestrict_size, obddRestrict_size]
  · dsimp only [obddExists]
    rw [hev x, evalOBDD_obddRestrict hord v false x, evalOBDD_obddRestrict hord v true x]
/-- Every assignment satisfying `D` also satisfies `obddExists π v D` (`D ⊨ ∃ x_v, D`). -/
theorem evalOBDD_imp_obddExists {n : Nat} {π : Equiv.Perm (Fin n)} {D : OBDD n}
    (hord : WellOrderedOBDD π D = true) (v : Fin n) {x : Assignment n}
    (hx : evalOBDD D x = true) : evalOBDD (obddExists π v D) x = true := by
  rw [(obddExists_spec hord v).2.2 x]
  cases hxv : x v with
  | false =>
      have hup : Function.update x v false = x := by
        funext u; dcases hu : u = v
        · subst hu; simp [Function.update, hxv]
        · simp [Function.update, hu]
      rw [hup, hx]; rfl
  | true =>
      have hup : Function.update x v true = x := by
        funext u; dcases hu : u = v
        · subst hu; simp [Function.update, hxv]
        · simp [Function.update, hu]
      rw [hup, hx, Bool.or_true]

/-! ### Linear-Time Reachability Unsatisfiability Test (`isAllFalse`) & Implication Checkers -/
private def satReachStep {n : Nat} (vals : List Bool) : OBDDNode n → Bool
  | .falseSink => false
  | .trueSink => true
  | .branch _ lo hi => vals.getD lo false || vals.getD hi false
/-- Linear-time `O(|D|)` bottom-up `.trueSink`-reachability check on `D`. -/
def isSatisfiableOBDD {n : Nat} (D : OBDD n) : Bool :=
  (D.nodes.foldl (fun vals nd => vals ++ [satReachStep vals nd]) []).getD D.root false
/-- Linear-time `O(|D|)` unsatisfiability test checking whether `D` evaluates to `false` on
every assignment. -/
def isAllFalse {n : Nat} (D : OBDD n) : Bool :=
  !isSatisfiableOBDD D
private def witnessSatStep {n : Nat} (acc : List (Bool × Assignment n)) :
    OBDDNode n → Bool × Assignment n
  | .falseSink => (false, fun _ => false)
  | .trueSink => (true, fun _ => false)
  | .branch v lo hi =>
      let rLo := acc.getD lo (false, fun _ => false)
      let rHi := acc.getD hi (false, fun _ => false)
      if rLo.1 then (true, Function.update rLo.2 v false)
      else if rHi.1 then (true, Function.update rHi.2 v true)
      else (false, fun _ => false)
private theorem foldl_satReach_eq_witness {n : Nat} (ns : List (OBDDNode n)) :
    ∀ acc : List (Bool × Assignment n),
      ns.foldl (fun vals nd => vals ++ [satReachStep vals nd]) (acc.map Prod.fst) =
        (ns.foldl (fun a nd => a ++ [witnessSatStep a nd]) acc).map Prod.fst := by
  induction ns with
  | nil => intro _; rfl
  | cons nd ns ih =>
      intro acc
      simp only [List.foldl_cons]
      have h1 : (acc ++ [witnessSatStep acc nd]).map Prod.fst =
          acc.map Prod.fst ++ [satReachStep (acc.map Prod.fst) nd] := by
        rw [List.map_append, List.map_singleton]
        congr 1; congr 1
        rcases nd with _ | _ | ⟨v, lo, hi⟩
        · rfl
        · rfl
        · dsimp only [witnessSatStep, satReachStep]
          have hlo : (acc.map Prod.fst).getD lo false = (acc.getD lo (false, fun _ => false)).1 := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
            cases acc[lo]? <;> rfl
          have hhi : (acc.map Prod.fst).getD hi false = (acc.getD hi (false, fun _ => false)).1 := by
            simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
            cases acc[hi]? <;> rfl
          rw [hlo, hhi]
          cases (acc.getD lo (false, fun _ => false)).1 <;>
            cases (acc.getD hi (false, fun _ => false)).1 <;> rfl
      rw [← ih (acc ++ [witnessSatStep acc nd]), h1]
private theorem foldl_witness_length {n : Nat} (ns : List (OBDDNode n))
    (acc : List (Bool × Assignment n)) :
    (ns.foldl (fun a nd => a ++ [witnessSatStep a nd]) acc).length = acc.length + ns.length := by
  induction ns generalizing acc with
  | nil => exact (Nat.add_zero _).symm
  | cons nd ns ih =>
      simp only [List.foldl_cons] at ih ⊢
      rw [ih, List.length_append, List.length_singleton, List.length_cons]
      omega
private def witnessSatNodes {n : Nat} (nodes : List (OBDDNode n)) :
    List (Bool × Assignment n) :=
  nodes.foldl (fun a nd => a ++ [witnessSatStep a nd]) []
private theorem foldl_witness_prefix {n : Nat} (ns : List (OBDDNode n))
    (acc : List (Bool × Assignment n)) {i : Nat} (hi : i < acc.length) :
    (ns.foldl (fun a nd => a ++ [witnessSatStep a nd]) acc).getD i (false, fun _ => false) =
      acc.getD i (false, fun _ => false) := by
  induction ns generalizing acc with
  | nil => rfl
  | cons nd ns ih =>
      have hi' : i < (acc ++ [witnessSatStep acc nd]).length := by
        rw [List.length_append, List.length_singleton]; omega
      simp only [List.foldl_cons] at ih ⊢
      rw [ih _ hi']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
private theorem witnessSat_step_getD {n : Nat} (nodes : List (OBDDNode n))
    {i : Nat} (hi : i < nodes.length) (hwf : (nodes.getD i .falseSink).wfAt i = true) :
    (witnessSatNodes nodes).getD i (false, fun _ => false) =
      witnessSatStep (witnessSatNodes nodes) (nodes.getD i .falseSink) := by
  have hsplit : nodes = nodes.take i ++ (nodes.getD i .falseSink :: nodes.drop (i + 1)) := by
    have h1 := (List.take_append_drop i nodes).symm
    have hdrop : nodes.drop i = nodes[i] :: nodes.drop (i + 1) := List.drop_eq_getElem_cons hi
    have hget : nodes.getD i .falseSink = nodes[i] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rw [hget, ← hdrop]; exact h1
  let pre := nodes.take i
  let nd := nodes.getD i .falseSink
  let suf := nodes.drop (i + 1)
  have hpre_len : pre.length = i := List.length_take_of_le (Nat.le_of_lt hi)
  let accPre := pre.foldl (fun a nd => a ++ [witnessSatStep a nd]) []
  have hacc_len : accPre.length = i := by
    rw [foldl_witness_length, List.length_nil, Nat.zero_add, hpre_len]
  have hW_eq : witnessSatNodes nodes = suf.foldl (fun a d => a ++ [witnessSatStep a d])
      (accPre ++ [witnessSatStep accPre nd]) := by
    dsimp only [witnessSatNodes]
    conv_lhs => rw [hsplit]
    rw [List.foldl_append, List.foldl_cons]
  have hi_lt : i < (accPre ++ [witnessSatStep accPre nd]).length := by
    rw [List.length_append, hacc_len, List.length_singleton]; exact Nat.lt_succ_self i
  have hget_i : (witnessSatNodes nodes).getD i (false, fun _ => false) =
      witnessSatStep accPre nd := by
    rw [hW_eq, foldl_witness_prefix suf _ hi_lt]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq hacc_len),
      hacc_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  rw [hget_i]
  dsimp only [nd]
  rcases hnd : nodes.getD i .falseSink with _ | _ | ⟨v, lo, hi_c⟩
  · rfl
  · rfl
  · rw [hnd] at hwf
    dsimp only [nd] at hW_eq
    rw [hnd] at hW_eq
    simp only [OBDDNode.wfAt, Bool.and_eq_true, decide_eq_true_eq] at hwf
    dsimp only [witnessSatStep]
    have hlo : accPre.getD lo (false, fun _ => false) =
        (witnessSatNodes nodes).getD lo (false, fun _ => false) := by
      rw [hW_eq]
      have hlt_lo : lo < (accPre ++ [witnessSatStep accPre (.branch v lo hi_c)]).length := by
        rw [List.length_append, hacc_len, List.length_singleton]; omega
      rw [foldl_witness_prefix suf _ hlt_lo]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hacc_len.symm ▸ hwf.1)]
    have hhi : accPre.getD hi_c (false, fun _ => false) =
        (witnessSatNodes nodes).getD hi_c (false, fun _ => false) := by
      rw [hW_eq]
      have hlt_hi : hi_c < (accPre ++ [witnessSatStep accPre (.branch v lo hi_c)]).length := by
        rw [List.length_append, hacc_len, List.length_singleton]; omega
      rw [foldl_witness_prefix suf _ hlt_hi]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (hacc_len.symm ▸ hwf.2)]
    rw [hlo, hhi]
/-- **Exact Linear-Time Unsatisfiability Theorem (`isAllFalse_iff`, `100%` `[propext, Quot.sound]`):**
For every `WellOrderedOBDD π D`, `isAllFalse D = true` iff `evalOBDD D x = false` for all `x`. -/
theorem isAllFalse_iff {n : Nat} {π : Equiv.Perm (Fin n)} {D : OBDD n}
    (hord : WellOrderedOBDD π D = true) :
    isAllFalse D = true ↔ ∀ x : Assignment n, evalOBDD D x = false := by
  obtain ⟨hroot, hnodes⟩ := wellOrderedOBDD_iff.mp hord
  have hwf := (WellOrderedOBDD.wellFormed hord).1
  simp only [WellFormedOBDD, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hwf
  have hinv : ∀ i : Nat, i < D.nodes.length →
      (((witnessSatNodes D.nodes).getD i (false, fun _ => false)).1 = true →
        (evalOBDDNodes ((witnessSatNodes D.nodes).getD i (false, fun _ => false)).2 D.nodes []).getD
          i false = true) ∧
      (∀ x : Assignment n, (evalOBDDNodes x D.nodes []).getD i false = true →
        ((witnessSatNodes D.nodes).getD i (false, fun _ => false)).1 = true) := by
    refine nat_strong_ind fun i ih hi => ?_
    have hstepW := witnessSat_step_getD D.nodes hi (hwf.2 i hi)
    have ho := hnodes i hi
    refine ⟨fun hsat => ?_, fun x hx => ?_⟩
    · rw [evalOBDDNodes_getD_step _ D.nodes hi (hwf.2 i hi)]
      rcases hnd : D.nodes.getD i .falseSink with _ | _ | ⟨v, lo, hi_c⟩
      · rw [hstepW, hnd] at hsat; cases hsat
      · rfl
      · rw [hnd] at ho
        simp only [OBDDNode.orderedAt, Bool.and_eq_true, decide_eq_true_eq] at ho
        rw [hstepW, hnd] at hsat ⊢
        dsimp only [witnessSatStep] at hsat ⊢
        cases hlo : ((witnessSatNodes D.nodes).getD lo (false, fun _ => false)).1 with
        | true =>
            simp only [↓reduceIte, OBDDNode.evalStep, Function.update_self, Bool.false_eq_true]
            have heval_lo := (ih lo ho.1.1.1 (Nat.lt_trans ho.1.1.1 hi)).1 hlo
            have hloc := evalOBDDNodes_eq_of_agree_ge_rank hord lo (Nat.lt_trans ho.1.1.1 hi)
              (x₁ := Function.update ((witnessSatNodes D.nodes).getD lo (false, fun _ => false)).2 v false)
              (x₂ := ((witnessSatNodes D.nodes).getD lo (false, fun _ => false)).2)
              fun w hw => by
                have hne : w ≠ v := fun heq => by
                  subst heq; exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le ho.1.2 hw)
                exact Function.update_of_ne hne _ _
            rw [hloc, heval_lo]
        | false =>
            rw [hlo] at hsat
            simp only [Bool.false_eq_true, ↓reduceIte] at hsat ⊢
            cases hhi : ((witnessSatNodes D.nodes).getD hi_c (false, fun _ => false)).1 with
            | false =>
                rw [hhi] at hsat
                simp only [Bool.false_eq_true, ↓reduceIte] at hsat
            | true =>
                simp only [↓reduceIte, OBDDNode.evalStep, Function.update_self]
                have heval_hi := (ih hi_c ho.1.1.2 (Nat.lt_trans ho.1.1.2 hi)).1 hhi
                have hloc := evalOBDDNodes_eq_of_agree_ge_rank hord hi_c (Nat.lt_trans ho.1.1.2 hi)
                  (x₁ := Function.update ((witnessSatNodes D.nodes).getD hi_c (false, fun _ => false)).2
                    v true)
                  (x₂ := ((witnessSatNodes D.nodes).getD hi_c (false, fun _ => false)).2)
                  fun w hw => by
                    have hne : w ≠ v := fun heq => by
                      subst heq; exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le ho.2 hw)
                    exact Function.update_of_ne hne _ _
                rw [hloc, heval_hi]
    · rw [evalOBDDNodes_getD_step x D.nodes hi (hwf.2 i hi)] at hx
      rw [hstepW]
      rcases hnd : D.nodes.getD i .falseSink with _ | _ | ⟨v, lo, hi_c⟩
      · rw [hnd] at hx; cases hx
      · rfl
      · rw [hnd] at ho hx
        simp only [OBDDNode.orderedAt, Bool.and_eq_true, decide_eq_true_eq] at ho
        dsimp only [OBDDNode.evalStep] at hx
        dsimp only [witnessSatStep]
        cases hxv : x v with
        | false =>
            rw [hxv] at hx; simp only [Bool.false_eq_true, ↓reduceIte] at hx
            have hlo : ((witnessSatNodes D.nodes).getD lo (false, fun _ => false)).1 = true :=
              (ih lo ho.1.1.1 (Nat.lt_trans ho.1.1.1 hi)).2 x hx
            rw [hlo]; rfl
        | true =>
            rw [hxv] at hx; simp only [↓reduceIte] at hx
            have hhi : ((witnessSatNodes D.nodes).getD hi_c (false, fun _ => false)).1 = true :=
              (ih hi_c ho.1.1.2 (Nat.lt_trans ho.1.1.2 hi)).2 x hx
            rw [hhi]
            cases ((witnessSatNodes D.nodes).getD lo (false, fun _ => false)).1 <;> rfl
  have hisSat : isSatisfiableOBDD D =
      ((witnessSatNodes D.nodes).getD D.root (false, fun _ => false)).1 := by
    dsimp only [isSatisfiableOBDD]
    have hmap : D.nodes.foldl (fun vals nd => vals ++ [satReachStep vals nd]) [] =
        (witnessSatNodes D.nodes).map Prod.fst :=
      foldl_satReach_eq_witness D.nodes []
    rw [hmap]
    let wn := witnessSatNodes D.nodes
    change (wn.map Prod.fst).getD D.root false = (wn.getD D.root (false, fun _ => false)).1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases wn[D.root]? <;> rfl
  dsimp only [isAllFalse]
  rw [hisSat]
  obtain ⟨h1, h2⟩ := hinv D.root hroot
  constructor
  · intro hall x
    cases hev : evalOBDD D x with
    | false => rfl
    | true =>
        have hs := h2 x hev
        rw [hs] at hall
        cases hall
  · intro hall
    cases hw_root : ((witnessSatNodes D.nodes).getD D.root (false, fun _ => false)).1 with
    | false => rfl
    | true =>
        have hev := h1 hw_root
        have hf := hall ((witnessSatNodes D.nodes).getD D.root (false, fun _ => false)).2
        dsimp only [evalOBDD] at hf
        rw [hev] at hf
        cases hf
/-- Polynomial-time semantic implication checker `obddImplies π D₁ D₂` (`O(|D₁| · |D₂|)`),
testing `isAllFalse (obddAnd π D₁ (obddNot D₂))`. -/
def obddImplies {n : Nat} (π : Equiv.Perm (Fin n)) (D₁ D₂ : OBDD n) : Bool :=
  isAllFalse (obddAnd π D₁ (obddNot D₂))
/-- Polynomial-time pairwise semantic implication checker `obddImpliesPair π D₁ D₂ D₃`
(`O(|D₁| · |D₂| · |D₃|)`), testing `D₁ ∧ D₂ ⊨ D₃`. -/
def obddImpliesPair {n : Nat} (π : Equiv.Perm (Fin n)) (D₁ D₂ D₃ : OBDD n) : Bool :=
  isAllFalse (obddAnd π (obddAnd π D₁ D₂) (obddNot D₃))
/-- Polynomial-time equivalence checker `obddEquivSameOrder π D₁ D₂` (`O(|D₁| · |D₂|)`),
testing `isAllFalse (obddXor π D₁ D₂)`. -/
def obddEquivSameOrder {n : Nat} (π : Equiv.Perm (Fin n)) (D₁ D₂ : OBDD n) : Bool :=
  isAllFalse (obddXor π D₁ D₂)
/-- Exact semantic characterization of `obddImplies π D₁ D₂` (and product size `|D₁| * |D₂|`). -/
theorem obddImplies_iff {n : Nat} {π : Equiv.Perm (Fin n)} {D₁ D₂ : OBDD n}
    (h₁ : WellOrderedOBDD π D₁ = true) (h₂ : WellOrderedOBDD π D₂ = true) :
    (obddAnd π D₁ (obddNot D₂)).size = D₁.size * D₂.size ∧
    (obddImplies π D₁ D₂ = true ↔
      ∀ x : Assignment n, evalOBDD D₁ x = true → evalOBDD D₂ x = true) := by
  have hn₂ := wellOrdered_obddNot h₂
  obtain ⟨hord, hsz, hev⟩ := obddAnd_spec h₁ hn₂
  rw [obddNot_size] at hsz
  refine ⟨hsz, ?_⟩
  dsimp only [obddImplies]
  rw [isAllFalse_iff hord]
  constructor
  · intro hall x hx₁
    have hx := hall x
    rw [hev x, hx₁, evalOBDD_obddNot (WellOrderedOBDD.wellFormed h₂).1 x] at hx
    cases hd₂ : evalOBDD D₂ x with
    | true => rfl
    | false => rw [hd₂] at hx; cases hx
  · intro himp x
    rw [hev x, evalOBDD_obddNot (WellOrderedOBDD.wellFormed h₂).1 x]
    cases hx₁ : evalOBDD D₁ x with
    | false => rfl
    | true => rw [himp x hx₁]; rfl
/-- Exact semantic characterization of `obddImpliesPair π D₁ D₂ D₃` (and cubic product size
`|D₁| * |D₂| * |D₃|`). -/
theorem obddImpliesPair_iff {n : Nat} {π : Equiv.Perm (Fin n)} {D₁ D₂ D₃ : OBDD n}
    (h₁ : WellOrderedOBDD π D₁ = true) (h₂ : WellOrderedOBDD π D₂ = true)
    (h₃ : WellOrderedOBDD π D₃ = true) :
    (obddAnd π (obddAnd π D₁ D₂) (obddNot D₃)).size = D₁.size * D₂.size * D₃.size ∧
    (obddImpliesPair π D₁ D₂ D₃ = true ↔
      ∀ x : Assignment n,
        evalOBDD D₁ x = true → evalOBDD D₂ x = true → evalOBDD D₃ x = true) := by
  obtain ⟨h12_ord, h12_sz, h12_ev⟩ := obddAnd_spec h₁ h₂
  obtain ⟨hsz, himp⟩ := obddImplies_iff h12_ord h₃
  rw [h12_sz] at hsz
  refine ⟨hsz, ?_⟩
  change obddImplies π (obddAnd π D₁ D₂) D₃ = true ↔ _
  rw [himp]
  constructor
  · intro h x hx₁ hx₂
    exact h x (by rw [h12_ev x, hx₁, hx₂]; rfl)
  · intro h x hx12
    rw [h12_ev x, Bool.and_eq_true] at hx12
    exact h x hx12.1 hx12.2
/-- Exact semantic characterization of `obddEquivSameOrder π D₁ D₂` (`O(|D₁| · |D₂|)`). -/
theorem obddEquivSameOrder_iff {n : Nat} {π : Equiv.Perm (Fin n)} {D₁ D₂ : OBDD n}
    (h₁ : WellOrderedOBDD π D₁ = true) (h₂ : WellOrderedOBDD π D₂ = true) :
    obddEquivSameOrder π D₁ D₂ = true ↔
      ∀ x : Assignment n, evalOBDD D₁ x = evalOBDD D₂ x := by
  have hord := wellOrdered_obddApply xor h₁ h₂
  dsimp only [obddEquivSameOrder, obddXor]
  rw [isAllFalse_iff hord]
  constructor
  · intro hall x
    have hx := hall x
    rw [evalOBDD_obddApply xor h₁ h₂ x] at hx
    rcases hd₁ : evalOBDD D₁ x <;> rcases hd₂ : evalOBDD D₂ x
    · rfl
    · rw [hd₁, hd₂] at hx; cases hx
    · rw [hd₁, hd₂] at hx; cases hx
    · rfl
  · intro heq x
    rw [evalOBDD_obddApply xor h₁ h₂ x, heq x]
    cases evalOBDD D₂ x <;> rfl

/-! ## Section 3: Adjacent Variable Swaps, Poly-Time Reorder Check, & `O(n^2)` Bubble Sort -/
/-- Computable Boolean equality test on `Equiv.Perm (Fin n)` (`0` `Classical.choice`). -/
def permEqBool {n : Nat} (ord₁ ord₂ : Equiv.Perm (Fin n)) : Bool :=
  (List.finRange n).all fun i => decide (ord₁ i = ord₂ i)
/-- `permEqBool ord₁ ord₂ = true` iff `ord₁ = ord₂`. -/
theorem permEqBool_iff {n : Nat} (ord₁ ord₂ : Equiv.Perm (Fin n)) :
    permEqBool ord₁ ord₂ = true ↔ ord₁ = ord₂ := by
  simp only [permEqBool, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun h => Equiv.ext fun i => h i (List.mem_finRange i), fun h i _ => h ▸ rfl⟩
/-- Explicit adjacent transposition on `Fin n` swapping `pos` and `pos + 1` (`0`-axiom). -/
def swapFin (n pos : Nat) (hpos : pos + 1 < n) : Equiv.Perm (Fin n) where
  toFun i :=
    if i.val = pos then ⟨pos + 1, hpos⟩
    else if i.val = pos + 1 then ⟨pos, Nat.lt_trans (Nat.lt_succ_self pos) hpos⟩
    else i
  invFun i :=
    if i.val = pos then ⟨pos + 1, hpos⟩
    else if i.val = pos + 1 then ⟨pos, Nat.lt_trans (Nat.lt_succ_self pos) hpos⟩
    else i
  left_inv i := by
    dsimp only
    have hne : pos + 1 ≠ pos := by omega
    dcases h1 : i.val = pos
    · simp only [h1, hne, ↓reduceIte]
      exact Fin.ext h1.symm
    · dcases h2 : i.val = pos + 1
      · simp only [h1, h2, hne, ↓reduceIte]
        exact Fin.ext h2.symm
      · simp only [h1, h2, ↓reduceIte]
  right_inv i := by
    dsimp only
    have hne : pos + 1 ≠ pos := by omega
    dcases h1 : i.val = pos
    · simp only [h1, hne, ↓reduceIte]
      exact Fin.ext h1.symm
    · dcases h2 : i.val = pos + 1
      · simp only [h1, h2, hne, ↓reduceIte]
        exact Fin.ext h2.symm
      · simp only [h1, h2, ↓reduceIte]
/-- Adjacent variable-order swap `swapAdjOrder π pos hpos`, exchanging the variables at
positions `pos` and `pos + 1` in `π`. -/
def swapAdjOrder {n : Nat} (π : Equiv.Perm (Fin n)) (pos : Nat) (hpos : pos + 1 < n) :
    Equiv.Perm (Fin n) :=
  (swapFin n pos hpos).trans π
/-- Rank formula under `swapAdjOrder π pos hpos`: `(swapAdjOrder π pos hpos).symm v` applies
`swapFin n pos hpos` to `π.symm v`. -/
theorem swapAdjOrder_symm_apply {n : Nat} (π : Equiv.Perm (Fin n)) (pos : Nat)
    (hpos : pos + 1 < n) (v : Fin n) :
    (swapAdjOrder π pos hpos).symm v = swapFin n pos hpos (π.symm v) := rfl
/-- `swapAdjOrder` is an involution at the same `pos`. -/
theorem swapAdjOrder_involutive {n : Nat} (π : Equiv.Perm (Fin n)) (pos : Nat)
    (hpos : pos + 1 < n) :
    swapAdjOrder (swapAdjOrder π pos hpos) pos hpos = π := by
  ext i
  dsimp only [swapAdjOrder, Equiv.trans_apply]
  have hinv := (swapFin n pos hpos).left_inv i
  change swapFin n pos hpos (swapFin n pos hpos i) = i at hinv
  rw [hinv]
/-- Any `π`-OBDD `D` that never branches on the variable `u = π ⟨pos, _⟩` at rank `pos` is
already `WellOrderedOBDD (swapAdjOrder π pos hpos)` with zero node modifications. -/
theorem wellOrdered_swapAdj_of_not_appears {n : Nat} {π : Equiv.Perm (Fin n)} {D : OBDD n}
    (pos : Nat) (hpos : pos + 1 < n)
    (hord : WellOrderedOBDD π D = true)
    (hnot : appearsInOBDD (π ⟨pos, Nat.lt_trans (Nat.lt_succ_self pos) hpos⟩) D = true → False) :
    WellOrderedOBDD (swapAdjOrder π pos hpos) D = true := by
  obtain ⟨hroot, hnodes⟩ := wellOrderedOBDD_iff.mp hord
  let u := π ⟨pos, Nat.lt_trans (Nat.lt_succ_self pos) hpos⟩
  let π' := swapAdjOrder π pos hpos
  have hno_var : ∀ i : Nat, i < D.nodes.length → ∀ w lo hi_c,
      D.nodes.getD i .falseSink = .branch w lo hi_c → w ≠ u := by
    intro i hi w lo hi_c hnd heq
    have hmem : OBDDNode.branch w lo hi_c ∈ D.nodes := by
      have hget : D.nodes.getD i .falseSink = D.nodes[i] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
      rw [hget] at hnd; exact hnd ▸ List.getElem_mem hi
    refine hnot ?_
    simp only [appearsInOBDD, List.any_eq_true]
    exact ⟨.branch w lo hi_c, hmem, decide_eq_true heq⟩
  have hrk_ne_pos : ∀ w : Fin n, w ≠ u → (π.symm w).val ≠ pos := by
    intro w hw heq
    apply hw
    have hf : π.symm w = ⟨pos, Nat.lt_trans (Nat.lt_succ_self pos) hpos⟩ := Fin.ext heq
    simpa [u] using congrArg π hf
  have hrk_preserve : ∀ (v : Fin n) (nd : OBDDNode n),
      v ≠ u → (∀ w lo hi_c, nd = .branch w lo hi_c → w ≠ u) →
      (π.symm v).val < nodeRank π nd →
      (π'.symm v).val < nodeRank π' nd := by
    intro v nd hv hnd_nu hlt
    have hrv_ne : (π.symm v).val ≠ pos := hrk_ne_pos v hv
    have hv_new : (π'.symm v).val =
        if (π.symm v).val = pos + 1 then pos else (π.symm v).val := by
      simp only [π', swapAdjOrder, Equiv.symm_trans_apply, swapFin, Equiv.coe_fn_symm_mk]
      simp only [hrv_ne, ↓reduceIte]
      dcases h1 : (π.symm v).val = pos + 1 <;> simp [h1]
    rcases nd with _ | _ | ⟨w, lo, hi_c⟩
    · dsimp only [nodeRank]
      exact (π'.symm v).isLt
    · dsimp only [nodeRank]
      exact (π'.symm v).isLt
    · have hw_nu : w ≠ u := hnd_nu w lo hi_c rfl
      have hrw_ne : (π.symm w).val ≠ pos := hrk_ne_pos w hw_nu
      dsimp only [nodeRank] at hlt ⊢
      have hw_new : (π'.symm w).val =
          if (π.symm w).val = pos + 1 then pos else (π.symm w).val := by
        simp only [π', swapAdjOrder, Equiv.symm_trans_apply, swapFin, Equiv.coe_fn_symm_mk]
        simp only [hrw_ne, ↓reduceIte]
        dcases h1 : (π.symm w).val = pos + 1 <;> simp [h1]
      rw [hv_new, hw_new]
      dcases hv1 : (π.symm v).val = pos + 1 <;>
        dcases hw1 : (π.symm w).val = pos + 1 <;>
        simp only [hv1, hw1, ↓reduceIte] <;> omega
  rw [wellOrderedOBDD_iff]
  refine ⟨hroot, fun i hi => ?_⟩
  have ho := hnodes i hi
  rcases hnd : D.nodes.getD i .falseSink with _ | _ | ⟨v, lo, hi_c⟩
  · rfl
  · rfl
  · rw [hnd] at ho
    simp only [OBDDNode.orderedAt, Bool.and_eq_true, decide_eq_true_eq] at ho ⊢
    have hv_nu := hno_var i hi v lo hi_c hnd
    exact ⟨⟨⟨ho.1.1.1, ho.1.1.2⟩,
      hrk_preserve v _ hv_nu (hno_var lo (Nat.lt_trans ho.1.1.1 hi)) ho.1.2⟩,
      hrk_preserve v _ hv_nu (hno_var hi_c (Nat.lt_trans ho.1.1.2 hi)) ho.2⟩
/-- **Polynomial-Time Adjacent-Swap Equivalence Checker (`O(|D₁| · |D₂|)`):**
Given a `π`-OBDD `D₁` and a `(swapAdjOrder π pos hpos)`-OBDD `D₂`, cofactor both on
`u = π ⟨pos, _⟩` so both cofactors lie in `swapAdjOrder π pos hpos`, and check equivalence
on both cofactors via `obddEquivSameOrder`. -/
def checkAdjSwapEquiv {n : Nat} (π : Equiv.Perm (Fin n)) (pos : Nat) (hpos : pos + 1 < n)
    (D₁ D₂ : OBDD n) : Bool :=
  let u := π ⟨pos, Nat.lt_trans (Nat.lt_succ_self pos) hpos⟩
  let π' := swapAdjOrder π pos hpos
  obddEquivSameOrder π' (obddRestrict u false D₁) (obddRestrict u false D₂) &&
  obddEquivSameOrder π' (obddRestrict u true D₁) (obddRestrict u true D₂)
/-- **Exact Characterization of `checkAdjSwapEquiv`:** For any `π`-ordered `D₁` and
`(swapAdjOrder π pos hpos)`-ordered `D₂`, `checkAdjSwapEquiv π pos hpos D₁ D₂ = true` iff
`evalOBDD D₁ x = evalOBDD D₂ x` for every assignment `x`. -/
theorem checkAdjSwapEquiv_iff {n : Nat} {π : Equiv.Perm (Fin n)} (pos : Nat)
    (hpos : pos + 1 < n) {D₁ D₂ : OBDD n}
    (h₁ : WellOrderedOBDD π D₁ = true)
    (h₂ : WellOrderedOBDD (swapAdjOrder π pos hpos) D₂ = true) :
    checkAdjSwapEquiv π pos hpos D₁ D₂ = true ↔
      ∀ x : Assignment n, evalOBDD D₁ x = evalOBDD D₂ x := by
  let u := π ⟨pos, Nat.lt_trans (Nat.lt_succ_self pos) hpos⟩
  let π' := swapAdjOrder π pos hpos
  obtain ⟨hr1_f, hna1_f⟩ := wellOrdered_obddRestrict h₁ u false
  obtain ⟨hr1_t, hna1_t⟩ := wellOrdered_obddRestrict h₁ u true
  have hr1_f' : WellOrderedOBDD π' (obddRestrict u false D₁) = true :=
    wellOrdered_swapAdj_of_not_appears pos hpos hr1_f (by rw [hna1_f]; intro h; cases h)
  have hr1_t' : WellOrderedOBDD π' (obddRestrict u true D₁) = true :=
    wellOrdered_swapAdj_of_not_appears pos hpos hr1_t (by rw [hna1_t]; intro h; cases h)
  have hr2_f' := (wellOrdered_obddRestrict h₂ u false).1
  have hr2_t' := (wellOrdered_obddRestrict h₂ u true).1
  dsimp only [checkAdjSwapEquiv]
  rw [Bool.and_eq_true, obddEquivSameOrder_iff hr1_f' hr2_f',
    obddEquivSameOrder_iff hr1_t' hr2_t']
  constructor
  · rintro ⟨hf, ht⟩ x
    cases hxu : x u with
    | false =>
        have hup : Function.update x u false = x := by
          funext w; dcases hw : w = u
          · subst hw; simp [Function.update, hxu]
          · simp [Function.update, hw]
        have h := hf x
        rw [evalOBDD_obddRestrict h₁ u false x, evalOBDD_obddRestrict h₂ u false x, hup] at h
        exact h
    | true =>
        have hup : Function.update x u true = x := by
          funext w; dcases hw : w = u
          · subst hw; simp [Function.update, hxu]
          · simp [Function.update, hw]
        have h := ht x
        rw [evalOBDD_obddRestrict h₁ u true x, evalOBDD_obddRestrict h₂ u true x, hup] at h
        exact h
  · intro hall
    refine ⟨fun x => ?_, fun x => ?_⟩
    · rw [evalOBDD_obddRestrict h₁ u false x, evalOBDD_obddRestrict h₂ u false x, hall]
    · rw [evalOBDD_obddRestrict h₁ u true x, evalOBDD_obddRestrict h₂ u true x, hall]

/-! ### Constructive `O(n^2)` Bubble-Sort Adjacent-Swap Path Between Arbitrary Orders -/
/-- Inductive predicate asserting that executing adjacent swaps at positions `swaps` transforms
initial variable order `ord₁` into `ord₂`. -/
def ValidAdjSwapPath {n : Nat} : Equiv.Perm (Fin n) → List Nat → Equiv.Perm (Fin n) → Prop
  | ord₁, [], ord₂ => ord₁ = ord₂
  | ord₁, pos :: rest, ord₂ =>
      ∃ hpos : pos + 1 < n, ValidAdjSwapPath (swapAdjOrder ord₁ pos hpos) rest ord₂
private theorem validAdjSwapPath_append {n : Nat} {ord₁ ord₂ ord₃ : Equiv.Perm (Fin n)}
    {s₁ s₂ : List Nat} (h₁ : ValidAdjSwapPath ord₁ s₁ ord₂) (h₂ : ValidAdjSwapPath ord₂ s₂ ord₃) :
    ValidAdjSwapPath ord₁ (s₁ ++ s₂) ord₃ := by
  induction s₁ generalizing ord₁ with
  | nil => subst h₁; exact h₂
  | cons pos rest ih =>
      obtain ⟨hpos, hrest⟩ := h₁
      exact ⟨hpos, ih hrest⟩
private theorem validAdjSwapPath_reverse {n : Nat} {ord₁ ord₂ : Equiv.Perm (Fin n)}
    {s : List Nat} (h : ValidAdjSwapPath ord₁ s ord₂) :
    ValidAdjSwapPath ord₂ s.reverse ord₁ := by
  induction s generalizing ord₁ with
  | nil => subst h; exact rfl
  | cons pos rest ih =>
      obtain ⟨hpos, hrest⟩ := h
      rw [List.reverse_cons]
      refine validAdjSwapPath_append (ih hrest) ?_
      exact ⟨hpos, swapAdjOrder_involutive ord₁ pos hpos⟩
private def bubbleLeftSteps (k : Nat) : Nat → List Nat
  | 0 => []
  | d + 1 => (k + d) :: bubbleLeftSteps k d
private theorem bubbleLeftSteps_length (k d : Nat) :
    (bubbleLeftSteps k d).length = d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [bubbleLeftSteps, ih]
private theorem bubbleLeft_spec {n : Nat} (k : Nat) (hk : k < n) :
    ∀ (d : Nat) (π : Equiv.Perm (Fin n)) (hkd_lt : k + d < n),
      (∀ i : Nat, (hi : i < k) → π ⟨i, Nat.lt_trans hi hk⟩ = ⟨i, Nat.lt_trans hi hk⟩) →
      π ⟨k + d, hkd_lt⟩ = ⟨k, hk⟩ →
      ∃ π' : Equiv.Perm (Fin n),
        ValidAdjSwapPath π (bubbleLeftSteps k d) π' ∧
        (∀ i : Nat, (hi : i < k + 1) →
          π' ⟨i, Nat.lt_of_lt_of_le hi (Nat.succ_le_of_lt hk)⟩ =
            ⟨i, Nat.lt_of_lt_of_le hi (Nat.succ_le_of_lt hk)⟩)
  | 0, π, _, hpre, hkd => by
      refine ⟨π, rfl, fun i hi => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
      · exact hpre i hlt
      · simpa only [Nat.add_zero] using hkd
  | d + 1, π, hkd_lt, hpre, hkd => by
      have hpos : (k + d) + 1 < n := by omega
      let ord₁ := swapAdjOrder π (k + d) hpos
      have hpre₁ : ∀ i : Nat, (hi : i < k) →
          ord₁ ⟨i, Nat.lt_trans hi hk⟩ = ⟨i, Nat.lt_trans hi hk⟩ := by
        intro i hi
        simp only [ord₁, swapAdjOrder, Equiv.trans_apply, swapFin, Equiv.coe_fn_mk]
        have h1 : i ≠ k + d := by omega
        have h2 : i ≠ k + d + 1 := by omega
        simp only [h1, h2, ↓reduceIte]
        exact hpre i hi
      have hkd₁ : ord₁ ⟨k + d, by omega⟩ = ⟨k, hk⟩ := by
        simp only [ord₁, swapAdjOrder, Equiv.trans_apply, swapFin, Equiv.coe_fn_mk, ↓reduceIte]
        have hf : (⟨k + d + 1, hpos⟩ : Fin n) = ⟨k + (d + 1), hkd_lt⟩ :=
          Fin.ext (show k + d + 1 = k + (d + 1) by omega)
        rw [hf, hkd]
      obtain ⟨π', hpath, hpost⟩ := bubbleLeft_spec k hk d ord₁ (by omega) hpre₁ hkd₁
      exact ⟨π', ⟨hpos, hpath⟩, hpost⟩
private def sortPrefixAux (n : Nat) : Nat → Equiv.Perm (Fin n) → List Nat × Equiv.Perm (Fin n)
  | 0, π => ([], π)
  | rem + 1, π =>
      if hk : n - (rem + 1) < n then
        let k := n - (rem + 1)
        let p := (π.symm ⟨k, hk⟩).val
        let steps := bubbleLeftSteps k (p - k)
        let π_next := steps.foldl (fun cur pos =>
          if hp : pos + 1 < n then swapAdjOrder cur pos hp else cur) π
        let tail := sortPrefixAux n rem π_next
        (steps ++ tail.1, tail.2)
      else
        ([], π)
private theorem foldl_validPath_eq {n : Nat} :
    ∀ (steps : List Nat) (π π' : Equiv.Perm (Fin n)),
      ValidAdjSwapPath π steps π' →
      steps.foldl (fun cur pos =>
        if hp : pos + 1 < n then swapAdjOrder cur pos hp else cur) π = π'
  | [], _, _, h => h
  | pos :: rest, π, π', ⟨hpos, hrest⟩ => by
      simp only [List.foldl_cons, hpos, ↓reduceDIte]
      exact foldl_validPath_eq rest _ _ hrest
private theorem sortPrefixAux_spec {n : Nat} :
    ∀ (rem : Nat) (hrem : rem ≤ n) (π : Equiv.Perm (Fin n)),
      (∀ i : Nat, (hi : i < n - rem) →
        π ⟨i, Nat.lt_of_lt_of_le hi (Nat.sub_le n rem)⟩ =
          ⟨i, Nat.lt_of_lt_of_le hi (Nat.sub_le n rem)⟩) →
      let out := sortPrefixAux n rem π
      ValidAdjSwapPath π out.1 out.2 ∧
      out.2 = Equiv.refl (Fin n) ∧
      out.1.length ≤ rem * n
  | 0, _, π, hpre => by
      dsimp only [sortPrefixAux, ValidAdjSwapPath]
      have heq : π = Equiv.refl (Fin n) := by
        ext ⟨i, hi⟩
        exact congrArg Fin.val (hpre i (by omega))
      exact ⟨rfl, heq, Nat.zero_le _⟩
  | rem + 1, hrem, π, hpre => by
      have hk : n - (rem + 1) < n := by omega
      let k := n - (rem + 1)
      let p := (π.symm ⟨k, hk⟩).val
      have hp_lt : p < n := (π.symm ⟨k, hk⟩).isLt
      have hk_le_p : k ≤ p := by
        dcases h : k ≤ p
        · exact h
        · exfalso
          have hplt : p < k := Nat.lt_of_not_ge h
          have hfix := hpre p hplt
          have happ : π ⟨p, hp_lt⟩ = ⟨k, hk⟩ := by
            have hf : (⟨p, hp_lt⟩ : Fin n) = π.symm ⟨k, hk⟩ := rfl
            rw [hf, Equiv.apply_symm_apply]
          rw [hfix] at happ
          have hv : p = k := congrArg Fin.val happ
          omega
      have hkd_eq : k + (p - k) = p := Nat.add_sub_of_le hk_le_p
      have hkd_lt : k + (p - k) < n := by omega
      have happ_kd : π ⟨k + (p - k), hkd_lt⟩ = ⟨k, hk⟩ := by
        have hf : (⟨k + (p - k), hkd_lt⟩ : Fin n) = π.symm ⟨k, hk⟩ := Fin.ext hkd_eq
        rw [hf, Equiv.apply_symm_apply]
      obtain ⟨π', hpath₁, hpre'⟩ :=
        bubbleLeft_spec k hk (p - k) π hkd_lt hpre happ_kd
      have hfold : (bubbleLeftSteps k (p - k)).foldl
          (fun cur pos => if hp : pos + 1 < n then swapAdjOrder cur pos hp else cur) π = π' :=
        foldl_validPath_eq _ _ _ hpath₁
      have hsub_eq : n - rem = k + 1 := by dsimp only [k]; omega
      have hpre_rem : ∀ i : Nat, (hi : i < n - rem) →
          π' ⟨i, Nat.lt_of_lt_of_le hi (Nat.sub_le n rem)⟩ =
            ⟨i, Nat.lt_of_lt_of_le hi (Nat.sub_le n rem)⟩ := by
        intro i hi
        exact hpre' i (hsub_eq ▸ hi)
      obtain ⟨hpath₂, hrefl, hlen₂⟩ := sortPrefixAux_spec rem (by omega) π' hpre_rem
      dsimp only [sortPrefixAux]
      simp only [hk, ↓reduceDIte]
      change ValidAdjSwapPath π (bubbleLeftSteps k (p - k) ++ (sortPrefixAux n rem _).1)
        (sortPrefixAux n rem _).2 ∧ _ ∧ _
      rw [hfold]
      refine ⟨validAdjSwapPath_append hpath₁ hpath₂, hrefl, ?_⟩
      rw [List.length_append, bubbleLeftSteps_length, Nat.succ_mul]
      omega
/-- Computable sequence of at most `2 * n ^ 2` adjacent variable swaps transforming any
variable order `ord₁` into any variable order `ord₂`. -/
def adjSwapChain {n : Nat} (ord₁ ord₂ : Equiv.Perm (Fin n)) : List Nat :=
  (sortPrefixAux n n ord₁).1 ++ (sortPrefixAux n n ord₂).1.reverse
/-- **Constructive `O(n^2)` Bubble-Sort Reordering Theorem (`100%` `[propext, Quot.sound]`):**
For any two variable orders `ord₁, ord₂ : Equiv.Perm (Fin n)`, `adjSwapChain ord₁ ord₂` has length
`≤ 2 * n ^ 2` and transforms `ord₁` into `ord₂` by valid adjacent variable transpositions. -/
theorem adjSwapChain_spec {n : Nat} (ord₁ ord₂ : Equiv.Perm (Fin n)) :
    ValidAdjSwapPath ord₁ (adjSwapChain ord₁ ord₂) ord₂ ∧
    (adjSwapChain ord₁ ord₂).length ≤ 2 * n ^ 2 := by
  have h0 : ∀ (π : Equiv.Perm (Fin n)) (i : Nat) (hi : i < n - n),
      π ⟨i, Nat.lt_of_lt_of_le hi (Nat.sub_le n n)⟩ =
        ⟨i, Nat.lt_of_lt_of_le hi (Nat.sub_le n n)⟩ :=
    fun _ i hi => False.elim (by omega)
  obtain ⟨hp₁, hr₁, hl₁⟩ := sortPrefixAux_spec n (Nat.le_refl n) ord₁ (h0 ord₁)
  obtain ⟨hp₂, hr₂, hl₂⟩ := sortPrefixAux_spec n (Nat.le_refl n) ord₂ (h0 ord₂)
  rw [hr₁] at hp₁
  rw [hr₂] at hp₂
  dsimp only [adjSwapChain]
  refine ⟨validAdjSwapPath_append hp₁ (validAdjSwapPath_reverse hp₂), ?_⟩
  rw [List.length_append, List.length_reverse, Nat.pow_two]
  omega

/-! ## Section 4: Clause OBDDs, the Three Canonical OBDD Proof Systems, Soundness, & Pullback -/
private def clauseDFAStep {n : Nat} (π : Equiv.Perm (Fin n)) (c : Clause n)
    (lvl : Fin n) (st : Fin 2) (b : Bool) : Fin 2 :=
  if st.val == 1 || c.any (fun lt => decide (lt.var = π lvl) && (b == lt.sign)) then
    ⟨1, Nat.one_lt_succ_succ 0⟩
  else
    ⟨0, Nat.zero_lt_succ 1⟩
/-- Compile any clause `c : Clause n` into a `2`-state `π`-OBDD of exact size `2 * (n + 1)`
for **every** variable order `π : Equiv.Perm (Fin n)`. -/
def clauseOBDD {n : Nat} (π : Equiv.Perm (Fin n)) (c : Clause n) : OBDD n :=
  dfaToOBDD π 2 (Nat.zero_lt_succ 1) ⟨0, Nat.zero_lt_succ 1⟩ (fun st => st.val == 1)
    (clauseDFAStep π c)
/-- Exact node count `(n + 1) * 2` of `clauseOBDD π c` for every order `π`. -/
@[simp] theorem clauseOBDD_size {n : Nat} (π : Equiv.Perm (Fin n)) (c : Clause n) :
    (clauseOBDD π c).size = (n + 1) * 2 :=
  dfaToOBDD_size π 2 (Nat.zero_lt_succ 1) _ _ _
/-- `clauseOBDD π c` always satisfies `WellOrderedOBDD π`. -/
theorem wellOrdered_clauseOBDD {n : Nat} (π : Equiv.Perm (Fin n)) (c : Clause n) :
    WellOrderedOBDD π (clauseOBDD π c) = true :=
  wellOrdered_dfaToOBDD π 2 (Nat.zero_lt_succ 1) _ _ _
private theorem foldl_clauseDFAStep {n : Nat} (π : Equiv.Perm (Fin n)) (c : Clause n)
    (x : Assignment n) :
    ∀ (ls : List (Fin n)) (st : Fin 2),
      ((ls.foldl (fun s lvl => clauseDFAStep π c lvl s (x (π lvl))) st).val == 1) =
        ((st.val == 1) || c.any (fun lt => ls.any (fun lvl => decide (lt.var = π lvl)) && lt.eval x))
  | [], st => by
      simp [List.any_nil]
  | lvl :: ls, st => by
      rw [List.foldl_cons, foldl_clauseDFAStep π c x ls]
      have hany_eq : c.any (fun lt => decide (lt.var = π lvl) && (x (π lvl) == lt.sign)) =
          c.any (fun lt => decide (lt.var = π lvl) && lt.eval x) := by
        congr 1; funext lt
        dcases h : lt.var = π lvl
        · simp [h, Lit.eval]
        · simp [h]
      have hst : ((clauseDFAStep π c lvl st (x (π lvl))).val == 1) =
          ((st.val == 1) || c.any (fun lt => decide (lt.var = π lvl) && lt.eval x)) := by
        dsimp only [clauseDFAStep]
        rw [hany_eq]
        cases (st.val == 1) || c.any (fun lt => decide (lt.var = π lvl) && lt.eval x) <;> rfl
      rw [hst, Bool.or_assoc]
      clear hany_eq hst
      congr 1
      induction c with
      | nil => rfl
      | cons lt cs ih =>
          simp only [List.any_cons]
          rw [← Bool.or_assoc, Bool.or_right_comm (decide (lt.var = π lvl) && lt.eval x),
            Bool.or_assoc, ih]
          congr 1
          cases decide (lt.var = π lvl) <;> cases ls.any (fun l => decide (lt.var = π l)) <;>
            cases lt.eval x <;> rfl
/-- **Exact Clause OBDD Semantics:** For every variable order `π` and clause `c`,
`evalOBDD (clauseOBDD π c) x = c.eval x`. -/
theorem evalOBDD_clauseOBDD {n : Nat} (π : Equiv.Perm (Fin n)) (c : Clause n) (x : Assignment n) :
    evalOBDD (clauseOBDD π c) x = c.eval x := by
  dsimp only [clauseOBDD]
  rw [evalOBDD_dfaToOBDD, foldl_clauseDFAStep]
  have h0 : ((⟨0, Nat.zero_lt_succ 1⟩ : Fin 2).val == 1) = false := rfl
  rw [h0, Bool.false_or]
  have hany_all : ∀ lt : Lit n,
      (List.finRange n).any (fun lvl => decide (lt.var = π lvl)) = true := by
    intro lt
    rw [List.any_eq_true]
    exact ⟨π.symm lt.var, List.mem_finRange _, decide_eq_true (π.apply_symm_apply lt.var).symm⟩
  dsimp only [Clause.eval]
  induction c with
  | nil => rfl
  | cons lt cs ih =>
      simp only [List.any_cons, hany_all lt, Bool.true_and, ih]

/-! ### The Three Canonical OBDD Proof Systems (`OBDD(∧)`, `OBDD(∧, ∃)`, `OBDD(∧, ∃, reorder)`) -/
/-- Inference step in fixed-order `OBDD(∧)` (`OBDDConjProof π cnf`). -/
inductive OBDDConjStep (n : Nat) where
  | axiomClause (c : Clause n) (obdd : OBDD n)
  | conjImplies (i j : Nat) (obdd : OBDD n)
  deriving DecidableEq, Repr
/-- Extract the derived `OBDD n` line of an `OBDDConjStep`. -/
def OBDDConjStep.obdd {n : Nat} : OBDDConjStep n → OBDD n
  | .axiomClause _ D => D
  | .conjImplies _ _ D => D
/-- Polynomial-time step verifier for `OBDDConjStep` under fixed variable order `π`. -/
def OBDDConjStep.isValid {n : Nat} (π : Equiv.Perm (Fin n)) (cnf : CNF n)
    (prev : List (OBDD n)) : OBDDConjStep n → Bool
  | .axiomClause c D =>
      decide (c ∈ cnf) && WellOrderedOBDD π D && obddImplies π (clauseOBDD π c) D
  | .conjImplies i j D =>
      match prev[i]?, prev[j]? with
      | some D₁, some D₂ => WellOrderedOBDD π D && obddImpliesPair π D₁ D₂ D
      | _, _ => false
/-- Sequential step verifier for fixed-order `OBDD(∧)`. -/
def obddConjStepsValid {n : Nat} (π : Equiv.Perm (Fin n)) (cnf : CNF n)
    (prev : List (OBDD n)) : List (OBDDConjStep n) → Bool
  | [] => true
  | s :: ss => s.isValid π cnf prev && obddConjStepsValid π cnf (prev ++ [s.obdd]) ss
/-- Valid fixed-order `OBDD(∧)` refutation of `cnf` ending in `OBDD.falseConst n`. -/
structure OBDDConjProof {n : Nat} (π : Equiv.Perm (Fin n)) (cnf : CNF n) where
  steps : List (OBDDConjStep n)
  valid : obddConjStepsValid π cnf [] steps = true
  nonempty : steps ≠ []
  last_false : (steps.getLast nonempty).obdd = OBDD.falseConst n
/-- Total OBDD size (`∑ |D_k|`) of an `OBDDConjProof`. -/
def OBDDConjProof.totalSize {n : Nat} {π : Equiv.Perm (Fin n)} {cnf : CNF n}
    (P : OBDDConjProof π cnf) : Nat :=
  P.steps.foldl (fun acc s => acc + s.obdd.size) 0
/-- Number of proof lines in an `OBDDConjProof`. -/
def OBDDConjProof.lineCount {n : Nat} {π : Equiv.Perm (Fin n)} {cnf : CNF n}
    (P : OBDDConjProof π cnf) : Nat :=
  P.steps.length
/-- Inference step in fixed-order `OBDD(∧, ∃)` (`OBDDProjProof π cnf`). -/
inductive OBDDProjStep (n : Nat) where
  | axiomClause (c : Clause n) (obdd : OBDD n)
  | conjImplies (i j : Nat) (obdd : OBDD n)
  | projImplies (i : Nat) (v : Fin n) (obdd : OBDD n)
  deriving DecidableEq, Repr
/-- Extract the derived `OBDD n` line of an `OBDDProjStep`. -/
def OBDDProjStep.obdd {n : Nat} : OBDDProjStep n → OBDD n
  | .axiomClause _ D => D
  | .conjImplies _ _ D => D
  | .projImplies _ _ D => D
/-- Polynomial-time step verifier for `OBDDProjStep` under fixed variable order `π`. -/
def OBDDProjStep.isValid {n : Nat} (π : Equiv.Perm (Fin n)) (cnf : CNF n)
    (prev : List (OBDD n)) : OBDDProjStep n → Bool
  | .axiomClause c D =>
      decide (c ∈ cnf) && WellOrderedOBDD π D && obddImplies π (clauseOBDD π c) D
  | .conjImplies i j D =>
      match prev[i]?, prev[j]? with
      | some D₁, some D₂ => WellOrderedOBDD π D && obddImpliesPair π D₁ D₂ D
      | _, _ => false
  | .projImplies i v D =>
      match prev[i]? with
      | some D₁ => WellOrderedOBDD π D && obddImplies π (obddExists π v D₁) D
      | none => false
/-- Sequential step verifier for fixed-order `OBDD(∧, ∃)`. -/
def obddProjStepsValid {n : Nat} (π : Equiv.Perm (Fin n)) (cnf : CNF n)
    (prev : List (OBDD n)) : List (OBDDProjStep n) → Bool
  | [] => true
  | s :: ss => s.isValid π cnf prev && obddProjStepsValid π cnf (prev ++ [s.obdd]) ss
/-- Valid fixed-order `OBDD(∧, ∃)` refutation of `cnf` ending in `OBDD.falseConst n`. -/
structure OBDDProjProof {n : Nat} (π : Equiv.Perm (Fin n)) (cnf : CNF n) where
  steps : List (OBDDProjStep n)
  valid : obddProjStepsValid π cnf [] steps = true
  nonempty : steps ≠ []
  last_false : (steps.getLast nonempty).obdd = OBDD.falseConst n
/-- Total OBDD size (`∑ |D_k|`) of an `OBDDProjProof`. -/
def OBDDProjProof.totalSize {n : Nat} {π : Equiv.Perm (Fin n)} {cnf : CNF n}
    (P : OBDDProjProof π cnf) : Nat :=
  P.steps.foldl (fun acc s => acc + s.obdd.size) 0
/-- Number of proof lines in an `OBDDProjProof`. -/
def OBDDProjProof.lineCount {n : Nat} {π : Equiv.Perm (Fin n)} {cnf : CNF n}
    (P : OBDDProjProof π cnf) : Nat :=
  P.steps.length
/-- Paired `(ord, obdd)` proof line in `OBDD(∧, ∃, reorder)`. -/
structure OrderedOBDD (n : Nat) where
  ord : Equiv.Perm (Fin n)
  obdd : OBDD n
/-- Inference step in `OBDD(∧, ∃, reorder)` (`OBDDReorderProof cnf`), featuring the polynomial-time
Buss–Itsykson–Knop–Sokolov adjacent-transposition reordering rule `reorderAdj`. -/
inductive OBDDReorderStep (n : Nat) where
  | axiomClause (ord : Equiv.Perm (Fin n)) (c : Clause n) (obdd : OBDD n)
  | conjImplies (ord : Equiv.Perm (Fin n)) (i j : Nat) (obdd : OBDD n)
  | projImplies (ord : Equiv.Perm (Fin n)) (i : Nat) (v : Fin n) (obdd : OBDD n)
  | reorderAdj (i : Nat) (pos : Nat) (ord : Equiv.Perm (Fin n)) (obdd : OBDD n)
/-- Extract the derived `OrderedOBDD n` line of an `OBDDReorderStep`. -/
def OBDDReorderStep.line {n : Nat} : OBDDReorderStep n → OrderedOBDD n
  | .axiomClause ord _ D => ⟨ord, D⟩
  | .conjImplies ord _ _ D => ⟨ord, D⟩
  | .projImplies ord _ _ D => ⟨ord, D⟩
  | .reorderAdj _ _ ord D => ⟨ord, D⟩
/-- Extract the underlying `OBDD n` of an `OBDDReorderStep`. -/
def OBDDReorderStep.obdd {n : Nat} (s : OBDDReorderStep n) : OBDD n :=
  s.line.obdd
/-- Polynomial-time step verifier for `OBDDReorderStep`. -/
def OBDDReorderStep.isValid {n : Nat} (cnf : CNF n) (prev : List (OrderedOBDD n)) :
    OBDDReorderStep n → Bool
  | .axiomClause ord c D =>
      decide (c ∈ cnf) && WellOrderedOBDD ord D && obddImplies ord (clauseOBDD ord c) D
  | .conjImplies ord i j D =>
      match prev[i]?, prev[j]? with
      | some L₁, some L₂ =>
          permEqBool L₁.ord ord && permEqBool L₂.ord ord &&
          WellOrderedOBDD ord D && obddImpliesPair ord L₁.obdd L₂.obdd D
      | _, _ => false
  | .projImplies ord i v D =>
      match prev[i]? with
      | some L₁ =>
          permEqBool L₁.ord ord && WellOrderedOBDD ord D &&
          obddImplies ord (obddExists ord v L₁.obdd) D
      | none => false
  | .reorderAdj i pos ord D =>
      if hpos : pos + 1 < n then
        match prev[i]? with
        | some L₁ =>
            permEqBool ord (swapAdjOrder L₁.ord pos hpos) &&
            WellOrderedOBDD ord D &&
            checkAdjSwapEquiv L₁.ord pos hpos L₁.obdd D
        | none => false
      else
        false
/-- Sequential step verifier for `OBDD(∧, ∃, reorder)`. -/
def obddReorderStepsValid {n : Nat} (cnf : CNF n) (prev : List (OrderedOBDD n)) :
    List (OBDDReorderStep n) → Bool
  | [] => true
  | s :: ss => s.isValid cnf prev && obddReorderStepsValid cnf (prev ++ [s.line]) ss
/-- Valid `OBDD(∧, ∃, reorder)` refutation of `cnf` ending in `OBDD.falseConst n`. -/
structure OBDDReorderProof {n : Nat} (cnf : CNF n) where
  steps : List (OBDDReorderStep n)
  valid : obddReorderStepsValid cnf [] steps = true
  nonempty : steps ≠ []
  last_false : (steps.getLast nonempty).obdd = OBDD.falseConst n
/-- Total OBDD size (`∑ |D_k|`) of an `OBDDReorderProof`. -/
def OBDDReorderProof.totalSize {n : Nat} {cnf : CNF n} (P : OBDDReorderProof cnf) : Nat :=
  P.steps.foldl (fun acc s => acc + s.obdd.size) 0
/-- Number of proof lines in an `OBDDReorderProof`. -/
def OBDDReorderProof.lineCount {n : Nat} {cnf : CNF n} (P : OBDDReorderProof cnf) : Nat :=
  P.steps.length

/-! ### Exact Size-Preserving Embeddings & Unconditional Choice-Free Soundness -/
/-- Lift a single `OBDDConjStep` into `OBDDProjStep`. -/
def OBDDConjStep.toProj {n : Nat} : OBDDConjStep n → OBDDProjStep n
  | .axiomClause c D => .axiomClause c D
  | .conjImplies i j D => .conjImplies i j D
/-- Lift a single `OBDDProjStep` under fixed order `π` into `OBDDReorderStep`. -/
def OBDDProjStep.toReorder {n : Nat} (π : Equiv.Perm (Fin n)) :
    OBDDProjStep n → OBDDReorderStep n
  | .axiomClause c D => .axiomClause π c D
  | .conjImplies i j D => .conjImplies π i j D
  | .projImplies i v D => .projImplies π i v D
/-- Additive accumulator shift for `List.foldl` size sums. -/
theorem foldl_size_add_init {α : Type} (f : α → Nat) (xs : List α) (init : Nat) :
    xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + f x), ih (f x), Nat.add_assoc]
/-- Distributivity of `List.foldl` size sums over list append. -/
theorem foldl_size_append {α : Type} (f : α → Nat) (xs ys : List α) :
    (xs ++ ys).foldl (fun acc x => acc + f x) 0 =
      xs.foldl (fun acc x => acc + f x) 0 + ys.foldl (fun acc x => acc + f x) 0 := by
  rw [List.foldl_append, foldl_size_add_init f ys]
/-- Naturality of `List.foldl` size sums under `List.map`. -/
theorem foldl_size_map {α β : Type} (g : α → β) (f : β → Nat) (xs : List α) (init : Nat) :
    (xs.map g).foldl (fun acc y => acc + f y) init =
      xs.foldl (fun acc x => acc + f (g x)) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.foldl_cons]; exact ih _
private theorem conjStepsValid_toProj {n : Nat} (π : Equiv.Perm (Fin n)) (cnf : CNF n) :
    ∀ (ss : List (OBDDConjStep n)) (prev : List (OBDD n)),
      obddConjStepsValid π cnf prev ss = true →
      obddProjStepsValid π cnf prev (ss.map OBDDConjStep.toProj) = true
  | [], _, _ => rfl
  | s :: ss, prev, hv => by
      simp only [obddConjStepsValid, Bool.and_eq_true] at hv
      simp only [List.map_cons, obddProjStepsValid, Bool.and_eq_true]
      have h1 : s.toProj.isValid π cnf prev = true := by cases s <;> exact hv.1
      have hobdd : s.toProj.obdd = s.obdd := by cases s <;> rfl
      rw [hobdd]
      exact ⟨h1, conjStepsValid_toProj π cnf ss _ hv.2⟩
/-- Exact size-preserving embedding of `OBDDConjProof π cnf` into `OBDDProjProof π cnf`. -/
def obddConj_embeds_in_obddProj {n : Nat} {π : Equiv.Perm (Fin n)} {cnf : CNF n}
    (P : OBDDConjProof π cnf) : OBDDProjProof π cnf where
  steps := P.steps.map OBDDConjStep.toProj
  valid := conjStepsValid_toProj π cnf P.steps [] P.valid
  nonempty := by intro h; exact P.nonempty (List.map_eq_nil_iff.mp h)
  last_false := by
    rw [List.getLast_map]
    have hobdd : (P.steps.getLast P.nonempty).toProj.obdd = (P.steps.getLast P.nonempty).obdd := by
      cases P.steps.getLast P.nonempty <;> rfl
    rw [hobdd, P.last_false]
/-- `obddConj_embeds_in_obddProj` preserves exact `totalSize` and `lineCount`. -/
@[simp] theorem obddConj_embeds_in_obddProj_size {n : Nat} {π : Equiv.Perm (Fin n)} {cnf : CNF n}
    (P : OBDDConjProof π cnf) :
    (obddConj_embeds_in_obddProj P).totalSize = P.totalSize ∧
    (obddConj_embeds_in_obddProj P).lineCount = P.lineCount := by
  refine ⟨?_, List.length_map _⟩
  dsimp only [OBDDProjProof.totalSize, OBDDConjProof.totalSize, obddConj_embeds_in_obddProj]
  rw [foldl_size_map]
  congr 1; funext acc s; cases s <;> rfl
private theorem projStepsValid_toReorder {n : Nat} (π : Equiv.Perm (Fin n)) (cnf : CNF n) :
    ∀ (ss : List (OBDDProjStep n)) (prev : List (OBDD n)),
      obddProjStepsValid π cnf prev ss = true →
      obddReorderStepsValid cnf (prev.map fun D => ⟨π, D⟩) (ss.map (OBDDProjStep.toReorder π)) = true
  | [], _, _ => rfl
  | s :: ss, prev, hv => by
      simp only [obddProjStepsValid, Bool.and_eq_true] at hv
      simp only [List.map_cons, obddReorderStepsValid, Bool.and_eq_true]
      have h1 : (s.toReorder π).isValid cnf (prev.map fun D => ⟨π, D⟩) = true := by
        cases s with
        | axiomClause c D => exact hv.1
        | conjImplies i j D =>
            dsimp only [OBDDProjStep.isValid] at hv
            dsimp only [OBDDProjStep.toReorder, OBDDReorderStep.isValid]
            simp only [List.getElem?_map]
            rcases hi : prev[i]? with _ | D₁
            · rw [hi] at hv; cases hv.1
            · rcases hj : prev[j]? with _ | D₂
              · rw [hi, hj] at hv; cases hv.1
              · rw [hi, hj] at hv
                simp only [Option.map_some, (permEqBool_iff π π).mpr rfl, Bool.true_and]
                exact hv.1
        | projImplies i v D =>
            dsimp only [OBDDProjStep.isValid] at hv
            dsimp only [OBDDProjStep.toReorder, OBDDReorderStep.isValid]
            simp only [List.getElem?_map]
            rcases hi : prev[i]? with _ | D₁
            · rw [hi] at hv; cases hv.1
            · rw [hi] at hv
              simp only [Option.map_some, (permEqBool_iff π π).mpr rfl, Bool.true_and]
              exact hv.1
      have hline : (s.toReorder π).line = ⟨π, s.obdd⟩ := by cases s <;> rfl
      rw [hline, ← List.map_singleton (f := fun D => (⟨π, D⟩ : OrderedOBDD n)), ← List.map_append]
      exact ⟨h1, projStepsValid_toReorder π cnf ss _ hv.2⟩
/-- Exact size-preserving embedding of `OBDDProjProof π cnf` into `OBDDReorderProof cnf`. -/
def obddProj_embeds_in_obddReorder {n : Nat} {π : Equiv.Perm (Fin n)} {cnf : CNF n}
    (P : OBDDProjProof π cnf) : OBDDReorderProof cnf where
  steps := P.steps.map (OBDDProjStep.toReorder π)
  valid := projStepsValid_toReorder π cnf P.steps [] P.valid
  nonempty := by intro h; exact P.nonempty (List.map_eq_nil_iff.mp h)
  last_false := by
    rw [List.getLast_map]
    have hobdd : ((P.steps.getLast P.nonempty).toReorder π).obdd =
        (P.steps.getLast P.nonempty).obdd := by
      cases P.steps.getLast P.nonempty <;> rfl
    rw [hobdd, P.last_false]
/-- `obddProj_embeds_in_obddReorder` preserves exact `totalSize` and `lineCount`. -/
@[simp] theorem obddProj_embeds_in_obddReorder_size {n : Nat} {π : Equiv.Perm (Fin n)} {cnf : CNF n}
    (P : OBDDProjProof π cnf) :
    (obddProj_embeds_in_obddReorder P).totalSize = P.totalSize ∧
    (obddProj_embeds_in_obddReorder P).lineCount = P.lineCount := by
  refine ⟨?_, List.length_map _⟩
  dsimp only [OBDDReorderProof.totalSize, OBDDProjProof.totalSize, obddProj_embeds_in_obddReorder]
  rw [foldl_size_map]
  congr 1; funext acc s; cases s <;> rfl
private theorem obddReorderStep_sound_inv {n : Nat} {cnf : CNF n} {prev : List (OrderedOBDD n)}
    {s : OBDDReorderStep n} (x : Assignment n) (hx : cnf.eval x = true)
    (hprev : ∀ L ∈ prev, WellOrderedOBDD L.ord L.obdd = true ∧ evalOBDD L.obdd x = true)
    (hv : s.isValid cnf prev = true) :
    WellOrderedOBDD s.line.ord s.line.obdd = true ∧ evalOBDD s.line.obdd x = true := by
  cases s with
  | axiomClause ord c D =>
      simp only [OBDDReorderStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      obtain ⟨⟨hc, hord⟩, himp⟩ := hv
      have hc_ev : evalOBDD (clauseOBDD ord c) x = true := by
        rw [evalOBDD_clauseOBDD]; exact (CNF.eval_eq_true_iff cnf x).mp hx c hc
      exact ⟨hord, ((obddImplies_iff (wellOrdered_clauseOBDD ord c) hord).2.mp himp) x hc_ev⟩
  | conjImplies ord i j D =>
      dsimp only [OBDDReorderStep.isValid] at hv
      rcases hi : prev[i]? with _ | L₁
      · rw [hi] at hv; cases hv
      · rcases hj : prev[j]? with _ | L₂
        · rw [hi, hj] at hv; cases hv
        · rw [hi, hj] at hv
          simp only [Bool.and_eq_true] at hv
          obtain ⟨⟨⟨hp₁, hp₂⟩, hord⟩, himp⟩ := hv
          have heq₁ := (permEqBool_iff _ _).mp hp₁
          have heq₂ := (permEqBool_iff _ _).mp hp₂
          obtain ⟨hord₁, hev₁⟩ := hprev L₁ (List.mem_of_getElem? hi)
          obtain ⟨hord₂, hev₂⟩ := hprev L₂ (List.mem_of_getElem? hj)
          rw [heq₁] at hord₁; rw [heq₂] at hord₂
          exact ⟨hord, (obddImpliesPair_iff hord₁ hord₂ hord).2.mp himp x hev₁ hev₂⟩
  | projImplies ord i v D =>
      dsimp only [OBDDReorderStep.isValid] at hv
      rcases hi : prev[i]? with _ | L₁
      · rw [hi] at hv; cases hv
      · rw [hi] at hv
        simp only [Bool.and_eq_true] at hv
        obtain ⟨⟨hp₁, hord⟩, himp⟩ := hv
        have heq₁ := (permEqBool_iff _ _).mp hp₁
        obtain ⟨hord₁, hev₁⟩ := hprev L₁ (List.mem_of_getElem? hi)
        rw [heq₁] at hord₁
        have hex_ord := (obddExists_spec hord₁ v).1
        have hex_ev := evalOBDD_imp_obddExists hord₁ v hev₁
        exact ⟨hord, ((obddImplies_iff hex_ord hord).2.mp himp) x hex_ev⟩
  | reorderAdj i pos ord D =>
      dsimp only [OBDDReorderStep.isValid] at hv
      dcases hpos : pos + 1 < n
      · simp only [hpos, ↓reduceDIte] at hv
        rcases hi : prev[i]? with _ | L₁
        · rw [hi] at hv; cases hv
        · rw [hi] at hv
          simp only [Bool.and_eq_true] at hv
          obtain ⟨⟨hp, hord⟩, hequiv⟩ := hv
          have heq_ord := (permEqBool_iff _ _).mp hp
          obtain ⟨hord₁, hev₁⟩ := hprev L₁ (List.mem_of_getElem? hi)
          have hord_sw : WellOrderedOBDD (swapAdjOrder L₁.ord pos hpos) D = true :=
            heq_ord ▸ hord
          have hev_eq := (checkAdjSwapEquiv_iff pos hpos hord₁ hord_sw).mp hequiv x
          exact ⟨hord, hev_eq.symm.trans hev₁⟩
      · simp only [hpos, ↓reduceDIte] at hv; cases hv
private theorem obddReorderStepsValid_sound_inv {n : Nat} {cnf : CNF n}
    (x : Assignment n) (hx : cnf.eval x = true) :
    ∀ (steps : List (OBDDReorderStep n)) (prev : List (OrderedOBDD n)),
      (∀ L ∈ prev, WellOrderedOBDD L.ord L.obdd = true ∧ evalOBDD L.obdd x = true) →
      obddReorderStepsValid cnf prev steps = true →
      ∀ s ∈ steps, WellOrderedOBDD s.line.ord s.line.obdd = true ∧ evalOBDD s.line.obdd x = true
  | [], _, _, _, _, hs => False.elim (by cases hs)
  | s :: ss, prev, hprev, hv, s', hs' => by
      simp only [obddReorderStepsValid, Bool.and_eq_true] at hv
      have hs_inv := obddReorderStep_sound_inv x hx hprev hv.1
      rcases List.mem_cons.mp hs' with rfl | hmem
      · exact hs_inv
      · refine obddReorderStepsValid_sound_inv x hx ss (prev ++ [s.line]) (fun L hL => ?_) hv.2 s' hmem
        rcases List.mem_append.mp hL with h | h
        · exact hprev L h
        · obtain rfl := List.mem_singleton.mp h; exact hs_inv
/-- **Unconditional Soundness of `OBDD(∧, ∃, reorder)` (`100%` `[propext, Quot.sound]`):**
Every valid `OBDDReorderProof cnf` certifies `cnf.Unsatisfiable`. -/
theorem obddReorder_sound {n : Nat} {cnf : CNF n} (P : OBDDReorderProof cnf) :
    cnf.Unsatisfiable := by
  intro x
  cases hx : cnf.eval x with
  | false => rfl
  | true =>
      exfalso
      have hlast := (obddReorderStepsValid_sound_inv x hx P.steps [] (fun _ h => by cases h)
        P.valid (P.steps.getLast P.nonempty) (List.getLast_mem P.nonempty)).2
      change evalOBDD (P.steps.getLast P.nonempty).obdd x = true at hlast
      rw [P.last_false] at hlast
      cases hlast
/-- **Unconditional Soundness of `OBDD(∧, ∃)` (`100%` `[propext, Quot.sound]`):**
Every valid `OBDDProjProof π cnf` certifies `cnf.Unsatisfiable`. -/
theorem obddProj_sound {n : Nat} {π : Equiv.Perm (Fin n)} {cnf : CNF n}
    (P : OBDDProjProof π cnf) : cnf.Unsatisfiable :=
  obddReorder_sound (obddProj_embeds_in_obddReorder P)
/-- **Unconditional Soundness of `OBDD(∧)` (`100%` `[propext, Quot.sound]`):**
Every valid `OBDDConjProof π cnf` certifies `cnf.Unsatisfiable`. -/
theorem obddConj_sound {n : Nat} {π : Equiv.Perm (Fin n)} {cnf : CNF n}
    (P : OBDDConjProof π cnf) : cnf.Unsatisfiable :=
  obddProj_sound (obddConj_embeds_in_obddProj P)
/-- Canonical `CNFProofSystem` packaging of `OBDD(∧)` (under the standard variable order). -/
def obddConjCNFSystem : CNFProofSystem where
  Proof cnf := OBDDConjProof (Equiv.refl _) cnf
  size P := P.totalSize
  sound P := obddConj_sound P
/-- Canonical `CNFProofSystem` packaging of `OBDD(∧, ∃)` (under the standard variable order). -/
def obddProjCNFSystem : CNFProofSystem where
  Proof cnf := OBDDProjProof (Equiv.refl _) cnf
  size P := P.totalSize
  sound P := obddProj_sound P
/-- Canonical `CNFProofSystem` packaging of `OBDD(∧, ∃, reorder)`. -/
def obddReorderCNFSystem : CNFProofSystem where
  Proof cnf := OBDDReorderProof cnf
  size P := P.totalSize
  sound P := obddReorder_sound P
/-- Partial inverse lookup `invEmb? emb w` returning `some u` when `emb u = w`. -/
def invEmb? {m N : Nat} (emb : Fin m → Fin N) (w : Fin N) : Option (Fin m) :=
  (List.finRange m).find? fun u => decide (emb u = w)
/-- When `emb` is injective, `invEmb? emb (emb u) = some u`. -/
theorem invEmb?_eq_some_of_injective {m N : Nat} {emb : Fin m → Fin N}
    (hinj : Function.Injective emb) (u : Fin m) :
    invEmb? emb (emb u) = some u := by
  dsimp only [invEmb?]
  cases hf : (List.finRange m).find? (fun u' => decide (emb u' = emb u)) with
  | none =>
      exfalso
      have h := (List.find?_eq_none.mp hf) u (List.mem_finRange u)
      exact h (decide_eq_true rfl)
  | some u' =>
      have h := of_decide_eq_true (List.find?_some (p := fun u' => decide (emb u' = emb u)) hf)
      exact congrArg some (hinj h)
/-- Any `invEmb? emb w = some u` satisfies `emb u = w`. -/
theorem invEmb?_some_imp {m N : Nat} {emb : Fin m → Fin N} {w : Fin N} {u : Fin m}
    (h : invEmb? emb w = some u) : emb u = w :=
  of_decide_eq_true (List.find?_some (p := fun u' => decide (emb u' = w)) h)
/-- Lift an assignment `x : Assignment m` along `emb : Fin m → Fin N` with default `base : Assignment N`
outside the range of `emb`. -/
def liftAssign {m N : Nat} (emb : Fin m → Fin N) (base : Assignment N)
    (x : Assignment m) : Assignment N :=
  fun w => match invEmb? emb w with
    | some u => x u
    | none => base w
/-- On `emb u`, `liftAssign emb base x (emb u) = x u` whenever `emb` is injective. -/
@[simp] theorem liftAssign_emb {m N : Nat} {emb : Fin m → Fin N} (hinj : Function.Injective emb)
    (base : Assignment N) (x : Assignment m) (u : Fin m) :
    liftAssign emb base x (emb u) = x u := by
  dsimp only [liftAssign]
  rw [invEmb?_eq_some_of_injective hinj u]
/-- Outside the range of `emb`, `liftAssign emb base x w = base w`. -/
theorem liftAssign_of_not_range {m N : Nat} {emb : Fin m → Fin N} (base : Assignment N)
    (x : Assignment m) {w : Fin N} (hw : ∀ u : Fin m, emb u ≠ w) :
    liftAssign emb base x w = base w := by
  dsimp only [liftAssign]
  cases hf : invEmb? emb w with
  | none => rfl
  | some u => exact False.elim (hw u (invEmb?_some_imp hf))

/-! ## Section 5: `p`-Simulation of `DAGRes` & Polynomial-Size `𝔽₂` Parity / Tseitin Refutations -/
private abbrev listGet? {α : Type} (xs : List α) (i : Nat) : Option α := xs[i]?
private theorem dagStep_imp_eval {n : Nat} {cnf : CNF n} {prev : List (Clause n)}
    {s : DAGResStep n} (hv : s.isValid cnf prev = true) :
    match s with
    | .axiomClause c => c ∈ cnf
    | .weaken idx c => ∃ c₀, prev[idx]? = some c₀ ∧ ∀ x, c₀.eval x = true → c.eval x = true
    | .resolve v iL iR c =>
        ∃ cL cR, prev[iL]? = some cL ∧ prev[iR]? = some cR ∧
          (∀ x, cL.eval x = true → cR.eval x = true → c.eval x = true) ∧
          (c.any (fun lt => decide (lt.var = v)) = false →
            ∀ x b, cL.eval (Function.update x v b) = true →
              cR.eval (Function.update x v b) = true → c.eval x = true) := by
  cases s with
  | axiomClause c => exact of_decide_eq_true hv
  | weaken idx c =>
      dsimp only [DAGResStep.isValid] at hv
      rcases h : prev[idx]? with _ | c₀
      · rw [h] at hv; cases hv
      · rw [h] at hv
        refine ⟨c₀, h, fun x hx => ?_⟩
        obtain ⟨lt, hlt, hev⟩ := (Clause.eval_eq_true_iff c₀ x).mp hx
        exact (Clause.eval_eq_true_iff c x).mpr
          ⟨lt, of_decide_eq_true (List.all_eq_true.mp hv lt hlt), hev⟩
  | resolve v iL iR c =>
      dsimp only [DAGResStep.isValid] at hv
      rcases hL : prev[iL]? with _ | cL
      · rw [hL] at hv; cases hv
      · rcases hR : prev[iR]? with _ | cR
        · rw [hL, hR] at hv; cases hv
        · rw [hL, hR] at hv
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hv
          have hcore : ∀ y : Assignment n, cL.eval y = true → cR.eval y = true → c.eval y = true := by
            intro y hyL hyR
            cases hyv : y v with
            | false =>
                obtain ⟨lt, hmem, hev⟩ := (Clause.eval_eq_true_iff cL y).mp hyL
                rcases hv.1.2 lt hmem with rfl | hinc
                · simp only [Lit.eval, hyv] at hev; cases hev
                · exact (Clause.eval_eq_true_iff c y).mpr ⟨lt, hinc, hev⟩
            | true =>
                obtain ⟨lt, hmem, hev⟩ := (Clause.eval_eq_true_iff cR y).mp hyR
                rcases hv.2 lt hmem with rfl | hinc
                · simp only [Lit.eval, hyv] at hev; cases hev
                · exact (Clause.eval_eq_true_iff c y).mpr ⟨lt, hinc, hev⟩
          refine ⟨cL, cR, hL, hR, hcore, fun hnov x b hyL hyR => ?_⟩
          have hcy := hcore (Function.update x v b) hyL hyR
          obtain ⟨lt, hlt, hev⟩ := (Clause.eval_eq_true_iff c _).mp hcy
          have hne : lt.var ≠ v := by
            intro heq
            have ha : c.any (fun l => decide (l.var = v)) = true :=
              List.any_eq_true.mpr ⟨lt, hlt, decide_eq_true heq⟩
            rw [hnov] at ha; cases ha
          dsimp only [Lit.eval] at hev
          rw [Function.update_of_ne hne] at hev
          exact (Clause.eval_eq_true_iff c x).mpr ⟨lt, hlt, hev⟩
private def dagStepToProjSteps {n : Nat} (π : Equiv.Perm (Fin n)) (prevClauses : List (Clause n))
    (k : Nat) : DAGResStep n → List (OBDDProjStep n)
  | .axiomClause c =>
      [.axiomClause c (clauseOBDD π c), .conjImplies (2 * k) (2 * k) (clauseOBDD π c)]
  | .weaken idx c =>
      [.conjImplies (2 * idx + 1) (2 * idx + 1) (clauseOBDD π c),
       .conjImplies (2 * k) (2 * k) (clauseOBDD π c)]
  | .resolve v iL iR c =>
      let cL := prevClauses.getD iL []
      let cR := prevClauses.getD iR []
      if c.any (fun lt => decide (lt.var = v)) then
        [.conjImplies (2 * iL + 1) (2 * iR + 1) (clauseOBDD π c),
         .conjImplies (2 * k) (2 * k) (clauseOBDD π c)]
      else
        [.conjImplies (2 * iL + 1) (2 * iR + 1) (obddAnd π (clauseOBDD π cL) (clauseOBDD π cR)),
         .projImplies (2 * k) v (clauseOBDD π c)]
private def buildDagToProjSteps {n : Nat} (π : Equiv.Perm (Fin n)) :
    List (Clause n) → List (DAGResStep n) → List (OBDDProjStep n)
  | _, [] => []
  | prevC, s :: ss =>
      dagStepToProjSteps π prevC prevC.length s ++ buildDagToProjSteps π (prevC ++ [s.clause]) ss
/-- **Theorem 1A (`OBDD(∧, ∃)` `p`-Simulates General DAG Resolution `DAGResProof`):**
For **every** variable order `π : Equiv.Perm (Fin n)` and every `P_res : DAGResProof cnf`,
there is an explicit `OBDDProjProof π cnf` (simulating non-degenerate resolution steps via
existential projection `∃ v (D(C_L) ∧ D(C_R)) ⊨ D(C)`) of total OBDD size
`≤ 8 * P_res.size * (n + 1) ^ 2 + 1`. -/
theorem obddProj_p_simulates_dagRes {n : Nat} (π : Equiv.Perm (Fin n)) {cnf : CNF n}
    (P_res : DAGResProof cnf) :
    ∃ P : OBDDProjProof π cnf,
      P.totalSize ≤ 8 * P_res.size * (n + 1) ^ 2 + 1 ∧
      P.lineCount = 2 * P_res.size + 1 := by
  have hsim : ∀ (ss : List (DAGResStep n)) (prevC : List (Clause n)) (prevD : List (OBDD n)),
      dagStepsValid cnf prevC ss = true →
      prevD.length = 2 * prevC.length →
      (∀ idx < prevC.length, listGet? prevD (2 * idx + 1) = some (clauseOBDD π (prevC.getD idx []))) →
      let out := buildDagToProjSteps π prevC ss
      obddProjStepsValid π cnf prevD out = true ∧
      out.length = 2 * ss.length ∧
      (∀ idx < (prevC ++ ss.map DAGResStep.clause).length,
        listGet? (prevD ++ out.map OBDDProjStep.obdd) (2 * idx + 1) =
          some (clauseOBDD π ((prevC ++ ss.map DAGResStep.clause).getD idx []))) ∧
      out.foldl (fun acc st => acc + st.obdd.size) 0 ≤ ss.length * (8 * (n + 1) ^ 2) := by
    intro ss
    induction ss with
    | nil =>
        intro prevC prevD _ _ hlookup
        dsimp only [buildDagToProjSteps]
        refine ⟨rfl, rfl, ?_, Nat.zero_le _⟩
        intro idx hidx
        rw [List.map_nil, List.append_nil] at hidx ⊢
        rw [List.map_nil, List.append_nil]
        exact hlookup idx hidx
    | cons s ss ih =>
        intro prevC prevD hv hlenD hlookup
        simp only [dagStepsValid, Bool.and_eq_true] at hv
        let k := prevC.length
        let pair := dagStepToProjSteps π prevC k s
        have hsq : n + 1 ≤ (n + 1) * (n + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
        have hpair : obddProjStepsValid π cnf prevD pair = true ∧
            pair.length = 2 ∧
            listGet? (pair.map OBDDProjStep.obdd) 1 = some (clauseOBDD π s.clause) ∧
            pair.foldl (fun acc st => acc + st.obdd.size) 0 ≤ 8 * (n + 1) ^ 2 := by
          have himp := dagStep_imp_eval hv.1
          have hself_imp : ∀ c₀ : Clause n,
              obddImpliesPair π (clauseOBDD π c₀) (clauseOBDD π c₀) (clauseOBDD π c₀) = true := by
            intro c₀
            rw [(obddImpliesPair_iff (wellOrdered_clauseOBDD π c₀)
              (wellOrdered_clauseOBDD π c₀) (wellOrdered_clauseOBDD π c₀)).2]
            exact fun _ h _ => h
          cases s with
          | axiomClause c =>
              dsimp only [pair, dagStepToProjSteps, obddProjStepsValid, OBDDProjStep.isValid,
                OBDDProjStep.obdd]
              have hget2k : listGet? (prevD ++ [clauseOBDD π c]) (2 * k) = some (clauseOBDD π c) := by
                dsimp only [listGet?]; rw [List.getElem?_append_right (by omega), hlenD, Nat.sub_self]; rfl
              have hc_imp : obddImplies π (clauseOBDD π c) (clauseOBDD π c) = true := by
                rw [(obddImplies_iff (wellOrdered_clauseOBDD π c) (wellOrdered_clauseOBDD π c)).2]
                exact fun _ h => h
              refine ⟨?_, rfl, rfl, ?_⟩
              · dsimp only [listGet?] at hget2k; rw [hget2k]
                simp only [Bool.and_eq_true, decide_eq_true_eq, himp, wellOrdered_clauseOBDD,
                  hc_imp, hself_imp c, true_and, and_true]
              · simp only [List.foldl_cons, List.foldl_nil, OBDDProjStep.obdd, clauseOBDD_size,
                  Nat.pow_two]; omega
          | weaken idx c =>
              obtain ⟨c₀, hc₀_get, hc₀_imp⟩ := himp
              have hidx_lt : idx < prevC.length := (List.getElem?_eq_some_iff.mp hc₀_get).1
              have hc₀_getD : prevC.getD idx [] = c₀ := by simp [List.getD_eq_getElem?_getD, hc₀_get]
              have hd_idx : prevD[2 * idx + 1]? = some (clauseOBDD π c₀) := by
                simpa only [listGet?, hc₀_getD] using hlookup idx hidx_lt
              have hget2k : listGet? (prevD ++ [clauseOBDD π c]) (2 * k) = some (clauseOBDD π c) := by
                dsimp only [listGet?]; rw [List.getElem?_append_right (by omega), hlenD, Nat.sub_self]; rfl
              have hw_imp : obddImpliesPair π (clauseOBDD π c₀) (clauseOBDD π c₀)
                  (clauseOBDD π c) = true := by
                rw [(obddImpliesPair_iff (wellOrdered_clauseOBDD π c₀)
                  (wellOrdered_clauseOBDD π c₀) (wellOrdered_clauseOBDD π c)).2]
                intro x hx _; rw [evalOBDD_clauseOBDD] at hx ⊢; exact hc₀_imp x hx
              dsimp only [pair, dagStepToProjSteps, obddProjStepsValid, OBDDProjStep.isValid,
                OBDDProjStep.obdd]
              refine ⟨?_, rfl, rfl, ?_⟩
              · dsimp only [listGet?] at hget2k; rw [hd_idx, hget2k]
                simp only [Bool.and_eq_true, wellOrdered_clauseOBDD, hw_imp, hself_imp c,
                  true_and, and_true]
              · simp only [List.foldl_cons, List.foldl_nil, OBDDProjStep.obdd, clauseOBDD_size,
                  Nat.pow_two]; omega
          | resolve v iL iR c =>
              obtain ⟨cL, cR, hcL_get, hcR_get, hboth, hnov_imp⟩ := himp
              have hiL : iL < prevC.length := (List.getElem?_eq_some_iff.mp hcL_get).1
              have hiR : iR < prevC.length := (List.getElem?_eq_some_iff.mp hcR_get).1
              have hcL_d : prevC.getD iL [] = cL := by simp [List.getD_eq_getElem?_getD, hcL_get]
              have hcR_d : prevC.getD iR [] = cR := by simp [List.getD_eq_getElem?_getD, hcR_get]
              have hdL : prevD[2 * iL + 1]? = some (clauseOBDD π cL) := by
                simpa only [listGet?, hcL_d] using hlookup iL hiL
              have hdR : prevD[2 * iR + 1]? = some (clauseOBDD π cR) := by
                simpa only [listGet?, hcR_d] using hlookup iR hiR
              dsimp only [pair, dagStepToProjSteps]
              rw [hcL_d, hcR_d]
              dcases hv_in : c.any (fun lt => decide (lt.var = v)) = true
              · simp only [hv_in, ↓reduceIte, obddProjStepsValid, OBDDProjStep.isValid,
                  OBDDProjStep.obdd]
                have hget2k : listGet? (prevD ++ [clauseOBDD π c]) (2 * k) = some (clauseOBDD π c) := by
                  dsimp only [listGet?]; rw [List.getElem?_append_right (by omega), hlenD, Nat.sub_self]; rfl
                have hr_imp : obddImpliesPair π (clauseOBDD π cL) (clauseOBDD π cR)
                    (clauseOBDD π c) = true := by
                  rw [(obddImpliesPair_iff (wellOrdered_clauseOBDD π cL)
                    (wellOrdered_clauseOBDD π cR) (wellOrdered_clauseOBDD π c)).2]
                  intro x hxL hxR; rw [evalOBDD_clauseOBDD] at hxL hxR ⊢; exact hboth x hxL hxR
                refine ⟨?_, rfl, rfl, ?_⟩
                · dsimp only [listGet?] at hget2k; rw [hdL, hdR, hget2k]
                  simp only [Bool.and_eq_true, wellOrdered_clauseOBDD, hr_imp, hself_imp c,
                    true_and, and_true]
                · simp only [List.foldl_cons, List.foldl_nil, OBDDProjStep.obdd, clauseOBDD_size,
                    Nat.pow_two]; omega
              · have hv_f : c.any (fun lt => decide (lt.var = v)) = false :=
                  Bool.eq_false_iff.mpr hv_in
                simp only [hv_f, Bool.false_eq_true, ↓reduceIte, obddProjStepsValid,
                  OBDDProjStep.isValid, OBDDProjStep.obdd]
                let Dand := obddAnd π (clauseOBDD π cL) (clauseOBDD π cR)
                have hDand_ord := (obddAnd_spec (wellOrdered_clauseOBDD π cL)
                  (wellOrdered_clauseOBDD π cR)).1
                have hand_imp : obddImpliesPair π (clauseOBDD π cL) (clauseOBDD π cR) Dand = true := by
                  rw [(obddImpliesPair_iff (wellOrdered_clauseOBDD π cL)
                    (wellOrdered_clauseOBDD π cR) hDand_ord).2]
                  intro x hxL hxR
                  rw [(obddAnd_spec (wellOrdered_clauseOBDD π cL)
                    (wellOrdered_clauseOBDD π cR)).2.2 x, hxL, hxR]; rfl
                have hget2k : listGet? (prevD ++ [Dand]) (2 * k) = some Dand := by
                  dsimp only [listGet?]; rw [List.getElem?_append_right (by omega), hlenD, Nat.sub_self]; rfl
                have hproj_imp : obddImplies π (obddExists π v Dand) (clauseOBDD π c) = true := by
                  rw [(obddImplies_iff (obddExists_spec hDand_ord v).1
                    (wellOrdered_clauseOBDD π c)).2]
                  intro x hex
                  rw [(obddExists_spec hDand_ord v).2.2 x, Bool.or_eq_true] at hex
                  rw [evalOBDD_clauseOBDD]
                  rcases hex with hf | ht
                  · rw [(obddAnd_spec (wellOrdered_clauseOBDD π cL)
                      (wellOrdered_clauseOBDD π cR)).2.2, Bool.and_eq_true,
                      evalOBDD_clauseOBDD, evalOBDD_clauseOBDD] at hf
                    exact hnov_imp hv_f x false hf.1 hf.2
                  · rw [(obddAnd_spec (wellOrdered_clauseOBDD π cL)
                      (wellOrdered_clauseOBDD π cR)).2.2, Bool.and_eq_true,
                      evalOBDD_clauseOBDD, evalOBDD_clauseOBDD] at ht
                    exact hnov_imp hv_f x true ht.1 ht.2
                refine ⟨?_, rfl, rfl, ?_⟩
                · dsimp only [listGet?] at hget2k
                  dsimp only [Dand] at hDand_ord hand_imp hget2k hproj_imp
                  rw [hdL, hdR, hget2k]
                  simp only [Bool.and_eq_true, hDand_ord, hand_imp,
                    wellOrdered_clauseOBDD, hproj_imp, true_and, and_true]
                · have hszA : (obddAnd π (clauseOBDD π cL) (clauseOBDD π cR)).size =
                      4 * ((n + 1) * (n + 1)) := by
                    rw [(obddAnd_spec (wellOrdered_clauseOBDD π cL)
                      (wellOrdered_clauseOBDD π cR)).2.1, clauseOBDD_size, clauseOBDD_size]
                    change (n + 1) * 2 * ((n + 1) * 2) = 2 * 2 * ((n + 1) * (n + 1))
                    simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
                  simp only [List.foldl_cons, List.foldl_nil, OBDDProjStep.obdd,
                    hszA, clauseOBDD_size, Nat.pow_two]
                  omega
        have hprevD' : (prevD ++ pair.map OBDDProjStep.obdd).length =
            2 * (prevC ++ [s.clause]).length := by
          rw [List.length_append, List.length_map, hpair.2.1, List.length_append,
            List.length_singleton, hlenD]; omega
        have hlookup' : ∀ idx < (prevC ++ [s.clause]).length,
            listGet? (prevD ++ pair.map OBDDProjStep.obdd) (2 * idx + 1) =
              some (clauseOBDD π ((prevC ++ [s.clause]).getD idx [])) := by
          intro idx hidx
          rw [List.length_append, List.length_singleton] at hidx
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hidx) with hlt | rfl
          · dsimp only [listGet?]
            rw [List.getElem?_append_left (by omega)]
            simpa [listGet?, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt] using
              hlookup idx hlt
          · have hsub : 2 * prevC.length + 1 - prevD.length = 1 := by omega
            dsimp only [listGet?]
            rw [List.getElem?_append_right (by omega), hsub]
            simpa [listGet?, List.getD_eq_getElem?_getD,
              List.getElem?_append_right (Nat.le_refl _)] using hpair.2.2.1
        have hv_append : ∀ (p1 p2 : List (OBDDProjStep n)) (pd : List (OBDD n)),
            obddProjStepsValid π cnf pd p1 = true →
            obddProjStepsValid π cnf (pd ++ p1.map OBDDProjStep.obdd) p2 = true →
            obddProjStepsValid π cnf pd (p1 ++ p2) = true := by
          intro p1
          induction p1 with
          | nil => intro p2 pd _ h2; simpa using h2
          | cons a as iha =>
              intro p2 pd h1 h2
              rw [List.cons_append]
              simp only [obddProjStepsValid, Bool.and_eq_true] at h1 ⊢
              refine ⟨h1.1, iha p2 (pd ++ [a.obdd]) h1.2 ?_⟩
              simpa [List.append_assoc] using h2
        obtain ⟨hv_r, hlen_r, hl_r, hsz_r⟩ :=
          ih (prevC ++ [s.clause]) (prevD ++ pair.map OBDDProjStep.obdd) hv.2 hprevD' hlookup'
        dsimp only [buildDagToProjSteps]
        refine ⟨hv_append pair _ prevD hpair.1 hv_r, ?_, ?_, ?_⟩
        · rw [List.length_append, hpair.2.1, hlen_r, List.length_cons]; omega
        · intro idx hidx
          have h1 : prevC ++ (s :: ss).map DAGResStep.clause =
              (prevC ++ [s.clause]) ++ ss.map DAGResStep.clause := by simp [List.append_assoc]
          have h2 : prevD ++ (pair ++ buildDagToProjSteps π (prevC ++ [s.clause]) ss).map
              OBDDProjStep.obdd =
              (prevD ++ pair.map OBDDProjStep.obdd) ++
                (buildDagToProjSteps π (prevC ++ [s.clause]) ss).map OBDDProjStep.obdd := by
            simp [List.append_assoc]
          rw [h1] at hidx ⊢; rw [h2]; exact hl_r idx hidx
        · rw [foldl_size_append (fun st : OBDDProjStep n => st.obdd.size),
            List.length_cons, Nat.succ_mul, Nat.add_comm _ (8 * (n + 1) ^ 2)]
          exact Nat.add_le_add hpair.2.2.2 hsz_r
  obtain ⟨hv_all, hlen_all, hlook_all, hsz_all⟩ :=
    hsim P_res.steps [] [] P_res.valid rfl (fun _ h => False.elim (by cases h))
  let body := buildDagToProjSteps π [] P_res.steps
  have hM_pos : 0 < P_res.steps.length := P_res.one_le_size
  let lastIdx := P_res.steps.length - 1
  have hlast_lt : lastIdx < ([] ++ P_res.steps.map DAGResStep.clause).length := by
    rw [List.nil_append, List.length_map]; exact Nat.sub_lt hM_pos Nat.one_pos
  have hlast_clause : (P_res.steps.map DAGResStep.clause).getD lastIdx [] = [] := by
    have hlt_m : lastIdx < (P_res.steps.map DAGResStep.clause).length := by
      rw [List.length_map]; exact Nat.sub_lt hM_pos Nat.one_pos
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_m, List.getElem_map]
    exact (congrArg DAGResStep.clause (List.getLast_eq_getElem P_res.nonempty).symm).trans P_res.last_nil
  have hlook_last := hlook_all lastIdx hlast_lt
  dsimp only [listGet?, List.nil_append] at hlook_last
  rw [hlast_clause] at hlook_last
  let finStep : OBDDProjStep n := .conjImplies (2 * lastIdx + 1) (2 * lastIdx + 1) (OBDD.falseConst n)
  have hfin_ok : finStep.isValid π cnf (body.map OBDDProjStep.obdd) = true := by
    dsimp only [finStep, OBDDProjStep.isValid]
    rw [hlook_last]
    have hf_ord : WellOrderedOBDD π (OBDD.falseConst n) = true := by
      rw [wellOrderedOBDD_iff]; refine ⟨Nat.zero_lt_one, fun i hi => ?_⟩
      have hi0 : i = 0 := by dsimp only [OBDD.falseConst, List.length] at hi; omega
      subst hi0; rfl
    simp only [hf_ord, Bool.true_and]
    rw [(obddImpliesPair_iff (wellOrdered_clauseOBDD π []) (wellOrdered_clauseOBDD π []) hf_ord).2]
    intro x hx _; rw [evalOBDD_clauseOBDD] at hx; cases hx
  have hv_full : obddProjStepsValid π cnf [] (body ++ [finStep]) = true := by
    suffices h : ∀ (bs : List (OBDDProjStep n)) (pd : List (OBDD n)),
        obddProjStepsValid π cnf pd bs = true →
        finStep.isValid π cnf (pd ++ bs.map OBDDProjStep.obdd) = true →
        obddProjStepsValid π cnf pd (bs ++ [finStep]) = true from
      h body [] hv_all (by simpa using hfin_ok)
    intro bs
    induction bs with
    | nil => intro pd _ hf; simpa [obddProjStepsValid] using hf
    | cons b bs ihb =>
        intro pd hb hf
        rw [List.cons_append]
        simp only [obddProjStepsValid, Bool.and_eq_true] at hb ⊢
        exact ⟨hb.1, ihb (pd ++ [b.obdd]) hb.2 (by simpa [List.append_assoc] using hf)⟩
  refine ⟨{ steps := body ++ [finStep]
            valid := hv_full
            nonempty := by simp
            last_false := by simp [finStep, OBDDProjStep.obdd] }, ?_, ?_⟩
  · dsimp only [OBDDProjProof.totalSize]
    rw [foldl_size_append (fun st : OBDDProjStep n => st.obdd.size)]
    have hfin_sz : [finStep].foldl (fun acc (st : OBDDProjStep n) => acc + st.obdd.size) 0 = 1 := rfl
    rw [hfin_sz]
    have hmul : P_res.steps.length * (8 * (n + 1) ^ 2) = 8 * P_res.size * (n + 1) ^ 2 := by
      dsimp only [DAGResProof.size]
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    exact Nat.add_le_add_right (hmul ▸ hsz_all) 1
  · dsimp only [OBDDProjProof.lineCount, DAGResProof.size]
    rw [List.length_append, List.length_singleton, hlen_all]

/-! ### `𝔽₂` Parity OBDDs & Polynomial-Size Refutation of `gridTseitinCNF` -/
private def parityDFAStep {n : Nat} (π : Equiv.Perm (Fin n)) (vs : List (Fin n))
    (lvl : Fin n) (st : Fin 2) (b : Bool) : Fin 2 :=
  if xor (st.val == 1) (decide (countEq vs (π lvl) % 2 = 1) && b) then
    ⟨1, Nat.one_lt_succ_succ 0⟩
  else
    ⟨0, Nat.zero_lt_succ 1⟩
/-- Compile any linear `𝔽₂` equation `⨁_{v ∈ vs} x_v = rhs` into a `2`-state `π`-OBDD of exact
size `2 * (n + 1)` for **every** variable order `π : Equiv.Perm (Fin n)`. -/
def parityConstraintOBDD {n : Nat} (π : Equiv.Perm (Fin n)) (vs : List (Fin n))
    (rhs : Bool) : OBDD n :=
  dfaToOBDD π 2 (Nat.zero_lt_succ 1) ⟨0, Nat.zero_lt_succ 1⟩
    (fun st => (st.val == 1) == rhs) (parityDFAStep π vs)
/-- `parityConstraintOBDD π vs rhs` has exact size `(n + 1) * 2` and satisfies `WellOrderedOBDD π`. -/
theorem parityConstraintOBDD_spec {n : Nat} (π : Equiv.Perm (Fin n)) (vs : List (Fin n))
    (rhs : Bool) :
    (parityConstraintOBDD π vs rhs).size = (n + 1) * 2 ∧
    WellOrderedOBDD π (parityConstraintOBDD π vs rhs) = true ∧
    ∀ x : Assignment n, evalOBDD (parityConstraintOBDD π vs rhs) x = (xorList x vs == rhs) := by
  refine ⟨dfaToOBDD_size π 2 (Nat.zero_lt_succ 1) _ _ _,
    wellOrdered_dfaToOBDD π 2 (Nat.zero_lt_succ 1) _ _ _, fun x => ?_⟩
  dsimp only [parityConstraintOBDD]
  rw [evalOBDD_dfaToOBDD]
  have hfold : ∀ (ls : List (Fin n)) (st : Fin 2),
      ((ls.foldl (fun s lvl => parityDFAStep π vs lvl s (x (π lvl))) st).val == 1) =
        xor (st.val == 1)
          (xorList (fun lvl => decide (countEq vs (π lvl) % 2 = 1) && x (π lvl)) ls) := by
    intro ls
    induction ls with
    | nil => intro st; simp [xorList]
    | cons lvl ls ih =>
        intro st
        rw [List.foldl_cons, ih]
        have hst : ((parityDFAStep π vs lvl st (x (π lvl))).val == 1) =
            xor (st.val == 1) (decide (countEq vs (π lvl) % 2 = 1) && x (π lvl)) := by
          dsimp only [parityDFAStep]
          cases xor (st.val == 1) (decide (countEq vs (π lvl) % 2 = 1) && x (π lvl)) <;> rfl
        rw [hst, xorList]
        cases (st.val == 1) <;>
          cases (decide (countEq vs (π lvl) % 2 = 1) && x (π lvl)) <;>
          cases xorList (fun l => decide (countEq vs (π l) % 2 = 1) && x (π l)) ls <;> rfl
  rw [hfold, show ((⟨0, Nat.zero_lt_succ 1⟩ : Fin 2).val == 1) = false from rfl, Bool.false_xor]
  suffices hsum : ∀ ws : List (Fin n),
      xorList (fun lvl => decide (countEq ws (π lvl) % 2 = 1) && x (π lvl)) (List.finRange n) =
        xorList x ws by
    rw [hsum vs]
  intro ws
  induction ws with
  | nil =>
      have hzero : ∀ ls : List (Fin n),
          xorList (fun _ : Fin n => false) ls = false := by
        intro ls; induction ls with
        | nil => rfl
        | cons _ _ ihl => simp [xorList, ihl]
      simpa [countEq, xorList] using hzero (List.finRange n)
  | cons w ws ih =>
      have hflip : ∀ (ls : List (Fin n)) (hnd : ls.Nodup) (lvl₀ : Fin n) (hl : lvl₀ ∈ ls)
          (g : Fin n → Bool) (val : Bool),
          xorList (fun l => if l = lvl₀ then xor val (g l) else g l) ls =
            xor val (xorList g ls) := by
        intro ls
        induction ls with
        | nil => intro _ _ hl; cases hl
        | cons a ls ihl =>
            intro hnd lvl₀ hl g val
            obtain ⟨ha_nin, hls_nd⟩ := List.nodup_cons.mp hnd
            rcases List.mem_cons.mp hl with rfl | hmem
            · simp only [xorList, ↓reduceIte]
              have hrest : ∀ (bs : List (Fin n)), lvl₀ ∉ bs →
                  xorList (fun l => if l = lvl₀ then xor val (g l) else g l) bs =
                    xorList g bs := by
                intro bs; induction bs with
                | nil => intros; rfl
                | cons b bs ihb =>
                    intro hnin
                    have hba : b ≠ lvl₀ := fun h => hnin (h ▸ List.mem_cons_self)
                    have hbs : lvl₀ ∉ bs := fun h => hnin (List.mem_cons_of_mem _ h)
                    simp only [xorList, hba, ↓reduceIte, ihb hbs]
              rw [hrest ls ha_nin]
              cases val <;> cases g lvl₀ <;> cases xorList g ls <;> rfl
            · have hne : a ≠ lvl₀ := fun h => ha_nin (h ▸ hmem)
              simp only [xorList, hne, ↓reduceIte, ihl hls_nd lvl₀ hmem g val]
              cases val <;> cases g a <;> cases xorList g ls <;> rfl
      have hfn : (fun lvl : Fin n => decide (countEq (w :: ws) (π lvl) % 2 = 1) && x (π lvl)) =
          (fun lvl : Fin n => if lvl = π.symm w then
            xor (x w) (decide (countEq ws (π lvl) % 2 = 1) && x (π lvl))
          else decide (countEq ws (π lvl) % 2 = 1) && x (π lvl)) := by
        funext lvl
        dcases hl : lvl = π.symm w
        · subst hl
          simp only [↓reduceIte, Equiv.apply_symm_apply, countEq, ↓reduceIte]
          have hmod : decide ((1 + countEq ws w) % 2 = 1) = !decide (countEq ws w % 2 = 1) := by
            rcases Nat.mod_two_eq_zero_or_one (countEq ws w) with h0 | h1
            · simp [Nat.add_mod, h0]
            · simp [Nat.add_mod, h1]
          rw [hmod]
          cases decide (countEq ws w % 2 = 1) <;> cases x w <;> rfl
        · have hne_w : w ≠ π lvl := fun h => hl (by rw [h]; exact (Equiv.symm_apply_apply π lvl).symm)
          simp only [hl, ↓reduceIte, countEq, hne_w, Nat.zero_add]
      rw [hfn, hflip (List.finRange n) (List.nodup_finRange n) (π.symm w)
        (List.mem_finRange _) _ (x w), ih, xorList]
private def getBitRec : Nat → Nat → Bool
  | m, 0 => m % 2 == 1
  | m, j + 1 => getBitRec (m / 2) j
private theorem getBitRec_zero : ∀ j : Nat, getBitRec 0 j = false
  | 0 => rfl
  | j + 1 => getBitRec_zero j
private def setBitTrueRec : ∀ (d : Nat), Fin (2 ^ d) → Fin d → Fin (2 ^ d)
  | 0, _, j => Fin.elim0 j
  | d + 1, ⟨m, hm⟩, ⟨0, _⟩ =>
      ⟨2 * (m / 2) + 1, by
        have hlt : m < 2 ^ d * 2 := by simpa [Nat.pow_succ] using hm
        have hd : m / 2 < 2 ^ d := Nat.div_lt_of_lt_mul (by omega)
        rw [Nat.pow_succ]; omega⟩
  | d + 1, ⟨m, hm⟩, ⟨j + 1, hj⟩ =>
      let sub := setBitTrueRec d ⟨m / 2, by
        have hlt : m < 2 ^ d * 2 := by simpa [Nat.pow_succ] using hm
        exact Nat.div_lt_of_lt_mul (by omega)⟩ ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      ⟨2 * sub.val + m % 2, by
        have hs := sub.isLt; have hmod := Nat.mod_lt m Nat.two_pos
        rw [Nat.pow_succ]; omega⟩
private theorem getBitRec_setBitTrueRec :
    ∀ (d : Nat) (st : Fin (2 ^ d)) (j : Fin d) (k : Nat),
      getBitRec (setBitTrueRec d st j).val k =
        if k = j.val then true else getBitRec st.val k
  | 0, _, j, _ => Fin.elim0 j
  | d + 1, ⟨m, hm⟩, ⟨0, _⟩, 0 => by
      dsimp only [setBitTrueRec, getBitRec]
      have hmod : (2 * (m / 2) + 1) % 2 = 1 := by omega
      simp [hmod]
  | d + 1, ⟨m, hm⟩, ⟨0, _⟩, k + 1 => by
      dsimp only [setBitTrueRec, getBitRec]
      have hdiv : (2 * (m / 2) + 1) / 2 = m / 2 := by omega
      simp [hdiv]
  | d + 1, ⟨m, hm⟩, ⟨j + 1, hj⟩, 0 => by
      dsimp only [setBitTrueRec, getBitRec]
      let m2 : Fin (2 ^ d) := ⟨m / 2, by
        have hlt : m < 2 ^ d * 2 := by simpa [Nat.pow_succ] using hm
        exact Nat.div_lt_of_lt_mul (by omega)⟩
      let j0 : Fin d := ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      have hmod : (2 * (setBitTrueRec d m2 j0).val + m % 2) % 2 = m % 2 := by omega
      change ((2 * (setBitTrueRec d m2 j0).val + m % 2) % 2 == 1) = _
      simp [hmod]
  | d + 1, ⟨m, hm⟩, ⟨j + 1, hj⟩, k + 1 => by
      dsimp only [setBitTrueRec, getBitRec]
      let m2 : Fin (2 ^ d) := ⟨m / 2, by
        have hlt : m < 2 ^ d * 2 := by simpa [Nat.pow_succ] using hm
        exact Nat.div_lt_of_lt_mul (by omega)⟩
      let j0 : Fin d := ⟨j, Nat.lt_of_succ_lt_succ hj⟩
      have hdiv : (2 * (setBitTrueRec d m2 j0).val + m % 2) / 2 =
          (setBitTrueRec d m2 j0).val := by omega
      change getBitRec ((2 * (setBitTrueRec d m2 j0).val + m % 2) / 2) k = _
      rw [hdiv, getBitRec_setBitTrueRec d m2 j0 k]
      dcases hkj : k = j <;> simp [m2, j0, hkj]
private def subMaskDFAStep {n : Nat} (π : Equiv.Perm (Fin n)) (vs : List (Fin n))
    (lvl : Fin n) (st : Fin (2 ^ vs.length)) (b : Bool) : Fin (2 ^ vs.length) :=
  if b then
    match invEmb? (fun j : Fin vs.length => vs[j]) (π lvl) with
    | some j => setBitTrueRec vs.length st j
    | none => st
  else
    st
private def subAssign {n : Nat} (vs : List (Fin n)) (st : Fin (2 ^ vs.length)) : Assignment n :=
  liftAssign (fun j : Fin vs.length => vs[j]) (fun _ => false) (fun j => getBitRec st.val j.val)
private def subMaskOBDD {n : Nat} (π : Equiv.Perm (Fin n)) (vs : List (Fin n))
    (accept : Fin (2 ^ vs.length) → Bool) : OBDD n :=
  dfaToOBDD π (2 ^ vs.length) (Nat.two_pow_pos vs.length)
    ⟨0, Nat.two_pow_pos vs.length⟩ accept (subMaskDFAStep π vs)
private theorem subMaskOBDD_eval_clause {n : Nat} (π : Equiv.Perm (Fin n))
    (vs : List (Fin n)) (hnd : vs.Nodup) (accept : Assignment n → Bool)
    (hdep : ∀ x₁ x₂ : Assignment n, (∀ v ∈ vs, x₁ v = x₂ v) → accept x₁ = accept x₂)
    (x : Assignment n) :
    evalOBDD (subMaskOBDD π vs (fun st => accept (subAssign vs st))) x = accept x := by
  have hinj : Function.Injective (fun j : Fin vs.length => vs[j]) := by
    intro j₁ j₂ heq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)
  dsimp only [subMaskOBDD]
  rw [evalOBDD_dfaToOBDD]
  have hfold : ∀ (ls : List (Fin n)) (st : Fin (2 ^ vs.length)) (j : Fin vs.length),
      getBitRec (ls.foldl (fun s lvl => subMaskDFAStep π vs lvl s (x (π lvl))) st).val j.val =
        (getBitRec st.val j.val || (ls.any (fun lvl => decide (π lvl = vs[j])) && x (vs[j]))) := by
    intro ls
    induction ls with
    | nil => intro st j; simp
    | cons lvl ls ih =>
        intro st j
        rw [List.foldl_cons, ih]
        have hstep : getBitRec (subMaskDFAStep π vs lvl st (x (π lvl))).val j.val =
            (getBitRec st.val j.val || (decide (π lvl = vs[j]) && x (π lvl))) := by
          dsimp only [subMaskDFAStep]
          cases hxb : x (π lvl) with
          | false => simp
          | true =>
              simp only [↓reduceIte, Bool.and_true]
              cases hinv : invEmb? (fun i : Fin vs.length => vs[i]) (π lvl) with
              | some j' =>
                  have heq_v : vs[j'] = π lvl := invEmb?_some_imp hinv
                  rw [getBitRec_setBitTrueRec]
                  dcases hjj : j.val = j'.val
                  · have hj_eq : j = j' := Fin.ext hjj
                    subst hj_eq; simp [heq_v]
                  · have hne_v : π lvl ≠ vs[j.val] := fun h =>
                      hjj (congrArg Fin.val (hinj (h.symm.trans heq_v.symm)))
                    simp [hjj, hne_v]
              | none =>
                  have hne_v : π lvl ≠ vs[j.val] := fun h => by
                    have h' : π lvl = vs[j] := h
                    rw [h', invEmb?_eq_some_of_injective hinj j] at hinv; cases hinv
                  simp [hne_v]
        have hx_eq : (decide (π lvl = vs[j]) && x (π lvl)) =
            (decide (π lvl = vs[j]) && x (vs[j])) := by
          dcases h : π lvl = vs[j]
          · rw [h, decide_eq_true rfl]
          · rw [decide_eq_false h, Bool.false_and, Bool.false_and]
        rw [hstep, hx_eq, List.any_cons]
        cases getBitRec st.val j.val <;> cases decide (π lvl = vs[j]) <;>
          cases ls.any (fun l => decide (π l = vs[j])) <;> cases x (vs[j]) <;> rfl
  apply hdep
  intro v hv
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
  let j : Fin vs.length := ⟨k, hk⟩
  change subAssign vs _ (vs[j]) = x (vs[j])
  dsimp only [subAssign]
  rw [liftAssign_emb hinj, hfold (List.finRange n) _ j, getBitRec_zero, Bool.false_or]
  have hany : (List.finRange n).any (fun lvl => decide (π lvl = vs[j])) = true :=
    List.any_eq_true.mpr ⟨π.symm (vs[j]), List.mem_finRange _, decide_eq_true (π.apply_symm_apply _)⟩
  rw [hany, Bool.true_and]
private theorem parityClausesAux_length_le {n : Nat} :
    ∀ (vs : List (Fin n)) (rhs : Bool), (parityClausesAux vs rhs).length ≤ 2 ^ vs.length
  | [], rhs => by cases rhs <;> simp [parityClausesAux]
  | v :: vs, rhs => by
      simp only [parityClausesAux, List.length_append, List.length_map, List.length_cons,
        Nat.pow_succ]
      have h1 := parityClausesAux_length_le vs (!rhs)
      have h2 := parityClausesAux_length_le vs rhs
      omega
private theorem parityClausesAux_vars_subset {n : Nat} :
    ∀ (vs : List (Fin n)) (rhs : Bool) {c : Clause n},
      c ∈ parityClausesAux vs rhs → ∀ lt ∈ c, lt.var ∈ vs
  | [], rhs, c, hc, lt, hlt => by
      cases rhs <;> simp [parityClausesAux] at hc
      subst hc; cases hlt
  | v :: vs, rhs, c, hc, lt, hlt => by
      simp only [parityClausesAux, List.mem_append, List.mem_map] at hc
      rcases hc with ⟨c', hc', rfl⟩ | ⟨c', hc', rfl⟩
      · rcases List.mem_cons.mp hlt with rfl | hmem
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (parityClausesAux_vars_subset vs _ hc' lt hmem)
      · rcases List.mem_cons.mp hlt with rfl | hmem
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (parityClausesAux_vars_subset vs _ hc' lt hmem)
/-- **Polynomial-Size `OBDD(∧)` Refutation of Bounded-Degree Tseitin Formulas:**
For every odd-charged `TseitinGraph` `G` of maximum degree `≤ d` and **every** variable order
`π : Equiv.Perm (Fin G.numE)`, `tseitinCNF G charge` has a valid `OBDDConjProof π` of total
OBDD size `≤ G.numV * (2 ^ d * (2 ^ d + 3) + 6) * (G.numE + 1) + 1`. -/
theorem tseitin_obddConj_poly_refutation (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (hodd : totalCharge G charge = true) (d : Nat)
    (hdeg : ∀ v : Fin G.numV, (incEdges G v).length ≤ d)
    (π : Equiv.Perm (Fin G.numE)) :
    ∃ P : OBDDConjProof π (tseitinCNF G charge),
      P.totalSize ≤ G.numV * (2 ^ d * (2 ^ d + 3) + 6) * (G.numE + 1) + 1 := by
  let cnf := tseitinCNF G charge
  have hex_c₀ : (1 ≤ G.numV) ∧ ∃ c₀, c₀ ∈ cnf := by
    have hex_v : ∃ v ∈ List.finRange G.numV, charge v = true := by
      cases hf : (List.finRange G.numV).find? charge with
      | some v => exact ⟨v, List.mem_of_find?_eq_some hf, List.find?_some hf⟩
      | none =>
          exfalso
          have hall : ∀ v ∈ List.finRange G.numV, charge v = false := fun v hv =>
            Bool.eq_false_iff.mpr fun ht => List.find?_eq_none.mp hf v hv ht
          have hzero : ∀ ls : List (Fin G.numV), (∀ v ∈ ls, charge v = false) →
              xorList charge ls = false := by
            intro ls; induction ls with
            | nil => intros; rfl
            | cons a as ih =>
                intro ha; simp [xorList, ha a List.mem_cons_self,
                  ih (fun b hb => ha b (List.mem_cons_of_mem _ hb))]
          have hf0 := hzero (List.finRange G.numV) hall
          dsimp only [totalCharge] at hodd
          rw [hf0] at hodd; cases hodd
    obtain ⟨v₀, hv₀, hch₀⟩ := hex_v
    have hsum_pos : ∀ xs : List (Fin G.numE),
        0 < (parityClausesAux xs false).length + (parityClausesAux xs true).length := by
      intro xs; induction xs with
      | nil => simp [parityClausesAux]
      | cons _ xs ihx =>
          simp only [parityClausesAux, Bool.not_false, Bool.not_true,
            List.length_append, List.length_map]
          omega
    have hne_p : ∀ ws : List (Fin G.numE), parityClausesAux ws true ≠ [] := by
      intro ws; cases ws with
      | nil => simp [parityClausesAux]
      | cons w ws =>
          intro hnil
          have h0 : (parityClausesAux (w :: ws) true).length = 0 := by rw [hnil]; rfl
          simp only [parityClausesAux, Bool.not_true, List.length_append, List.length_map] at h0
          have hp := hsum_pos ws; omega
    cases hp : parityClausesAux (incEdges G v₀) true with
    | nil => exact False.elim (hne_p _ hp)
    | cons c₀ _ =>
        refine ⟨Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) v₀.isLt), c₀, ?_⟩
        dsimp only [cnf, tseitinCNF]; rw [List.mem_flatMap]
        exact ⟨v₀, hv₀, by rw [hch₀, hp]; exact List.mem_cons_self⟩
  obtain ⟨hV_pos, c₀, hc₀⟩ := hex_c₀
  have hconj_app : ∀ (s₁ s₂ : List (OBDDConjStep G.numE)) (pd : List (OBDD G.numE)),
      obddConjStepsValid π cnf pd s₁ = true →
      obddConjStepsValid π cnf (pd ++ s₁.map OBDDConjStep.obdd) s₂ = true →
      obddConjStepsValid π cnf pd (s₁ ++ s₂) = true := by
    intro s₁; induction s₁ with
    | nil => intro s₂ pd _ h2; simpa using h2
    | cons a as iha =>
        intro s₂ pd h1 h2
        rw [List.cons_append]
        simp only [obddConjStepsValid, Bool.and_eq_true] at h1 ⊢
        exact ⟨h1.1, iha s₂ (pd ++ [a.obdd]) h1.2 (by simpa [List.append_assoc] using h2)⟩
  have hvert : ∀ (v : Fin G.numV) (prev : List (OBDD G.numE)),
      ∃ (ext : List (OBDDConjStep G.numE)),
        ext ≠ [] ∧
        obddConjStepsValid π cnf prev ext = true ∧
        (prev ++ ext.map OBDDConjStep.obdd).getLast? =
          some (parityConstraintOBDD π (incEdges G v) (charge v)) ∧
        ext.foldl (fun acc s => acc + s.obdd.size) 0 ≤
          (2 ^ d * (2 ^ d + 3) + 2) * (G.numE + 1) := by
    intro v prev
    let vs := incEdges G v
    have hvs_nd : vs.Nodup := (List.nodup_finRange G.numE).filter _
    have hpow_le : 2 ^ vs.length ≤ 2 ^ d := Nat.pow_le_pow_right Nat.two_pos (hdeg v)
    let cs := parityClausesAux vs (charge v)
    have hcs_mem : ∀ c ∈ cs, c ∈ cnf ∧ ∀ lt ∈ c, lt.var ∈ vs := fun c hc =>
      ⟨by dsimp only [cnf, tseitinCNF]; rw [List.mem_flatMap]; exact ⟨v, List.mem_finRange v, hc⟩,
       parityClausesAux_vars_subset vs (charge v) hc⟩
    let D0 := subMaskOBDD π vs (fun _ => true)
    have hD0_ord : WellOrderedOBDD π D0 = true :=
      wellOrdered_dfaToOBDD π _ (Nat.two_pow_pos _) _ _ _
    let s0 : OBDDConjStep G.numE := .axiomClause c₀ D0
    have hs0_ok : s0.isValid π cnf prev = true := by
      simp only [s0, OBDDConjStep.isValid, Bool.and_eq_true, decide_eq_true_eq, hc₀, hD0_ord, true_and]
      rw [(obddImplies_iff (wellOrdered_clauseOBDD π c₀) hD0_ord).2]
      exact fun x _ => subMaskOBDD_eval_clause π vs hvs_nd (fun _ => true) (fun _ _ _ => rfl) x
    have hce_eq : ∀ (c : Clause G.numE), (∀ lt ∈ c, lt.var ∈ vs) →
        ∀ x₁ x₂ : Assignment G.numE, (∀ w ∈ vs, x₁ w = x₂ w) → c.eval x₁ = c.eval x₂ := by
      intro c; induction c with
      | nil => intros; rfl
      | cons lt lts ihl =>
          intro hc_v x₁ x₂ hw
          simp only [Clause.eval_cons, Lit.eval, hw lt.var (hc_v lt List.mem_cons_self),
            ihl (fun l hl => hc_v l (List.mem_cons_of_mem _ hl)) x₁ x₂ hw]
    have hfold_cs : ∀ (rem : CNF G.numE) (curPrev : List (OBDD G.numE))
        (accP : Assignment G.numE → Bool),
        (∀ c ∈ rem, c ∈ cnf ∧ ∀ lt ∈ c, lt.var ∈ vs) →
        (∀ x₁ x₂ : Assignment G.numE, (∀ w ∈ vs, x₁ w = x₂ w) → accP x₁ = accP x₂) →
        curPrev.getLast? = some (subMaskOBDD π vs (fun st => accP (subAssign vs st))) →
        ∃ (extC : List (OBDDConjStep G.numE)),
          obddConjStepsValid π cnf curPrev extC = true ∧
          (curPrev ++ extC.map OBDDConjStep.obdd).getLast? =
            some (subMaskOBDD π vs (fun st =>
              (accP (subAssign vs st) && rem.eval (subAssign vs st)))) ∧
          extC.foldl (fun acc s => acc + s.obdd.size) 0 ≤
            rem.length * ((2 ^ d + 2) * (G.numE + 1)) := by
      intro rem; induction rem with
      | nil =>
          intro curPrev accP _ _ hlast
          refine ⟨[], rfl, ?_, Nat.zero_le _⟩
          have heq : (fun st => accP (subAssign vs st) && CNF.eval [] (subAssign vs st)) =
              (fun st => accP (subAssign vs st)) := by funext st; simp [CNF.eval]
          simpa [heq] using hlast
      | cons c rest ih =>
          intro curPrev accP hrem hdep hlast
          obtain ⟨hc_in, hc_vars⟩ := hrem c List.mem_cons_self
          have hne_p : curPrev ≠ [] := by intro h; rw [h] at hlast; cases hlast
          have hp_idx : curPrev[curPrev.length - 1]? =
              some (subMaskOBDD π vs (fun st => accP (subAssign vs st))) := by
            rw [List.getElem?_eq_getElem (by have := List.length_pos_of_ne_nil hne_p; omega),
              ← List.getLast_eq_getElem hne_p]
            simpa [List.getLast?_eq_getLast_of_ne_nil hne_p] using hlast
          let accP' : Assignment G.numE → Bool := fun x => accP x && c.eval x
          have hdep' : ∀ x₁ x₂ : Assignment G.numE, (∀ w ∈ vs, x₁ w = x₂ w) → accP' x₁ = accP' x₂ :=
            fun x₁ x₂ hw => by dsimp only [accP']; rw [hdep x₁ x₂ hw, hce_eq c hc_vars x₁ x₂ hw]
          let Dprev := subMaskOBDD π vs (fun st => accP (subAssign vs st))
          let Dnext := subMaskOBDD π vs (fun st => accP' (subAssign vs st))
          have hDp_ord : WellOrderedOBDD π Dprev = true :=
            wellOrdered_dfaToOBDD π _ (Nat.two_pow_pos _) _ _ _
          have hDn_ord : WellOrderedOBDD π Dnext = true :=
            wellOrdered_dfaToOBDD π _ (Nat.two_pow_pos _) _ _ _
          let sa : OBDDConjStep G.numE := .axiomClause c (clauseOBDD π c)
          let sb : OBDDConjStep G.numE := .conjImplies (curPrev.length - 1) curPrev.length Dnext
          have hsa_ok : sa.isValid π cnf curPrev = true := by
            simp only [sa, OBDDConjStep.isValid, Bool.and_eq_true, decide_eq_true_eq,
              hc_in, wellOrdered_clauseOBDD, true_and]
            rw [(obddImplies_iff (wellOrdered_clauseOBDD π c) (wellOrdered_clauseOBDD π c)).2]
            exact fun _ h => h
          have hsb_ok : sb.isValid π cnf (curPrev ++ [clauseOBDD π c]) = true := by
            have h1 : listGet? (curPrev ++ [clauseOBDD π c]) (curPrev.length - 1) = some Dprev := by
              dsimp only [listGet?]
              rw [List.getElem?_append_left (by have := List.length_pos_of_ne_nil hne_p; omega), hp_idx]
            have h2 : listGet? (curPrev ++ [clauseOBDD π c]) curPrev.length = some (clauseOBDD π c) := by
              dsimp only [listGet?]; rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
            dsimp only [sb, OBDDConjStep.isValid]
            dsimp only [listGet?] at h1 h2
            rw [h1, h2]
            simp only [hDn_ord, Bool.true_and]
            rw [(obddImpliesPair_iff hDp_ord (wellOrdered_clauseOBDD π c) hDn_ord).2]
            intro x hx1 hx2
            rw [subMaskOBDD_eval_clause π vs hvs_nd accP hdep x] at hx1
            rw [evalOBDD_clauseOBDD] at hx2
            rw [subMaskOBDD_eval_clause π vs hvs_nd accP' hdep' x]
            dsimp only [accP']; rw [hx1, hx2]; rfl
          let curPrev2 := curPrev ++ [clauseOBDD π c, Dnext]
          obtain ⟨extR, hvR, hlR, hszR⟩ := ih curPrev2 accP'
            (fun c' hc' => hrem c' (List.mem_cons_of_mem _ hc')) hdep' (by simp [curPrev2, Dnext])
          refine ⟨sa :: sb :: extR, ?_, ?_, ?_⟩
          · simp only [obddConjStepsValid, Bool.and_eq_true]
            refine ⟨hsa_ok, ?_⟩
            dsimp only [sa, OBDDConjStep.obdd]
            exact ⟨hsb_ok, by simpa [curPrev2, sb, OBDDConjStep.obdd, List.append_assoc] using hvR⟩
          · have heq_fn : (fun st => accP' (subAssign vs st) && CNF.eval rest (subAssign vs st)) =
                (fun st => accP (subAssign vs st) && CNF.eval (c :: rest) (subAssign vs st)) := by
              funext st; dsimp only [accP', CNF.eval, List.all_cons]; rw [Bool.and_assoc]
            rw [← heq_fn]
            simpa [curPrev2, sa, sb, OBDDConjStep.obdd, List.append_assoc] using hlR
          · simp only [List.foldl_cons, Nat.zero_add]
            rw [foldl_size_add_init (fun st : OBDDConjStep G.numE => st.obdd.size) extR
              (sa.obdd.size + sb.obdd.size), List.length_cons, Nat.succ_mul,
              Nat.add_comm _ ((2 ^ d + 2) * (G.numE + 1))]
            have hstep_sz : sa.obdd.size + sb.obdd.size ≤ (2 ^ d + 2) * (G.numE + 1) := by
              dsimp only [sa, sb, OBDDConjStep.obdd, Dnext, subMaskOBDD]
              rw [clauseOBDD_size, dfaToOBDD_size]
              have hm := Nat.mul_le_mul_left (G.numE + 1) hpow_le
              have hc_eq : (G.numE + 1) * 2 + (G.numE + 1) * 2 ^ d =
                  (2 ^ d + 2) * (G.numE + 1) := by
                rw [← Nat.mul_add, Nat.add_comm 2 (2 ^ d), Nat.mul_comm]
              omega
            exact Nat.add_le_add hstep_sz hszR
    obtain ⟨extC, hvC, hlC, hszC⟩ := hfold_cs cs (prev ++ [D0]) (fun _ => true) hcs_mem
      (fun _ _ _ => rfl) (by simp [D0])
    let midPrev := prev ++ [D0] ++ extC.map OBDDConjStep.obdd
    let Dcs := subMaskOBDD π vs (fun st => true && cs.eval (subAssign vs st))
    have hne_mid : midPrev ≠ [] := by simp [midPrev]
    have hidx_cs : midPrev[midPrev.length - 1]? = some Dcs := by
      rw [List.getElem?_eq_getElem (by have := List.length_pos_of_ne_nil hne_mid; omega),
        ← List.getLast_eq_getElem hne_mid]
      change midPrev.getLast? = some Dcs at hlC
      rw [List.getLast?_eq_getLast_of_ne_nil hne_mid] at hlC
      exact hlC
    let Dpar := parityConstraintOBDD π vs (charge v)
    have hDcs_ord : WellOrderedOBDD π Dcs = true :=
      wellOrdered_dfaToOBDD π _ (Nat.two_pow_pos _) _ _ _
    have hDpar_spec := parityConstraintOBDD_spec π vs (charge v)
    let spar : OBDDConjStep G.numE := .conjImplies (midPrev.length - 1) (midPrev.length - 1) Dpar
    have hdep_cs : ∀ x₁ x₂ : Assignment G.numE, (∀ w ∈ vs, x₁ w = x₂ w) →
        (true && cs.eval x₁) = (true && cs.eval x₂) := by
      intro x₁ x₂ hw
      simp only [Bool.true_and, cs, parityClausesAux_eval]
      have hxor_eq : ∀ ws : List (Fin G.numE), (∀ w ∈ ws, x₁ w = x₂ w) → xorList x₁ ws = xorList x₂ ws := by
        intro ws; induction ws with
        | nil => intros; rfl
        | cons a as iha =>
            intro ha; simp [xorList, ha a List.mem_cons_self,
              iha (fun b hb => ha b (List.mem_cons_of_mem _ hb))]
      rw [hxor_eq vs hw]
    have hspar_ok : spar.isValid π cnf midPrev = true := by
      dsimp only [spar, Dpar, OBDDConjStep.isValid]
      rw [hidx_cs]
      simp only [hDpar_spec.2.1, Bool.true_and]
      rw [(obddImpliesPair_iff hDcs_ord hDcs_ord hDpar_spec.2.1).2]
      intro x hx _
      rw [subMaskOBDD_eval_clause π vs hvs_nd (fun y => true && cs.eval y) hdep_cs x,
        Bool.true_and, parityClausesAux_eval] at hx
      rw [hDpar_spec.2.2 x]; exact hx
    refine ⟨s0 :: (extC ++ [spar]), List.cons_ne_nil _ _, ?_, ?_, ?_⟩
    · simp only [obddConjStepsValid, Bool.and_eq_true]
      refine ⟨hs0_ok, ?_⟩
      dsimp only [s0, OBDDConjStep.obdd]
      exact hconj_app extC [spar] (prev ++ [D0]) hvC
        (by simp [obddConjStepsValid, midPrev, List.append_assoc] at hspar_ok ⊢; exact hspar_ok)
    · rw [List.map_cons, List.map_append, List.map_singleton, ← List.cons_append,
        ← List.append_assoc, List.getLast?_concat]
      rfl
    · simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_size_add_init (fun st : OBDDConjStep G.numE => st.obdd.size) (extC ++ [spar]) s0.obdd.size,
        foldl_size_append (fun st : OBDDConjStep G.numE => st.obdd.size)]
      have hs0_sz : s0.obdd.size ≤ 2 ^ d * (G.numE + 1) := by
        dsimp only [s0, OBDDConjStep.obdd, D0, subMaskOBDD]; rw [dfaToOBDD_size]
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_right (G.numE + 1) hpow_le
      have hsp_sz : [spar].foldl (fun acc (st : OBDDConjStep G.numE) => acc + st.obdd.size) 0 =
          2 * (G.numE + 1) := by
        simp [spar, OBDDConjStep.obdd, Dpar, hDpar_spec.1, Nat.mul_comm]
      have hcs_len : cs.length ≤ 2 ^ d := Nat.le_trans (parityClausesAux_length_le vs _) hpow_le
      have hmul_cs : extC.foldl (fun acc s => acc + s.obdd.size) 0 ≤
          2 ^ d * ((2 ^ d + 2) * (G.numE + 1)) :=
        Nat.le_trans hszC (Nat.mul_le_mul_right _ hcs_len)
      rw [hsp_sz]
      have hlin : 2 ^ d * (G.numE + 1) + (2 ^ d * ((2 ^ d + 2) * (G.numE + 1)) + 2 * (G.numE + 1)) =
          (2 ^ d * (2 ^ d + 3) + 2) * (G.numE + 1) := by
        rw [← Nat.mul_assoc, ← Nat.add_assoc, ← Nat.add_mul, ← Nat.add_mul]
        congr 1; rw [Nat.mul_add, Nat.mul_add]; omega
      exact hlin ▸ Nat.add_le_add hs0_sz (Nat.add_le_add_right hmul_cs _)
  let accPar (accV : List (Fin G.numV)) : OBDD G.numE :=
    parityConstraintOBDD π (accV.flatMap (incEdges G)) (xorList charge accV)
  have hxor_app : ∀ {α : Type} (f : α → Bool) (xs ys : List α),
      xorList f (xs ++ ys) = xor (xorList f xs) (xorList f ys) := by
    intro α f xs ys; induction xs with
    | nil => simp [xorList]
    | cons a as iha =>
        simp only [List.cons_append, xorList, iha]
        cases f a <;> cases xorList f as <;> cases xorList f ys <;> rfl
  let sInit : OBDDConjStep G.numE := .axiomClause c₀ (accPar [])
  have hsInit_ok : sInit.isValid π cnf [] = true := by
    have hsp := parityConstraintOBDD_spec π ([] : List (Fin G.numE)) false
    simp only [sInit, accPar, List.flatMap_nil, xorList, OBDDConjStep.isValid, Bool.and_eq_true,
      decide_eq_true_eq, hc₀, hsp.2.1, true_and]
    rw [(obddImplies_iff (wellOrdered_clauseOBDD π c₀) hsp.2.1).2]
    intro x _; rw [hsp.2.2 x]; rfl
  have hchain : ∀ (remV accV : List (Fin G.numV)) (curPrev : List (OBDD G.numE)),
      curPrev.getLast? = some (accPar accV) →
      ∃ (extAll : List (OBDDConjStep G.numE)),
        obddConjStepsValid π cnf curPrev extAll = true ∧
        (curPrev ++ extAll.map OBDDConjStep.obdd).getLast? = some (accPar (accV ++ remV)) ∧
        extAll.foldl (fun acc s => acc + s.obdd.size) 0 ≤
          remV.length * ((2 ^ d * (2 ^ d + 3) + 4) * (G.numE + 1)) := by
    intro remV; induction remV with
    | nil => intro accV curPrev hlast; refine ⟨[], rfl, by simpa using hlast, Nat.zero_le _⟩
    | cons v remV ihr =>
        intro accV curPrev hlast
        have hne_c : curPrev ≠ [] := by intro h; rw [h] at hlast; cases hlast
        have hidx1 : curPrev[curPrev.length - 1]? = some (accPar accV) := by
          rw [List.getElem?_eq_getElem (by have := List.length_pos_of_ne_nil hne_c; omega),
            ← List.getLast_eq_getElem hne_c]
          simpa [List.getLast?_eq_getLast_of_ne_nil hne_c] using hlast
        obtain ⟨extV, hneV, hvV, hlV, hszV⟩ := hvert v curPrev
        let midP := curPrev ++ extV.map OBDDConjStep.obdd
        have hne_m : midP ≠ [] := by
          intro h; exact hneV (List.map_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).2)
        have hm_idx1 : midP[curPrev.length - 1]? = some (accPar accV) := by
          dsimp only [midP]
          rw [List.getElem?_append_left (by have := List.length_pos_of_ne_nil hne_c; omega), hidx1]
        have hm_idx2 : midP[midP.length - 1]? =
            some (parityConstraintOBDD π (incEdges G v) (charge v)) := by
          rw [List.getElem?_eq_getElem (by have := List.length_pos_of_ne_nil hne_m; omega),
            ← List.getLast_eq_getElem hne_m]
          simpa [midP, List.getLast?_eq_getLast_of_ne_nil hne_m] using hlV
        let sadd : OBDDConjStep G.numE := .conjImplies (curPrev.length - 1) (midP.length - 1)
          (accPar (accV ++ [v]))
        have hsadd_ok : sadd.isValid π cnf midP = true := by
          have sp1 := parityConstraintOBDD_spec π (accV.flatMap (incEdges G)) (xorList charge accV)
          have sp2 := parityConstraintOBDD_spec π (incEdges G v) (charge v)
          have sp3 := parityConstraintOBDD_spec π ((accV ++ [v]).flatMap (incEdges G))
            (xorList charge (accV ++ [v]))
          dsimp only [sadd, OBDDConjStep.isValid]
          rw [hm_idx1, hm_idx2]
          simp only [accPar, sp3.2.1, Bool.true_and]
          rw [(obddImpliesPair_iff sp1.2.1 sp2.2.1 sp3.2.1).2]
          intro x hx1 hx2
          rw [sp1.2.2 x] at hx1; rw [sp2.2.2 x] at hx2; rw [sp3.2.2 x]
          rw [List.flatMap_append, List.flatMap_singleton, hxor_app, hxor_app, xorList, xorList,
            Bool.xor_false]
          have h1 : xorList x (accV.flatMap (incEdges G)) = xorList charge accV := beq_iff_eq.mp hx1
          have h2 : xorList x (incEdges G v) = charge v := beq_iff_eq.mp hx2
          rw [h1, h2]; simp
        obtain ⟨extR, hvR, hlR, hszR⟩ := ihr (accV ++ [v]) (midP ++ [accPar (accV ++ [v])]) (by simp)
        refine ⟨extV ++ [sadd] ++ extR, ?_, ?_, ?_⟩
        · refine hconj_app (extV ++ [sadd]) extR curPrev ?_ ?_
          · exact hconj_app extV [sadd] curPrev hvV (by simp [obddConjStepsValid, midP, hsadd_ok])
          · simpa [midP, sadd, OBDDConjStep.obdd, List.append_assoc] using hvR
        · simpa [midP, sadd, OBDDConjStep.obdd, List.append_assoc] using hlR
        · rw [foldl_size_append (fun st : OBDDConjStep G.numE => st.obdd.size),
            foldl_size_append (fun st : OBDDConjStep G.numE => st.obdd.size),
            List.length_cons, Nat.succ_mul, Nat.add_comm _ ((2 ^ d * (2 ^ d + 3) + 4) * (G.numE + 1))]
          have hsadd_sz : [sadd].foldl (fun acc (st : OBDDConjStep G.numE) => acc + st.obdd.size) 0 =
              2 * (G.numE + 1) := by
            simp [sadd, OBDDConjStep.obdd, accPar, (parityConstraintOBDD_spec π _ _).1, Nat.mul_comm]
          rw [hsadd_sz]
          have hv_eq : (2 ^ d * (2 ^ d + 3) + 2) * (G.numE + 1) + 2 * (G.numE + 1) =
              (2 ^ d * (2 ^ d + 3) + 4) * (G.numE + 1) := by rw [← Nat.add_mul, Nat.add_assoc]
          exact Nat.add_le_add (hv_eq ▸ Nat.add_le_add_right hszV (2 * (G.numE + 1))) hszR
  obtain ⟨extAll, hvAll, hlAll, hszAll⟩ := hchain (List.finRange G.numV) [] [accPar []] (by simp)
  let fullMid := [accPar []] ++ extAll.map OBDDConjStep.obdd
  have hne_fm : fullMid ≠ [] := by simp [fullMid]
  have hfm_idx : fullMid[fullMid.length - 1]? = some (accPar (List.finRange G.numV)) := by
    rw [List.getElem?_eq_getElem (by have := List.length_pos_of_ne_nil hne_fm; omega),
      ← List.getLast_eq_getElem hne_fm]
    change fullMid.getLast? = some (accPar (List.finRange G.numV)) at hlAll
    simpa [List.getLast?_eq_getLast_of_ne_nil hne_fm] using hlAll
  let sFin : OBDDConjStep G.numE := .conjImplies (fullMid.length - 1) (fullMid.length - 1)
    (OBDD.falseConst G.numE)
  have heven_edges : ∀ e : Fin G.numE,
      countEq ((List.finRange G.numV).flatMap (incEdges G)) e % 2 = 0 := by
    intro e
    have haux : ∀ (vs : List (Fin G.numV)), vs.Nodup →
        countEq (vs.flatMap (incEdges G)) e =
          (if (G.endpoints e).1 ∈ vs then 1 else 0) +
          (if (G.endpoints e).2 ∈ vs then 1 else 0) := by
      intro vs; induction vs with
      | nil => intros; simp [countEq]
      | cons v vs ihv =>
          intro hnd
          obtain ⟨hv_nin, hvs_nd⟩ := List.nodup_cons.mp hnd
          have hcnt_f : ∀ (es : List (Fin G.numE)), es.Nodup → e ∈ es →
              ∀ p : Fin G.numE → Bool, countEq (es.filter p) e = if p e then 1 else 0 := by
            intro es; induction es with
            | nil => intro _ he; cases he
            | cons a es ihe =>
                intro hnde he p
                obtain ⟨ha_n, hes_nd⟩ := List.nodup_cons.mp hnde
                rcases List.mem_cons.mp he with rfl | hmem
                · have hnot : ∀ bs : List (Fin G.numE), e ∉ bs → countEq bs e = 0 := by
                    intro bs; induction bs with
                    | nil => intros; rfl
                    | cons b bs ihb =>
                        intro hnb
                        have hbe : b ≠ e := fun h => hnb (h ▸ List.mem_cons_self)
                        simp [countEq, hbe, ihb (fun h => hnb (List.mem_cons_of_mem _ h))]
                  have hnf : e ∉ es.filter p := fun h => ha_n (List.mem_of_mem_filter h)
                  cases hp : p e <;> simp [List.filter_cons, hp, countEq, hnot _ hnf]
                · have hae : a ≠ e := fun h => ha_n (h ▸ hmem)
                  cases hp : p a <;> simp [List.filter_cons, hp, countEq, hae, ihe hes_nd hmem p]
          have hinc : countEq (incEdges G v) e =
              if (G.endpoints e).1 = v ∨ (G.endpoints e).2 = v then 1 else 0 := by
            dsimp only [incEdges]
            rw [hcnt_f (List.finRange G.numE) (List.nodup_finRange G.numE) (List.mem_finRange e)]
            dcases h1 : (G.endpoints e).1 = v <;> dcases h2 : (G.endpoints e).2 = v <;>
              simp [h1, h2]
          have hca : ∀ xs ys : List (Fin G.numE), countEq (xs ++ ys) e = countEq xs e + countEq ys e := by
            intro xs ys; induction xs with
            | nil => simp [countEq]
            | cons a as iha => simp only [List.cons_append, countEq, iha]; omega
          rw [List.flatMap_cons, hca, hinc, ihv hvs_nd]
          dcases h1 : (G.endpoints e).1 = v <;> dcases h2 : (G.endpoints e).2 = v
          · exact False.elim (G.no_self_loop e (h1.trans h2.symm))
          · simp [h1, h2, hv_nin]
          · simp only [h1, h2, hv_nin, List.mem_cons, false_or, true_or, ↓reduceIte]; omega
          · simp [h1, h2]
    rw [haux (List.finRange G.numV) (List.nodup_finRange G.numV)]
    simp [List.mem_finRange]
  have hsFin_ok : sFin.isValid π cnf fullMid = true := by
    have spF := parityConstraintOBDD_spec π ((List.finRange G.numV).flatMap (incEdges G))
      (xorList charge (List.finRange G.numV))
    have hf_ord : WellOrderedOBDD π (OBDD.falseConst G.numE) = true := by
      rw [wellOrderedOBDD_iff]; refine ⟨Nat.zero_lt_one, fun i hi => ?_⟩
      have hi0 : i = 0 := by dsimp only [OBDD.falseConst, List.length] at hi; omega
      subst hi0; rfl
    dsimp only [sFin, OBDDConjStep.isValid]
    rw [hfm_idx]
    simp only [accPar, hf_ord, Bool.true_and]
    rw [(obddImpliesPair_iff spF.2.1 spF.2.1 hf_ord).2]
    intro x hx _
    rw [spF.2.2 x] at hx
    have hpc : parityCancel G.numE ((List.finRange G.numV).flatMap (incEdges G)) = [] := by
      dsimp only [parityCancel]
      rw [List.filter_eq_nil_iff]
      intro e _; rw [heven_edges e]; decide
    have hxl : xorList x ((List.finRange G.numV).flatMap (incEdges G)) = false := by
      rw [← xorList_parityCancel x, hpc]; rfl
    have htot : xorList charge (List.finRange G.numV) = true := hodd
    rw [hxl, htot] at hx; cases hx
  let allSteps := [sInit] ++ extAll ++ [sFin]
  have hall_ok : obddConjStepsValid π cnf [] allSteps = true := by
    refine hconj_app ([sInit] ++ extAll) [sFin] [] ?_ ?_
    · simp only [List.singleton_append, obddConjStepsValid, Bool.and_eq_true]
      exact ⟨hsInit_ok, hvAll⟩
    · simp only [obddConjStepsValid, Bool.and_true]
      simpa [fullMid, sInit, OBDDConjStep.obdd, List.append_assoc] using hsFin_ok
  have hne_all : allSteps ≠ [] := by simp [allSteps]
  have hlast_all : (allSteps.getLast hne_all).obdd = OBDD.falseConst G.numE := by
    have hgl : allSteps.getLast hne_all = sFin := by simp [allSteps]
    rw [hgl]; rfl
  refine ⟨{ steps := allSteps
            valid := hall_ok
            nonempty := hne_all
            last_false := hlast_all }, ?_⟩
  dsimp only [OBDDConjProof.totalSize, allSteps]
  rw [foldl_size_append (fun st : OBDDConjStep G.numE => st.obdd.size),
    foldl_size_append (fun st : OBDDConjStep G.numE => st.obdd.size)]
  have h1_sz : [sInit].foldl (fun acc (st : OBDDConjStep G.numE) => acc + st.obdd.size) 0 =
      2 * (G.numE + 1) := by
    simp [sInit, OBDDConjStep.obdd, accPar, (parityConstraintOBDD_spec π _ _).1, Nat.mul_comm]
  have h3_sz : [sFin].foldl (fun acc (st : OBDDConjStep G.numE) => acc + st.obdd.size) 0 = 1 := rfl
  rw [h1_sz, h3_sz]
  rw [List.length_finRange] at hszAll
  have hV_mul : 2 * (G.numE + 1) ≤ G.numV * (2 * (G.numE + 1)) := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (2 * (G.numE + 1)) hV_pos
  have hsum : G.numV * (2 * (G.numE + 1)) + G.numV * ((2 ^ d * (2 ^ d + 3) + 4) * (G.numE + 1)) =
      G.numV * (2 ^ d * (2 ^ d + 3) + 6) * (G.numE + 1) := by
    rw [← Nat.mul_add, ← Nat.add_mul, ← Nat.mul_assoc]
    congr 2; omega
  exact Nat.add_le_add_right (hsum ▸ Nat.add_le_add hV_mul hszAll) 1
/-- **Theorem 1B (Exponential Separation `DAGRes <_p OBDD(∧)` and `DAGRes <_p OBDD(∧, ∃)`):**
For every grid side `m ≥ 2` and **every** variable order `π`, `gridTseitinCNF m hm` admits both an
`OBDDConjProof π` and an `OBDDProjProof π` of polynomial total OBDD size `≤ 340000 * m ^ 8 + 1`,
whereas every general `DAGResProof` requires `≥ 2 ^ (m ^ 2 / 4096)` steps. -/
theorem obddProj_exponentially_separates_from_dagRes (m : Nat) (hm : 2 ≤ m)
    (π : Equiv.Perm (Fin (grid4Graph m hm).numE)) :
    (∃ Pc : OBDDConjProof π (gridTseitinCNF m hm), Pc.totalSize ≤ 340000 * m ^ 8 + 1) ∧
    (∃ Pp : OBDDProjProof π (gridTseitinCNF m hm), Pp.totalSize ≤ 340000 * m ^ 8 + 1) ∧
    (∀ Pr : DAGResProof (gridTseitinCNF m hm), 2 ^ (m ^ 2 / 4096) ≤ Pr.size) := by
  obtain ⟨Pc, hPc⟩ := tseitin_obddConj_poly_refutation (grid4Graph m hm) (grid4OddCharge m hm)
    (grid4OddCharge_total m hm) 8 (grid4_maxDeg_le_8 m hm) π
  have hV : (grid4Graph m hm).numV = m ^ 4 := rfl
  have hE : (grid4Graph m hm).numE ≤ 4 * m ^ 4 := by
    dsimp only [grid4Graph, grid4NumE]
    have h2 := Nat.mul_le_mul_left (4 * (m * (m * m))) (Nat.sub_le m 1)
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one, Nat.mul_assoc] at h2 ⊢
    exact h2
  have hm4 : 1 ≤ m ^ 4 := Nat.one_le_pow 4 m (Nat.lt_of_lt_of_le Nat.two_pos hm)
  have hbound : Pc.totalSize ≤ 340000 * m ^ 8 + 1 := by
    have hc : 2 ^ 8 * (2 ^ 8 + 3) + 6 = 66310 := by decide
    rw [hc, hV] at hPc
    have hE1 : (grid4Graph m hm).numE + 1 ≤ 5 * m ^ 4 := by omega
    have hmul := Nat.mul_le_mul_left (m ^ 4 * 66310) hE1
    have hring : m ^ 4 * 66310 * (5 * m ^ 4) = 331550 * m ^ 8 := by
      rw [show (331550 : Nat) = 66310 * 5 from rfl, show m ^ 8 = m ^ 4 * m ^ 4 by rw [← Nat.pow_add]]
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    omega
  exact ⟨⟨Pc, hbound⟩,
    ⟨obddConj_embeds_in_obddProj Pc, (obddConj_embeds_in_obddProj_size Pc).1.trans_le hbound⟩,
    gridTseitin_dag_resolution_lower_bound m hm⟩

end PNP.OBDDProofSystemCore
