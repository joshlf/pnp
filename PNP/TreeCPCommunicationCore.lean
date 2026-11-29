/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BoundedDepthFregeAndInterpolation
import PNP.PudlakCuttingPlanesLowerBound
import PNP.AC0FregePHPLowerBound
import PNP.BussFregePHPPolyProof
import PNP.ChvatalGomoryRankCore

/-!
# Tree-Like Cutting Planes (`TreeCP`), `PHP_n` Refutations, and IPU Communication Extraction

Formalizes the tree-like Cutting Planes (`TreeCP`) proof system, polynomial-size tree-like
Cutting Planes refutations of the Pigeonhole Principle `phpCNF n` (both the `O(n^3)` linear-chain
Cook–Coullard–Turán tree proof and the balanced 3-way Chvátal–Gomory subset-merging tree proof of
`O(log n)` division depth), the unconditional non-simulation `TreeCP ≰_p DAGRes`, and the
Impagliazzo–Pitassi–Urquhart (*SICOMP* 1994) centroid tree-splitting and real-communication /
threshold-rectangle extraction machinery.

Prior-art acknowledgement: builds on `PNP.BoundedDepthFregeAndInterpolation`,
`PNP.PudlakCuttingPlanesLowerBound`, `PNP.AC0FregePHPLowerBound`, `PNP.BussFregePHPPolyProof`,
and `PNP.ChvatalGomoryRankCore`; complements `cslib-frontier`
(`Logics/Propositional/CuttingPlanes/*`, `Logics/Propositional/ParitySystem/*`),
`bernborgess/lean-cutting-planes`, and `open-goat/pequalnp-proofs` (`L107`), none of which
formalize tree-like Cutting Planes, balanced 3-way Chvátal–Gomory `PHP_n` refutations, or
Impagliazzo–Pitassi–Urquhart centroid threshold-protocol extraction.

## Main Components

1. **Tree-Like Cutting Planes (`TreeCPTree`, `TreeCPProof`, `treeCPSystem`):**
   - Inductive derivation trees over `CPLineq n` with axioms (`axiomNonneg`, `axiomUpper`,
     `axiomClause`) and inference rules (`add`, `scale`, `div`) enforcing strict single-use
     tree structure without DAG sharing.
   - Constructive soundness (`treeCP_sound`, `treeCP_unsat`) and linear compilation into
     DAG Cutting Planes (`treeCP_to_dagCP`, `dagCP_p_simulates_treeCP`).

2. **Polynomial `TreeCP` Refutations of `phpCNF n` & `TreeCP ≰_p DAGRes`:**
   - `php_treeCP_poly_refutation`: explicit `O(n^3)` Cook–Coullard–Turán tree-like Cutting Planes
     refutation (`size ≤ 4 * (n + 1) ^ 3`).
   - `php_treeCP_balanced_3way_refutation`: balanced 3-way Chvátal–Gomory subset merging
     `(A + B ≤ 1) + (A + C ≤ 1) + (B + C ≤ 1) ⊢ A + B + C ≤ 1` yielding `O(log n)` CG-division
     depth and `O(n^4)` tree size.
   - `dagRes_to_ac0Frege_depth1`: compiles any `DAGResProof cnf` into depth-`1` `AC0FregeRefutation`,
     yielding unconditional exponential (`2 ^ ⌊n ^ (1 / 125)⌋`) and superpolynomial `DAGResProof`
     lower bounds on `phpCNF n` (`dagRes_php_exp_lower_bound`, `dagRes_php_superpoly_lower_bound`)
     and `dagRes_cannot_p_simulate_treeCP : ¬ PSimulates dagResSystem treeCPSystem`.

3. **Impagliazzo–Pitassi–Urquhart (`1994`) Centroid Splitting & Real Communication Extraction:**
   - Exact centroid binary-tree decomposition (`treeCP_centroid_split`) shrinking leaf counts by a
     `2/3` factor on both branches (`3 * (L_branch - 2) ≤ 2 * (L - 2)`).
   - Threshold decision tree extraction (`treeCP_to_thresholdDT`: depth `≤ 2 * Nat.log 2 L + 2`,
     leaves `≤ L ^ 2`), compilation to two-party real communication protocols
     (`thresholdDT_to_realProtocol`), the exact lossless median-split monochromatic rectangle lemma
     (`realProtocol_rectangle_split`), and the `IP_2` Lindsey discrepancy bridge
     (`realProtocol_ip2_discrepancy_bridge`).
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.TreeCPCommunicationCore

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.PudlakCuttingPlanesLowerBound
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.AC0FregePHPLowerBound
open PNP.BussFregePHP
open PNP.ThresholdAndNaturalProofsFrontier hiding Word intSum_add intSum_cons intSum_congr
  intSum_mul_left intSum_nil intSum_nonneg intSum_sub

/-! ## Section 1: Tree-Like Cutting Planes (`TreeCPTree`, `TreeCPProof`, `treeCPSystem`) -/

/-- Tree-like Cutting Planes derivation tree over `0/1` variables `Fin n` relative to `cnf`.
Every derived premise is owned exclusively by its parent node (no DAG sharing). -/
inductive TreeCPTree {n : Nat} (cnf : CNF n) : CPLineq n → Type where
  | axiomNonneg (v : Fin n) :
      TreeCPTree cnf ⟨fun w => if w == v then 1 else 0, 0⟩
  | axiomUpper (v : Fin n) :
      TreeCPTree cnf ⟨fun w => if w == v then -1 else 0, -1⟩
  | axiomClause (c : Clause n) (hc : c ∈ cnf) :
      TreeCPTree cnf (clauseToCPLineq c)
  | add {l₁ l₂ : CPLineq n} (t₁ : TreeCPTree cnf l₁) (t₂ : TreeCPTree cnf l₂) :
      TreeCPTree cnf (l₁.add l₂)
  | scale (k : Nat) {l : CPLineq n} (t : TreeCPTree cnf l) :
      TreeCPTree cnf (l.scale k)
  | div (d : Nat) (hd : 0 < d) {l : CPLineq n}
      (hdiv : ∀ v ∈ List.finRange n, l.coeffs v % (d : Int) = 0)
      (t : TreeCPTree cnf l) :
      TreeCPTree cnf (l.div d)

/-- Total number of nodes (derivation steps) in a `TreeCPTree`. -/
def TreeCPTree.size {n : Nat} {cnf : CNF n} {l : CPLineq n} : TreeCPTree cnf l → Nat
  | .axiomNonneg _ => 1
  | .axiomUpper _ => 1
  | .axiomClause _ _ => 1
  | .add t₁ t₂ => t₁.size + t₂.size + 1
  | .scale _ t => t.size + 1
  | .div _ _ _ t => t.size + 1

/-- Number of leaf (axiom) occurrences in a `TreeCPTree`. -/
def TreeCPTree.leaves {n : Nat} {cnf : CNF n} {l : CPLineq n} : TreeCPTree cnf l → Nat
  | .axiomNonneg _ => 1
  | .axiomUpper _ => 1
  | .axiomClause _ _ => 1
  | .add t₁ t₂ => t₁.leaves + t₂.leaves
  | .scale _ t => t.leaves
  | .div _ _ _ t => t.leaves

/-- Chvátal–Gomory division depth (maximum number of `.div` rules along any root-to-leaf path). -/
def TreeCPTree.divDepth {n : Nat} {cnf : CNF n} {l : CPLineq n} : TreeCPTree cnf l → Nat
  | .axiomNonneg _ => 0
  | .axiomUpper _ => 0
  | .axiomClause _ _ => 0
  | .add t₁ t₂ => max t₁.divDepth t₂.divDepth
  | .scale _ t => t.divDepth
  | .div _ _ _ t => t.divDepth + 1

/-- Every `TreeCPTree` has at least one leaf. -/
theorem TreeCPTree.leaves_pos {n : Nat} {cnf : CNF n} {l : CPLineq n} :
    ∀ t : TreeCPTree cnf l, 1 ≤ t.leaves
  | .axiomNonneg _ | .axiomUpper _ | .axiomClause _ _ => Nat.le_refl 1
  | .add t₁ t₂ => by
      have h1 := t₁.leaves_pos
      have h2 := t₂.leaves_pos
      dsimp only [TreeCPTree.leaves]; omega
  | .scale _ t => t.leaves_pos
  | .div _ _ _ t => t.leaves_pos

/-- Leaf count is always bounded by total node count: `t.leaves ≤ t.size`. -/
theorem TreeCPTree.leaves_le_size {n : Nat} {cnf : CNF n} {l : CPLineq n} :
    ∀ t : TreeCPTree cnf l, t.leaves ≤ t.size
  | .axiomNonneg _ | .axiomUpper _ | .axiomClause _ _ => Nat.le_refl 1
  | .add t₁ t₂ => by
      have h1 := t₁.leaves_le_size
      have h2 := t₂.leaves_le_size
      dsimp only [TreeCPTree.leaves, TreeCPTree.size]; omega
  | .scale _ t => by
      have h := t.leaves_le_size
      dsimp only [TreeCPTree.leaves, TreeCPTree.size]; omega
  | .div _ _ _ t => by
      have h := t.leaves_le_size
      dsimp only [TreeCPTree.leaves, TreeCPTree.size]; omega

/-- Transport a `TreeCPTree` along an extensional equality of `CPLineq`s preserving size, leaves,
and division depth. -/
def TreeCPTree.cast {n : Nat} {cnf : CNF n} {l₁ l₂ : CPLineq n}
    (h : l₁ = l₂) (t : TreeCPTree cnf l₁) : TreeCPTree cnf l₂ :=
  h ▸ t

/-- `TreeCPTree.cast` preserves total node size. -/
@[simp] theorem TreeCPTree.size_cast {n : Nat} {cnf : CNF n} {l₁ l₂ : CPLineq n}
    (h : l₁ = l₂) (t : TreeCPTree cnf l₁) : (t.cast h).size = t.size := by
  subst h; rfl

/-- `TreeCPTree.cast` preserves leaf count. -/
@[simp] theorem TreeCPTree.leaves_cast {n : Nat} {cnf : CNF n} {l₁ l₂ : CPLineq n}
    (h : l₁ = l₂) (t : TreeCPTree cnf l₁) : (t.cast h).leaves = t.leaves := by
  subst h; rfl

/-- `TreeCPTree.cast` preserves division depth. -/
@[simp] theorem TreeCPTree.divDepth_cast {n : Nat} {cnf : CNF n} {l₁ l₂ : CPLineq n}
    (h : l₁ = l₂) (t : TreeCPTree cnf l₁) : (t.cast h).divDepth = t.divDepth := by
  subst h; rfl

/-- A tree-like Cutting Planes refutation of `cnf` deriving a contradictory inequality `0 ≥ b`
(`b ≥ 1`). -/
structure TreeCPProof {n : Nat} (cnf : CNF n) where
  ineq : CPLineq n
  tree : TreeCPTree cnf ineq
  contra : ineq.isContradiction = true

/-- Total node size of a `TreeCPProof`. -/
def TreeCPProof.size {n : Nat} {cnf : CNF n} (π : TreeCPProof cnf) : Nat :=
  π.tree.size

/-- Leaf count of a `TreeCPProof`. -/
def TreeCPProof.leaves {n : Nat} {cnf : CNF n} (π : TreeCPProof cnf) : Nat :=
  π.tree.leaves

private theorem intSum_foldl_shift {α : Type} (l : List α) (f : α → Int) (a : Int) :
    l.foldl (fun acc x => acc + f x) a = a + intSum l f := by
  induction l generalizing a with
  | nil => dsimp only [intSum, List.foldl_nil]; omega
  | cons x xs ih =>
      dsimp only [intSum, List.foldl_cons]
      rw [ih (a + f x), ih (0 + f x)]
      omega

private theorem intSum_cons_local {α : Type} (x : α) (xs : List α) (f : α → Int) :
    intSum (x :: xs) f = f x + intSum xs f := by
  change (x :: xs).foldl (fun acc a => acc + f a) 0 = f x + intSum xs f
  rw [List.foldl_cons, intSum_foldl_shift xs f (0 + f x)]
  omega

private theorem intSum_nonneg_local {α : Type} (l : List α) (f : α → Int)
    (h : ∀ x ∈ l, 0 ≤ f x) : 0 ≤ intSum l f := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons x xs ih =>
      rw [intSum_cons_local]
      have hx := h x List.mem_cons_self
      have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
      omega

private theorem intSum_zero_local {α : Type} (l : List α) (f : α → Int)
    (h : ∀ x ∈ l, f x = 0) : intSum l f = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      rw [intSum_cons_local, h x List.mem_cons_self,
        ih (fun y hy => h y (List.mem_cons_of_mem x hy))]
      rfl

private theorem intSum_single_local {α : Type} {l : List α} (hnd : l.Nodup)
    {a : α} (ha : a ∈ l) (f : α → Int) (hz : ∀ x ∈ l, x ≠ a → f x = 0) :
    intSum l f = f a := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
      obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
      rw [intSum_cons_local]
      rcases List.mem_cons.mp ha with rfl | hmem
      · rw [intSum_zero_local xs f (fun y hy => hz y (List.mem_cons_of_mem _ hy)
          (fun heq => hx_not (heq ▸ hy))), Int.add_zero]
      · have hne : x ≠ a := fun heq => hx_not (heq ▸ hmem)
        rw [hz x List.mem_cons_self hne, Int.zero_add,
          ih hxs_nd hmem (fun y hy hne' => hz y (List.mem_cons_of_mem x hy) hne')]

/-- Soundness of the variable non-negativity axiom `x_v ≥ 0`. -/
theorem axiomNonneg_eval_true {n : Nat} (v : Fin n) (a : Assignment n) :
    (⟨fun w => if w == v then 1 else 0, 0⟩ : CPLineq n).eval a = true := by
  rw [CPLineq.eval_eq_true_iff]
  dsimp only [CPLineq.lhs]
  exact intSum_nonneg_local _ _ fun w _ => by
    cases a w <;> cases (w == v) <;> decide

/-- Soundness of the variable upper-bound axiom `-x_v ≥ -1`. -/
theorem axiomUpper_eval_true {n : Nat} (v : Fin n) (a : Assignment n) :
    (⟨fun w => if w == v then -1 else 0, -1⟩ : CPLineq n).eval a = true := by
  rw [CPLineq.eval_eq_true_iff]
  dsimp only [CPLineq.lhs]
  have hsingle := intSum_single_local (List.nodup_finRange n) (List.mem_finRange v)
    (fun w => if a w then (if w == v then (-1 : Int) else 0) else 0)
    fun w _ hne => by
      have hbf : (w == v) = false := decide_eq_false hne
      cases a w <;> simp only [hbf, ↓reduceIte, Bool.false_eq_true]
  rw [hsingle]
  have hself : (v == v) = true := decide_eq_true rfl
  cases a v <;> simp only [hself, ↓reduceIte, Bool.false_eq_true] <;> omega

/-- **Local Soundness of `TreeCPTree` (`[propext, Quot.sound]`):**
Every inequality derived by a `TreeCPTree cnf l` holds on every assignment satisfying `cnf`. -/
theorem treeCPTree_sound {n : Nat} {cnf : CNF n} {l : CPLineq n}
    (t : TreeCPTree cnf l) (a : Assignment n) (ha : cnf.eval a = true) :
    l.eval a = true := by
  induction t with
  | axiomNonneg v => exact axiomNonneg_eval_true v a
  | axiomUpper v => exact axiomUpper_eval_true v a
  | axiomClause c hc =>
      exact clauseToCPLineq_sound c a ((CNF.eval_eq_true_iff cnf a).mp ha c hc)
  | add _ _ ih₁ ih₂ => exact CPLineq.add_sound ih₁ ih₂
  | scale k _ ih => exact CPLineq.scale_sound k ih
  | div d hd hdiv _ ih => exact CPLineq.div_sound hd hdiv ih

/-- **Refutational Soundness of `TreeCPProof` (`[propext, Quot.sound]`):**
Any `TreeCPProof cnf` certifies `cnf.Unsatisfiable`. -/
theorem treeCP_sound {n : Nat} {cnf : CNF n} (π : TreeCPProof cnf) : cnf.Unsatisfiable := by
  intro a
  cases ha : cnf.eval a with
  | false => rfl
  | true =>
      have ht := treeCPTree_sound π.tree a ha
      have hf := CPLineq.isContradiction_unsat π.contra a
      rw [ht] at hf
      cases hf

/-- Tree-like Cutting Planes packaged as a `CNFProofSystem` (size = total tree node count). -/
def treeCPSystem : CNFProofSystem where
  Proof := fun cnf => TreeCPProof cnf
  size := fun π => π.size
  sound := fun π => treeCP_sound π

/-! ### Linear Compilation `TreeCP → DAG-CP` (`PSimulates cuttingPlanesSystem treeCPSystem`) -/

private structure CompiledCP {n : Nat} (cnf : CNF n) (prev : List (CPLineq n)) (l : CPLineq n) where
  steps : List (CPStep n)
  valid : cpStepsValid cnf prev steps = true
  nonempty : steps ≠ []
  last_eq : (cpRun prev steps).getD (prev.length + steps.length - 1) (.zero n) = l

private theorem cpRun_getD_last_push {n : Nat} (prev : List (CPLineq n)) (s : CPStep n) :
    (cpRun prev [s]).getD prev.length (.zero n) = s.ineq prev := by
  rw [cpRun, cpRun, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
  rfl

private def compileTreeCP {n : Nat} {cnf : CNF n} {l : CPLineq n} :
    (t : TreeCPTree cnf l) → (prev : List (CPLineq n)) →
    { c : CompiledCP cnf prev l // c.steps.length = t.size }
  | .axiomNonneg v, prev =>
      ⟨{ steps := [.axiomNonneg v]
         valid := rfl
         nonempty := List.cons_ne_nil _ _
         last_eq := by
           have h := cpRun_getD_last_push prev (.axiomNonneg v)
           simpa only [List.length_singleton, Nat.add_sub_cancel, CPStep.ineq] using h }, rfl⟩
  | .axiomUpper v, prev =>
      ⟨{ steps := [.axiomUpper v]
         valid := rfl
         nonempty := List.cons_ne_nil _ _
         last_eq := by
           have h := cpRun_getD_last_push prev (.axiomUpper v)
           simpa only [List.length_singleton, Nat.add_sub_cancel, CPStep.ineq] using h }, rfl⟩
  | .axiomClause c hc, prev =>
      ⟨{ steps := [.axiomClause c]
         valid := by
           dsimp only [cpStepsValid, CPStep.isValid]
           rw [decide_eq_true hc]; rfl
         nonempty := List.cons_ne_nil _ _
         last_eq := by
           have h := cpRun_getD_last_push prev (.axiomClause c)
           simpa only [List.length_singleton, Nat.add_sub_cancel, CPStep.ineq] using h }, rfl⟩
  | .add (l₁ := l₁) (l₂ := l₂) t₁ t₂, prev => by
      obtain ⟨c₁, hlen₁⟩ := compileTreeCP t₁ prev
      let prev₁ := cpRun prev c₁.steps
      obtain ⟨c₂, hlen₂⟩ := compileTreeCP t₂ prev₁
      let prev₂ := cpRun prev₁ c₂.steps
      let i₁ := prev.length + c₁.steps.length - 1
      let i₂ := prev₁.length + c₂.steps.length - 1
      have hpos₁ : 0 < c₁.steps.length := List.length_pos_of_ne_nil c₁.nonempty
      have hpos₂ : 0 < c₂.steps.length := List.length_pos_of_ne_nil c₂.nonempty
      have hp1len : prev₁.length = prev.length + c₁.steps.length := cpRun_length prev c₁.steps
      have hp2len : prev₂.length = prev₁.length + c₂.steps.length := cpRun_length prev₁ c₂.steps
      have hi1_lt1 : i₁ < prev₁.length := by omega
      have hi1_lt2 : i₁ < prev₂.length := by omega
      have hi2_lt2 : i₂ < prev₂.length := by omega
      let addStep : CPStep n := .add i₁ i₂
      have hval_add : addStep.isValid cnf prev₂ = true := by
        dsimp only [addStep, CPStep.isValid]
        rw [decide_eq_true hi1_lt2, decide_eq_true hi2_lt2]; rfl
      have hget1 : prev₂.getD i₁ (.zero n) = l₁ := by
        dsimp only [prev₂]
        rw [cpRun_prefix_getD prev₁ c₂.steps hi1_lt1]
        exact c₁.last_eq
      have hget2 : prev₂.getD i₂ (.zero n) = l₂ := c₂.last_eq
      refine ⟨{
        steps := c₁.steps ++ c₂.steps ++ [addStep]
        valid := by
          rw [cpStepsValid_append, cpStepsValid_append, c₁.valid, Bool.true_and]
          change (cpStepsValid cnf prev₁ c₂.steps &&
            cpStepsValid cnf (cpRun prev (c₁.steps ++ c₂.steps)) [addStep]) = true
          rw [c₂.valid, Bool.true_and, cpRun_append]
          change (addStep.isValid cnf prev₂ && true) = true
          rw [hval_add]; rfl
        nonempty := by
          intro h
          have hlen := congrArg List.length h
          simp only [List.length_append, List.length_singleton, List.length_nil] at hlen
          omega
        last_eq := by
          have hlen_tot : (c₁.steps ++ c₂.steps ++ [addStep]).length =
              c₁.steps.length + c₂.steps.length + 1 := by
            simp only [List.length_append, List.length_singleton]
          have hidx : prev.length + (c₁.steps ++ c₂.steps ++ [addStep]).length - 1 = prev₂.length := by
            omega
          rw [hidx, cpRun_append, cpRun_append]
          change (cpRun prev₂ [addStep]).getD prev₂.length (.zero n) = l₁.add l₂
          rw [cpRun_getD_last_push prev₂ addStep]
          dsimp only [addStep, CPStep.ineq]
          rw [hget1, hget2] }, ?_⟩
      simp only [List.length_append, List.length_singleton, hlen₁, hlen₂, TreeCPTree.size]
  | .scale k t, prev => by
      obtain ⟨c₁, hlen₁⟩ := compileTreeCP t prev
      let prev₁ := cpRun prev c₁.steps
      let i₁ := prev.length + c₁.steps.length - 1
      have hpos₁ : 0 < c₁.steps.length := List.length_pos_of_ne_nil c₁.nonempty
      have hp1len : prev₁.length = prev.length + c₁.steps.length := cpRun_length prev c₁.steps
      have hi1_lt1 : i₁ < prev₁.length := by omega
      let scStep : CPStep n := .scale k i₁
      have hval_sc : scStep.isValid cnf prev₁ = true := by
        dsimp only [scStep, CPStep.isValid]; exact decide_eq_true hi1_lt1
      refine ⟨{
        steps := c₁.steps ++ [scStep]
        valid := by
          rw [cpStepsValid_append, c₁.valid, Bool.true_and]
          change scStep.isValid cnf prev₁ && true = true
          rw [hval_sc]; rfl
        nonempty := by
          intro h
          have hlen := congrArg List.length h
          simp only [List.length_append, List.length_singleton, List.length_nil] at hlen
          omega
        last_eq := by
          have hidx : prev.length + (c₁.steps ++ [scStep]).length - 1 = prev₁.length := by
            simp only [List.length_append, List.length_singleton]; omega
          rw [hidx, cpRun_append]
          change (cpRun prev₁ [scStep]).getD prev₁.length (.zero n) = _
          rw [cpRun_getD_last_push prev₁ scStep]
          dsimp only [scStep, CPStep.ineq]
          rw [c₁.last_eq] }, ?_⟩
      simp only [List.length_append, List.length_singleton, hlen₁, TreeCPTree.size]
  | .div d hd hdiv t, prev => by
      obtain ⟨c₁, hlen₁⟩ := compileTreeCP t prev
      let prev₁ := cpRun prev c₁.steps
      let i₁ := prev.length + c₁.steps.length - 1
      have hpos₁ : 0 < c₁.steps.length := List.length_pos_of_ne_nil c₁.nonempty
      have hp1len : prev₁.length = prev.length + c₁.steps.length := cpRun_length prev c₁.steps
      have hi1_lt1 : i₁ < prev₁.length := by omega
      let dStep : CPStep n := .div d i₁
      have hval_d : dStep.isValid cnf prev₁ = true := by
        dsimp only [dStep, CPStep.isValid]
        rw [decide_eq_true hi1_lt1, decide_eq_true hd, Bool.true_and, Bool.true_and, List.all_eq_true]
        intro v hv
        rw [c₁.last_eq, beq_iff_eq]
        exact hdiv v hv
      refine ⟨{
        steps := c₁.steps ++ [dStep]
        valid := by
          rw [cpStepsValid_append, c₁.valid, Bool.true_and]
          change dStep.isValid cnf prev₁ && true = true
          rw [hval_d]; rfl
        nonempty := by
          intro h
          have hlen := congrArg List.length h
          simp only [List.length_append, List.length_singleton, List.length_nil] at hlen
          omega
        last_eq := by
          have hidx : prev.length + (c₁.steps ++ [dStep]).length - 1 = prev₁.length := by
            simp only [List.length_append, List.length_singleton]; omega
          rw [hidx, cpRun_append]
          change (cpRun prev₁ [dStep]).getD prev₁.length (.zero n) = _
          rw [cpRun_getD_last_push prev₁ dStep]
          dsimp only [dStep, CPStep.ineq]
          rw [c₁.last_eq] }, ?_⟩
      simp only [List.length_append, List.length_singleton, hlen₁, TreeCPTree.size]

/-- Exact size-preserving compilation of any `TreeCPProof cnf` into a DAG `CPProof cnf`. -/
def treeCP_to_dagCP {n : Nat} {cnf : CNF n} (π : TreeCPProof cnf) :
    { π' : CPProof cnf // π'.size = π.size } := by
  obtain ⟨c, hlen⟩ := compileTreeCP π.tree []
  refine ⟨{
    steps := c.steps
    valid := c.valid
    nonempty := c.nonempty
    last_contra := by
      have h := c.last_eq
      simp only [List.length_nil, Nat.zero_add] at h
      rw [h]; exact π.contra }, hlen⟩

/-- **DAG Cutting Planes `p`-simulates Tree-Like Cutting Planes** with exact unit overhead. -/
theorem dagCP_p_simulates_treeCP : PSimulates cuttingPlanesSystem treeCPSystem := by
  refine ⟨1, 1, fun {n cnf} π => ?_⟩
  obtain ⟨π', hsz⟩ := treeCP_to_dagCP π
  refine ⟨π', ?_⟩
  show π'.size ≤ 1 * (π.size + cnfSize cnf + n + 2) ^ 1
  rw [hsz, Nat.pow_one, Nat.one_mul]
  omega

/-! ## Section 2: Polynomial `TreeCP` Refutations of `phpCNF n` & `TreeCP ≰_p DAGRes` -/

/-- Exact extensionality for `CPLineq n`. -/
theorem cpLineq_ext {n : Nat} {l₁ l₂ : CPLineq n}
    (hc : ∀ v, l₁.coeffs v = l₂.coeffs v) (hr : l₁.rhs = l₂.rhs) : l₁ = l₂ := by
  cases l₁; cases l₂; congr 1; exact funext hc

/-- Target hole-subset inequality `-∑_{i ∈ S} x_{i, j} ≥ -1` for hole `j` and pigeon subset `S`. -/
def phpHoleSubsetIneq (n : Nat) (j : Fin n) (S : Fin (n + 1) → Bool) : CPLineq ((n + 1) * n) where
  coeffs := fun v =>
    if (decodePhpVar n v).2 == j && S (decodePhpVar n v).1 then -1 else 0
  rhs := -1

private theorem phpTotalityClause_mem (n : Nat) (i : Fin (n + 1)) :
    phpTotalityClause n i ∈ phpCNF n := by
  dsimp only [phpCNF]
  exact List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)

private theorem phpInjectivityClause_mem (n : Nat) (i₁ i₂ : Fin (n + 1)) (j : Fin n)
    (hlt : i₁.val < i₂.val) :
    phpInjectivityClause n i₁ i₂ j ∈ phpCNF n := by
  dsimp only [phpCNF]
  apply List.mem_append_right
  rw [List.mem_flatMap]
  refine ⟨i₁, List.mem_finRange i₁, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨i₂, List.mem_filter.mpr ⟨List.mem_finRange i₂, decide_eq_true hlt⟩, ?_⟩
  exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩

private theorem decodePhpVar_phpVar (n : Nat) (i : Fin (n + 1)) (j : Fin n) :
    decodePhpVar n (phpVar n i j) = (i, j) := by
  cases n with
  | zero => exact Fin.elim0 j
  | succ m =>
      dsimp only [decodePhpVar, phpVar]
      have hpos : 0 < m + 1 := Nat.succ_pos m
      have hdiv : (i.val * (m + 1) + j.val) / (m + 1) = i.val := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt j.isLt,
          Nat.zero_add]
      have hmod : (i.val * (m + 1) + j.val) % (m + 1) = j.val := by
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
      exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)

private theorem phpVar_decodePhpVar (n : Nat) (v : Fin ((n + 1) * n)) :
    phpVar n (decodePhpVar n v).1 (decodePhpVar n v).2 = v := by
  cases n with
  | zero => exact Fin.elim0 v
  | succ m =>
      dsimp only [decodePhpVar, phpVar]
      apply Fin.ext
      have hdiv := Nat.div_add_mod v.val (m + 1)
      rw [Nat.mul_comm] at hdiv
      exact hdiv

private theorem clauseToCPLineq_phpInjectivity (n : Nat) (i₁ i₂ : Fin (n + 1)) (j : Fin n)
    (hne : i₁ ≠ i₂) :
    clauseToCPLineq (phpInjectivityClause n i₁ i₂ j) =
      phpHoleSubsetIneq n j (fun i => decide (i = i₁ ∨ i = i₂)) := by
  apply cpLineq_ext
  · intro v
    dsimp only [clauseToCPLineq, phpInjectivityClause, phpHoleSubsetIneq]
    rw [intSum_cons_local, intSum_cons_local]
    change (if (phpVar n i₁ j == v) = true then (-1 : Int) else 0) +
      ((if (phpVar n i₂ j == v) = true then (-1 : Int) else 0) + 0) = _
    have hv1 : (phpVar n i₁ j == v) = ((decodePhpVar n v).2 == j && (decodePhpVar n v).1 == i₁) := by
      cases h1 : (phpVar n i₁ j == v) with
      | true =>
          have heq := of_decide_eq_true h1
          rw [← heq, decodePhpVar_phpVar]
          simp only [beq_self_eq_true, Bool.and_self]
      | false =>
          symm
          apply Bool.eq_false_iff.mpr
          intro ht
          obtain ⟨hj, hi⟩ := Bool.and_eq_true _ _ |>.mp ht
          have heq : phpVar n i₁ j = v := by
            rw [← of_decide_eq_true hi, ← of_decide_eq_true hj, phpVar_decodePhpVar]
          rw [heq, beq_self_eq_true] at h1
          cases h1
    have hv2 : (phpVar n i₂ j == v) = ((decodePhpVar n v).2 == j && (decodePhpVar n v).1 == i₂) := by
      cases h2 : (phpVar n i₂ j == v) with
      | true =>
          have heq := of_decide_eq_true h2
          rw [← heq, decodePhpVar_phpVar]
          simp only [beq_self_eq_true, Bool.and_self]
      | false =>
          symm
          apply Bool.eq_false_iff.mpr
          intro ht
          obtain ⟨hj, hi⟩ := Bool.and_eq_true _ _ |>.mp ht
          have heq : phpVar n i₂ j = v := by
            rw [← of_decide_eq_true hi, ← of_decide_eq_true hj, phpVar_decodePhpVar]
          rw [heq, beq_self_eq_true] at h2
          cases h2
    rw [hv1, hv2]
    cases hj : ((decodePhpVar n v).2 == j) with
    | false => simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.add_zero]
    | true =>
        simp only [Bool.true_and]
        by_cases h1 : (decodePhpVar n v).1 = i₁
        · have h2 : (decodePhpVar n v).1 ≠ i₂ := fun h => hne (h1.symm.trans h)
          simp only [h1, h2, hne, beq_self_eq_true, beq_iff_eq, ↓reduceIte, true_or, decide_true,
            Int.add_zero]
        · by_cases h2 : (decodePhpVar n v).1 = i₂
          · simp only [h1, h2, hne.symm, beq_self_eq_true, beq_iff_eq, ↓reduceIte, or_true,
              decide_true, Int.zero_add, Int.add_zero]
          · simp only [h1, h2, beq_iff_eq, ↓reduceIte, or_self, decide_false, Bool.false_eq_true,
              Int.add_zero]
  · dsimp only [clauseToCPLineq, phpInjectivityClause, phpHoleSubsetIneq]
    rw [intSum_cons_local, intSum_cons_local]
    change 1 - (1 + (1 + 0)) = -1
    omega

/-- Tree-like derivation of the pairwise injectivity inequality `-x_{i₁, j} - x_{i₂, j} ≥ -1`
for any distinct pigeons `i₁ ≠ i₂` and hole `j` (`1` leaf, `0` divisions). -/
def phpPairTree (n : Nat) (i₁ i₂ : Fin (n + 1)) (j : Fin n) (hne : i₁ ≠ i₂) :
    TreeCPTree (phpCNF n) (phpHoleSubsetIneq n j (fun i => decide (i = i₁ ∨ i = i₂))) :=
  if hlt : i₁.val < i₂.val then
    (TreeCPTree.axiomClause _ (phpInjectivityClause_mem n i₁ i₂ j hlt)).cast
      (clauseToCPLineq_phpInjectivity n i₁ i₂ j hne)
  else
    have hgt : i₂.val < i₁.val := by
      have hne' : i₁.val ≠ i₂.val := fun h => hne (Fin.ext h)
      omega
    (TreeCPTree.axiomClause _ (phpInjectivityClause_mem n i₂ i₁ j hgt)).cast (by
      rw [clauseToCPLineq_phpInjectivity n i₂ i₁ j hne.symm]
      apply cpLineq_ext
      · intro v
        dsimp only [phpHoleSubsetIneq]
        have hor : ((decodePhpVar n v).1 = i₂ ∨ (decodePhpVar n v).1 = i₁) ↔
            ((decodePhpVar n v).1 = i₁ ∨ (decodePhpVar n v).1 = i₂) := Or.comm
        simp only [hor]
      · rfl)

/-- Tree-like derivation of the single-variable upper bound `-x_{i, j} ≥ -1` (`1` leaf). -/
def phpSingletonTree (n : Nat) (i₀ : Fin (n + 1)) (j : Fin n) :
    TreeCPTree (phpCNF n) (phpHoleSubsetIneq n j (fun i => decide (i = i₀))) :=
  (TreeCPTree.axiomUpper (phpVar n i₀ j)).cast (by
    apply cpLineq_ext
    · intro v
      dsimp only [phpHoleSubsetIneq]
      by_cases hv : v = phpVar n i₀ j
      · subst hv
        rw [decodePhpVar_phpVar]
        simp only [beq_self_eq_true, decide_true, Bool.and_self, ↓reduceIte]
      · have hbf : (v == phpVar n i₀ j) = false := decide_eq_false hv
        have hbf2 : ((decodePhpVar n v).2 == j && decide ((decodePhpVar n v).1 = i₀)) = false := by
          apply Bool.eq_false_iff.mpr
          intro ht
          obtain ⟨hj, hi⟩ := Bool.and_eq_true _ _ |>.mp ht
          apply hv
          rw [← of_decide_eq_true hj, ← of_decide_eq_true hi, phpVar_decodePhpVar]
        simp only [hbf, hbf2, Bool.false_eq_true, ↓reduceIte]
    · rfl)

/-- Tree-like derivation of the empty-subset inequality `0 ≥ -1` (`2` leaves, `0` divisions). -/
def phpEmptySubsetTree (n : Nat) (j : Fin n) :
    TreeCPTree (phpCNF n) (phpHoleSubsetIneq n j (fun _ => false)) :=
  let v₀ : Fin ((n + 1) * n) := phpVar n ⟨0, Nat.succ_pos n⟩ j
  (TreeCPTree.add (TreeCPTree.axiomNonneg v₀) (TreeCPTree.axiomUpper v₀)).cast (by
    apply cpLineq_ext
    · intro v
      dsimp only [CPLineq.add, phpHoleSubsetIneq]
      cases (v == v₀) <;> simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte] <;> omega
    · dsimp only [CPLineq.add, phpHoleSubsetIneq]; omega)

private theorem threeWay_mod2 (bj a b c : Bool)
    (hab : !(a && b) = true) (hac : !(a && c) = true) (hbc : !(b && c) = true) :
    (((if (bj && (a || b)) = true then (-1 : Int) else 0) +
      (if (bj && (a || c)) = true then (-1 : Int) else 0)) +
      (if (bj && (b || c)) = true then (-1 : Int) else 0)) % (2 : Int) = 0 := by
  revert hab hac hbc
  cases bj <;> cases a <;> cases b <;> cases c <;> decide

private theorem threeWay_div2 (bj a b c : Bool)
    (hab : !(a && b) = true) (hac : !(a && c) = true) (hbc : !(b && c) = true) :
    ((((if (bj && (a || b)) = true then (-1 : Int) else 0) +
      (if (bj && (a || c)) = true then (-1 : Int) else 0)) +
      (if (bj && (b || c)) = true then (-1 : Int) else 0)) / (2 : Int)) =
    if (bj && (a || b || c)) = true then (-1 : Int) else 0 := by
  revert hab hac hbc
  cases bj <;> cases a <;> cases b <;> cases c <;> decide

/-- **Balanced 3-Way Chvátal–Gomory Subset Merge Rule:**
Given pairwise-disjoint subsets `A, B, C` of `Fin (n + 1)` and tree-like Cutting Planes
derivations of `-(A ∪ B) ≥ -1`, `-(A ∪ C) ≥ -1`, and `-(B ∪ C) ≥ -1` for hole `j`, adding the
three inequalities yields `-2(A ∪ B ∪ C) ≥ -3`, and dividing by `2` rounds `⌈-3 / 2⌉ = -1` to
derive `-(A ∪ B ∪ C) ≥ -1` in `+3` nodes and `+1` Chvátal–Gomory division depth. -/
def phpThreeWayMerge {n : Nat} {j : Fin n}
    {A B C : Fin (n + 1) → Bool}
    (hAB : ∀ i, !(A i && B i) = true)
    (hAC : ∀ i, !(A i && C i) = true)
    (hBC : ∀ i, !(B i && C i) = true)
    (tAB : TreeCPTree (phpCNF n) (phpHoleSubsetIneq n j (fun i => A i || B i)))
    (tAC : TreeCPTree (phpCNF n) (phpHoleSubsetIneq n j (fun i => A i || C i)))
    (tBC : TreeCPTree (phpCNF n) (phpHoleSubsetIneq n j (fun i => B i || C i))) :
    TreeCPTree (phpCNF n) (phpHoleSubsetIneq n j (fun i => A i || B i || C i)) :=
  let sumTree := TreeCPTree.add (TreeCPTree.add tAB tAC) tBC
  have hdiv2 : ∀ v ∈ List.finRange ((n + 1) * n),
      (((phpHoleSubsetIneq n j (fun i => A i || B i)).add
        (phpHoleSubsetIneq n j (fun i => A i || C i))).add
        (phpHoleSubsetIneq n j (fun i => B i || C i))).coeffs v % (2 : Int) = 0 := by
    intro v _
    dsimp only [CPLineq.add, phpHoleSubsetIneq]
    exact threeWay_mod2 ((decodePhpVar n v).2 == j) (A (decodePhpVar n v).1)
      (B (decodePhpVar n v).1) (C (decodePhpVar n v).1)
      (hAB _) (hAC _) (hBC _)
  (TreeCPTree.div 2 (by decide) hdiv2 sumTree).cast (by
    apply cpLineq_ext
    · intro v
      dsimp only [CPLineq.div, CPLineq.add, phpHoleSubsetIneq]
      exact threeWay_div2 ((decodePhpVar n v).2 == j) (A (decodePhpVar n v).1)
        (B (decodePhpVar n v).1) (C (decodePhpVar n v).1)
        (hAB _) (hAC _) (hBC _)
    · dsimp only [CPLineq.div, CPLineq.add, phpHoleSubsetIneq, ceilDiv]
      decide)

/-- Size of a 3-way merge equals `tAB.size + tAC.size + tBC.size + 3`. -/
theorem phpThreeWayMerge_size {n : Nat} {j : Fin n}
    {A B C : Fin (n + 1) → Bool}
    (hAB : ∀ i, !(A i && B i) = true)
    (hAC : ∀ i, !(A i && C i) = true)
    (hBC : ∀ i, !(B i && C i) = true)
    (tAB : TreeCPTree (phpCNF n) (phpHoleSubsetIneq n j (fun i => A i || B i)))
    (tAC : TreeCPTree (phpCNF n) (phpHoleSubsetIneq n j (fun i => A i || C i)))
    (tBC : TreeCPTree (phpCNF n) (phpHoleSubsetIneq n j (fun i => B i || C i))) :
    (phpThreeWayMerge hAB hAC hBC tAB tAC tBC).size = tAB.size + tAC.size + tBC.size + 3 := by
  dsimp only [phpThreeWayMerge]
  rw [TreeCPTree.size_cast]
  dsimp only [TreeCPTree.size]
  omega

/-- Division depth of a 3-way merge equals `max (max tAB.divDepth tAC.divDepth) tBC.divDepth + 1`. -/
theorem phpThreeWayMerge_divDepth {n : Nat} {j : Fin n}
    {A B C : Fin (n + 1) → Bool}
    (hAB : ∀ i, !(A i && B i) = true)
    (hAC : ∀ i, !(A i && C i) = true)
    (hBC : ∀ i, !(B i && C i) = true)
    (tAB : TreeCPTree (phpCNF n) (phpHoleSubsetIneq n j (fun i => A i || B i)))
    (tAC : TreeCPTree (phpCNF n) (phpHoleSubsetIneq n j (fun i => A i || C i)))
    (tBC : TreeCPTree (phpCNF n) (phpHoleSubsetIneq n j (fun i => B i || C i))) :
    (phpThreeWayMerge hAB hAC hBC tAB tAC tBC).divDepth =
      max (max tAB.divDepth tAC.divDepth) tBC.divDepth + 1 := by
  dsimp only [phpThreeWayMerge]
  rw [TreeCPTree.divDepth_cast]
  rfl

/-- Predicate characterizing membership in a list of pigeons `S : List (Fin (n + 1))`. -/
def listPred {α : Type} [DecidableEq α] (S : List α) (x : α) : Bool :=
  decide (x ∈ S)

private theorem listPred_append {α : Type} [DecidableEq α] (S₁ S₂ : List α) (x : α) :
    listPred (S₁ ++ S₂) x = (listPred S₁ x || listPred S₂ x) := by
  dsimp only [listPred]
  by_cases h1 : x ∈ S₁ <;> by_cases h2 : x ∈ S₂ <;>
    simp [List.mem_append, h1, h2]

private theorem disjoint_listPred {α : Type} [DecidableEq α] {S₁ S₂ : List α}
    (hdisj : ∀ x, x ∈ S₁ → x ∉ S₂) :
    ∀ x, !(listPred S₁ x && listPred S₂ x) = true := by
  intro x
  dsimp only [listPred]
  by_cases h1 : x ∈ S₁
  · have h2 := hdisj x h1
    simp [h1, h2]
  · simp [h1]

private theorem nodup_split_three {α : Type} {S : List α} (hnd : S.Nodup) (hlen : 3 ≤ S.length) :
    let q := S.length / 3
    let A := S.take q
    let rest := S.drop q
    let B := rest.take q
    let C := rest.drop q
    (A ++ B ++ C = S) ∧
    (A ++ B).Nodup ∧ (A ++ C).Nodup ∧ (B ++ C).Nodup ∧
    (∀ x, x ∈ A → x ∉ B) ∧ (∀ x, x ∈ A → x ∉ C) ∧ (∀ x, x ∈ B → x ∉ C) ∧
    (A ++ B).length < S.length ∧ (A ++ C).length < S.length ∧ (B ++ C).length < S.length ∧
    3 * (A ++ B).length ≤ 2 * S.length + 2 ∧
    3 * (A ++ C).length ≤ 2 * S.length + 2 ∧
    3 * (B ++ C).length ≤ 2 * S.length + 2 := by
  intro q A rest B C
  have hq_pos : 1 ≤ q := Nat.div_pos hlen (by decide)
  have hBC : B ++ C = rest := List.take_append_drop q rest
  have hABC : A ++ (B ++ C) = S := by rw [hBC]; exact List.take_append_drop q S
  have hABC' : A ++ B ++ C = S := by rw [List.append_assoc, hABC]
  have hndABC : (A ++ (B ++ C)).Nodup := hABC ▸ hnd
  obtain ⟨hndA, hndRest, hA_rest⟩ := List.nodup_append.mp hndABC
  obtain ⟨hndB, hndC, hB_C⟩ := List.nodup_append.mp hndRest
  have hA_B : ∀ x, x ∈ A → x ∉ B := fun x hxA hxB =>
    hA_rest x hxA x (List.mem_append_left C hxB) rfl
  have hA_C : ∀ x, x ∈ A → x ∉ C := fun x hxA hxC =>
    hA_rest x hxA x (List.mem_append_right B hxC) rfl
  have hB_C' : ∀ x, x ∈ B → x ∉ C := fun x hxB hxC => hB_C x hxB x hxC rfl
  have hndAB : (A ++ B).Nodup :=
    List.nodup_append.mpr ⟨hndA, hndB, fun x hx y hy hxy => hA_B x hx (hxy ▸ hy)⟩
  have hndAC : (A ++ C).Nodup :=
    List.nodup_append.mpr ⟨hndA, hndC, fun x hx y hy hxy => hA_C x hx (hxy ▸ hy)⟩
  have hndBC : (B ++ C).Nodup :=
    List.nodup_append.mpr ⟨hndB, hndC, fun x hx y hy hxy => hB_C' x hx (hxy ▸ hy)⟩
  have hlenA : A.length = q := by
    dsimp only [A]; rw [List.length_take]; exact Nat.min_eq_left (by omega)
  have hlenRest : rest.length = S.length - q := List.length_drop
  have hlenB : B.length = q := by
    dsimp only [B]; rw [List.length_take, hlenRest]; exact Nat.min_eq_left (by omega)
  have hlenC : C.length = S.length - 2 * q := by
    dsimp only [C]; rw [List.length_drop, hlenRest]; omega
  refine ⟨hABC', hndAB, hndAC, hndBC, hA_B, hA_C, hB_C', ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [List.length_append, hlenA, hlenB, hlenC] <;> omega

/-- **Balanced 3-Way Chvátal–Gomory Hole-Subset Tree Derivation (`O(log |S|)` CG-division depth):**
For any duplicate-free list `S` of pigeons and hole `j : Fin n`, derives `-∑_{i ∈ S} x_{i, j} ≥ -1`
via balanced 3-way CG merging with tree size `≤ 3 * (S.length - 2) ^ 4 + 3` and geometric division
depth bound `3 ^ t.divDepth ≤ 3 * 2 ^ t.divDepth * max 1 (S.length - 2)`. -/
def phpBalancedSubsetTree (n : Nat) (j : Fin n) :
    ∀ (k : Nat) (S : List (Fin (n + 1))), S.Nodup → S.length ≤ k →
    { t : TreeCPTree (phpCNF n) (phpHoleSubsetIneq n j (listPred S)) //
      t.size ≤ 3 * (S.length - 2) ^ 4 + 3 ∧
      3 ^ t.divDepth ≤ 3 * 2 ^ t.divDepth * max 1 (S.length - 2) ∧
      (S.length = 2 → t.size = 1) ∧
      (S.length ≤ 2 → t.divDepth = 0) }
  | _, [], _, _ =>
      ⟨(phpEmptySubsetTree n j).cast (by
        apply cpLineq_ext
        · intro v; dsimp only [phpHoleSubsetIneq, listPred]; simp
        · rfl), by
        rw [TreeCPTree.size_cast, TreeCPTree.divDepth_cast]
        dsimp only [phpEmptySubsetTree]
        rw [TreeCPTree.size_cast, TreeCPTree.divDepth_cast]
        dsimp only [TreeCPTree.size, TreeCPTree.divDepth]
        exact ⟨by simp, by simp, fun h => by simp at h, fun _ => rfl⟩⟩
  | _, [a], _, _ =>
      ⟨(phpSingletonTree n a j).cast (by
        apply cpLineq_ext
        · intro v; dsimp only [phpHoleSubsetIneq, listPred]; simp
        · rfl), by
        rw [TreeCPTree.size_cast, TreeCPTree.divDepth_cast]
        dsimp only [phpSingletonTree]
        rw [TreeCPTree.size_cast, TreeCPTree.divDepth_cast]
        dsimp only [TreeCPTree.size, TreeCPTree.divDepth]
        exact ⟨by simp, by simp, fun h => by simp at h, fun _ => rfl⟩⟩
  | _, [a, b], hnd, _ =>
      have hab : a ≠ b := by
        obtain ⟨h1, _⟩ := List.nodup_cons.mp hnd
        intro heq; subst heq; exact h1 List.mem_cons_self
      ⟨(phpPairTree n a b j hab).cast (by
        apply cpLineq_ext
        · intro v
          dsimp only [phpHoleSubsetIneq, listPred]
          simp only [List.mem_cons, List.not_mem_nil, or_false]
        · rfl), by
        have hsz1 : (phpPairTree n a b j hab).size = 1 := by
          dsimp only [phpPairTree]; split <;> rw [TreeCPTree.size_cast] <;> rfl
        have hdp0 : (phpPairTree n a b j hab).divDepth = 0 := by
          dsimp only [phpPairTree]; split <;> rw [TreeCPTree.divDepth_cast] <;> rfl
        rw [TreeCPTree.size_cast, TreeCPTree.divDepth_cast, hsz1, hdp0]
        exact ⟨by simp, by simp, fun _ => rfl, fun _ => rfl⟩⟩
  | 0, _ :: _ :: _ :: _, _, hle => by simp at hle
  | k + 1, a :: b :: c :: rest, hnd, hle => by
      let S := a :: b :: c :: rest
      have hSlen : S.length ≤ k + 1 := hle
      have hlen3 : 3 ≤ S.length := by simp [S]
      let q := S.length / 3
      let A := S.take q
      let R := S.drop q
      let B := R.take q
      let C := R.drop q
      obtain ⟨hABC, hndAB, hndAC, hndBC, hABd, hACd, hBCd,
        hABlt, hAClt, hBClt, hAB3, hAC3, hBC3⟩ := nodup_split_three hnd hlen3
      change (A ++ B).length < S.length at hABlt
      change (A ++ C).length < S.length at hAClt
      change (B ++ C).length < S.length at hBClt
      change 3 * (A ++ B).length ≤ 2 * S.length + 2 at hAB3
      change 3 * (A ++ C).length ≤ 2 * S.length + 2 at hAC3
      change 3 * (B ++ C).length ≤ 2 * S.length + 2 at hBC3
      have hABk : (A ++ B).length ≤ k := by omega
      have hACk : (A ++ C).length ≤ k := by omega
      have hBCk : (B ++ C).length ≤ k := by omega
      obtain ⟨tAB, hszAB, hdpAB, h2AB, hd0AB⟩ := phpBalancedSubsetTree n j k (A ++ B) hndAB hABk
      obtain ⟨tAC, hszAC, hdpAC, h2AC, hd0AC⟩ := phpBalancedSubsetTree n j k (A ++ C) hndAC hACk
      obtain ⟨tBC, hszBC, hdpBC, h2BC, hd0BC⟩ := phpBalancedSubsetTree n j k (B ++ C) hndBC hBCk
      have eqAB : phpHoleSubsetIneq n j (listPred (A ++ B)) =
          phpHoleSubsetIneq n j (fun i => listPred A i || listPred B i) :=
        cpLineq_ext (fun v => by dsimp only [phpHoleSubsetIneq]; rw [listPred_append]) rfl
      have eqAC : phpHoleSubsetIneq n j (listPred (A ++ C)) =
          phpHoleSubsetIneq n j (fun i => listPred A i || listPred C i) :=
        cpLineq_ext (fun v => by dsimp only [phpHoleSubsetIneq]; rw [listPred_append]) rfl
      have eqBC : phpHoleSubsetIneq n j (listPred (B ++ C)) =
          phpHoleSubsetIneq n j (fun i => listPred B i || listPred C i) :=
        cpLineq_ext (fun v => by dsimp only [phpHoleSubsetIneq]; rw [listPred_append]) rfl
      have eqAll : phpHoleSubsetIneq n j (fun i => listPred A i || listPred B i || listPred C i) =
          phpHoleSubsetIneq n j (listPred S) :=
        cpLineq_ext (fun v => by
          dsimp only [phpHoleSubsetIneq]
          have h1 : (listPred A (decodePhpVar n v).1 || listPred B (decodePhpVar n v).1 ||
                listPred C (decodePhpVar n v).1) = listPred S (decodePhpVar n v).1 := by
            rw [← listPred_append, ← listPred_append, hABC]
          simp only [h1]) rfl
      let merged := (phpThreeWayMerge
        (disjoint_listPred hABd) (disjoint_listPred hACd) (disjoint_listPred hBCd)
        (tAB.cast eqAB) (tAC.cast eqAC) (tBC.cast eqBC)).cast eqAll
      have hshrink : ∀ m : Nat, 3 * m ≤ 2 * S.length + 2 → 3 * (m - 2) ≤ 2 * (S.length - 2) := by
        intro m hm; omega
      refine ⟨merged, ?_, ?_, fun h => by change S.length = 2 at h; omega,
        fun h => by change S.length ≤ 2 at h; omega⟩
      · have hmsz : merged.size = tAB.size + tAC.size + tBC.size + 3 := by
          dsimp only [merged]
          rw [TreeCPTree.size_cast, phpThreeWayMerge_size, TreeCPTree.size_cast,
            TreeCPTree.size_cast, TreeCPTree.size_cast]
        rw [hmsz]
        have hpow4 : ∀ m : Nat, 3 * (m - 2) ≤ 2 * (S.length - 2) →
            81 * (m - 2) ^ 4 ≤ 16 * (S.length - 2) ^ 4 := fun m hm => by
          calc 81 * (m - 2) ^ 4 = 3 ^ 4 * (m - 2) ^ 4 := rfl
            _ = (3 * (m - 2)) ^ 4 := (Nat.mul_pow 3 (m - 2) 4).symm
            _ ≤ (2 * (S.length - 2)) ^ 4 := Nat.pow_le_pow_left hm 4
            _ = 16 * (S.length - 2) ^ 4 := Nat.mul_pow 2 (S.length - 2) 4
        have h4AB := hpow4 _ (hshrink _ hAB3)
        have h4AC := hpow4 _ (hshrink _ hAC3)
        have h4BC := hpow4 _ (hshrink _ hBC3)
        by_cases hS3 : S.length = 3
        · have hq1 : q = 1 := by dsimp only [q]; omega
          have hAB2 : (A ++ B).length = 2 := by
            simp only [List.length_append, A, B, R, List.length_take, List.length_drop, hq1, hS3]
            omega
          have hAC2 : (A ++ C).length = 2 := by
            simp only [List.length_append, A, C, R, List.length_take, List.length_drop, hq1, hS3]
            omega
          have hBC2 : (B ++ C).length = 2 := by
            simp only [List.length_append, B, C, R, List.length_take, List.length_drop, hq1, hS3]
            omega
          have h1 : tAB.size = 1 := h2AB hAB2
          have h2 : tAC.size = 1 := h2AC hAC2
          have h3 : tBC.size = 1 := h2BC hBC2
          change tAB.size + tAC.size + tBC.size + 3 ≤ 3 * (S.length - 2) ^ 4 + 3
          rw [h1, h2, h3, hS3]; decide
        · have hS4 : 4 ≤ S.length := by omega
          have h16 : 16 ≤ (S.length - 2) ^ 4 := by
            calc 16 = 2 ^ 4 := rfl
              _ ≤ (S.length - 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
          change tAB.size + tAC.size + tBC.size + 3 ≤ 3 * (S.length - 2) ^ 4 + 3
          omega
      · have hmdp : merged.divDepth =
            max (max tAB.divDepth tAC.divDepth) tBC.divDepth + 1 := by
          dsimp only [merged]
          rw [TreeCPTree.divDepth_cast, phpThreeWayMerge_divDepth, TreeCPTree.divDepth_cast,
            TreeCPTree.divDepth_cast, TreeCPTree.divDepth_cast]
        rw [hmdp]
        have hstep_dp : ∀ (m d : Nat), 3 * (m - 2) ≤ 2 * (S.length - 2) →
            3 ^ d ≤ 3 * 2 ^ d * max 1 (m - 2) →
            (m ≤ 2 → d = 0) →
            3 ^ (d + 1) ≤ 3 * 2 ^ (d + 1) * max 1 (S.length - 2) := by
          intro m d hm hd hd0
          have hmaxS : max 1 (S.length - 2) = S.length - 2 := Nat.max_eq_right (by omega)
          rw [hmaxS]
          by_cases hm2 : m ≤ 2
          · have hd_eq : d = 0 := hd0 hm2
            subst hd_eq
            have hS1 : 1 ≤ S.length - 2 := by omega
            simp only [Nat.zero_add, Nat.pow_one]
            omega
          · have hmaxm : max 1 (m - 2) = m - 2 := Nat.max_eq_right (by omega)
            rw [hmaxm] at hd
            calc 3 ^ (d + 1) = 3 * 3 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
              _ ≤ 3 * (3 * 2 ^ d * (m - 2)) := Nat.mul_le_mul_left 3 hd
              _ = 3 * 2 ^ d * (3 * (m - 2)) := by ac_rfl
              _ ≤ 3 * 2 ^ d * (2 * (S.length - 2)) := Nat.mul_le_mul_left _ hm
              _ = 3 * (2 ^ d * 2) * (S.length - 2) := by ac_rfl
              _ = 3 * 2 ^ (d + 1) * (S.length - 2) := by rw [← Nat.pow_succ]
        have hAB_ok := hstep_dp _ tAB.divDepth (hshrink _ hAB3) hdpAB hd0AB
        have hAC_ok := hstep_dp _ tAC.divDepth (hshrink _ hAC3) hdpAC hd0AC
        have hBC_ok := hstep_dp _ tBC.divDepth (hshrink _ hBC3) hdpBC hd0BC
        change 3 ^ (max (max tAB.divDepth tAC.divDepth) tBC.divDepth + 1) ≤
          3 * 2 ^ (max (max tAB.divDepth tAC.divDepth) tBC.divDepth + 1) * max 1 (S.length - 2)
        by_cases h1 : max tAB.divDepth tAC.divDepth ≤ tBC.divDepth
        · rw [Nat.max_eq_right h1]; exact hBC_ok
        · rw [Nat.max_eq_left (by omega)]
          by_cases h2 : tAB.divDepth ≤ tAC.divDepth
          · rw [Nat.max_eq_right h2]; exact hAC_ok
          · rw [Nat.max_eq_left (by omega)]; exact hAB_ok

/-- Logarithmic consequence of the geometric bound `3 ^ d ≤ 3 * 2 ^ d * m`: `d ≤ 2 * Nat.log 2 m + 6`. -/
theorem divDepth_log_bound_of_geom {d m : Nat} (hm : 1 ≤ m)
    (h : 3 ^ d ≤ 3 * 2 ^ d * m) : d ≤ 2 * Nat.log 2 m + 6 := by
  have hpow9 : ∀ k : Nat, 2 ^ k * 4 ^ k ≤ 9 ^ k := fun k => by
    calc 2 ^ k * 4 ^ k = (2 * 4) ^ k := (Nat.mul_pow 2 4 k).symm
      _ = 8 ^ k := rfl
      _ ≤ 9 ^ k := Nat.pow_le_pow_left (by decide) k
  have hhalf : 2 ^ (d / 2) ≤ 3 * m := by
    have hd2 : 2 * (d / 2) ≤ d := by omega
    have hstep1 : 3 ^ (2 * (d / 2)) ≤ 3 * 2 ^ (2 * (d / 2)) * m := by
      have hge : 3 ^ (2 * (d / 2)) * 2 ^ (d - 2 * (d / 2)) ≤ 3 ^ d := by
        have hsub : d = 2 * (d / 2) + (d - 2 * (d / 2)) := by omega
        calc 3 ^ (2 * (d / 2)) * 2 ^ (d - 2 * (d / 2))
            ≤ 3 ^ (2 * (d / 2)) * 3 ^ (d - 2 * (d / 2)) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
          _ = 3 ^ (2 * (d / 2) + (d - 2 * (d / 2))) := (Nat.pow_add _ _ _).symm
          _ = 3 ^ d := by rw [← hsub]
      have h2split : 2 ^ d = 2 ^ (2 * (d / 2)) * 2 ^ (d - 2 * (d / 2)) := by
        have hsub : d = 2 * (d / 2) + (d - 2 * (d / 2)) := by omega
        conv_lhs => rw [hsub, Nat.pow_add]
      have hmul : 3 ^ (2 * (d / 2)) * 2 ^ (d - 2 * (d / 2)) ≤
          (3 * 2 ^ (2 * (d / 2)) * m) * 2 ^ (d - 2 * (d / 2)) := by
        calc 3 ^ (2 * (d / 2)) * 2 ^ (d - 2 * (d / 2))
            ≤ 3 ^ d := hge
          _ ≤ 3 * 2 ^ d * m := h
          _ = 3 * (2 ^ (2 * (d / 2)) * 2 ^ (d - 2 * (d / 2))) * m := by rw [h2split]
          _ = (3 * 2 ^ (2 * (d / 2)) * m) * 2 ^ (d - 2 * (d / 2)) := by ac_rfl
      exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by decide))
    have h9 : 9 ^ (d / 2) = 3 ^ (2 * (d / 2)) := by rw [Nat.pow_mul]
    have h4 : 4 ^ (d / 2) = 2 ^ (2 * (d / 2)) := by rw [Nat.pow_mul]
    have hcomb : 2 ^ (d / 2) * 4 ^ (d / 2) ≤ (3 * m) * 4 ^ (d / 2) := by
      calc 2 ^ (d / 2) * 4 ^ (d / 2) ≤ 9 ^ (d / 2) := hpow9 (d / 2)
        _ = 3 ^ (2 * (d / 2)) := h9
        _ ≤ 3 * 2 ^ (2 * (d / 2)) * m := hstep1
        _ = (3 * m) * 4 ^ (d / 2) := by rw [← h4]; ac_rfl
    exact Nat.le_of_mul_le_mul_right hcomb (Nat.pow_pos (by decide))
  have hlog : d / 2 ≤ Nat.log 2 (3 * m) := Nat.le_log_of_pow_le (by decide) hhalf
  have h3m : 3 * m < 2 ^ (Nat.log 2 m + 3) := by
    have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by decide) m
    have h2 : 2 ^ (Nat.log 2 m + 3) = 4 * 2 ^ (Nat.log 2 m + 1) := by
      have hadd : Nat.log 2 m + 3 = (Nat.log 2 m + 1) + 2 := by omega
      rw [hadd, Nat.pow_add, Nat.mul_comm]
    omega
  have hlog3 : Nat.log 2 (3 * m) < Nat.log 2 m + 3 :=
    Nat.log_lt_of_lt_pow (by omega) h3m
  omega

/-- Target prefix-hole inequality `-∑_{j < k} ∑_{i < n + 1} x_{i, j} ≥ -k`. -/
def phpPrefixHolesIneq (n k : Nat) : CPLineq ((n + 1) * n) where
  coeffs := fun v => if (decodePhpVar n v).2.val < k then -1 else 0
  rhs := -(k : Int)

/-- Target prefix-pigeon inequality `∑_{i < k} ∑_{j < n} x_{i, j} ≥ k`. -/
def phpPrefixPigeonsIneq (n k : Nat) : CPLineq ((n + 1) * n) where
  coeffs := fun v => if (decodePhpVar n v).1.val < k then 1 else 0
  rhs := (k : Int)

private theorem clauseToCPLineq_phpTotality (n : Nat) (i : Fin (n + 1)) :
    clauseToCPLineq (phpTotalityClause n i) =
      ⟨fun v => if (decodePhpVar n v).1 == i then 1 else 0, 1⟩ := by
  apply cpLineq_ext
  · intro v
    dsimp only [clauseToCPLineq, phpTotalityClause]
    rw [intSum_map]
    by_cases hi : (decodePhpVar n v).1 = i
    · have hsingle := intSum_single_local (List.nodup_finRange n)
        (List.mem_finRange (decodePhpVar n v).2)
        (fun j : Fin n => if phpVar n i j == v then (1 : Int) else 0)
        fun j _ hne => by
          have hbf : (phpVar n i j == v) = false := decide_eq_false fun heq => by
            have hd := congrArg (decodePhpVar n) heq
            rw [decodePhpVar_phpVar] at hd
            exact hne (congrArg Prod.snd hd)
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      have hself : (phpVar n i (decodePhpVar n v).2 == v) = true := by
        rw [← hi, phpVar_decodePhpVar]; exact beq_self_eq_true v
      change intSum (List.finRange n) (fun j : Fin n => if phpVar n i j == v then (1 : Int) else 0) = _
      rw [hsingle]
      simp only [hi, beq_self_eq_true, hself, ↓reduceIte]
    · have hzero : intSum (List.finRange n)
          (fun j : Fin n => if phpVar n i j == v then (1 : Int) else 0) = 0 :=
        intSum_zero_local _ _ fun j _ => by
          have hbf : (phpVar n i j == v) = false := decide_eq_false fun heq => by
            have hd := congrArg (decodePhpVar n) heq
            rw [decodePhpVar_phpVar] at hd
            exact hi (congrArg Prod.fst hd).symm
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      have hbf : ((decodePhpVar n v).1 == i) = false := decide_eq_false hi
      change intSum (List.finRange n) (fun j : Fin n => if phpVar n i j == v then (1 : Int) else 0) = _
      rw [hzero]
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
  · dsimp only [clauseToCPLineq, phpTotalityClause]
    rw [intSum_map]
    change 1 - intSum (List.finRange n) (fun _ : Fin n => (0 : Int)) = 1
    have hz : intSum (List.finRange n) (fun _ : Fin n => (0 : Int)) = 0 :=
      intSum_zero_local _ _ fun _ _ => rfl
    rw [hz]; omega

/-- Zero inequality `0 ≥ 0` derived in `2` tree nodes (for any `n ≥ 1`). -/
def phpZeroTree (n : Nat) (hn : 1 ≤ n) :
    TreeCPTree (phpCNF n) ⟨fun _ => 0, 0⟩ :=
  let v₀ : Fin ((n + 1) * n) := phpVar n ⟨0, Nat.succ_pos n⟩ ⟨0, hn⟩
  (TreeCPTree.scale 0 (TreeCPTree.axiomNonneg v₀)).cast (by
    apply cpLineq_ext
    · intro v; dsimp only [CPLineq.scale]; omega
    · dsimp only [CPLineq.scale]; omega)

/-- Sum all `k ≤ n + 1` pigeon totality axioms in a `TreeCPTree` of size `≤ 2 * k + 2` and
division depth `0`. -/
def phpSumPigeonsTree (n : Nat) (hn : 1 ≤ n) :
    ∀ (k : Nat), k ≤ n + 1 →
    { t : TreeCPTree (phpCNF n) (phpPrefixPigeonsIneq n k) //
      t.size ≤ 2 * k + 2 ∧ t.divDepth = 0 }
  | 0, _ =>
      ⟨(phpZeroTree n hn).cast (by
        apply cpLineq_ext
        · intro v; dsimp only [phpPrefixPigeonsIneq]; simp
        · dsimp only [phpPrefixPigeonsIneq]; rfl),
        by
          rw [TreeCPTree.size_cast]; dsimp only [phpZeroTree]; rw [TreeCPTree.size_cast]
          dsimp only [TreeCPTree.size]; omega,
        by
          rw [TreeCPTree.divDepth_cast]; dsimp only [phpZeroTree]; rw [TreeCPTree.divDepth_cast]
          rfl⟩
  | k + 1, hk => by
      obtain ⟨prev, hpsz, hpdp⟩ := phpSumPigeonsTree n hn k (by omega)
      let i : Fin (n + 1) := ⟨k, hk⟩
      let ax := (TreeCPTree.axiomClause _ (phpTotalityClause_mem n i)).cast
        (clauseToCPLineq_phpTotality n i)
      refine ⟨(TreeCPTree.add prev ax).cast (by
        apply cpLineq_ext
        · intro v
          dsimp only [CPLineq.add, phpPrefixPigeonsIneq]
          by_cases hlt : (decodePhpVar n v).1.val < k
          · have hne : ((decodePhpVar n v).1 == i) = false := decide_eq_false fun h => by
              have hv := congrArg Fin.val h; dsimp only [i] at hv; omega
            have hlt1 : (decodePhpVar n v).1.val < k + 1 := by omega
            simp only [hlt, hne, hlt1, ↓reduceIte, Bool.false_eq_true, Int.add_zero]
          · by_cases heq : (decodePhpVar n v).1 = i
            · have hbe : ((decodePhpVar n v).1 == i) = true := decide_eq_true heq
              have hlt1 : (decodePhpVar n v).1.val < k + 1 := by rw [heq]; dsimp only [i]; omega
              simp only [hlt, hbe, hlt1, ↓reduceIte, Int.zero_add]
            · have hbe : ((decodePhpVar n v).1 == i) = false := decide_eq_false heq
              have hne : (decodePhpVar n v).1.val ≠ k := fun h => heq (Fin.ext h)
              have hnot1 : ¬((decodePhpVar n v).1.val < k + 1) := by omega
              simp only [hlt, hbe, hnot1, ↓reduceIte, Bool.false_eq_true, Int.add_zero]
        · dsimp only [CPLineq.add, phpPrefixPigeonsIneq]; omega), ?_, ?_⟩
      · rw [TreeCPTree.size_cast]; dsimp only [TreeCPTree.size, ax]; rw [TreeCPTree.size_cast]
        dsimp only [TreeCPTree.size]; omega
      · rw [TreeCPTree.divDepth_cast]; dsimp only [TreeCPTree.divDepth, ax]
        rw [TreeCPTree.divDepth_cast, hpdp]; rfl

/-- Sum all `k ≤ n` balanced hole-capacity trees `-∑_{i} x_{i, j} ≥ -1`. -/
def phpSumBalancedHolesTree (n : Nat) (hn : 1 ≤ n) :
    ∀ (k : Nat), k ≤ n →
    { t : TreeCPTree (phpCNF n) (phpPrefixHolesIneq n k) //
      t.size ≤ 2 + k * (3 * (n - 1) ^ 4 + 4) ∧
      t.divDepth ≤ 2 * Nat.log 2 (n + 1) + 6 }
  | 0, _ =>
      ⟨(phpZeroTree n hn).cast (by
        apply cpLineq_ext
        · intro v; dsimp only [phpPrefixHolesIneq]; simp
        · dsimp only [phpPrefixHolesIneq]; rfl),
        by
          rw [TreeCPTree.size_cast]; dsimp only [phpZeroTree]; rw [TreeCPTree.size_cast]
          dsimp only [TreeCPTree.size]; omega,
        by
          rw [TreeCPTree.divDepth_cast]; dsimp only [phpZeroTree]; rw [TreeCPTree.divDepth_cast]
          dsimp only [TreeCPTree.divDepth]; omega⟩
  | k + 1, hk => by
      obtain ⟨prev, hpsz, hpdp⟩ := phpSumBalancedHolesTree n hn k (by omega)
      let j : Fin n := ⟨k, hk⟩
      let allP := List.finRange (n + 1)
      obtain ⟨htree, hsz, hdp, _, _⟩ := phpBalancedSubsetTree n j (n + 1) allP
        (List.nodup_finRange (n + 1)) (by simp [allP])
      have hall_len : allP.length = n + 1 := List.length_finRange
      have hdp_log : htree.divDepth ≤ 2 * Nat.log 2 (n + 1) + 6 := by
        have hm1 : 1 ≤ max 1 (allP.length - 2) := Nat.le_max_left _ _
        have h1 := divDepth_log_bound_of_geom hm1 hdp
        have hle_m : max 1 (allP.length - 2) ≤ n + 1 := by rw [hall_len]; omega
        have hlog_le : Nat.log 2 (max 1 (allP.length - 2)) ≤ Nat.log 2 (n + 1) :=
          Nat.log_mono_right hle_m
        omega
      refine ⟨(TreeCPTree.add prev htree).cast (by
        apply cpLineq_ext
        · intro v
          dsimp only [CPLineq.add, phpPrefixHolesIneq, phpHoleSubsetIneq, listPred]
          have hmem : decide ((decodePhpVar n v).1 ∈ allP) = true :=
            decide_eq_true (List.mem_finRange _)
          simp only [hmem, Bool.and_true]
          by_cases hlt : (decodePhpVar n v).2.val < k
          · have hne : ((decodePhpVar n v).2 == j) = false := decide_eq_false fun h => by
              have hv := congrArg Fin.val h; dsimp only [j] at hv; omega
            have hlt1 : (decodePhpVar n v).2.val < k + 1 := by omega
            simp only [hlt, hne, hlt1, ↓reduceIte, Bool.false_eq_true, Int.add_zero]
          · by_cases heq : (decodePhpVar n v).2 = j
            · have hbe : ((decodePhpVar n v).2 == j) = true := decide_eq_true heq
              have hlt1 : (decodePhpVar n v).2.val < k + 1 := by rw [heq]; dsimp only [j]; omega
              simp only [hlt, hbe, hlt1, ↓reduceIte, Int.zero_add]
            · have hbe : ((decodePhpVar n v).2 == j) = false := decide_eq_false heq
              have hne : (decodePhpVar n v).2.val ≠ k := fun h => heq (Fin.ext h)
              have hnot1 : ¬((decodePhpVar n v).2.val < k + 1) := by omega
              simp only [hlt, hbe, hnot1, ↓reduceIte, Bool.false_eq_true, Int.add_zero]
        · dsimp only [CPLineq.add, phpPrefixHolesIneq, phpHoleSubsetIneq]; omega), ?_, ?_⟩
      · simp only [TreeCPTree.size_cast, TreeCPTree.size]
        rw [hall_len] at hsz
        have hsub : n + 1 - 2 = n - 1 := by omega
        rw [hsub] at hsz
        have hmul : (k + 1) * (3 * (n - 1) ^ 4 + 4) =
            k * (3 * (n - 1) ^ 4 + 4) + (3 * (n - 1) ^ 4 + 4) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
      · simp only [TreeCPTree.divDepth_cast, TreeCPTree.divDepth]
        exact Nat.max_le.mpr ⟨hpdp, hdp_log⟩

/-- **Balanced 3-Way Chvátal–Gomory `TreeCP` Refutation of `phpCNF n` (`O(log n)` CG-Division Depth):**
For every `n`, constructs an explicit `TreeCPProof (phpCNF n)` using balanced 3-way subset
merging with total size `≤ 6 * (n + 1) ^ 5` and Chvátal–Gomory division depth
`≤ 2 * Nat.log 2 (n + 1) + 6`. -/
def php_treeCP_balanced_3way_refutation (n : Nat) :
    { π : TreeCPProof (phpCNF n) //
      π.size ≤ 6 * (n + 1) ^ 5 ∧ π.tree.divDepth ≤ 2 * Nat.log 2 (n + 1) + 6 } := by
  by_cases hn : n = 0
  · subst hn
    let c₀ := phpTotalityClause 0 ⟨0, Nat.succ_pos 0⟩
    have hc₀ : c₀ ∈ phpCNF 0 := phpTotalityClause_mem 0 ⟨0, Nat.succ_pos 0⟩
    refine ⟨{
      ineq := clauseToCPLineq c₀
      tree := TreeCPTree.axiomClause c₀ hc₀
      contra := by
        dsimp only [CPLineq.isContradiction, clauseToCPLineq, c₀, phpTotalityClause]
        decide }, by simp [TreeCPProof.size, TreeCPTree.size], by simp [TreeCPTree.divDepth]⟩
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    obtain ⟨tP, hPsz, hPdp⟩ := phpSumPigeonsTree n hn1 (n + 1) (Nat.le_refl _)
    obtain ⟨tH, hHsz, hHdp⟩ := phpSumBalancedHolesTree n hn1 n (Nat.le_refl _)
    let combined : TreeCPTree (phpCNF n) ⟨fun _ => 0, 1⟩ := (TreeCPTree.add tP tH).cast (by
      apply cpLineq_ext
      · intro v
        dsimp only [CPLineq.add, phpPrefixPigeonsIneq, phpPrefixHolesIneq]
        have h1 := (decodePhpVar n v).1.isLt
        have h2 := (decodePhpVar n v).2.isLt
        simp only [h1, h2, ↓reduceIte]; omega
      · dsimp only [CPLineq.add, phpPrefixPigeonsIneq, phpPrefixHolesIneq]; omega)
    refine ⟨{
      ineq := ⟨fun _ => 0, 1⟩
      tree := combined
      contra := by
        dsimp only [CPLineq.isContradiction]
        simp only [Bool.and_eq_true, List.all_eq_true, beq_self_eq_true, decide_eq_true_eq]
        exact ⟨fun _ _ => trivial, by decide⟩ }, ?_, ?_⟩
    · show combined.size ≤ 6 * (n + 1) ^ 5
      dsimp only [combined]
      rw [TreeCPTree.size_cast, TreeCPTree.size]
      have hle4 : (n - 1) ^ 4 ≤ (n + 1) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      have hpow5 : (n + 1) * (n + 1) ^ 4 = (n + 1) ^ 5 := by
        rw [Nat.mul_comm, ← Nat.pow_succ]
      have hn4 : n + 1 ≤ (n + 1) ^ 4 := by
        calc n + 1 = (n + 1) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (n + 1) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
      have h1 : n * (3 * (n - 1) ^ 4 + 4) ≤ 3 * (n + 1) ^ 5 + 4 * (n + 1) ^ 4 := by
        have h4le : 4 * n ≤ 4 * (n + 1) ^ 4 := by omega
        calc n * (3 * (n - 1) ^ 4 + 4)
            = 3 * (n * (n - 1) ^ 4) + 4 * n := by rw [Nat.mul_add]; ac_rfl
          _ ≤ 3 * ((n + 1) * (n + 1) ^ 4) + 4 * (n + 1) ^ 4 :=
              Nat.add_le_add (Nat.mul_le_mul_left 3 (Nat.mul_le_mul (by omega) hle4)) h4le
          _ = 3 * (n + 1) ^ 5 + 4 * (n + 1) ^ 4 := by rw [hpow5]
      have h3 : 4 * (n + 1) ^ 4 + 2 * (n + 1) + 5 ≤ 3 * (n + 1) ^ 5 := by
        have hge2 : 2 ≤ n + 1 := by omega
        have hmul5 : 2 * (n + 1) ^ 4 ≤ (n + 1) ^ 5 := by
          rw [← hpow5]; exact Nat.mul_le_mul_right _ hge2
        have h4ge16 : 8 * (n + 1) ≤ (n + 1) ^ 4 := by
          have h3ge8 : 8 ≤ (n + 1) ^ 3 := by
            calc 8 = 2 ^ 3 := rfl
              _ ≤ (n + 1) ^ 3 := Nat.pow_le_pow_left hge2 3
          calc 8 * (n + 1) ≤ (n + 1) ^ 3 * (n + 1) := Nat.mul_le_mul_right _ h3ge8
            _ = (n + 1) ^ 4 := (Nat.pow_succ (n + 1) 3).symm
        omega
      omega
    · dsimp only [combined]
      rw [TreeCPTree.divDepth_cast, TreeCPTree.divDepth, hPdp]
      exact Nat.max_le.mpr ⟨Nat.zero_le _, hHdp⟩

/-! ### Cook–Coullard–Turán `O(n^3)` Linear-Chain `TreeCP` Refutation of `phpCNF n` -/

private def phpLinearAddLoop (n m : Nat) (hm : m + 1 < n + 1) (j : Fin n)
    (t0 : TreeCPTree (phpCNF n)
      ⟨fun v => if (decodePhpVar n v).2 == j && (decodePhpVar n v).1.val ≤ m then -(m : Int) else 0,
        -(m : Int)⟩) :
    ∀ (k : Nat), k ≤ m + 1 →
    { t : TreeCPTree (phpCNF n)
        ⟨fun v =>
          if (decodePhpVar n v).2 == j then
            (if (decodePhpVar n v).1.val ≤ m then -(m : Int) else 0) +
            (if (decodePhpVar n v).1.val < k then -1 else 0) +
            (if (decodePhpVar n v).1.val == m + 1 then -(k : Int) else 0)
          else 0,
          -((m : Int) + (k : Int))⟩ //
      t.size = t0.size + 2 * k }
  | 0, _ =>
      ⟨t0.cast (by
        apply cpLineq_ext
        · intro v
          by_cases hj : ((decodePhpVar n v).2 == j) = true
          · simp only [hj, Bool.true_and, ↓reduceIte, Nat.not_lt_zero, Int.ofNat_zero,
              Int.neg_zero, Int.add_zero]
            by_cases heq : ((decodePhpVar n v).1.val == m + 1) = true <;>
              simp only [heq, ↓reduceIte, Bool.false_eq_true, Int.add_zero, decide_eq_true_eq]
          · simp only [hj, Bool.false_eq_true, Bool.false_and, ↓reduceIte]
        · simp only [Int.ofNat_zero, Int.add_zero]), by rw [TreeCPTree.size_cast]; omega⟩
  | k + 1, hk => by
      obtain ⟨prev, hpsz⟩ := phpLinearAddLoop n m hm j t0 k (by omega)
      let i₁ : Fin (n + 1) := ⟨k, by omega⟩
      let i₂ : Fin (n + 1) := ⟨m + 1, hm⟩
      have hne : i₁ ≠ i₂ := fun h => by
        have hv := congrArg Fin.val h; dsimp only [i₁, i₂] at hv; omega
      let ax := phpPairTree n i₁ i₂ j hne
      have hax_sz : ax.size = 1 := by
        dsimp only [ax, phpPairTree]; split <;> rw [TreeCPTree.size_cast] <;> rfl
      refine ⟨(TreeCPTree.add prev ax).cast (by
        apply cpLineq_ext
        · intro v
          dsimp only [CPLineq.add, phpHoleSubsetIneq]
          cases hj : ((decodePhpVar n v).2 == j)
          · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.add_zero]
          · simp only [Bool.true_and, ↓reduceIte]
            by_cases h1 : (decodePhpVar n v).1 = i₁
            · rw [h1]; dsimp only [i₁]
              have hlem : k ≤ m := by omega
              have hlt1 : k < k + 1 := Nat.lt_succ_self k
              have hnotlt : ¬(k < k) := Nat.lt_irrefl k
              have hnem : (k == m + 1) = false := decide_eq_false (by omega)
              simp only [hlem, hlt1, hnotlt, hnem, true_or, decide_true, ↓reduceIte,
                Bool.false_eq_true, Int.add_zero]
            · by_cases h2 : (decodePhpVar n v).1 = i₂
              · rw [h2]; dsimp only [i₂]
                have hnotlem : ¬(m + 1 ≤ m) := by omega
                have hnotlt : ¬(m + 1 < k) := by omega
                have hnotlt1 : ¬(m + 1 < k + 1) := by omega
                have heqm : (m + 1 == m + 1) = true := decide_eq_true rfl
                simp only [hnotlem, hnotlt, hnotlt1, heqm, or_true, decide_true, ↓reduceIte,
                  Int.zero_add]
                omega
              · have hne1 : (decodePhpVar n v).1.val ≠ k := fun h => h1 (Fin.ext h)
                have hne2 : (decodePhpVar n v).1.val ≠ m + 1 := fun h => h2 (Fin.ext h)
                have hnem : ((decodePhpVar n v).1.val == m + 1) = false :=
                  decide_eq_false hne2
                have hiff : ((decodePhpVar n v).1.val < k + 1) ↔
                    ((decodePhpVar n v).1.val < k) := by omega
                simp only [h1, h2, or_self, decide_false, Bool.false_eq_true, ↓reduceIte, hnem,
                  hiff]
                omega
        · dsimp only [CPLineq.add, phpHoleSubsetIneq]; omega), ?_⟩
      simp only [TreeCPTree.size_cast, TreeCPTree.size, hpsz, hax_sz]; omega

private theorem ceilDiv_neg_two_mul_add_one_local (m : Nat) :
    ceilDiv (-(2 * (m : Int) + 1)) (m + 1) = -1 := by
  dsimp only [ceilDiv]
  have h1 : -(-(2 * (m : Int) + 1)) = (2 * (m : Int) + 1) := by omega
  have h2 : (2 * (m : Int) + 1) / ((m + 1 : Nat) : Int) = 1 := by
    have hq : 2 * (m : Int) + 1 = ((m + 1 : Nat) : Int) * 1 + (m : Int) := by omega
    rw [hq, Int.mul_add_ediv_left _ _ (by omega),
      Int.ediv_eq_zero_of_lt (by omega) (by omega), Int.add_zero]
  rw [h1, h2]

private def phpLinearHoleTree (n : Nat) (j : Fin n) :
    ∀ (m : Nat), m < n + 1 →
    { t : TreeCPTree (phpCNF n)
        (phpHoleSubsetIneq n j (fun i => decide (i.val ≤ m))) //
      t.size ≤ (m + 1) * (m + 4) }
  | 0, _ =>
      ⟨(phpSingletonTree n ⟨0, Nat.succ_pos n⟩ j).cast (by
        apply cpLineq_ext
        · intro v
          dsimp only [phpHoleSubsetIneq]
          have hiff : ((decodePhpVar n v).1 = ⟨0, Nat.succ_pos n⟩) ↔
              ((decodePhpVar n v).1.val ≤ 0) := by
            constructor
            · intro h; rw [h]
            · intro h; exact Fin.ext (Nat.eq_zero_of_le_zero h)
          simp only [hiff]
        · rfl), by
        rw [TreeCPTree.size_cast]; dsimp only [phpSingletonTree]; rw [TreeCPTree.size_cast]
        dsimp only [TreeCPTree.size]; decide⟩
  | m + 1, hm => by
      obtain ⟨prev, hpsz⟩ := phpLinearHoleTree n j m (by omega)
      let scaled : TreeCPTree (phpCNF n)
          ⟨fun v => if (decodePhpVar n v).2 == j && (decodePhpVar n v).1.val ≤ m then -(m : Int) else 0,
            -(m : Int)⟩ := (TreeCPTree.scale m prev).cast (by
        apply cpLineq_ext
        · intro v
          dsimp only [CPLineq.scale, phpHoleSubsetIneq]
          cases ((decodePhpVar n v).2 == j && decide ((decodePhpVar n v).1.val ≤ m)) <;>
            simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_neg_one, Int.mul_zero]
        · dsimp only [CPLineq.scale, phpHoleSubsetIneq]; exact Int.mul_neg_one (m : Int))
      obtain ⟨loop, hlsz⟩ := phpLinearAddLoop n m hm j scaled (m + 1) (Nat.le_refl _)
      have hdiv : ∀ v ∈ List.finRange ((n + 1) * n),
          (if (decodePhpVar n v).2 == j then
            (if (decodePhpVar n v).1.val ≤ m then -(m : Int) else 0) +
            (if (decodePhpVar n v).1.val < m + 1 then -1 else 0) +
            (if (decodePhpVar n v).1.val == m + 1 then -((m + 1 : Nat) : Int) else 0)
          else 0) % ((m + 1 : Nat) : Int) = 0 := by
        intro v _
        cases hj : ((decodePhpVar n v).2 == j)
        · simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_emod]
        · simp only [↓reduceIte]
          by_cases hle : (decodePhpVar n v).1.val ≤ m
          · have hlt : (decodePhpVar n v).1.val < m + 1 := by omega
            have hne : ((decodePhpVar n v).1.val == m + 1) = false := decide_eq_false (by omega)
            simp only [hle, hlt, hne, ↓reduceIte, Bool.false_eq_true, Int.add_zero]
            have heq : -(m : Int) + -1 = -((m + 1 : Nat) : Int) := by omega
            rw [heq, Int.neg_emod_self]
          · have hnotlt : ¬((decodePhpVar n v).1.val < m + 1) := by omega
            by_cases heq1 : (decodePhpVar n v).1.val = m + 1
            · have hb1 : ((decodePhpVar n v).1.val == m + 1) = true := decide_eq_true heq1
              simp only [hle, hnotlt, hb1, ↓reduceIte, Int.add_zero, Int.zero_add, Int.neg_emod_self]
            · have hb1 : ((decodePhpVar n v).1.val == m + 1) = false := decide_eq_false heq1
              simp only [hle, hnotlt, hb1, ↓reduceIte, Bool.false_eq_true, Int.add_zero, Int.zero_emod]
      let divT : TreeCPTree (phpCNF n)
          (phpHoleSubsetIneq n j (fun i => decide (i.val ≤ m + 1))) :=
        (TreeCPTree.div (m + 1) (Nat.succ_pos m) hdiv loop).cast (by
        apply cpLineq_ext
        · intro v
          dsimp only [CPLineq.div, phpHoleSubsetIneq]
          cases hj : ((decodePhpVar n v).2 == j)
          · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.zero_ediv]
          · simp only [Bool.true_and, ↓reduceIte]
            by_cases hle : (decodePhpVar n v).1.val ≤ m
            · have hlt : (decodePhpVar n v).1.val < m + 1 := by omega
              have hle1 : (decodePhpVar n v).1.val ≤ m + 1 := by omega
              have hne : ((decodePhpVar n v).1.val == m + 1) = false := decide_eq_false (by omega)
              simp only [hle, hlt, hle1, hne, decide_true, ↓reduceIte, Bool.false_eq_true,
                Int.add_zero]
              have heq : -(m : Int) + -1 = -((m + 1 : Nat) : Int) := by omega
              rw [heq, Int.neg_ediv_of_dvd (Int.dvd_refl _),
                Int.ediv_self (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero m))]
            · have hnotlt : ¬((decodePhpVar n v).1.val < m + 1) := by omega
              by_cases heq1 : (decodePhpVar n v).1.val = m + 1
              · have hb1 : ((decodePhpVar n v).1.val == m + 1) = true := decide_eq_true heq1
                have hle1 : (decodePhpVar n v).1.val ≤ m + 1 := by omega
                simp only [hle, hnotlt, hb1, hle1, decide_true, ↓reduceIte, Int.add_zero,
                  Int.zero_add]
                rw [Int.neg_ediv_of_dvd (Int.dvd_refl _),
                  Int.ediv_self (Int.ofNat_ne_zero.mpr (Nat.succ_ne_zero m))]
              · have hb1 : ((decodePhpVar n v).1.val == m + 1) = false := decide_eq_false heq1
                have hnotle1 : ¬((decodePhpVar n v).1.val ≤ m + 1) := by omega
                simp only [hle, hnotlt, hb1, hnotle1, decide_false, ↓reduceIte, Bool.false_eq_true,
                  Int.add_zero, Int.zero_ediv]
        · dsimp only [CPLineq.div, phpHoleSubsetIneq]
          have hr : -((m : Int) + ((m + 1 : Nat) : Int)) = -(2 * (m : Int) + 1) := by omega
          rw [hr]; exact ceilDiv_neg_two_mul_add_one_local m)
      refine ⟨divT, ?_⟩
      have hsz_eq : divT.size = prev.size + 2 * m + 4 := by
        dsimp only [divT, scaled]
        rw [TreeCPTree.size_cast, TreeCPTree.size, hlsz, TreeCPTree.size_cast, TreeCPTree.size]
        omega
      show divT.size ≤ (m + 2) * (m + 5)
      rw [hsz_eq]
      have hmul : (m + 2) * (m + 5) = (m + 1) * (m + 4) + 2 * m + 6 := by
        calc (m + 2) * (m + 5) = (m + 1) * (m + 5) + (m + 5) := Nat.succ_mul (m + 1) (m + 5)
          _ = (m + 1) * (m + 4) + (m + 1) + (m + 5) := by rw [Nat.mul_succ]
          _ = (m + 1) * (m + 4) + 2 * m + 6 := by omega
      omega

private def phpSumLinearHolesTree (n : Nat) (hn : 1 ≤ n) :
    ∀ (k : Nat), k ≤ n →
    { t : TreeCPTree (phpCNF n) (phpPrefixHolesIneq n k) //
      t.size ≤ 2 + k * ((n + 1) * (n + 4) + 1) }
  | 0, _ =>
      ⟨(phpZeroTree n hn).cast (by
        apply cpLineq_ext
        · intro v; dsimp only [phpPrefixHolesIneq]; simp
        · dsimp only [phpPrefixHolesIneq]; rfl),
        by
          rw [TreeCPTree.size_cast]; dsimp only [phpZeroTree]; rw [TreeCPTree.size_cast]
          dsimp only [TreeCPTree.size]; omega⟩
  | k + 1, hk => by
      obtain ⟨prev, hpsz⟩ := phpSumLinearHolesTree n hn k (by omega)
      let j : Fin n := ⟨k, hk⟩
      obtain ⟨htree, hsz⟩ := phpLinearHoleTree n j n (Nat.lt_succ_self n)
      refine ⟨(TreeCPTree.add prev htree).cast (by
        apply cpLineq_ext
        · intro v
          dsimp only [CPLineq.add, phpPrefixHolesIneq, phpHoleSubsetIneq]
          have hle_n : decide ((decodePhpVar n v).1.val ≤ n) = true :=
            decide_eq_true (Nat.le_of_lt_succ (decodePhpVar n v).1.isLt)
          simp only [hle_n, Bool.and_true]
          by_cases hlt : (decodePhpVar n v).2.val < k
          · have hne : ((decodePhpVar n v).2 == j) = false := decide_eq_false fun h => by
              have hv := congrArg Fin.val h; dsimp only [j] at hv; omega
            have hlt1 : (decodePhpVar n v).2.val < k + 1 := by omega
            simp only [hlt, hne, hlt1, ↓reduceIte, Bool.false_eq_true, Int.add_zero]
          · by_cases heq : (decodePhpVar n v).2 = j
            · have hbe : ((decodePhpVar n v).2 == j) = true := decide_eq_true heq
              have hlt1 : (decodePhpVar n v).2.val < k + 1 := by rw [heq]; dsimp only [j]; omega
              simp only [hlt, hbe, hlt1, ↓reduceIte, Int.zero_add]
            · have hbe : ((decodePhpVar n v).2 == j) = false := decide_eq_false heq
              have hne : (decodePhpVar n v).2.val ≠ k := fun h => heq (Fin.ext h)
              have hnot1 : ¬((decodePhpVar n v).2.val < k + 1) := by omega
              simp only [hlt, hbe, hnot1, ↓reduceIte, Bool.false_eq_true, Int.add_zero]
        · dsimp only [CPLineq.add, phpPrefixHolesIneq, phpHoleSubsetIneq]; omega), ?_⟩
      simp only [TreeCPTree.size_cast, TreeCPTree.size]
      have hmul : (k + 1) * ((n + 1) * (n + 4) + 1) =
          k * ((n + 1) * (n + 4) + 1) + ((n + 1) * (n + 4) + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega

/-- **Cook–Coullard–Turán `O(n^3)` Tree-Like Cutting Planes Refutation of `phpCNF n`:**
Constructs an explicit `TreeCPProof (phpCNF n)` with size `≤ 4 * (n + 1) ^ 3` (zero DAG sharing). -/
def php_treeCP_poly_refutation (n : Nat) :
    { π : TreeCPProof (phpCNF n) // π.size ≤ 4 * (n + 1) ^ 3 } := by
  by_cases hn : n = 0
  · subst hn
    let c₀ := phpTotalityClause 0 ⟨0, Nat.succ_pos 0⟩
    have hc₀ : c₀ ∈ phpCNF 0 := phpTotalityClause_mem 0 ⟨0, Nat.succ_pos 0⟩
    refine ⟨{
      ineq := clauseToCPLineq c₀
      tree := TreeCPTree.axiomClause c₀ hc₀
      contra := by
        dsimp only [CPLineq.isContradiction, clauseToCPLineq, c₀, phpTotalityClause]
        decide }, by simp [TreeCPProof.size, TreeCPTree.size]⟩
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    obtain ⟨tP, hPsz, _⟩ := phpSumPigeonsTree n hn1 (n + 1) (Nat.le_refl _)
    obtain ⟨tH, hHsz⟩ := phpSumLinearHolesTree n hn1 n (Nat.le_refl _)
    let combined : TreeCPTree (phpCNF n) ⟨fun _ => 0, 1⟩ := (TreeCPTree.add tP tH).cast (by
      apply cpLineq_ext
      · intro v
        dsimp only [CPLineq.add, phpPrefixPigeonsIneq, phpPrefixHolesIneq]
        have h1 := (decodePhpVar n v).1.isLt
        have h2 := (decodePhpVar n v).2.isLt
        simp only [h1, h2, ↓reduceIte]; omega
      · dsimp only [CPLineq.add, phpPrefixPigeonsIneq, phpPrefixHolesIneq]; omega)
    refine ⟨{
      ineq := ⟨fun _ => 0, 1⟩
      tree := combined
      contra := by
        dsimp only [CPLineq.isContradiction]
        simp only [Bool.and_eq_true, List.all_eq_true, beq_self_eq_true, decide_eq_true_eq]
        exact ⟨fun _ _ => trivial, by decide⟩ }, ?_⟩
    show combined.size ≤ 4 * (n + 1) ^ 3
    dsimp only [combined]
    rw [TreeCPTree.size_cast, TreeCPTree.size]
    have hpow3 : (n + 1) ^ 3 = (n + 1) * (n + 1) * (n + 1) := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    have h4 : n * ((n + 1) * (n + 4) + 1) + 2 * (n + 1) + 5 ≤ 4 * ((n + 1) * (n + 1) * (n + 1)) := by
      by_cases h1n : n = 1
      · subst h1n; decide
      · have h1 : n * ((n + 1) * (n + 4) + 1) ≤ (n + 1) * ((n + 1) * (n + 4) + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : (n + 1) * (n + 4) + 1 ≤ 3 * (n + 1) * (n + 1) := by
          have h1' : (n + 1) * (n + 4) + 1 ≤ (n + 1) * (n + 5) := by
            rw [Nat.mul_add (n + 1) (n + 4) 1, Nat.mul_one]; omega
          calc (n + 1) * (n + 4) + 1 ≤ (n + 1) * (n + 5) := h1'
            _ ≤ (n + 1) * (3 * (n + 1)) := Nat.mul_le_mul_left _ (by omega)
            _ = 3 * (n + 1) * (n + 1) := by ac_rfl
        have h3 : (n + 1) * ((n + 1) * (n + 4) + 1) ≤ 3 * ((n + 1) * (n + 1) * (n + 1)) := by
          calc (n + 1) * ((n + 1) * (n + 4) + 1)
              ≤ (n + 1) * (3 * (n + 1) * (n + 1)) := Nat.mul_le_mul_left _ h2
            _ = 3 * ((n + 1) * (n + 1) * (n + 1)) := by ac_rfl
        have h5 : 2 * (n + 1) + 5 ≤ (n + 1) * (n + 1) * (n + 1) := by
          have hge3 : 3 ≤ n + 1 := by omega
          have hsq : 9 ≤ (n + 1) * (n + 1) := Nat.mul_le_mul hge3 hge3
          have hcub : 3 * (n + 1) ≤ (n + 1) * (n + 1) * (n + 1) := by
            calc 3 * (n + 1) ≤ 9 * (n + 1) := by omega
              _ ≤ (n + 1) * (n + 1) * (n + 1) := Nat.mul_le_mul_right _ hsq
          have hcub2 : 27 ≤ (n + 1) * (n + 1) * (n + 1) :=
            Nat.mul_le_mul hsq hge3
          omega
        omega
    rw [hpow3]; omega

/-! ### Depth-`1` `AC⁰`-Frege Compilation of `DAGResProof` & `TreeCP ≰_p DAGRes` -/

/-- Negative literal variables of a clause `c`, deduplicated in `Fin n` order as atomic formulas. -/
def clauseNegForms {n : Nat} (c : Clause n) : List (AC02Formula n) :=
  ((List.finRange n).filter fun v => decide ((⟨v, false⟩ : Lit n) ∈ c)).map AC02Formula.var

/-- Positive literal variables of a clause `c`, deduplicated in `Fin n` order as atomic formulas. -/
def clausePosForms {n : Nat} (c : Clause n) : List (AC02Formula n) :=
  ((List.finRange n).filter fun v => decide ((⟨v, true⟩ : Lit n) ∈ c)).map AC02Formula.var

/-- Sequent encoding `clauseNegForms c ⊢ clausePosForms c` of a CNF clause `c` (depth `0`,
size `≤ 2 * n + 1`). -/
def clauseToSeq {n : Nat} (c : Clause n) : AC0Sequent n :=
  ⟨clauseNegForms c, clausePosForms c⟩

private theorem clauseNegForms_hasNoXor {n : Nat} (c : Clause n) :
    (clauseNegForms c).all AC02Formula.hasNoXor = true := by
  rw [List.all_eq_true]
  intro f hf
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf
  rfl

private theorem clausePosForms_hasNoXor {n : Nat} (c : Clause n) :
    (clausePosForms c).all AC02Formula.hasNoXor = true := by
  rw [List.all_eq_true]
  intro f hf
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf
  rfl

private theorem maxDepth_le_of_all {n : Nat} (l : List (AC02Formula n)) (d : Nat)
    (h : ∀ f ∈ l, f.depth ≤ d) : AC02Formula.depth.maxDepth l ≤ d := by
  induction l with
  | nil => exact Nat.zero_le d
  | cons x xs ih =>
      exact Nat.max_le.mpr ⟨h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))⟩

private theorem seqSumSize_le_of_all {n : Nat} (l : List (AC02Formula n)) (c : Nat)
    (h : ∀ f ∈ l, f.size ≤ c) : AC02Formula.size.sumSize l ≤ l.length * c := by
  induction l with
  | nil => simp [AC02Formula.size.sumSize]
  | cons x xs ih =>
      have hx := h x List.mem_cons_self
      have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
      simp only [AC02Formula.size.sumSize, List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

private theorem ac0Seq_depth_le_of_all {n : Nat} (Γ Δ : List (AC02Formula n)) (d : Nat)
    (hΓ : ∀ f ∈ Γ, f.depth ≤ d) (hΔ : ∀ f ∈ Δ, f.depth ≤ d) :
    (AC0Sequent.mk Γ Δ).depth ≤ d :=
  Nat.max_le.mpr ⟨maxDepth_le_of_all Γ d hΓ, maxDepth_le_of_all Δ d hΔ⟩

private theorem clauseNegForms_len_le {n : Nat} (c : Clause n) : (clauseNegForms c).length ≤ n := by
  dsimp only [clauseNegForms]
  rw [List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_finRange)

private theorem clausePosForms_len_le {n : Nat} (c : Clause n) : (clausePosForms c).length ≤ n := by
  dsimp only [clausePosForms]
  rw [List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_finRange)

private theorem clauseNegForms_sumSize_le {n : Nat} (c : Clause n) :
    AC02Formula.size.sumSize (clauseNegForms c) ≤ n := by
  have h1 := seqSumSize_le_of_all (clauseNegForms c) 1 (fun f hf => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; exact Nat.le_refl 1)
  have h2 := clauseNegForms_len_le c
  omega

private theorem clausePosForms_sumSize_le {n : Nat} (c : Clause n) :
    AC02Formula.size.sumSize (clausePosForms c) ≤ n := by
  have h1 := seqSumSize_le_of_all (clausePosForms c) 1 (fun f hf => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; exact Nat.le_refl 1)
  have h2 := clausePosForms_len_le c
  omega

private theorem clauseToSeq_depth {n : Nat} (c : Clause n) : (clauseToSeq c).depth ≤ 1 :=
  ac0Seq_depth_le_of_all _ _ 1
    (fun f hf => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; exact Nat.zero_le 1)
    (fun f hf => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; exact Nat.zero_le 1)

private theorem clauseToSeq_size_le {n : Nat} (c : Clause n) :
    (clauseToSeq c).size ≤ 2 * n + 1 := by
  dsimp only [clauseToSeq, AC0Sequent.size]
  have h1 := clauseNegForms_sumSize_le c
  have h2 := clausePosForms_sumSize_le c
  omega

private theorem ac02Formula_size_clause {n : Nat} (c : Clause n) :
    (clauseToAC02 c).size ≤ 2 * c.length + 1 := by
  dsimp only [clauseToAC02, AC02Formula.size]
  have hsum := seqSumSize_le_of_all (c.map litToAC02) 2 (fun f hf => by
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hf
    dsimp only [litToAC02]; cases l.sign <;> simp [AC02Formula.size])
  rw [List.length_map] at hsum
  omega

private theorem mem_clauseNegForms_iff {n : Nat} {c : Clause n} {v : Fin n} :
    AC02Formula.var v ∈ clauseNegForms c ↔ (⟨v, false⟩ : Lit n) ∈ c := by
  dsimp only [clauseNegForms]
  constructor
  · intro h
    obtain ⟨w, hw, heq⟩ := List.mem_map.mp h
    cases heq
    exact of_decide_eq_true (List.mem_filter.mp hw).2
  · intro h
    exact List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true h⟩, rfl⟩

private theorem mem_clausePosForms_iff {n : Nat} {c : Clause n} {v : Fin n} :
    AC02Formula.var v ∈ clausePosForms c ↔ (⟨v, true⟩ : Lit n) ∈ c := by
  dsimp only [clausePosForms]
  constructor
  · intro h
    obtain ⟨w, hw, heq⟩ := List.mem_map.mp h
    cases heq
    exact of_decide_eq_true (List.mem_filter.mp hw).2
  · intro h
    exact List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true h⟩, rfl⟩

private theorem clauseToAC02_hasNoXor {n : Nat} (c : Clause n) :
    (clauseToAC02 c).hasNoXor = true := by
  dsimp only [clauseToAC02, AC02Formula.hasNoXor]
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [List.map_cons, AC02Formula.hasNoXor.allNoXor, ih, Bool.and_true]
      dsimp only [litToAC02]; cases l.sign <;> rfl

private def emitLitCases {n : Nat} {cnf : CNF n} {maxSz : Nat} (c : Clause n)
    (hsz : 2 * n + 5 ≤ maxSz) :
    ∀ (ls : List (Lit n)), (∀ l ∈ ls, l ∈ c) →
    (b : AC0FregeBuilder cnf 1 maxSz) →
    { p : AC0FregeBuilder cnf 1 maxSz × List Nat //
      p.1.steps.length ≤ b.steps.length + 3 * ls.length ∧
      (∀ i S, ac0FregeGet (ac0FregeRun [] b.steps) i = some S →
        ac0FregeGet (ac0FregeRun [] p.1.steps) i = some S) ∧
      p.2.length = ls.length ∧
      ∀ k (hk : k < ls.length) (hkp : k < p.2.length),
        ac0FregeGet (ac0FregeRun [] p.1.steps) (p.2[k]'hkp) =
          some ⟨litToAC02 (ls[k]'hk) :: clauseNegForms c, clausePosForms c⟩ }
  | [], _, b =>
      ⟨(b, []), by simp, fun _ _ h => h, rfl, fun _ hk _ => absurd hk (Nat.not_lt_zero _)⟩
  | l :: ls, hsub, b => by
      have hl_mem : l ∈ c := hsub l List.mem_cons_self
      have hls_sub : ∀ l' ∈ ls, l' ∈ c := fun l' hl' => hsub l' (List.mem_cons_of_mem l hl')
      have hax_val : (AC0FregeStep.ax (.var l.var)).isValid cnf (ac0FregeRun [] b.steps) = true := rfl
      have hax_dp : (AC0FregeStep.ax (.var l.var)).sequent.depth ≤ 1 := by
        dsimp only [AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth,
          AC02Formula.depth]; omega
      have hax_sz : (AC0FregeStep.ax (.var l.var)).sequent.size ≤ maxSz := by
        dsimp only [AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
          AC02Formula.size]; omega
      obtain ⟨⟨b1, idxAx⟩, hb1_eq, _, hb1_get⟩ := b.push (.ax (.var l.var)) hax_val hax_dp hax_sz
      have hbase_step :
          { p : AC0FregeBuilder cnf 1 maxSz × Nat //
            p.1.steps.length ≤ b1.steps.length + 2 ∧
            (∀ i S, ac0FregeGet (ac0FregeRun [] b1.steps) i = some S →
              ac0FregeGet (ac0FregeRun [] p.1.steps) i = some S) ∧
            ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 =
              some ⟨litToAC02 l :: clauseNegForms c, clausePosForms c⟩ } := by
        cases hsign : l.sign with
        | true =>
            have hlit : litToAC02 l = .var l.var := by dsimp only [litToAC02]; rw [hsign]; rfl
            have hmemP : AC02Formula.var l.var ∈ clausePosForms c :=
              mem_clausePosForms_iff.mpr (by cases l; dsimp only at hsign; subst hsign; exact hl_mem)
            let stStep : AC0FregeStep n :=
              .struct idxAx (litToAC02 l :: clauseNegForms c) (clausePosForms c)
            have hst_val : stStep.isValid cnf (ac0FregeRun [] b1.steps) = true := by
              dsimp only [stStep, AC0FregeStep.isValid]
              dsimp only [ac0FregeGet] at hb1_get
              rw [hb1_get]
              simp only [AC0FregeStep.sequent, Bool.and_eq_true, listSubsetBool_eq_true_iff,
                List.all_cons, clauseNegForms_hasNoXor, clausePosForms_hasNoXor]
              refine ⟨⟨⟨?_, ?_⟩, ⟨by rw [hlit]; rfl, trivial⟩⟩, trivial⟩
              · intro x hx; obtain rfl := List.mem_singleton.mp hx; rw [hlit]; exact List.mem_cons_self
              · intro x hx; obtain rfl := List.mem_singleton.mp hx; exact hmemP
            have hst_dp : stStep.sequent.depth ≤ 1 := by
              apply ac0Seq_depth_le_of_all
              · intro f hf
                rcases List.mem_cons.mp hf with rfl | hf'
                · rw [litToAC02_depth]; exact Nat.zero_le 1
                · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf'; exact Nat.zero_le 1
              · intro f hf
                obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; exact Nat.zero_le 1
            have hst_sz : stStep.sequent.size ≤ maxSz := by
              dsimp only [stStep, AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]
              have h1 := clauseNegForms_sumSize_le c
              have h2 := clausePosForms_sumSize_le c
              rw [hlit]; dsimp only [AC02Formula.size]; omega
            obtain ⟨⟨b2, idx2⟩, hb2_eq, _, hb2_get⟩ := b1.push stStep hst_val hst_dp hst_sz
            refine ⟨(b2, idx2), ?_, ?_, hb2_get⟩
            · rw [hb2_eq, List.length_append, List.length_singleton]; omega
            · intro i S hi; rw [hb2_eq]; exact ac0FregeRun_mono_get b1.steps [stStep] i S hi
        | false =>
            have hlit : litToAC02 l = .neg (.var l.var) := by dsimp only [litToAC02]; rw [hsign]; rfl
            have hmemN : AC02Formula.var l.var ∈ clauseNegForms c :=
              mem_clauseNegForms_iff.mpr (by cases l; dsimp only at hsign; subst hsign; exact hl_mem)
            let negStep : AC0FregeStep n := .negL idxAx (.var l.var) [.var l.var] []
            have hneg_val : negStep.isValid cnf (ac0FregeRun [] b1.steps) = true := by
              dsimp only [negStep, AC0FregeStep.isValid]
              dsimp only [ac0FregeGet] at hb1_get
              exact decide_eq_true hb1_get
            have hneg_dp : negStep.sequent.depth ≤ 1 := by
              dsimp only [negStep, AC0FregeStep.sequent, AC0Sequent.depth,
                AC02Formula.depth.maxDepth, AC02Formula.depth]; omega
            have hneg_sz : negStep.sequent.size ≤ maxSz := by
              dsimp only [negStep, AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
                AC02Formula.size]; omega
            obtain ⟨⟨b2, idxNeg⟩, hb2_eq, _, hb2_get⟩ := b1.push negStep hneg_val hneg_dp hneg_sz
            let stStep : AC0FregeStep n :=
              .struct idxNeg (litToAC02 l :: clauseNegForms c) (clausePosForms c)
            have hst_val : stStep.isValid cnf (ac0FregeRun [] b2.steps) = true := by
              dsimp only [stStep, AC0FregeStep.isValid]
              dsimp only [ac0FregeGet] at hb2_get
              rw [hb2_get]
              simp only [negStep, AC0FregeStep.sequent, Bool.and_eq_true, listSubsetBool_eq_true_iff,
                List.all_cons, clauseNegForms_hasNoXor, clausePosForms_hasNoXor]
              refine ⟨⟨⟨?_, fun _ hx => by cases hx⟩, ⟨by rw [hlit]; rfl, trivial⟩⟩, trivial⟩
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · rw [hlit]; exact List.mem_cons_self
              · obtain rfl := List.mem_singleton.mp hx'
                exact List.mem_cons_of_mem _ hmemN
            have hst_dp : stStep.sequent.depth ≤ 1 := by
              apply ac0Seq_depth_le_of_all
              · intro f hf
                rcases List.mem_cons.mp hf with rfl | hf'
                · rw [litToAC02_depth]; exact Nat.zero_le 1
                · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf'; exact Nat.zero_le 1
              · intro f hf
                obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; exact Nat.zero_le 1
            have hst_sz : stStep.sequent.size ≤ maxSz := by
              dsimp only [stStep, AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]
              have h1 := clauseNegForms_sumSize_le c
              have h2 := clausePosForms_sumSize_le c
              rw [hlit]; dsimp only [AC02Formula.size]; omega
            obtain ⟨⟨b3, idx3⟩, hb3_eq, _, hb3_get⟩ := b2.push stStep hst_val hst_dp hst_sz
            refine ⟨(b3, idx3), ?_, ?_, hb3_get⟩
            · rw [hb3_eq, hb2_eq, List.length_append, List.length_append, List.length_singleton,
                List.length_singleton]
            · intro i S hi
              rw [hb3_eq, hb2_eq, List.append_assoc]
              exact ac0FregeRun_mono_get b1.steps [negStep, stStep] i S hi
      obtain ⟨⟨bMid, idxHead⟩, hbMid_len, hbMid_mono, hbMid_get⟩ := hbase_step
      obtain ⟨⟨bEnd, idxTail⟩, hbEnd_len, hbEnd_mono, htailLen, htailGet⟩ :=
        emitLitCases c hsz ls hls_sub bMid
      refine ⟨(bEnd, idxHead :: idxTail), ?_, ?_, ?_, ?_⟩
      · have hl1 : b1.steps.length = b.steps.length + 1 := by
          rw [hb1_eq, List.length_append, List.length_singleton]
        simp only [List.length_cons] at *
        omega
      · intro i S hi
        apply hbEnd_mono
        apply hbMid_mono
        rw [hb1_eq]; exact ac0FregeRun_mono_get b.steps [.ax (.var l.var)] i S hi
      · simp only [List.length_cons, htailLen]
      · intro k hk hkp
        cases k with
        | zero =>
            simp only [List.getElem_cons_zero]
            exact hbEnd_mono idxHead _ hbMid_get
        | succ k' =>
            simp only [List.getElem_cons_succ]
            exact htailGet k' (Nat.lt_of_succ_lt_succ hk) (Nat.lt_of_succ_lt_succ hkp)

private def emitClauseAx {n : Nat} {cnf : CNF n} {maxSz : Nat} (c : Clause n) (hc : c ∈ cnf)
    (hsz : 2 * n + 2 * c.length + 5 ≤ maxSz) (b : AC0FregeBuilder cnf 1 maxSz) :
    { p : AC0FregeBuilder cnf 1 maxSz × Nat //
      p.1.steps.length ≤ b.steps.length + 3 * c.length + 4 ∧
      (∀ i S, ac0FregeGet (ac0FregeRun [] b.steps) i = some S →
        ac0FregeGet (ac0FregeRun [] p.1.steps) i = some S) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some (clauseToSeq c) } := by
  let hypStep : AC0FregeStep n := .hyp c
  have hhyp_val : hypStep.isValid cnf (ac0FregeRun [] b.steps) = true := decide_eq_true hc
  have hhyp_dp : hypStep.sequent.depth ≤ 1 := by
    apply ac0Seq_depth_le_of_all
    · intro _ h; cases h
    · intro f hf; obtain rfl := List.mem_singleton.mp hf; rw [clauseToAC02_depth]
  have hhyp_sz : hypStep.sequent.size ≤ maxSz := by
    dsimp only [hypStep, AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]
    have h1 := ac02Formula_size_clause c; omega
  obtain ⟨⟨b1, idxHyp⟩, hb1_eq, _, hb1_get⟩ := b.push hypStep hhyp_val hhyp_dp hhyp_sz
  let wkStep : AC0FregeStep n := .struct idxHyp (clauseNegForms c) (clauseToAC02 c :: clausePosForms c)
  have hwk_val : wkStep.isValid cnf (ac0FregeRun [] b1.steps) = true := by
    dsimp only [wkStep, AC0FregeStep.isValid]
    dsimp only [ac0FregeGet] at hb1_get
    rw [hb1_get]
    simp only [hypStep, AC0FregeStep.sequent, Bool.and_eq_true, listSubsetBool_eq_true_iff,
      List.all_cons, clauseNegForms_hasNoXor, clausePosForms_hasNoXor, clauseToAC02_hasNoXor,
      and_true, true_and, List.not_mem_nil, IsEmpty.forall_iff, implies_true]
    intro x hx
    obtain rfl := List.mem_singleton.mp hx; exact List.mem_cons_self
  have hwk_dp : wkStep.sequent.depth ≤ 1 := by
    apply ac0Seq_depth_le_of_all
    · intro f hf; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; exact Nat.zero_le 1
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf'
      · exact Nat.le_of_eq (clauseToAC02_depth c)
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf'; exact Nat.zero_le 1
  have hwk_sz : wkStep.sequent.size ≤ maxSz := by
    dsimp only [wkStep, AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]
    have h1 := clauseNegForms_sumSize_le c
    have h2 := clausePosForms_sumSize_le c
    have h3 := ac02Formula_size_clause c
    omega
  obtain ⟨⟨b2, idxWk⟩, hb2_eq, _, hb2_get⟩ := b1.push wkStep hwk_val hwk_dp hwk_sz
  obtain ⟨⟨b3, idxs⟩, hb3_len, hb3_mono, hidxs_len, hidxs_get⟩ :=
    emitLitCases c (by omega) c (fun _ h => h) b2
  dsimp only at hb3_len hidxs_len
  let orStep : AC0FregeStep n :=
    .orL idxs (c.map litToAC02) (clauseNegForms c) (clausePosForms c)
  have hor_val : orStep.isValid cnf (ac0FregeRun [] b3.steps) = true := by
    dsimp only [orStep, AC0FregeStep.isValid]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_map, hidxs_len,
      clauseNegForms_hasNoXor, clausePosForms_hasNoXor, List.all_eq_true, and_true, true_and]
    intro p hp
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    have hkc : k < c.length := by simp [hidxs_len] at hk; exact hk
    have hki : k < idxs.length := by omega
    have hget := hidxs_get k hkc hki
    dsimp only [ac0FregeGet] at hget
    simpa [List.getElem_zip, List.getElem_map] using hget
  have hor_dp : orStep.sequent.depth ≤ 1 := by
    apply ac0Seq_depth_le_of_all
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf'
      · exact Nat.le_of_eq (clauseToAC02_depth c)
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf'; exact Nat.zero_le 1
    · intro f hf; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; exact Nat.zero_le 1
  have hor_sz : orStep.sequent.size ≤ maxSz := by
    dsimp only [orStep, AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize]
    have h1 := clauseNegForms_sumSize_le c
    have h2 := clausePosForms_sumSize_le c
    have h3 : (AC02Formula.orList (c.map litToAC02)).size ≤ 2 * c.length + 1 :=
      ac02Formula_size_clause c
    omega
  obtain ⟨⟨b4, idxOr⟩, hb4_eq, _, hb4_get⟩ := b3.push orStep hor_val hor_dp hor_sz
  let cutStep : AC0FregeStep n :=
    .cut idxWk idxOr (clauseToAC02 c) (clauseNegForms c) (clausePosForms c)
  have hwk_in_b4 : ac0FregeGet (ac0FregeRun [] b4.steps) idxWk =
      some ⟨clauseNegForms c, clauseToAC02 c :: clausePosForms c⟩ := by
    rw [hb4_eq]
    exact ac0FregeRun_mono_get b3.steps [orStep] idxWk _ (hb3_mono idxWk _ hb2_get)
  have hcut_val : cutStep.isValid cnf (ac0FregeRun [] b4.steps) = true := by
    dsimp only [cutStep, AC0FregeStep.isValid]
    dsimp only [ac0FregeGet, orStep, AC0FregeStep.sequent] at hwk_in_b4 hb4_get
    let seqs := ac0FregeRun [] b4.steps
    have h1 : seqs[idxWk]? = some ⟨clauseNegForms c, clauseToAC02 c :: clausePosForms c⟩ := hwk_in_b4
    have h2 : seqs[idxOr]? =
        some ⟨AC02Formula.orList (c.map litToAC02) :: clauseNegForms c, clausePosForms c⟩ := hb4_get
    change (decide (seqs[idxWk]? = some ⟨clauseNegForms c, clauseToAC02 c :: clausePosForms c⟩) &&
      decide (seqs[idxOr]? =
        some ⟨AC02Formula.orList (c.map litToAC02) :: clauseNegForms c, clausePosForms c⟩)) = true
    rw [decide_eq_true h1, decide_eq_true h2]; rfl
  have hcut_dp : cutStep.sequent.depth ≤ 1 := clauseToSeq_depth c
  have hcut_sz : cutStep.sequent.size ≤ maxSz := by
    change (clauseToSeq c).size ≤ maxSz; have := clauseToSeq_size_le c; omega
  obtain ⟨⟨b5, idxOut⟩, hb5_eq, _, hb5_get⟩ := b4.push cutStep hcut_val hcut_dp hcut_sz
  refine ⟨(b5, idxOut), ?_, ?_, hb5_get⟩
  · have hl1 : b1.steps.length = b.steps.length + 1 := by
      rw [hb1_eq, List.length_append, List.length_singleton]
    have hl2 : b2.steps.length = b1.steps.length + 1 := by
      rw [hb2_eq, List.length_append, List.length_singleton]
    have hl4 : b4.steps.length = b3.steps.length + 1 := by
      rw [hb4_eq, List.length_append, List.length_singleton]
    have hl5 : b5.steps.length = b4.steps.length + 1 := by
      rw [hb5_eq, List.length_append, List.length_singleton]
    dsimp only
    omega
  · intro i S hi
    rw [hb5_eq]
    apply ac0FregeRun_mono_get b4.steps [cutStep]
    rw [hb4_eq]
    apply ac0FregeRun_mono_get b3.steps [orStep]
    apply hb3_mono
    rw [hb2_eq]
    apply ac0FregeRun_mono_get b1.steps [wkStep]
    rw [hb1_eq]
    exact ac0FregeRun_mono_get b.steps [hypStep] i S hi

private def emitResolveStep {n : Nat} {cnf : CNF n} {maxSz : Nat}
    {c₁ c₂ r : Clause n} {v : Fin n}
    (hL : ∀ lt ∈ c₁, lt = ⟨v, true⟩ ∨ lt ∈ r)
    (hR : ∀ lt ∈ c₂, lt = ⟨v, false⟩ ∨ lt ∈ r)
    (hsz : 2 * n + 5 ≤ maxSz)
    (b : AC0FregeBuilder cnf 1 maxSz) (i₁ i₂ : Nat)
    (h1 : ac0FregeGet (ac0FregeRun [] b.steps) i₁ = some (clauseToSeq c₁))
    (h2 : ac0FregeGet (ac0FregeRun [] b.steps) i₂ = some (clauseToSeq c₂)) :
    { p : AC0FregeBuilder cnf 1 maxSz × Nat //
      p.1.steps.length ≤ b.steps.length + 3 ∧
      (∀ i S, ac0FregeGet (ac0FregeRun [] b.steps) i = some S →
        ac0FregeGet (ac0FregeRun [] p.1.steps) i = some S) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some (clauseToSeq r) } := by
  let w1Step : AC0FregeStep n :=
    .struct i₁ (clauseNegForms r) (.var v :: clausePosForms r)
  have hw1_val : w1Step.isValid cnf (ac0FregeRun [] b.steps) = true := by
    dsimp only [w1Step, AC0FregeStep.isValid]
    dsimp only [ac0FregeGet] at h1
    rw [h1]
    simp only [clauseToSeq, Bool.and_eq_true, listSubsetBool_eq_true_iff, List.all_cons,
      clauseNegForms_hasNoXor, clausePosForms_hasNoXor, AC02Formula.hasNoXor, and_true, true_and]
    refine ⟨?_, ?_⟩
    · intro f hf
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hf
      have hmem : (⟨w, false⟩ : Lit n) ∈ c₁ := of_decide_eq_true (List.mem_filter.mp hw).2
      rcases hL ⟨w, false⟩ hmem with heq | hmr
      · cases heq
      · exact mem_clauseNegForms_iff.mpr hmr
    · intro f hf
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hf
      have hmem : (⟨w, true⟩ : Lit n) ∈ c₁ := of_decide_eq_true (List.mem_filter.mp hw).2
      rcases hL ⟨w, true⟩ hmem with heq | hmr
      · cases heq; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_clausePosForms_iff.mpr hmr)
  have hw1_dp : w1Step.sequent.depth ≤ 1 := by
    apply ac0Seq_depth_le_of_all
    · intro f hf; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; exact Nat.zero_le 1
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf'
      · exact Nat.zero_le 1
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf'; exact Nat.zero_le 1
  have hw1_sz : w1Step.sequent.size ≤ maxSz := by
    dsimp only [w1Step, AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
      AC02Formula.size]
    have h1s := clauseNegForms_sumSize_le r
    have h2s := clausePosForms_sumSize_le r
    omega
  obtain ⟨⟨b1, idxW1⟩, hb1_eq, _, hb1_get⟩ := b.push w1Step hw1_val hw1_dp hw1_sz
  have h2_b1 : ac0FregeGet (ac0FregeRun [] b1.steps) i₂ = some (clauseToSeq c₂) := by
    rw [hb1_eq]; exact ac0FregeRun_mono_get b.steps [w1Step] i₂ _ h2
  let w2Step : AC0FregeStep n :=
    .struct i₂ (.var v :: clauseNegForms r) (clausePosForms r)
  have hw2_val : w2Step.isValid cnf (ac0FregeRun [] b1.steps) = true := by
    dsimp only [w2Step, AC0FregeStep.isValid]
    dsimp only [ac0FregeGet] at h2_b1
    rw [h2_b1]
    simp only [clauseToSeq, Bool.and_eq_true, listSubsetBool_eq_true_iff, List.all_cons,
      clauseNegForms_hasNoXor, clausePosForms_hasNoXor, AC02Formula.hasNoXor, and_true, true_and]
    refine ⟨?_, ?_⟩
    · intro f hf
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hf
      have hmem : (⟨w, false⟩ : Lit n) ∈ c₂ := of_decide_eq_true (List.mem_filter.mp hw).2
      rcases hR ⟨w, false⟩ hmem with heq | hmr
      · cases heq; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_clauseNegForms_iff.mpr hmr)
    · intro f hf
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hf
      have hmem : (⟨w, true⟩ : Lit n) ∈ c₂ := of_decide_eq_true (List.mem_filter.mp hw).2
      rcases hR ⟨w, true⟩ hmem with heq | hmr
      · cases heq
      · exact mem_clausePosForms_iff.mpr hmr
  have hw2_dp : w2Step.sequent.depth ≤ 1 := by
    apply ac0Seq_depth_le_of_all
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf'
      · exact Nat.zero_le 1
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf'; exact Nat.zero_le 1
    · intro f hf; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hf; exact Nat.zero_le 1
  have hw2_sz : w2Step.sequent.size ≤ maxSz := by
    dsimp only [w2Step, AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize,
      AC02Formula.size]
    have h1s := clauseNegForms_sumSize_le r
    have h2s := clausePosForms_sumSize_le r
    omega
  obtain ⟨⟨b2, idxW2⟩, hb2_eq, _, hb2_get⟩ := b1.push w2Step hw2_val hw2_dp hw2_sz
  have hw1_b2 : ac0FregeGet (ac0FregeRun [] b2.steps) idxW1 =
      some ⟨clauseNegForms r, .var v :: clausePosForms r⟩ := by
    rw [hb2_eq]; exact ac0FregeRun_mono_get b1.steps [w2Step] idxW1 _ hb1_get
  let cutStep : AC0FregeStep n := .cut idxW1 idxW2 (.var v) (clauseNegForms r) (clausePosForms r)
  have hcut_val : cutStep.isValid cnf (ac0FregeRun [] b2.steps) = true := by
    dsimp only [cutStep, AC0FregeStep.isValid]
    dsimp only [ac0FregeGet, w2Step, AC0FregeStep.sequent] at hw1_b2 hb2_get
    rw [decide_eq_true hw1_b2, decide_eq_true hb2_get]; rfl
  have hcut_dp : cutStep.sequent.depth ≤ 1 := clauseToSeq_depth r
  have hcut_sz : cutStep.sequent.size ≤ maxSz := by
    change (clauseToSeq r).size ≤ maxSz; have := clauseToSeq_size_le r; omega
  obtain ⟨⟨b3, idxOut⟩, hb3_eq, _, hb3_get⟩ := b2.push cutStep hcut_val hcut_dp hcut_sz
  refine ⟨(b3, idxOut), ?_, ?_, hb3_get⟩
  · rw [hb3_eq, hb2_eq, hb1_eq]
    simp only [List.length_append, List.length_singleton]; omega
  · intro i S hi
    rw [hb3_eq]; apply ac0FregeRun_mono_get b2.steps [cutStep]
    rw [hb2_eq]; apply ac0FregeRun_mono_get b1.steps [w2Step]
    rw [hb1_eq]; exact ac0FregeRun_mono_get b.steps [w1Step] i S hi

private def emitWeakenStep {n : Nat} {cnf : CNF n} {maxSz : Nat}
    {c₀ c : Clause n} (hsub : ∀ lt ∈ c₀, lt ∈ c)
    (hsz : 2 * n + 5 ≤ maxSz)
    (b : AC0FregeBuilder cnf 1 maxSz) (idx : Nat)
    (h0 : ac0FregeGet (ac0FregeRun [] b.steps) idx = some (clauseToSeq c₀)) :
    { p : AC0FregeBuilder cnf 1 maxSz × Nat //
      p.1.steps.length ≤ b.steps.length + 1 ∧
      (∀ i S, ac0FregeGet (ac0FregeRun [] b.steps) i = some S →
        ac0FregeGet (ac0FregeRun [] p.1.steps) i = some S) ∧
      ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some (clauseToSeq c) } := by
  let stStep : AC0FregeStep n := .struct idx (clauseNegForms c) (clausePosForms c)
  have hst_val : stStep.isValid cnf (ac0FregeRun [] b.steps) = true := by
    dsimp only [stStep, AC0FregeStep.isValid]
    dsimp only [ac0FregeGet] at h0
    rw [h0]
    simp only [clauseToSeq, Bool.and_eq_true, listSubsetBool_eq_true_iff,
      clauseNegForms_hasNoXor, clausePosForms_hasNoXor, and_true, true_and]
    refine ⟨?_, ?_⟩
    · intro f hf
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hf
      exact mem_clauseNegForms_iff.mpr (hsub _ (of_decide_eq_true (List.mem_filter.mp hw).2))
    · intro f hf
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hf
      exact mem_clausePosForms_iff.mpr (hsub _ (of_decide_eq_true (List.mem_filter.mp hw).2))
  have hst_dp : stStep.sequent.depth ≤ 1 := clauseToSeq_depth c
  have hst_sz : stStep.sequent.size ≤ maxSz := by
    change (clauseToSeq c).size ≤ maxSz; have := clauseToSeq_size_le c; omega
  obtain ⟨⟨b1, idxOut⟩, hb1_eq, _, hb1_get⟩ := b.push stStep hst_val hst_dp hst_sz
  refine ⟨(b1, idxOut), ?_, ?_, hb1_get⟩
  · rw [hb1_eq, List.length_append, List.length_singleton]
  · intro i S hi; rw [hb1_eq]; exact ac0FregeRun_mono_get b.steps [stStep] i S hi

private def compileDAGResSteps {n : Nat} {cnf : CNF n} {L maxSz : Nat}
    (hL : ∀ c ∈ cnf, c.length ≤ L) (hsz : 2 * n + 2 * L + 5 ≤ maxSz) :
    ∀ (steps : List (DAGResStep n)) (prev : List (Clause n))
      (b : AC0FregeBuilder cnf 1 maxSz) (idxs : List Nat),
      dagStepsValid cnf prev steps = true →
      idxs.length = prev.length →
      (∀ k (hk : k < prev.length) (hki : k < idxs.length),
        ac0FregeGet (ac0FregeRun [] b.steps) (idxs[k]'hki) = some (clauseToSeq (prev[k]'hk))) →
      { p : AC0FregeBuilder cnf 1 maxSz × List Nat //
        p.1.steps.length ≤ b.steps.length + steps.length * (3 * L + 4) ∧
        p.2.length = prev.length + steps.length ∧
        ∀ k (hk : k < (prev ++ steps.map DAGResStep.clause).length) (hkp : k < p.2.length),
          let all := prev ++ steps.map DAGResStep.clause
          ac0FregeGet (ac0FregeRun [] p.1.steps) (p.2[k]'hkp) =
            some (clauseToSeq (all[k]'hk)) }
  | [], prev, b, idxs, _, hlen, hget =>
      ⟨(b, idxs), by simp, by simpa using hlen,
        fun k hk hkp => by
          have hk' : k < prev.length := by simpa using hk
          simpa using hget k hk' hkp⟩
  | s :: ss, prev, b, idxs, hv, hlen, hget => by
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      have hstep :
          { p : AC0FregeBuilder cnf 1 maxSz × Nat //
            p.1.steps.length ≤ b.steps.length + (3 * L + 4) ∧
            (∀ i S, ac0FregeGet (ac0FregeRun [] b.steps) i = some S →
              ac0FregeGet (ac0FregeRun [] p.1.steps) i = some S) ∧
            ac0FregeGet (ac0FregeRun [] p.1.steps) p.2 = some (clauseToSeq s.clause) } := by
        cases s with
        | axiomClause c =>
            have hc : c ∈ cnf := of_decide_eq_true hv.1
            have hcl := hL c hc
            obtain ⟨p, hlen1, hmono1, hg⟩ := emitClauseAx c hc (by omega) b
            exact ⟨p, by omega, hmono1, hg⟩
        | weaken idx c =>
            dsimp only [DAGResStep.isValid] at hv
            cases hp : prev[idx]? with
            | none => rw [hp] at hv; cases hv.1
            | some c₀ =>
                rw [hp] at hv
                have hi : idx < prev.length := (List.getElem?_eq_some_iff.mp hp).1
                have hget0 : prev[idx]'hi = c₀ := (List.getElem?_eq_some_iff.mp hp).2
                have hsub : ∀ lt ∈ c₀, lt ∈ c := fun lt hlt =>
                  of_decide_eq_true (List.all_eq_true.mp hv.1 lt hlt)
                have hg0 := hget idx hi (by omega)
                rw [hget0] at hg0
                obtain ⟨p, hlen1, hmono1, hg⟩ := emitWeakenStep hsub (by omega) b _ hg0
                exact ⟨p, by omega, hmono1, hg⟩
        | resolve v iL iR c =>
            dsimp only [DAGResStep.isValid] at hv
            cases hpL : prev[iL]? with
            | none => rw [hpL] at hv; cases hv.1
            | some cL =>
                cases hpR : prev[iR]? with
                | none => rw [hpL, hpR] at hv; cases hv.1
                | some cR =>
                    rw [hpL, hpR] at hv
                    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
                      decide_eq_true_eq] at hv
                    have hiL : iL < prev.length := (List.getElem?_eq_some_iff.mp hpL).1
                    have hgL : prev[iL]'hiL = cL := (List.getElem?_eq_some_iff.mp hpL).2
                    have hiR : iR < prev.length := (List.getElem?_eq_some_iff.mp hpR).1
                    have hgR : prev[iR]'hiR = cR := (List.getElem?_eq_some_iff.mp hpR).2
                    have h1 := hget iL hiL (by omega); rw [hgL] at h1
                    have h2 := hget iR hiR (by omega); rw [hgR] at h2
                    obtain ⟨p, hlen1, hmono1, hg⟩ :=
                      emitResolveStep hv.1.1.2 hv.1.2 (by omega) b _ _ h1 h2
                    exact ⟨p, by omega, hmono1, hg⟩
      obtain ⟨⟨b1, idxNew⟩, hb1_len, hb1_mono, hb1_get⟩ := hstep
      have hget1 : ∀ k (hk : k < (prev ++ [s.clause]).length) (hki : k < (idxs ++ [idxNew]).length),
          let idxs1 := idxs ++ [idxNew]
          let prev1 := prev ++ [s.clause]
          ac0FregeGet (ac0FregeRun [] b1.steps) (idxs1[k]'hki) =
            some (clauseToSeq (prev1[k]'hk)) := by
        intro k hk hki idxs1 prev1
        by_cases hkp : k < prev.length
        · have hki0 : k < idxs.length := by omega
          dsimp only [idxs1, prev1]
          rw [List.getElem_append_left hki0, List.getElem_append_left hkp]
          exact hb1_mono _ _ (hget k hkp hki0)
        · have hkeq : k = prev.length := by
            simp only [List.length_append, List.length_singleton] at hk; omega
          subst hkeq
          dsimp only [idxs1, prev1]
          rw [List.getElem_append_right (by omega), List.getElem_append_right (Nat.le_refl _)]
          simp only [hlen, Nat.sub_self, List.getElem_cons_zero]
          exact hb1_get
      obtain ⟨⟨bEnd, idxsEnd⟩, hbEnd_len, hlenEnd, hgetEnd⟩ :=
        compileDAGResSteps hL hsz ss (prev ++ [s.clause]) b1 (idxs ++ [idxNew])
          hv.2 (by simp [hlen]) hget1
      refine ⟨(bEnd, idxsEnd), ?_, ?_, ?_⟩
      · have h1 : b1.steps.length ≤ b.steps.length + (3 * L + 4) := hb1_len
        have h2 : bEnd.steps.length ≤ b1.steps.length + ss.length * (3 * L + 4) := hbEnd_len
        simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
      · show idxsEnd.length = prev.length + (s :: ss).length
        have h2 : idxsEnd.length = (prev ++ [s.clause]).length + ss.length := hlenEnd
        simp only [List.length_append, List.length_cons, List.length_nil] at h2 ⊢; omega
      · intro k hk hkp
        have hlist : prev ++ (s :: ss).map DAGResStep.clause =
            (prev ++ [s.clause]) ++ ss.map DAGResStep.clause := by
          simp [List.append_assoc]
        have hk' : k < ((prev ++ [s.clause]) ++ ss.map DAGResStep.clause).length := by
          rwa [← hlist]
        have h := hgetEnd k hk' hkp
        simpa [hlist] using h

private theorem foldl_sum_seqSize_le {n : Nat} (l : List (AC0Sequent n)) (maxSz : Nat)
    (hall : ∀ S ∈ l, S.size ≤ maxSz) :
    l.foldl (fun acc S => acc + S.size) 0 ≤ l.length * maxSz := by
  have hgen : ∀ (acc : Nat), l.foldl (fun a S => a + S.size) acc ≤ acc + l.length * maxSz := by
    induction l with
    | nil => intro acc; simp
    | cons S ss ih =>
        intro acc
        have hS := hall S List.mem_cons_self
        have hss := ih (fun T hT => hall T (List.mem_cons_of_mem S hT)) (acc + S.size)
        simp only [List.foldl_cons, List.length_cons, Nat.add_mul, Nat.one_mul] at hss ⊢
        omega
  simpa only [Nat.zero_add] using hgen 0

/-- **Depth-`1` `AC⁰`-Frege Compilation of `DAGResProof` (`[propext, Quot.sound]`):**
Every `DAGResProof cnf` over `n` variables with maximum CNF clause length `≤ L` compiles into a
depth-`1` pure `AC⁰`-Frege refutation `AC0FregeRefutation cnf 1` of symbol size
`≤ (π.size * (3 * L + 4) + 1) * (2 * n + 2 * L + 5) + 1`. -/
def dagRes_to_ac0Frege_depth1 {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) (L : Nat)
    (hL : ∀ c ∈ cnf, c.length ≤ L) :
    { π' : AC0FregeRefutation cnf 1 //
      π'.symbolSize ≤ (π.size * (3 * L + 4) + 1) * (2 * n + 2 * L + 5) + 1 } := by
  let maxSz := 2 * n + 2 * L + 5
  obtain ⟨⟨b1, idxs⟩, hb1_len, hidxs_len, hidxs_get⟩ :=
    compileDAGResSteps hL (Nat.le_refl maxSz) π.steps []
      (AC0FregeBuilder.empty cnf 1 maxSz) [] π.valid rfl
      (fun _ hk _ => absurd hk (Nat.not_lt_zero _))
  dsimp only at hb1_len hidxs_len
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  let allClauses := ([] : List (Clause n)) ++ π.steps.map DAGResStep.clause
  have hlast_lt : π.steps.length - 1 < allClauses.length := by
    simp only [allClauses, List.nil_append, List.length_map]; exact Nat.sub_lt hpos Nat.one_pos
  have hlast_idx : π.steps.length - 1 < idxs.length := by
    rw [hidxs_len, List.length_nil, Nat.zero_add]; exact Nat.sub_lt hpos Nat.one_pos
  have hlast_eq : allClauses[π.steps.length - 1]'hlast_lt = [] := by
    simp only [allClauses, List.nil_append, List.getElem_map]
    have hgl : π.steps[π.steps.length - 1]'(Nat.sub_lt hpos Nat.one_pos) =
        π.steps.getLast π.nonempty := (List.getLast_eq_getElem π.nonempty).symm
    rw [hgl, π.last_nil]
  have hget_last := hidxs_get (π.steps.length - 1) hlast_lt hlast_idx
  change ac0FregeGet (ac0FregeRun [] b1.steps) (idxs[π.steps.length - 1]'hlast_idx) =
    some (clauseToSeq (allClauses[π.steps.length - 1]'hlast_lt)) at hget_last
  rw [hlast_eq] at hget_last
  let finIdx := idxs[π.steps.length - 1]'hlast_idx
  let finStep : AC0FregeStep n := .struct finIdx [] []
  have hfin_val : finStep.isValid cnf (ac0FregeRun [] b1.steps) = true := by
    dsimp only [finStep, AC0FregeStep.isValid]
    dsimp only [ac0FregeGet, finIdx] at hget_last ⊢
    rw [hget_last]
    have hnil : (List.finRange n).filter (fun (_ : Fin n) => false) = [] :=
      List.filter_eq_nil_iff.mpr (fun _ _ => by decide)
    simp only [clauseToSeq, clauseNegForms, clausePosForms, List.not_mem_nil, decide_false,
      hnil, List.map_nil, listSubsetBool, List.all_nil, Bool.and_self]
  have hfin_dp : finStep.sequent.depth ≤ 1 := by
    simp [finStep, AC0FregeStep.sequent, AC0Sequent.depth, AC02Formula.depth.maxDepth]
  have hfin_sz : finStep.sequent.size ≤ maxSz := by
    dsimp only [finStep, AC0FregeStep.sequent, AC0Sequent.size, AC02Formula.size.sumSize, maxSz]
    omega
  obtain ⟨⟨bFin, idxFin⟩, hbFin_eq, hidxFin_eq, hbFin_get⟩ := b1.push finStep hfin_val hfin_dp hfin_sz
  dsimp only at hbFin_eq hidxFin_eq hbFin_get
  have hne_fin : bFin.steps ≠ [] := by
    rw [hbFin_eq]; intro h
    have hl := congrArg List.length h
    simp only [List.length_append, List.length_singleton, List.length_nil] at hl; omega
  have hlast_fin : (ac0FregeRun [] bFin.steps).getD (bFin.steps.length - 1) ⟨[], []⟩ = ⟨[], []⟩ := by
    have hlen_f : bFin.steps.length - 1 = idxFin := by
      rw [hbFin_eq, List.length_append, List.length_singleton, hidxFin_eq]; omega
    rw [hlen_f, List.getD_eq_getElem?_getD]
    dsimp only [ac0FregeGet] at hbFin_get
    rw [hbFin_get]; rfl
  have hdepth_fin : (ac0FregeRun [] bFin.steps).foldl (fun acc S => max acc S.depth) 0 ≤ 1 := by
    have hgen : ∀ (l : List (AC0Sequent n)) (acc : Nat), acc ≤ 1 → (∀ S ∈ l, S.depth ≤ 1) →
        l.foldl (fun a S => max a S.depth) acc ≤ 1 := by
      intro l
      induction l with
      | nil => intro acc ha _; exact ha
      | cons S ss ih =>
          intro acc ha hss
          exact ih (max acc S.depth) (Nat.max_le.mpr ⟨ha, hss S List.mem_cons_self⟩)
            (fun T hT => hss T (List.mem_cons_of_mem S hT))
    exact hgen _ 0 (Nat.zero_le 1) bFin.depth_le
  have hnoxor_fin : (ac0FregeRun [] bFin.steps).all AC0Sequent.hasNoXor = true := by
    rw [List.all_eq_true]
    intro S hS
    have hinv : ∀ (ss : List (AC0FregeStep n)) (prev : List (AC0Sequent n)),
        ac0FregeStepsValid cnf prev ss = true →
        (∀ T ∈ prev, T.hasNoXor = true) →
        ∀ T ∈ ac0FregeRun prev ss, T.hasNoXor = true := by
      intro ss
      induction ss with
      | nil => intro prev _ hp T hT; exact hp T hT
      | cons st sts ih =>
          intro prev hvs hp T hT
          simp only [ac0FregeStepsValid, Bool.and_eq_true] at hvs
          apply ih (prev ++ [st.sequent]) hvs.2 _ T hT
          intro U hU
          rcases List.mem_append.mp hU with h1 | h2
          · exact hp U h1
          · obtain rfl := List.mem_singleton.mp h2
            exact AC0FregeStep.hasNoXor_of_valid hvs.1 hp
    exact hinv bFin.steps [] bFin.valid (fun _ h => by cases h) S hS
  let ref : AC0FregeRefutation cnf 1 :=
    { steps := bFin.steps
      valid := bFin.valid
      nonempty := hne_fin
      last_eq := hlast_fin
      depth_le := hdepth_fin
      no_xor := hnoxor_fin }
  refine ⟨ref, ?_⟩
  dsimp only [ref, AC0FregeDerivation.symbolSize]
  have hsum := foldl_sum_seqSize_le (ac0FregeRun [] bFin.steps) maxSz bFin.size_le
  have hlen_run : (ac0FregeRun [] bFin.steps).length = bFin.steps.length := by
    rw [ac0FregeRun_length, List.length_nil, Nat.zero_add]
  have hlen_bFin : bFin.steps.length ≤ π.size * (3 * L + 4) + 1 := by
    rw [hbFin_eq]
    dsimp only [AC0FregeBuilder.empty, DAGResProof.size] at hb1_len ⊢
    simp only [List.length_append, List.length_singleton, List.length_nil, Nat.zero_add] at hb1_len ⊢
    omega
  rw [hlen_run] at hsum
  have hmul : bFin.steps.length * maxSz ≤ (π.size * (3 * L + 4) + 1) * maxSz :=
    Nat.mul_le_mul_right maxSz hlen_bFin
  dsimp only [maxSz] at hsum hmul
  omega

/-- Maximum clause length in `phpCNF n` is at most `max n 2`. -/
theorem phpCNF_max_clause_len (n : Nat) : ∀ c ∈ phpCNF n, c.length ≤ max n 2 := by
  intro c hc
  dsimp only [phpCNF] at hc
  rcases List.mem_append.mp hc with htot | hinj
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp htot
    rw [phpTotalityClause, List.length_map, List.length_finRange]
    exact Nat.le_max_left n 2
  · obtain ⟨i₁, _, h1⟩ := List.mem_flatMap.mp hinj
    obtain ⟨i₂, _, h2⟩ := List.mem_flatMap.mp h1
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp h2
    exact Nat.le_max_right n 2

/-- **Unconditional Exponential `DAGResProof` Lower Bound on `phpCNF n`:**
For every `n ≥ 4 ^ 125`, every general `DAGResProof (phpCNF n)` satisfies
`2 ^ (natRoot 125 n) ≤ (π.size * (3 * n + 4) + 1) * (2 * (n + 1) * n + 2 * n + 5) + 1`. -/
theorem dagRes_php_exp_lower_bound (n : Nat) (hn : 4 ^ 125 ≤ n) (π : DAGResProof (phpCNF n)) :
    4 ≤ natRoot 125 n ∧
    2 ^ (natRoot 125 n) ≤ (π.size * (3 * n + 4) + 1) * (2 * (n + 1) * n + 2 * n + 5) + 1 := by
  have hn2 : 2 ≤ n := by
    have : 2 ≤ 4 ^ 125 := by
      calc 2 ≤ 4 ^ 1 := by decide
        _ ≤ 4 ^ 125 := Nat.pow_le_pow_right (by decide) (by decide)
    omega
  have hL : ∀ c ∈ phpCNF n, c.length ≤ n := fun c hc => by
    have := phpCNF_max_clause_len n c hc; omega
  obtain ⟨π', hsz⟩ := dagRes_to_ac0Frege_depth1 π n hL
  have hlb := ac0_frege_php_exponential_lower_bound 1 n hn π'
  refine ⟨hlb.1, Nat.le_trans hlb.2 ?_⟩
  have hmul : 2 * ((n + 1) * n) = 2 * (n + 1) * n := by ac_rfl
  rw [← hmul]; exact hsz

/-- **Unconditional Superpolynomial `DAGResProof` Lower Bound on `phpCNF n`:**
For every polynomial `(C, K)`, there exists `n ≥ 2` such that every `DAGResProof (phpCNF n)`
satisfies `C * (n + 2) ^ K < π.size`. -/
theorem dagRes_php_superpoly_lower_bound (K C : Nat) :
    ∃ n : Nat, 2 ≤ n ∧ ∀ (π : DAGResProof (phpCNF n)), C * (n + 2) ^ K < π.size := by
  obtain ⟨n, hn2, hlb⟩ := ac0_frege_php_superpoly_lower_bound 1 (K + 3) (32 * (C + 1))
  refine ⟨n, hn2, fun π => ?_⟩
  have hL : ∀ c ∈ phpCNF n, c.length ≤ n := fun c hc => by
    have := phpCNF_max_clause_len n c hc; omega
  obtain ⟨π', hsz⟩ := dagRes_to_ac0Frege_depth1 π n hL
  have hgt := hlb π'
  by_contra hle
  have hπle : π.size ≤ C * (n + 2) ^ K := by omega
  have hfac1 : π.size * (3 * n + 4) + 1 ≤ 4 * (C + 1) * (n + 2) ^ (K + 1) := by
    have h34 : 3 * n + 4 ≤ 4 * (n + 2) := by omega
    have hpow : (n + 2) ^ (K + 1) = (n + 2) ^ K * (n + 2) := Nat.pow_succ (n + 2) K
    have hpos : 1 ≤ (n + 2) ^ (K + 1) := Nat.pow_pos (by omega)
    calc π.size * (3 * n + 4) + 1
        ≤ (C * (n + 2) ^ K) * (4 * (n + 2)) + 1 := Nat.add_le_add_right (Nat.mul_le_mul hπle h34) 1
      _ = 4 * C * ((n + 2) ^ K * (n + 2)) + 1 := by ac_rfl
      _ = 4 * C * (n + 2) ^ (K + 1) + 1 := by rw [hpow]
      _ ≤ 4 * (C + 1) * (n + 2) ^ (K + 1) := by
          have : 4 * (C + 1) * (n + 2) ^ (K + 1) =
              4 * C * (n + 2) ^ (K + 1) + 4 * (n + 2) ^ (K + 1) := by
            rw [Nat.mul_add, Nat.add_mul, Nat.mul_one]
          omega
  have hfac2 : 2 * ((n + 1) * n) + 2 * n + 5 ≤ 4 * (n + 2) ^ 2 := by
    have hsq : (n + 2) ^ 2 = (n + 2) * (n + 2) := Nat.pow_two (n + 2)
    have h1 : (n + 1) * n ≤ (n + 2) * (n + 2) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : 2 * n + 5 ≤ 2 * ((n + 2) * (n + 2)) := by
      have hge4 : 4 ≤ n + 2 := by omega
      have hmul : 4 * (n + 2) ≤ (n + 2) * (n + 2) := Nat.mul_le_mul_right _ hge4
      omega
    rw [hsq]; omega
  have htot : π'.symbolSize ≤ 32 * (C + 1) * (n + 2) ^ (K + 3) := by
    have hpow3 : (n + 2) ^ (K + 3) = (n + 2) ^ (K + 1) * (n + 2) ^ 2 := by
      rw [← Nat.pow_add]
    have hpos : 1 ≤ (n + 2) ^ (K + 3) := Nat.pow_pos (by omega)
    have hmul4 : (4 * (C + 1) * (n + 2) ^ (K + 1)) * (4 * (n + 2) ^ 2) =
        16 * (C + 1) * ((n + 2) ^ (K + 1) * (n + 2) ^ 2) := by
      have h44 : 4 * 4 = 16 := rfl
      calc (4 * (C + 1) * (n + 2) ^ (K + 1)) * (4 * (n + 2) ^ 2)
          = (4 * 4) * (C + 1) * ((n + 2) ^ (K + 1) * (n + 2) ^ 2) := by ac_rfl
        _ = 16 * (C + 1) * ((n + 2) ^ (K + 1) * (n + 2) ^ 2) := by rw [h44]
    have hge1 : 1 ≤ 16 * (C + 1) * (n + 2) ^ (K + 3) := by
      have h16 : 1 ≤ 16 * (C + 1) := by omega
      exact Nat.mul_le_mul h16 hpos
    have hdbl : 16 * (C + 1) * (n + 2) ^ (K + 3) + 16 * (C + 1) * (n + 2) ^ (K + 3) =
        32 * (C + 1) * (n + 2) ^ (K + 3) := by
      have : 16 * (C + 1) + 16 * (C + 1) = 32 * (C + 1) := by omega
      rw [← Nat.add_mul, this]
    calc π'.symbolSize
        ≤ (π.size * (3 * n + 4) + 1) * (2 * ((n + 1) * n) + 2 * n + 5) + 1 := hsz
      _ ≤ (4 * (C + 1) * (n + 2) ^ (K + 1)) * (4 * (n + 2) ^ 2) + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul hfac1 hfac2) 1
      _ = 16 * (C + 1) * ((n + 2) ^ (K + 1) * (n + 2) ^ 2) + 1 := by rw [hmul4]
      _ = 16 * (C + 1) * (n + 2) ^ (K + 3) + 1 := by rw [← hpow3]
      _ ≤ 32 * (C + 1) * (n + 2) ^ (K + 3) := by omega
  omega

/-- **Unconditional Non-Simulation `TreeCP ≰_p DAGRes`:**
General DAG Resolution cannot polynomially simulate Tree-Like Cutting Planes, witnessed by
`phpCNF n` (polynomial `O(n^3)` `TreeCPProof` vs. superpolynomial `DAGResProof`). -/
theorem dagRes_cannot_p_simulate_treeCP : ¬ PSimulates dagResSystem treeCPSystem := by
  intro ⟨c, k, hsim⟩
  obtain ⟨n, hn2, hlb⟩ := dagRes_php_superpoly_lower_bound (3 * k) (c * 11 ^ k)
  obtain ⟨πT, hπT⟩ := php_treeCP_poly_refutation n
  obtain ⟨πR, hπR⟩ := hsim (cnf := phpCNF n) πT
  have hgt := hlb πR
  have hbase : πT.size + cnfSize (phpCNF n) + (n + 1) * n + 2 ≤ 11 * (n + 2) ^ 3 := by
    have hcnf := cnfSize_phpCNF_le n
    have h1 : πT.size ≤ 4 * (n + 2) ^ 3 :=
      Nat.le_trans hπT (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 3))
    have h2 : (n + 1) * n + 2 ≤ 3 * (n + 2) ^ 3 := by
      have hsq : (n + 1) * n ≤ (n + 2) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
      have hcub : (n + 2) ^ 2 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
      have hpos : 2 ≤ (n + 2) ^ 3 := by
        calc 2 ≤ 4 ^ 3 := by decide
          _ ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    omega
  have hup : πR.size ≤ c * 11 ^ k * (n + 2) ^ (3 * k) := by
    calc πR.size ≤ c * (πT.size + cnfSize (phpCNF n) + (n + 1) * n + 2) ^ k := hπR
      _ ≤ c * (11 * (n + 2) ^ 3) ^ k := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hbase k)
      _ = c * (11 ^ k * ((n + 2) ^ 3) ^ k) := by rw [Nat.mul_pow]
      _ = c * 11 ^ k * (n + 2) ^ (3 * k) := by rw [← Nat.pow_mul, Nat.mul_assoc]
  omega

/-! ## Section 3: Impagliazzo–Pitassi–Urquhart (`1994`) Centroid Splitting & Real Protocols -/

/-- Tree-like Cutting Planes derivation over `cnf` augmented with an explicit list `H` of
hypothesis inequalities (used as internal cut-points during centroid tree-splitting). -/
inductive TreeCPHyp {n : Nat} (cnf : CNF n) (H : List (CPLineq n)) : CPLineq n → Type where
  | axiomNonneg (v : Fin n) :
      TreeCPHyp cnf H ⟨fun w => if w == v then 1 else 0, 0⟩
  | axiomUpper (v : Fin n) :
      TreeCPHyp cnf H ⟨fun w => if w == v then -1 else 0, -1⟩
  | axiomClause (c : Clause n) (hc : c ∈ cnf) :
      TreeCPHyp cnf H (clauseToCPLineq c)
  | hyp (h : CPLineq n) (hm : h ∈ H) :
      TreeCPHyp cnf H h
  | add {l₁ l₂ : CPLineq n} (t₁ : TreeCPHyp cnf H l₁) (t₂ : TreeCPHyp cnf H l₂) :
      TreeCPHyp cnf H (l₁.add l₂)
  | scale (k : Nat) {l : CPLineq n} (t : TreeCPHyp cnf H l) :
      TreeCPHyp cnf H (l.scale k)
  | div (d : Nat) (hd : 0 < d) {l : CPLineq n}
      (hdiv : ∀ v ∈ List.finRange n, l.coeffs v % (d : Int) = 0)
      (t : TreeCPHyp cnf H l) :
      TreeCPHyp cnf H (l.div d)

/-- Leaf count (number of axioms and hypothesis leaves) of a `TreeCPHyp`. -/
def TreeCPHyp.leaves {n : Nat} {cnf : CNF n} {H : List (CPLineq n)} {l : CPLineq n} :
    TreeCPHyp cnf H l → Nat
  | .axiomNonneg _ | .axiomUpper _ | .axiomClause _ _ | .hyp _ _ => 1
  | .add t₁ t₂ => t₁.leaves + t₂.leaves
  | .scale _ t => t.leaves
  | .div _ _ _ t => t.leaves

/-- Every `TreeCPHyp` has at least one leaf. -/
theorem TreeCPHyp.leaves_pos {n : Nat} {cnf : CNF n} {H : List (CPLineq n)} {l : CPLineq n} :
    ∀ t : TreeCPHyp cnf H l, 1 ≤ t.leaves
  | .axiomNonneg _ | .axiomUpper _ | .axiomClause _ _ | .hyp _ _ => Nat.le_refl 1
  | .add t₁ t₂ => by
      have h1 := t₁.leaves_pos; have h2 := t₂.leaves_pos
      dsimp only [TreeCPHyp.leaves]; omega
  | .scale _ t => t.leaves_pos
  | .div _ _ _ t => t.leaves_pos

/-- Embed a `TreeCPTree cnf l` into `TreeCPHyp cnf [] l` preserving leaf count. -/
def TreeCPTree.toHyp {n : Nat} {cnf : CNF n} {l : CPLineq n} :
    (t : TreeCPTree cnf l) → { th : TreeCPHyp cnf [] l // th.leaves = t.leaves }
  | .axiomNonneg v => ⟨.axiomNonneg v, rfl⟩
  | .axiomUpper v => ⟨.axiomUpper v, rfl⟩
  | .axiomClause c hc => ⟨.axiomClause c hc, rfl⟩
  | .add t₁ t₂ =>
      let ⟨h₁, e₁⟩ := t₁.toHyp
      let ⟨h₂, e₂⟩ := t₂.toHyp
      ⟨.add h₁ h₂, by dsimp only [TreeCPHyp.leaves, TreeCPTree.leaves]; omega⟩
  | .scale k t =>
      let ⟨h, e⟩ := t.toHyp
      ⟨.scale k h, e⟩
  | .div d hd hdiv t =>
      let ⟨h, e⟩ := t.toHyp
      ⟨.div d hd hdiv h, e⟩

/-- Weaken the hypothesis list of a `TreeCPHyp` along any inclusion `H₁ ⊆ H₂`, preserving leaves. -/
def TreeCPHyp.weaken {n : Nat} {cnf : CNF n} {H₁ H₂ : List (CPLineq n)}
    (hsub : ∀ x ∈ H₁, x ∈ H₂) {l : CPLineq n} :
    (t : TreeCPHyp cnf H₁ l) → { t' : TreeCPHyp cnf H₂ l // t'.leaves = t.leaves }
  | .axiomNonneg v => ⟨.axiomNonneg v, rfl⟩
  | .axiomUpper v => ⟨.axiomUpper v, rfl⟩
  | .axiomClause c hc => ⟨.axiomClause c hc, rfl⟩
  | .hyp h hm => ⟨.hyp h (hsub h hm), rfl⟩
  | .add t₁ t₂ =>
      let ⟨w₁, e₁⟩ := t₁.weaken hsub
      let ⟨w₂, e₂⟩ := t₂.weaken hsub
      ⟨.add w₁ w₂, by dsimp only [TreeCPHyp.leaves]; omega⟩
  | .scale k t =>
      let ⟨w, e⟩ := t.weaken hsub
      ⟨.scale k w, e⟩
  | .div d hd hdiv t =>
      let ⟨w, e⟩ := t.weaken hsub
      ⟨.div d hd hdiv w, e⟩

/-- Soundness of `TreeCPHyp`: if `cnf` and all hypotheses in `H` hold at `a`, then `l` holds. -/
theorem treeCPHyp_sound {n : Nat} {cnf : CNF n} {H : List (CPLineq n)} {l : CPLineq n}
    (t : TreeCPHyp cnf H l) (a : Assignment n)
    (hcnf : cnf.eval a = true) (hH : ∀ h ∈ H, h.eval a = true) :
    l.eval a = true := by
  induction t with
  | axiomNonneg v => exact axiomNonneg_eval_true v a
  | axiomUpper v => exact axiomUpper_eval_true v a
  | axiomClause c hc => exact clauseToCPLineq_sound c a ((CNF.eval_eq_true_iff cnf a).mp hcnf c hc)
  | hyp h hm => exact hH h hm
  | add _ _ ih₁ ih₂ => exact CPLineq.add_sound ih₁ ih₂
  | scale k _ ih => exact CPLineq.scale_sound k ih
  | div d hd hdiv _ ih => exact CPLineq.div_sound hd hdiv ih

/-- A 1-leaf `TreeCPHyp cnf H l` falsified at `a` (while all `H` hold) must reduce to a single
falsified CNF clause `c ∈ cnf`. -/
def TreeCPHyp.extractSingleClause {n : Nat} {cnf : CNF n} {H : List (CPLineq n)} {l : CPLineq n} :
    (t : TreeCPHyp cnf H l) → t.leaves = 1 →
    { c : Clause n // c ∈ cnf ∨ ∀ a : Assignment n, (∀ h ∈ H, h.eval a = true) → l.eval a = true }
  | .axiomNonneg v, _ => ⟨[], Or.inr (fun a _ => axiomNonneg_eval_true v a)⟩
  | .axiomUpper v, _ => ⟨[], Or.inr (fun a _ => axiomUpper_eval_true v a)⟩
  | .axiomClause c hc, _ => ⟨c, Or.inl hc⟩
  | .hyp h hm, _ => ⟨[], Or.inr (fun a hH => hH h hm)⟩
  | .add t₁ t₂, h1 => by
      have p1 := t₁.leaves_pos; have p2 := t₂.leaves_pos
      dsimp only [TreeCPHyp.leaves] at h1; omega
  | .scale k t, h1 =>
      let ⟨c, hc⟩ := t.extractSingleClause h1
      ⟨c, hc.imp id (fun h a hH => CPLineq.scale_sound k (h a hH))⟩
  | .div d hd hdiv t, h1 =>
      let ⟨c, hc⟩ := t.extractSingleClause h1
      ⟨c, hc.imp id (fun h a hH => CPLineq.div_sound hd hdiv (h a hH))⟩

/-- Soundness of `TreeCPHyp.extractSingleClause`: when `l.eval a = false` and every `h ∈ H` holds
at `a`, the extracted clause belongs to `cnf` and is falsified at `a`. -/
theorem TreeCPHyp.extractSingleClause_falsifies {n : Nat} {cnf : CNF n} {H : List (CPLineq n)}
    {l : CPLineq n} :
    ∀ (t : TreeCPHyp cnf H l) (h1 : t.leaves = 1) (a : Assignment n),
      (∀ h ∈ H, h.eval a = true) → l.eval a = false →
      (t.extractSingleClause h1).1 ∈ cnf ∧ ((t.extractSingleClause h1).1).eval a = false
  | .axiomNonneg v, _, a, _, hf => by
      have ht := axiomNonneg_eval_true v a; rw [ht] at hf; cases hf
  | .axiomUpper v, _, a, _, hf => by
      have ht := axiomUpper_eval_true v a; rw [ht] at hf; cases hf
  | .axiomClause c hc, _, a, _, hf => by
      refine ⟨hc, ?_⟩
      cases hev : c.eval a with
      | false => exact hev
      | true =>
          have ht := clauseToCPLineq_sound c a hev
          rw [ht] at hf; cases hf
  | .hyp h hm, _, a, hH, hf => by
      have ht := hH h hm; rw [ht] at hf; cases hf
  | .add t₁ t₂, h1, _, _, _ => by
      have p1 := t₁.leaves_pos; have p2 := t₂.leaves_pos
      dsimp only [TreeCPHyp.leaves] at h1; omega
  | .scale k (l := l₀) t, h1, a, hH, hf => by
      have htf : l₀.eval a = false := by
        cases hv : l₀.eval a with
        | false => rfl
        | true => have := CPLineq.scale_sound k hv; rw [this] at hf; cases hf
      exact t.extractSingleClause_falsifies h1 a hH htf
  | .div d hd hdiv (l := l₀) t, h1, a, hH, hf => by
      have htf : l₀.eval a = false := by
        cases hv : l₀.eval a with
        | false => rfl
        | true => have := CPLineq.div_sound hd hdiv hv; rw [this] at hf; cases hf
      exact t.extractSingleClause_falsifies h1 a hH htf

/-- Threshold decision tree over `0/1` variables `Fin n` querying integer linear inequalities
`CPLineq n` at internal nodes and returning a candidate falsified clause at each leaf. -/
inductive ThresholdDT (n : Nat) where
  | leaf (c : Clause n)
  | branch (q : CPLineq n) (tFalse tTrue : ThresholdDT n)

/-- Evaluate a `ThresholdDT` on a Boolean assignment `a : Assignment n`. -/
def ThresholdDT.eval {n : Nat} (a : Assignment n) : ThresholdDT n → Clause n
  | .leaf c => c
  | .branch q tFalse tTrue => if q.eval a then tTrue.eval a else tFalse.eval a

/-- Depth (longest root-to-leaf path length) of a `ThresholdDT`. -/
def ThresholdDT.depth {n : Nat} : ThresholdDT n → Nat
  | .leaf _ => 0
  | .branch _ tF tT => max tF.depth tT.depth + 1

/-- Leaf count of a `ThresholdDT`. -/
def ThresholdDT.leaves {n : Nat} : ThresholdDT n → Nat
  | .leaf _ => 1
  | .branch _ tF tT => tF.leaves + tT.leaves

/-- Soundness predicate for a `ThresholdDT` solving the falsified-clause search problem of `cnf`. -/
def ThresholdDT.Solves {n : Nat} (cnf : CNF n) (T : ThresholdDT n) : Prop :=
  ∀ a : Assignment n, T.eval a ∈ cnf ∧ (T.eval a).eval a = false

/-- Recursive centroid search in a `TreeCPHyp` of size `t.leaves ≥ B` (with `B ≥ 2` and target
upper bound `2 * B ≤ 3 * t.leaves`): locates an internal subtree `tSub` whose leaf count lies in
`[B / 2, B]` (specifically `3 * tSub.leaves ≤ 2 * L` and `3 * tSub.leaves ≥ L + 1` when `L ≥ 3`). -/
private def centroidSearch {n : Nat} {cnf : CNF n} {H : List (CPLineq n)} (L : Nat)
    (hL3 : 3 ≤ L) :
    ∀ {l : CPLineq n} (t : TreeCPHyp cnf H l),
      3 * t.leaves > 2 * L →
      Σ q : CPLineq n,
        { p : TreeCPHyp cnf H q × TreeCPHyp cnf (q :: H) l //
          p.1.leaves + p.2.leaves = t.leaves + 1 ∧
          3 * p.1.leaves ≤ 2 * L ∧
          L + 1 ≤ 3 * p.1.leaves }
  | _, .axiomNonneg _, h => by dsimp only [TreeCPHyp.leaves] at h; omega
  | _, .axiomUpper _, h => by dsimp only [TreeCPHyp.leaves] at h; omega
  | _, .axiomClause _ _, h => by dsimp only [TreeCPHyp.leaves] at h; omega
  | _, .hyp _ _, h => by dsimp only [TreeCPHyp.leaves] at h; omega
  | _, .scale k t, h =>
      let ⟨q, ⟨tSub, tTop⟩, hsum, hup, hlo⟩ := centroidSearch L hL3 t h
      ⟨q, ⟨tSub, .scale k tTop⟩, hsum, hup, hlo⟩
  | _, .div d hd hdiv t, h =>
      let ⟨q, ⟨tSub, tTop⟩, hsum, hup, hlo⟩ := centroidSearch L hL3 t h
      ⟨q, ⟨tSub, .div d hd hdiv tTop⟩, hsum, hup, hlo⟩
  | _, .add (l₁ := l₁) (l₂ := l₂) t₁ t₂, h =>
      if h1 : 3 * t₁.leaves > 2 * L then
        let ⟨q, ⟨tSub, tTop1⟩, hsum, hup, hlo⟩ := centroidSearch L hL3 t₁ h1
        let ⟨w₂, ew₂⟩ := t₂.weaken (H₂ := q :: H) (fun _ hm => List.mem_cons_of_mem q hm)
        ⟨q, ⟨tSub, .add tTop1 w₂⟩, by
          dsimp only [TreeCPHyp.leaves] at hsum ⊢; rw [ew₂]; omega, hup, hlo⟩
      else if h2 : 3 * t₂.leaves > 2 * L then
        let ⟨q, ⟨tSub, tTop2⟩, hsum, hup, hlo⟩ := centroidSearch L hL3 t₂ h2
        let ⟨w₁, ew₁⟩ := t₁.weaken (H₂ := q :: H) (fun _ hm => List.mem_cons_of_mem q hm)
        ⟨q, ⟨tSub, .add w₁ tTop2⟩, by
          dsimp only [TreeCPHyp.leaves] at hsum ⊢; rw [ew₁]; omega, hup, hlo⟩
      else if hge : t₁.leaves ≥ t₂.leaves then
        let ⟨w₂, ew₂⟩ := t₂.weaken (H₂ := l₁ :: H) (fun _ hm => List.mem_cons_of_mem l₁ hm)
        ⟨l₁, ⟨t₁, .add (.hyp l₁ List.mem_cons_self) w₂⟩,
          by dsimp only [TreeCPHyp.leaves]; rw [ew₂]; omega,
          by dsimp only; omega,
          by dsimp only [TreeCPHyp.leaves] at h ⊢; omega⟩
      else
        let ⟨w₁, ew₁⟩ := t₁.weaken (H₂ := l₂ :: H) (fun _ hm => List.mem_cons_of_mem l₂ hm)
        ⟨l₂, ⟨t₂, .add w₁ (.hyp l₂ List.mem_cons_self)⟩,
          by dsimp only [TreeCPHyp.leaves]; rw [ew₁]; omega,
          by dsimp only; omega,
          by dsimp only [TreeCPHyp.leaves] at h ⊢; omega⟩

/-- **Impagliazzo–Pitassi–Urquhart (`1994`) Centroid Tree-Splitting Lemma:**
Every `TreeCPHyp cnf H l` with `L := t.leaves ≥ 3` splits at a single internal inequality `q` into
`tSub : TreeCPHyp cnf H q` and `tTop : TreeCPHyp cnf (q :: H) l` satisfying:
1. `tSub.leaves + tTop.leaves = L + 1`,
2. `2 ≤ tSub.leaves`, `2 ≤ tTop.leaves`, `tSub.leaves < L`, `tTop.leaves < L`,
3. exact zero-error `2/3` contraction on both branches:
   `3 * (tSub.leaves - 2) ≤ 2 * (L - 2)` and `3 * (tTop.leaves - 2) ≤ 2 * (L - 2)`. -/
def treeCP_centroid_split {n : Nat} {cnf : CNF n} {H : List (CPLineq n)} {l : CPLineq n}
    (t : TreeCPHyp cnf H l) (h3 : 3 ≤ t.leaves) :
    Σ q : CPLineq n,
      { p : TreeCPHyp cnf H q × TreeCPHyp cnf (q :: H) l //
        p.1.leaves + p.2.leaves = t.leaves + 1 ∧
        2 ≤ p.1.leaves ∧ 2 ≤ p.2.leaves ∧
        p.1.leaves < t.leaves ∧ p.2.leaves < t.leaves ∧
        3 * (p.1.leaves - 2) ≤ 2 * (t.leaves - 2) ∧
        3 * (p.2.leaves - 2) ≤ 2 * (t.leaves - 2) } :=
  let ⟨q, ⟨tSub, tTop⟩, hsum, hup, hlo⟩ := centroidSearch t.leaves h3 t (by omega)
  ⟨q, ⟨tSub, tTop⟩, hsum, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Extract a `1`-leaf `ThresholdDT` for a `2`-leaf `TreeCPHyp` by branching on its unique `.add`. -/
private def extractTwoLeavesDT {n : Nat} {cnf : CNF n} {H : List (CPLineq n)} {l : CPLineq n} :
    (t : TreeCPHyp cnf H l) → t.leaves = 2 →
    { T : ThresholdDT n //
      T.depth ≤ 1 ∧ T.leaves ≤ 2 ∧
      ∀ a : Assignment n, (∀ h ∈ H, h.eval a = true) → l.eval a = false →
        T.eval a ∈ cnf ∧ (T.eval a).eval a = false }
  | .axiomNonneg _, h => by cases h
  | .axiomUpper _, h => by cases h
  | .axiomClause _ _, h => by cases h
  | .hyp _ _, h => by cases h
  | .scale k (l := l₀) t, h =>
      let ⟨T, hd, hl, hs⟩ := extractTwoLeavesDT t h
      ⟨T, hd, hl, fun a hH hf =>
        hs a hH (by cases hv : l₀.eval a with | false => rfl | true =>
          have := CPLineq.scale_sound k hv; rw [this] at hf; cases hf)⟩
  | .div d hd hdiv (l := l₀) t, h =>
      let ⟨T, hdp, hl, hs⟩ := extractTwoLeavesDT t h
      ⟨T, hdp, hl, fun a hH hf =>
        hs a hH (by cases hv : l₀.eval a with | false => rfl | true =>
          have := CPLineq.div_sound hd hdiv hv; rw [this] at hf; cases hf)⟩
  | .add (l₁ := l₁) (l₂ := l₂) t₁ t₂, h =>
      have p1 := t₁.leaves_pos; have p2 := t₂.leaves_pos
      have h1 : t₁.leaves = 1 := by dsimp only [TreeCPHyp.leaves] at h; omega
      have h2 : t₂.leaves = 1 := by dsimp only [TreeCPHyp.leaves] at h; omega
      let c₁ := (t₁.extractSingleClause h1).1
      let c₂ := (t₂.extractSingleClause h2).1
      ⟨.branch l₁ (.leaf c₁) (.leaf c₂), by simp [ThresholdDT.depth], by simp [ThresholdDT.leaves],
        fun a hH hf => by
          dsimp only [ThresholdDT.eval]
          cases hl1 : l₁.eval a with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact t₁.extractSingleClause_falsifies h1 a hH hl1
          | true =>
              simp only [↓reduceIte]
              have hl2 : l₂.eval a = false := by
                cases hv : l₂.eval a with
                | false => rfl
                | true =>
                    have := CPLineq.add_sound hl1 hv
                    rw [this] at hf; cases hf
              exact t₂.extractSingleClause_falsifies h2 a hH hl2⟩

private theorem sq_split_le (L x : Nat) (hL : 3 ≤ L) (hxlo : 2 ≤ x) (hxhi : x ≤ L - 1) :
    x ^ 2 + (L + 1 - x) ^ 2 ≤ L ^ 2 := by
  have h1 : x ^ 2 = x * x := Nat.pow_two x
  have h2 : (L + 1 - x) ^ 2 = (L + 1 - x) * (L + 1 - x) := Nat.pow_two _
  have h3 : L ^ 2 = L * L := Nat.pow_two L
  rw [h1, h2, h3]
  have ha : 1 ≤ x - 1 := by omega
  have hb : 1 ≤ L - x := by omega
  have hprod : 1 ≤ (x - 1) * (L - x) := Nat.mul_le_mul ha hb
  have hident : (x * x + (L + 1 - x) * (L + 1 - x)) + 2 * ((x - 1) * (L - x)) = L * L + 1 := by
    zify [show 1 ≤ x by omega, show x ≤ L by omega, show x ≤ L + 1 by omega]
    ring
  omega

/-- Recursive extraction of a balanced `ThresholdDT` from any `TreeCPHyp` by IPU centroid
splitting, guaranteeing `3 ^ T.depth ≤ 3 * 2 ^ T.depth * max 1 (t.leaves - 2)` and
`T.leaves ≤ t.leaves ^ 2`. -/
def treeCPHyp_to_thresholdDT {n : Nat} {cnf : CNF n} :
    ∀ (k : Nat) {H : List (CPLineq n)} {l : CPLineq n} (t : TreeCPHyp cnf H l),
      t.leaves ≤ k →
      { T : ThresholdDT n //
        3 ^ T.depth ≤ 3 * 2 ^ T.depth * max 1 (t.leaves - 2) ∧
        (t.leaves ≤ 2 → T.depth ≤ 1) ∧
        T.leaves ≤ t.leaves ^ 2 ∧
        ∀ a : Assignment n, (∀ h ∈ H, h.eval a = true) → l.eval a = false →
          T.eval a ∈ cnf ∧ (T.eval a).eval a = false }
  | 0, _, _, t, hle => by have := t.leaves_pos; omega
  | k + 1, H, l, t, hle => by
      if h1 : t.leaves = 1 then
        let c := (t.extractSingleClause h1).1
        refine ⟨.leaf c, ?_, fun _ => by simp [ThresholdDT.depth],
          by simp [ThresholdDT.leaves, h1],
          fun a hH hf => t.extractSingleClause_falsifies h1 a hH hf⟩
        have hmax : max 1 (t.leaves - 2) = 1 := by omega
        simp [ThresholdDT.depth, hmax]
      else if h2 : t.leaves = 2 then
        let ⟨T, hd, hl, hs⟩ := extractTwoLeavesDT t h2
        refine ⟨T, ?_, fun _ => hd, by rw [h2]; omega, hs⟩
        have hmax : max 1 (t.leaves - 2) = 1 := by omega
        rw [hmax, Nat.mul_one]
        cases hd_eq : T.depth with
        | zero => decide
        | succ d' =>
            have : d' = 0 := by omega
            subst this; decide
      else
        have h3 : 3 ≤ t.leaves := by have := t.leaves_pos; omega
        obtain ⟨q, ⟨tSub, tTop⟩, hsum, hsub2, htop2, hsublt, htoplt, hsub3, htop3⟩ :=
          treeCP_centroid_split t h3
        dsimp only at hsum hsub2 htop2 hsublt htoplt hsub3 htop3
        obtain ⟨TF, hdpF, hd1F, hlfF, hsF⟩ := treeCPHyp_to_thresholdDT k tSub (by omega)
        obtain ⟨TT, hdpT, hd1T, hlfT, hsT⟩ := treeCPHyp_to_thresholdDT k tTop (by omega)
        refine ⟨.branch q TF TT, ?_, fun h => by omega, ?_, ?_⟩
        · dsimp only [ThresholdDT.depth]
          have hstep : ∀ (m d : Nat), 3 * (m - 2) ≤ 2 * (t.leaves - 2) →
              3 ^ d ≤ 3 * 2 ^ d * max 1 (m - 2) →
              (m ≤ 2 → d ≤ 1) →
              3 ^ (d + 1) ≤ 3 * 2 ^ (d + 1) * max 1 (t.leaves - 2) := by
            intro m d hm hdg hd1
            have hmaxL : max 1 (t.leaves - 2) = t.leaves - 2 := Nat.max_eq_right (by omega)
            rw [hmaxL]
            by_cases hm2 : m ≤ 2
            · have hle1 : d ≤ 1 := hd1 hm2
              have hL1 : 1 ≤ t.leaves - 2 := by omega
              cases d with
              | zero => simp only [Nat.zero_add, Nat.pow_one]; omega
              | succ d' =>
                  have : d' = 0 := by omega
                  subst this
                  change 9 ≤ 3 * 4 * (t.leaves - 2)
                  omega
            · have hmaxm : max 1 (m - 2) = m - 2 := Nat.max_eq_right (by omega)
              rw [hmaxm] at hdg
              calc 3 ^ (d + 1) = 3 * 3 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
                _ ≤ 3 * (3 * 2 ^ d * (m - 2)) := Nat.mul_le_mul_left 3 hdg
                _ = 3 * 2 ^ d * (3 * (m - 2)) := by ac_rfl
                _ ≤ 3 * 2 ^ d * (2 * (t.leaves - 2)) := Nat.mul_le_mul_left _ hm
                _ = 3 * (2 ^ d * 2) * (t.leaves - 2) := by ac_rfl
                _ = 3 * 2 ^ (d + 1) * (t.leaves - 2) := by rw [← Nat.pow_succ]
          have hF_ok := hstep _ TF.depth hsub3 hdpF hd1F
          have hT_ok := hstep _ TT.depth htop3 hdpT hd1T
          by_cases hcmp : TF.depth ≤ TT.depth
          · rw [Nat.max_eq_right hcmp]; exact hT_ok
          · rw [Nat.max_eq_left (by omega)]; exact hF_ok
        · dsimp only [ThresholdDT.leaves]
          have htop_eq : tTop.leaves = t.leaves + 1 - tSub.leaves := by omega
          have hsq := sq_split_le t.leaves tSub.leaves h3 hsub2 (by omega)
          rw [htop_eq] at hlfT
          omega
        · intro a hH hf
          dsimp only [ThresholdDT.eval]
          cases hq : q.eval a with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact hsF a hH hq
          | true =>
              simp only [↓reduceIte]
              refine hsT a (fun h hm => ?_) hf
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact hq
              · exact hH h hm'

/-- **Impagliazzo–Pitassi–Urquhart (`1994`) Threshold Decision Tree Extraction Theorem:**
Every `TreeCPProof cnf` with `L := π.leaves` leaves yields a sound `ThresholdDT n` solving the
falsified-clause search problem of `cnf` with:
- depth `T.depth ≤ 2 * Nat.log 2 L + 6`, and
- leaf count `T.leaves ≤ L ^ 2`. -/
def treeCP_to_thresholdDT {n : Nat} {cnf : CNF n} (π : TreeCPProof cnf) :
    { T : ThresholdDT n //
      T.Solves cnf ∧
      T.depth ≤ 2 * Nat.log 2 π.leaves + 6 ∧
      T.leaves ≤ π.leaves ^ 2 } := by
  obtain ⟨th, hth_leaves⟩ := π.tree.toHyp
  obtain ⟨T, hdp, _, hlf, hs⟩ := treeCPHyp_to_thresholdDT th.leaves th (Nat.le_refl _)
  refine ⟨T, ?_, ?_, ?_⟩
  · intro a
    exact hs a (fun _ h => by cases h) (CPLineq.isContradiction_unsat π.contra a)
  · have hm1 : 1 ≤ max 1 (th.leaves - 2) := Nat.le_max_left _ _
    have hlog := divDepth_log_bound_of_geom hm1 hdp
    have hle : max 1 (th.leaves - 2) ≤ π.leaves := by
      have hp := π.tree.leaves_pos
      dsimp only [TreeCPProof.leaves] at ⊢
      omega
    have hmono : Nat.log 2 (max 1 (th.leaves - 2)) ≤ Nat.log 2 π.leaves :=
      Nat.log_mono_right hle
    omega
  · rw [hth_leaves] at hlf
    exact hlf

/-! ### Two-Party Real Communication Protocols & Lossless Median Rectangle Splitting -/

/-- Two-party real (threshold) communication protocol over Alice inputs `X`, Bob inputs `Y`,
returning an answer in `Ans`, where each internal node queries `f x + g y ≥ θ`. -/
inductive RealProtocol (X Y Ans : Type) where
  | leaf (ans : Ans)
  | query (f : X → Int) (g : Y → Int) (θ : Int) (tFalse tTrue : RealProtocol X Y Ans)

/-- Evaluate a `RealProtocol` on input pair `(x, y)`. -/
def RealProtocol.eval {X Y Ans : Type} (x : X) (y : Y) : RealProtocol X Y Ans → Ans
  | .leaf a => a
  | .query f g θ tF tT => if f x + g y ≥ θ then tT.eval x y else tF.eval x y

/-- Depth (communication round complexity) of a `RealProtocol`. -/
def RealProtocol.depth {X Y Ans : Type} : RealProtocol X Y Ans → Nat
  | .leaf _ => 0
  | .query _ _ _ tF tT => max tF.depth tT.depth + 1

/-- Leaf count of a `RealProtocol`. -/
def RealProtocol.leaves {X Y Ans : Type} : RealProtocol X Y Ans → Nat
  | .leaf _ => 1
  | .query _ _ _ tF tT => tF.leaves + tT.leaves

/-- Alice-side linear sum of `l : CPLineq n` restricted to variables with `isAlice v = true`. -/
def alicePartSum {n : Nat} (isAlice : Fin n → Bool) (l : CPLineq n) (a : Assignment n) : Int :=
  intSum (List.finRange n) fun v => if isAlice v && a v then l.coeffs v else 0

/-- Bob-side linear sum of `l : CPLineq n` restricted to variables with `isAlice v = false`. -/
def bobPartSum {n : Nat} (isAlice : Fin n → Bool) (l : CPLineq n) (a : Assignment n) : Int :=
  intSum (List.finRange n) fun v => if !isAlice v && a v then l.coeffs v else 0

/-- Exact additive decomposition of `l.lhs` across any Alice/Bob variable partition. -/
theorem cpLineq_lhs_split {n : Nat} (isAlice : Fin n → Bool) (l : CPLineq n)
    (aA aB : Assignment n) :
    let comb : Assignment n := fun v => if isAlice v then aA v else aB v
    l.lhs comb = alicePartSum isAlice l aA + bobPartSum isAlice l aB := by
  intro comb
  dsimp only [CPLineq.lhs, alicePartSum, bobPartSum]
  have hadd : ∀ (xs : List (Fin n)) (u w : Fin n → Int),
      intSum xs (fun v => u v + w v) = intSum xs u + intSum xs w := by
    intro xs u w
    induction xs with
    | nil => rfl
    | cons z zs ih =>
        rw [intSum_cons_local, intSum_cons_local, intSum_cons_local, ih]; omega
  rw [← hadd]
  have hcongr : ∀ (xs : List (Fin n)) (u w : Fin n → Int),
      (∀ v ∈ xs, u v = w v) → intSum xs u = intSum xs w := by
    intro xs u w h
    induction xs with
    | nil => rfl
    | cons z zs ih =>
        rw [intSum_cons_local, intSum_cons_local, h z List.mem_cons_self,
          ih (fun y hy => h y (List.mem_cons_of_mem z hy))]
  apply hcongr
  intro v _
  dsimp only [comb]
  have h1 : ∀ (b1 b2 b3 : Bool) (c : Int),
      (if (if b1 then b2 else b3) = true then c else 0) =
      (if (b1 && b2) = true then c else 0) + (if (!b1 && b3) = true then c else 0) := by
    intro b1 b2 b3 c; cases b1 <;> cases b2 <;> cases b3 <;> simp
  exact h1 (isAlice v) (aA v) (aB v) (l.coeffs v)

/-- Compile a `ThresholdDT n` into an exact two-party `RealProtocol` over any `(X, Y)` encoding
of Alice and Bob partial assignments, preserving depth and leaf count identically. -/
def thresholdDT_to_realProtocol {n : Nat} {X Y : Type} (isAlice : Fin n → Bool)
    (encA : X → Assignment n) (encB : Y → Assignment n) :
    ThresholdDT n → RealProtocol X Y (Clause n)
  | .leaf c => .leaf c
  | .branch q tF tT =>
      .query (fun x => alicePartSum isAlice q (encA x))
        (fun y => bobPartSum isAlice q (encB y)) q.rhs
        (thresholdDT_to_realProtocol isAlice encA encB tF)
        (thresholdDT_to_realProtocol isAlice encA encB tT)

/-- Exact semantic agreement of `thresholdDT_to_realProtocol`. -/
theorem thresholdDT_to_realProtocol_eval {n : Nat} {X Y : Type} (isAlice : Fin n → Bool)
    (encA : X → Assignment n) (encB : Y → Assignment n) (T : ThresholdDT n) (x : X) (y : Y) :
    (thresholdDT_to_realProtocol isAlice encA encB T).eval x y =
      T.eval (fun v => if isAlice v then encA x v else encB y v) := by
  induction T with
  | leaf c => rfl
  | branch q tF tT ihF ihT =>
      dsimp only [thresholdDT_to_realProtocol, RealProtocol.eval, ThresholdDT.eval, CPLineq.eval]
      have hsp := cpLineq_lhs_split isAlice q (encA x) (encB y)
      dsimp only at hsp
      simp only [hsp]
      by_cases h : q.rhs ≤ alicePartSum isAlice q (encA x) + bobPartSum isAlice q (encB y)
      · have hge : alicePartSum isAlice q (encA x) + bobPartSum isAlice q (encB y) ≥ q.rhs := h
        simp only [h, hge, decide_true, ↓reduceIte, ihT]
      · have hnge : ¬(alicePartSum isAlice q (encA x) + bobPartSum isAlice q (encB y) ≥ q.rhs) := h
        simp only [h, hnge, decide_false, Bool.false_eq_true, ↓reduceIte, ihF]

/-- `thresholdDT_to_realProtocol` preserves depth identically. -/
theorem thresholdDT_to_realProtocol_depth {n : Nat} {X Y : Type} (isAlice : Fin n → Bool)
    (encA : X → Assignment n) (encB : Y → Assignment n) (T : ThresholdDT n) :
    (thresholdDT_to_realProtocol isAlice encA encB T).depth = T.depth := by
  induction T with
  | leaf _ => rfl
  | branch _ _ _ ihF ihT =>
      dsimp only [thresholdDT_to_realProtocol, RealProtocol.depth, ThresholdDT.depth]
      rw [ihF, ihT]

/-- `thresholdDT_to_realProtocol` preserves leaf count identically. -/
theorem thresholdDT_to_realProtocol_leaves {n : Nat} {X Y : Type} (isAlice : Fin n → Bool)
    (encA : X → Assignment n) (encB : Y → Assignment n) (T : ThresholdDT n) :
    (thresholdDT_to_realProtocol isAlice encA encB T).leaves = T.leaves := by
  induction T with
  | leaf _ => rfl
  | branch _ _ _ ihF ihT =>
      dsimp only [thresholdDT_to_realProtocol, RealProtocol.leaves, ThresholdDT.leaves]
      rw [ihF, ihT]

private theorem pairwise_le_mergeSort {X : Type} (f : X → Int) (A : List X) :
    (A.mergeSort (fun x y => decide (f x ≤ f y))).Pairwise (fun x y => f x ≤ f y) := by
  have hp := List.pairwise_mergeSort (le := fun x y => decide (f x ≤ f y))
    (fun a b c hab hbc => decide_eq_true (Int.le_trans (of_decide_eq_true hab) (of_decide_eq_true hbc)))
    (fun a b => by
      rcases Int.le_total (f a) (f b) with h | h
      · exact Bool.or_eq_true_iff.mpr (Or.inl (decide_eq_true h))
      · exact Bool.or_eq_true_iff.mpr (Or.inr (decide_eq_true h))) A
  exact hp.imp (fun h => of_decide_eq_true h)

private theorem pairwise_getElem_le {X : Type} {f : X → Int} {L : List X}
    (hp : L.Pairwise (fun x y => f x ≤ f y)) :
    ∀ {i j : Nat} (hi : i < L.length) (hj : j < L.length), i ≤ j → f (L[i]'hi) ≤ f (L[j]'hj) := by
  intro i j hi hj hij
  by_cases heq : i = j
  · subst heq; exact Int.le_refl _
  · exact List.pairwise_iff_getElem.mp hp i j hi hj (by omega)

/-- **Exact Lossless Median-Split Rectangle Lemma for Real Threshold Queries (`[propext, Quot.sound]`):**
Given any nonempty duplicate-free lists `A : List X`, `B : List Y` and any threshold query
`f x + g y ≥ θ`, there exist duplicate-free sublists `A' ⊆ A`, `B' ⊆ B`, and a constant bit
`bit : Bool` such that:
1. `2 * A'.length ≥ A.length` and `2 * B'.length ≥ B.length` (zero rounding loss), and
2. `∀ x ∈ A', ∀ y ∈ B', decide (f x + g y ≥ θ) = bit`. -/
theorem realProtocol_rectangle_split {X Y : Type} (A : List X) (B : List Y)
    (hA_nd : A.Nodup) (hB_nd : B.Nodup) (hA_ne : A ≠ [])
    (f : X → Int) (g : Y → Int) (θ : Int) :
    ∃ (A' : List X) (B' : List Y) (bit : Bool),
      A'.Nodup ∧ B'.Nodup ∧
      (∀ x ∈ A', x ∈ A) ∧ (∀ y ∈ B', y ∈ B) ∧
      A.length ≤ 2 * A'.length ∧ B.length ≤ 2 * B'.length ∧
      ∀ x ∈ A', ∀ y ∈ B', decide (f x + g y ≥ θ) = bit := by
  let S := A.mergeSort (fun x y => decide (f x ≤ f y))
  have hperm : S.Perm A := List.mergeSort_perm A _
  have hS_len : S.length = A.length := hperm.length_eq
  have hS_nd : S.Nodup := hperm.nodup_iff.mpr hA_nd
  have hS_pos : 0 < S.length := by rw [hS_len]; exact List.length_pos_of_ne_nil hA_ne
  have hS_pw : S.Pairwise (fun x y => f x ≤ f y) := pairwise_le_mergeSort f A
  let mid := S.length / 2
  have hmid_lt : mid < S.length := Nat.div_lt_self hS_pos (by decide)
  let xMid := S[mid]'hmid_lt
  let AL := S.take (mid + 1)
  let AR := S.drop mid
  have hAL_nd : AL.Nodup := hS_nd.sublist (List.take_sublist _ _)
  have hAR_nd : AR.Nodup := hS_nd.sublist (List.drop_sublist _ _)
  have hAL_sub : ∀ x ∈ AL, x ∈ A := fun x hx =>
    hperm.subset (List.mem_of_mem_take hx)
  have hAR_sub : ∀ x ∈ AR, x ∈ A := fun x hx =>
    hperm.subset (List.mem_of_mem_drop hx)
  have hAL_len : A.length ≤ 2 * AL.length := by
    dsimp only [AL]; rw [List.length_take]; omega
  have hAR_len : A.length ≤ 2 * AR.length := by
    dsimp only [AR]; rw [List.length_drop]; omega
  have hAL_le : ∀ x ∈ AL, f x ≤ f xMid := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hi_le : i ≤ mid := by
      dsimp only [AL] at hi; rw [List.length_take] at hi; omega
    have hiS : i < S.length := by omega
    have heq : AL[i]'hi = S[i]'hiS := List.getElem_take
    rw [heq]
    exact pairwise_getElem_le hS_pw hiS hmid_lt hi_le
  have hAR_ge : ∀ x ∈ AR, f xMid ≤ f x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have hiS : mid + i < S.length := by
      dsimp only [AR] at hi; rw [List.length_drop] at hi; omega
    have heq : AR[i]'hi = S[mid + i]'hiS := List.getElem_drop
    rw [heq]
    exact pairwise_getElem_le hS_pw hmid_lt hiS (Nat.le_add_right mid i)
  let B0 := B.filter (fun y => !decide (f xMid + g y ≥ θ))
  let B1 := B.filter (fun y => decide (f xMid + g y ≥ θ))
  have hB0_nd : B0.Nodup := hB_nd.filter _
  have hB1_nd : B1.Nodup := hB_nd.filter _
  have hBsum : B0.length + B1.length = B.length := by
    have hgen : ∀ (l : List Y) (p : Y → Bool),
        (l.filter (fun y => !p y)).length + (l.filter p).length = l.length := by
      intro l p
      induction l with
      | nil => rfl
      | cons y ys ih =>
          cases hp : p y <;> simp [List.filter_cons, hp] <;> omega
    exact hgen B (fun y => decide (f xMid + g y ≥ θ))
  by_cases h0 : B.length ≤ 2 * B0.length
  · refine ⟨AL, B0, false, hAL_nd, hB0_nd, hAL_sub,
      fun y hy => (List.mem_filter.mp hy).1, hAL_len, h0, fun x hx y hy => ?_⟩
    have hfx := hAL_le x hx
    have hfy := (List.mem_filter.mp hy).2
    have hlt : f xMid + g y < θ := by
      cases hc : decide (f xMid + g y ≥ θ) with
      | true => rw [hc] at hfy; cases hfy
      | false =>
          have hnot : ¬(f xMid + g y ≥ θ) := of_decide_eq_false hc
          omega
    exact decide_eq_false (by omega)
  · have h1 : B.length ≤ 2 * B1.length := by omega
    refine ⟨AR, B1, true, hAR_nd, hB1_nd, hAR_sub,
      fun y hy => (List.mem_filter.mp hy).1, hAR_len, h1, fun x hx y hy => ?_⟩
    have hfx := hAR_ge x hx
    have hfy := of_decide_eq_true (List.mem_filter.mp hy).2
    exact decide_eq_true (by omega)

/-- **Lindsey `IP_2` Discrepancy Bridge for Real Protocols (`[propext, Quot.sound]`):**
Every `RealProtocol` of depth `d` over `{0, 1}^m × {0, 1}^m` contains a monochromatic rectangle
`A' × B'` with `|A'| ≥ 2 ^ m / 2 ^ d` and `|B'| ≥ 2 ^ m / 2 ^ d` (i.e., `2 ^ d * |A'| ≥ 2 ^ m`
and `2 ^ d * |B'| ≥ 2 ^ m`); when a protocol computes `ip2` on `{0, 1}^m × {0, 1}^m`, any
monochromatic rectangle `A' × B'` satisfies `(|A'| * |B'|) ^ 2 ≤ 2 ^ (3 * m)` by
`lindsey_lemma_ip2_bool`, forcing `2 ^ (4 * d) ≥ 2 ^ m` (`4 * d ≥ m`). -/
theorem realProtocol_ip2_discrepancy_bridge (m : Nat)
    (P : RealProtocol (List Bool) (List Bool) Bool)
    (hcorr : ∀ x ∈ ConstructiveKarpLipton.wordsOfLen m,
      ∀ y ∈ ConstructiveKarpLipton.wordsOfLen m, P.eval x y = ip2 x y) :
    m ≤ 4 * P.depth := by
  have hwalk : ∀ (Q : RealProtocol (List Bool) (List Bool) Bool)
      (A B : List (List Bool)),
      A.Nodup → B.Nodup → A ≠ [] → B ≠ [] →
      ∃ (A' B' : List (List Bool)) (b : Bool),
        A'.Nodup ∧ B'.Nodup ∧
        (∀ x ∈ A', x ∈ A) ∧ (∀ y ∈ B', y ∈ B) ∧
        A.length ≤ 2 ^ Q.depth * A'.length ∧
        B.length ≤ 2 ^ Q.depth * B'.length ∧
        ∀ x ∈ A', ∀ y ∈ B', Q.eval x y = b := by
    intro Q
    induction Q with
    | leaf ans =>
        intro A B hA hB _ _
        exact ⟨A, B, ans, hA, hB, fun _ h => h, fun _ h => h,
          by simp [RealProtocol.depth], by simp [RealProtocol.depth], fun _ _ _ _ => rfl⟩
    | query f g θ tF tT ihF ihT =>
        intro A B hA hB hAne hBne
        obtain ⟨A1, B1, bit, hA1nd, hB1nd, hA1sub, hB1sub, hA1len, hB1len, hmono⟩ :=
          realProtocol_rectangle_split A B hA hB hAne f g θ
        have hA1ne : A1 ≠ [] := by
          intro h; rw [h, List.length_nil] at hA1len
          have := List.length_pos_of_ne_nil hAne; omega
        have hB1ne : B1 ≠ [] := by
          intro h; rw [h, List.length_nil] at hB1len
          have := List.length_pos_of_ne_nil hBne; omega
        cases bit with
        | false =>
            obtain ⟨A2, B2, ans, hA2nd, hB2nd, hA2sub, hB2sub, hA2len, hB2len, hev⟩ :=
              ihF A1 B1 hA1nd hB1nd hA1ne hB1ne
            refine ⟨A2, B2, ans, hA2nd, hB2nd,
              fun x hx => hA1sub x (hA2sub x hx), fun y hy => hB1sub y (hB2sub y hy),
              ?_, ?_, fun x hx y hy => ?_⟩
            · have hle : tF.depth ≤ max tF.depth tT.depth := Nat.le_max_left _ _
              have hpow : 2 ^ tF.depth ≤ 2 ^ max tF.depth tT.depth :=
                Nat.pow_le_pow_right (by decide) hle
              dsimp only [RealProtocol.depth]
              rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]
              exact Nat.le_trans hA1len (Nat.mul_le_mul_left 2
                (Nat.le_trans hA2len (Nat.mul_le_mul_right _ hpow)))
            · have hle : tF.depth ≤ max tF.depth tT.depth := Nat.le_max_left _ _
              have hpow : 2 ^ tF.depth ≤ 2 ^ max tF.depth tT.depth :=
                Nat.pow_le_pow_right (by decide) hle
              dsimp only [RealProtocol.depth]
              rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]
              exact Nat.le_trans hB1len (Nat.mul_le_mul_left 2
                (Nat.le_trans hB2len (Nat.mul_le_mul_right _ hpow)))
            · dsimp only [RealProtocol.eval]
              have hm := hmono x (hA2sub x hx) y (hB2sub y hy)
              have hnge : ¬(f x + g y ≥ θ) := of_decide_eq_false hm
              simp only [hnge, ↓reduceIte]
              exact hev x hx y hy
        | true =>
            obtain ⟨A2, B2, ans, hA2nd, hB2nd, hA2sub, hB2sub, hA2len, hB2len, hev⟩ :=
              ihT A1 B1 hA1nd hB1nd hA1ne hB1ne
            refine ⟨A2, B2, ans, hA2nd, hB2nd,
              fun x hx => hA1sub x (hA2sub x hx), fun y hy => hB1sub y (hB2sub y hy),
              ?_, ?_, fun x hx y hy => ?_⟩
            · have hle : tT.depth ≤ max tF.depth tT.depth := Nat.le_max_right _ _
              have hpow : 2 ^ tT.depth ≤ 2 ^ max tF.depth tT.depth :=
                Nat.pow_le_pow_right (by decide) hle
              dsimp only [RealProtocol.depth]
              rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]
              exact Nat.le_trans hA1len (Nat.mul_le_mul_left 2
                (Nat.le_trans hA2len (Nat.mul_le_mul_right _ hpow)))
            · have hle : tT.depth ≤ max tF.depth tT.depth := Nat.le_max_right _ _
              have hpow : 2 ^ tT.depth ≤ 2 ^ max tF.depth tT.depth :=
                Nat.pow_le_pow_right (by decide) hle
              dsimp only [RealProtocol.depth]
              rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]
              exact Nat.le_trans hB1len (Nat.mul_le_mul_left 2
                (Nat.le_trans hB2len (Nat.mul_le_mul_right _ hpow)))
            · dsimp only [RealProtocol.eval]
              have hm := hmono x (hA2sub x hx) y (hB2sub y hy)
              have hge : f x + g y ≥ θ := of_decide_eq_true hm
              simp only [hge, ↓reduceIte]
              exact hev x hx y hy
  let W := ConstructiveKarpLipton.wordsOfLen m
  have hW_nd_all : ∀ k, (ConstructiveKarpLipton.wordsOfLen k).Nodup := by
    intro k
    induction k with
    | zero => exact List.nodup_singleton []
    | succ k ih =>
        dsimp only [ConstructiveKarpLipton.wordsOfLen]
        refine List.nodup_append.mpr ⟨ih.map (fun _ _ h => (List.cons.inj h).2),
          ih.map (fun _ _ h => (List.cons.inj h).2), fun x hx y hy hxy => ?_⟩
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
        cases hxy
  have hW_nd : W.Nodup := hW_nd_all m
  have hW_len_all : ∀ k, (ConstructiveKarpLipton.wordsOfLen k).length = 2 ^ k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        dsimp only [ConstructiveKarpLipton.wordsOfLen]
        rw [List.length_append, List.length_map, List.length_map, ih, Nat.pow_succ]; omega
  have hW_len : W.length = 2 ^ m := hW_len_all m
  have hW_ne : W ≠ [] := by
    intro h; rw [h, List.length_nil] at hW_len
    have := Nat.pow_pos (a := 2) (n := m) (by decide); omega
  obtain ⟨A', B', b, hAnd, hBnd, hAsub, hBsub, hAlen, hBlen, hmono⟩ :=
    hwalk P W W hW_nd hW_nd hW_ne hW_ne
  let fA : List Bool → Bool := fun x => decide (x ∈ A')
  let fB : List Bool → Bool := fun y => decide (y ∈ B')
  have hlind := lindsey_lemma_ip2_bool m fA fB
  let sgn : Int := if b then -1 else 1
  have hS_eq :
      ThresholdAndNaturalProofsFrontier.intSum W
        (fun x => ThresholdAndNaturalProofsFrontier.intSum W
          (fun y => if fA x && fB y then hadamardEntry x y else 0)) =
      sgn * ((A'.length : Int) * (B'.length : Int)) := by
    have hcount : ∀ (L S : List (List Bool)), L.Nodup → S.Nodup → (∀ z ∈ S, z ∈ L) →
        ThresholdAndNaturalProofsFrontier.intSum L
          (fun z => if decide (z ∈ S) = true then (1 : Int) else 0) = (S.length : Int) := by
      intro L S hLnd hSnd hsub
      have hlen : (L.filter (fun z => decide (z ∈ S))).length = S.length := by
        have hperm : (L.filter (fun z => decide (z ∈ S))).Perm S := by
          refine (List.perm_ext_iff_of_nodup (hLnd.filter _) hSnd).mpr fun z => ?_
          rw [List.mem_filter, decide_eq_true_eq]
          exact ⟨fun h => h.2, fun h => ⟨hsub z h, h⟩⟩
        exact hperm.length_eq
      rw [← hlen]
      have hfilt : ∀ L' : List (List Bool),
          ThresholdAndNaturalProofsFrontier.intSum L'
            (fun z => if decide (z ∈ S) = true then (1 : Int) else 0) =
          ((L'.filter (fun z => decide (z ∈ S))).length : Int) := by
        intro L'
        induction L' with
        | nil => rfl
        | cons z zs ih =>
            rw [ThresholdAndNaturalProofsFrontier.intSum_cons, List.filter_cons]
            cases hdz : decide (z ∈ S) with
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add, ih]
            | true =>
                simp only [↓reduceIte, List.length_cons, ih, Int.natCast_add, Int.natCast_one]
                exact Int.add_comm 1 _
      exact hfilt L
    have hinner : ∀ x ∈ W,
        ThresholdAndNaturalProofsFrontier.intSum W
          (fun y => if fA x && fB y then hadamardEntry x y else 0) =
        (if fA x then (1 : Int) else 0) * (sgn * (B'.length : Int)) := by
      intro x hx
      cases hfx : fA x with
      | false =>
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, Int.zero_mul]
          rw [ThresholdAndNaturalProofsFrontier.intSum_const, Int.mul_zero]
      | true =>
          have hxA : x ∈ A' := of_decide_eq_true hfx
          simp only [Bool.true_and, ↓reduceIte, Int.one_mul]
          have hcongr := ThresholdAndNaturalProofsFrontier.intSum_congr (l := W)
            (f := fun y => if fB y = true then hadamardEntry x y else 0)
            (g := fun y => sgn * (if fB y = true then (1 : Int) else 0)) fun y hy => by
              cases hfy : fB y with
              | false => simp only [Bool.false_eq_true, ↓reduceIte, Int.mul_zero]
              | true =>
                  have hyB : y ∈ B' := of_decide_eq_true hfy
                  have hip : ip2 x y = b := (hcorr x hx y hy).symm.trans (hmono x hxA y hyB)
                  dsimp only [hadamardEntry, sgn]
                  rw [hip]; simp only [↓reduceIte, Int.mul_one]
          rw [hcongr, ← ThresholdAndNaturalProofsFrontier.intSum_mul_left,
            hcount W B' hW_nd hBnd hBsub]
    rw [ThresholdAndNaturalProofsFrontier.intSum_congr hinner]
    have hpull : ∀ (L : List (List Bool)) (c : Int) (u : List Bool → Int),
        ThresholdAndNaturalProofsFrontier.intSum L (fun z => u z * c) =
          ThresholdAndNaturalProofsFrontier.intSum L u * c := by
      intro L c u
      induction L with
      | nil => simp [ThresholdAndNaturalProofsFrontier.intSum_nil]
      | cons z zs ih =>
          rw [ThresholdAndNaturalProofsFrontier.intSum_cons,
            ThresholdAndNaturalProofsFrontier.intSum_cons, ih, Int.add_mul]
    rw [hpull, hcount W A' hW_nd hAnd hAsub]
    ac_rfl
  dsimp only at hlind
  rw [hS_eq] at hlind
  have hsgn2 : sgn * sgn = 1 := by dsimp only [sgn]; cases b <;> decide
  have hAB2 : (A'.length * B'.length) ^ 2 ≤ 2 ^ (3 * m) := by
    have hsq : (sgn * ((A'.length : Int) * (B'.length : Int))) *
        (sgn * ((A'.length : Int) * (B'.length : Int))) =
        (((A'.length * B'.length) ^ 2 : Nat) : Int) := by
      have h1 : (sgn * ((A'.length : Int) * (B'.length : Int))) *
          (sgn * ((A'.length : Int) * (B'.length : Int))) =
          (sgn * sgn) * (((A'.length : Int) * (B'.length : Int)) *
            ((A'.length : Int) * (B'.length : Int))) := by ac_rfl
      rw [h1, hsgn2, Int.one_mul]
      push_cast [Nat.pow_two]; rfl
    rw [hsq] at hlind
    exact Int.ofNat_le.mp hlind
  have hprod : 2 ^ (2 * m) ≤ 2 ^ (2 * P.depth) * (A'.length * B'.length) := by
    rw [hW_len] at hAlen hBlen
    calc 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [Nat.two_mul, Nat.pow_add]
      _ ≤ (2 ^ P.depth * A'.length) * (2 ^ P.depth * B'.length) := Nat.mul_le_mul hAlen hBlen
      _ = (2 ^ P.depth * 2 ^ P.depth) * (A'.length * B'.length) := by ac_rfl
      _ = 2 ^ (2 * P.depth) * (A'.length * B'.length) := by rw [← Nat.pow_add, ← Nat.two_mul]
  have hpow_cmp : 2 ^ (4 * m) ≤ 2 ^ (4 * P.depth + 3 * m) := by
    calc 2 ^ (4 * m) = (2 ^ (2 * m)) ^ 2 := by rw [← Nat.pow_mul]; congr 1; omega
      _ ≤ (2 ^ (2 * P.depth) * (A'.length * B'.length)) ^ 2 := Nat.pow_le_pow_left hprod 2
      _ = (2 ^ (2 * P.depth)) ^ 2 * (A'.length * B'.length) ^ 2 := Nat.mul_pow _ _ 2
      _ ≤ (2 ^ (2 * P.depth)) ^ 2 * 2 ^ (3 * m) := Nat.mul_le_mul_left _ hAB2
      _ = 2 ^ (4 * P.depth) * 2 ^ (3 * m) := by rw [← Nat.pow_mul]; congr 2; omega
      _ = 2 ^ (4 * P.depth + 3 * m) := (Nat.pow_add _ _ _).symm
  have hle_exp : 4 * m ≤ 4 * P.depth + 3 * m := by
    by_contra hlt
    have hgt : 4 * P.depth + 3 * m < 4 * m := by omega
    have hpow_lt : 2 ^ (4 * P.depth + 3 * m) < 2 ^ (4 * m) :=
      Nat.pow_lt_pow_right (by decide) hgt
    omega
  omega

end PNP.TreeCPCommunicationCore




