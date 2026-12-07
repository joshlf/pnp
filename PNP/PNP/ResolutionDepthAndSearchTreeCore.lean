/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PigeonholeTreeResolution
import PNP.DAGResolutionWidthSize
import PNP.ExistentialPebbleConsistencyCore
import PNP.AtseriasDalmauWidthDuality

/-!
# Resolution Proof Depth, Tree Resolution Height, and Falsified-Clause Search Trees

Formalizes the foundational depth complexity theory of propositional Resolution proofs (Urquhart,
*Studia Logica* 99(1–3):349–364, 2011; Lovász–Naor–Newman–Wigderson 1995; Ben-Sasson–Wigderson
2001) strictly within `[propext, Quot.sound]` (`100%` `Classical.choice`-free):

1. **Resolution Depth & Operational `Search(cnf)` Decision Trees (`Section 1`):**
   - `dagStepDepths`, `dagResDepth` (longest resolution path from an axiom clause to the empty
     clause `[]`), and `dagResMaxDepth` (maximum depth over all steps in a `DAGResProof`).
   - `treeResHeight` (resolution height of a `TreeResTree`), `treeResProofHeight`, and
     `SearchDT cnf` (`DPLLRefutation cnf`) with `searchDTHeight`, `searchDTProofHeight`,
     operational clause search `dpllEvalSearch`, and query-count soundness `searchDT_eval_correct`.

2. **Bidirectional Depth-Preserving Compilers (`Section 2`):**
   - `dagResToTreeRes`: unfolds any `DAGResProof cnf` into a `TreeResProof cnf` with
     `treeResProofHeight ≤ dagResDepth` and `treeResWidth ≤ π.width`.
   - `treeResToSearchDT` (`TreeResProof.toDPLL`) with `searchDTProofHeight ≤ treeResProofHeight`.
   - `searchDTToTreeRes` (`DPLLRefutation.toTreeRes`) with `treeResProofHeight ≤ searchDTProofHeight`,
     derived-clause width `≤ searchDTProofHeight - 1`, and unconditional total width
     `treeResWidth ≤ searchDTProofHeight` (every falsified clause uses at most as many distinct
     literals as assigned variables along its root-to-leaf path).
   - `treeResToDAGRes` preserving depth and max-depth exactly (`dagResDepth = treeResProofHeight`).

3. **Universal `≤ n` Bound, Completeness, & Exact Choice-Free Minimum Depth (`Section 3`):**
   - `searchDT_height_le_n`: every valid `SearchDT cnf` has height `≤ n`.
   - `completeSearchDT`: constructive completeness showing `CNF.Unsatisfiable cnf` yields a
     `SearchDT`, `TreeResProof`, and `DAGResProof` of depth `≤ n`.
   - Computable decision procedure `hasSearchDTDepthBool` deciding bounded refutation depth,
     yielding computable choice-free `minDAGResDepth`, `minTreeResHeight`, `minSearchDTHeight`,
     and the exact equivalence `min_dagResDepth_eq_min_treeResHeight_eq_min_searchDTHeight`.

4. **Size–Depth, Logarithmic-Size, Width–Depth, & Atserias–Dalmau Bridges (`Section 4`):**
   - `treeRes_leaves_le_two_pow_height`, `treeRes_size_lt_two_pow_height_succ`,
     `log2_treeRes_le_height`, `log2_searchDT_le_height`, and
     `dagRes_unfold_size_le_two_pow_depth`.
   - Sharp unconditional width–depth bounds: `depth_implies_width_and_narrowWidth`
     (`∃ π', dagResDepth π' ≤ dagResDepth π ∧ π'.width ≤ dagResDepth π ∧ narrowWidth π' ≤ dagResDepth π - 1`),
     `width_lb_implies_depth_lb` (`(∀ π, w ≤ π.width) → ∀ π, w ≤ dagResDepth π`, improving to
     `w + 1 ≤ dagResDepth π` when `cnfWidth cnf < w`), and `kConsistencyFamily_implies_depth_lb`
     (`KConsistencyFamily cnf (k + 1)` forces depth `≥ k + 2`).

## References

- Alasdair Urquhart (2011), *The Depth of Resolution Proofs*, Studia Logica 99(1–3), 349–364,
  `doi:10.1007/s11225-011-9356-9`.
- Eli Ben-Sasson and Avi Wigderson (2001), *Short proofs are narrow — resolution made simple*,
  J. ACM 48(2), 149–169.
- Albert Atserias and Víctor Dalmau (2008), *A combinatorial characterization of resolution
  width*, J. Comput. System Sci. 74(3), 323–334.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ResolutionDepthAndSearchTreeCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.ExistentialPebbleConsistencyCore
open PNP.AtseriasDalmauWidthDuality

/-! ## Section 1: DAG Resolution Depth, Tree Resolution Height, & Search Decision Trees -/

/-- Depth contributed by a single `DAGResStep` relative to previously computed step depths. -/
def dagStepDepthOne {n : Nat} (depths : List Nat) : DAGResStep n → Nat
  | .axiomClause _ => 0
  | .weaken idx _ => (depths[idx]?).getD 0
  | .resolve _ iL iR _ => 1 + max ((depths[iL]?).getD 0) ((depths[iR]?).getD 0)

/-- Step-wise depth computation along a list of `DAGResStep`s. Axiom steps have depth `0`,
weakening steps inherit the depth of their premise, and resolution steps have depth
`1 + max dL dR`. -/
def dagStepDepthAux {n : Nat} : List Nat → List (DAGResStep n) → List Nat
  | depths, [] => depths
  | depths, s :: ss => dagStepDepthAux (depths ++ [dagStepDepthOne depths s]) ss

/-- Depth of each step in `steps : List (DAGResStep n)`. -/
def dagStepDepths {n : Nat} (steps : List (DAGResStep n)) : List Nat :=
  dagStepDepthAux [] steps

/-- **DAG Resolution Proof Depth (`dagResDepth`):** length of the longest resolution chain from
an axiom clause to the final empty clause `[]` in `π`. -/
def dagResDepth {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) : Nat :=
  (dagStepDepths π.steps).getLastD 0

/-- Maximum resolution depth attained by any step in `steps : List (DAGResStep n)`. -/
def dagStepsMaxDepth {n : Nat} (steps : List (DAGResStep n)) : Nat :=
  (dagStepDepths steps).foldl max 0

/-- Maximum resolution depth over all steps in a `DAGResProof`. -/
def dagResMaxDepth {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) : Nat :=
  dagStepsMaxDepth π.steps

/-- Appending two step lists threads the depth accumulator sequentially. -/
theorem dagStepDepthAux_append {n : Nat} (acc : List Nat) (s₁ s₂ : List (DAGResStep n)) :
    dagStepDepthAux acc (s₁ ++ s₂) = dagStepDepthAux (dagStepDepthAux acc s₁) s₂ := by
  induction s₁ generalizing acc with
  | nil => rfl
  | cons s ss ih =>
      dsimp only [List.cons_append, dagStepDepthAux]
      exact ih _

/-- Length of `dagStepDepthAux acc ss` equals `acc.length + ss.length`. -/
theorem dagStepDepthAux_length {n : Nat} (acc : List Nat) (ss : List (DAGResStep n)) :
    (dagStepDepthAux acc ss).length = acc.length + ss.length := by
  induction ss generalizing acc with
  | nil => simp [dagStepDepthAux]
  | cons s ss ih =>
      dsimp only [dagStepDepthAux]
      rw [ih, List.length_append, List.length_singleton, List.length_cons]
      omega

/-- Length of `dagStepDepths steps` equals `steps.length`. -/
theorem dagStepDepths_length {n : Nat} (steps : List (DAGResStep n)) :
    (dagStepDepths steps).length = steps.length := by
  simpa [dagStepDepths] using dagStepDepthAux_length [] steps

/-- Entries already in `acc` are preserved verbatim by `dagStepDepthAux acc ss`. -/
theorem dagStepDepthAux_prefix {n : Nat} (acc : List Nat) (ss : List (DAGResStep n))
    {i : Nat} (hi : i < acc.length) :
    let res := dagStepDepthAux acc ss
    res[i]? = acc[i]? := by
  induction ss generalizing acc with
  | nil => rfl
  | cons s ss ih =>
      dsimp only [dagStepDepthAux]
      let nxt := acc ++ [dagStepDepthOne acc s]
      have hi' : i < nxt.length := by
        dsimp only [nxt]; rw [List.length_append]; omega
      rw [ih nxt hi']
      exact List.getElem?_append_left hi

/-- Shifting step indices by `pref.length` commutes with `dagStepDepthAux` over prefix `pref`. -/
theorem dagStepDepthAux_shift {n : Nat} (pref acc : List Nat) (ss : List (DAGResStep n)) :
    dagStepDepthAux (pref ++ acc) (ss.map (shiftDAGStep pref.length)) =
      pref ++ dagStepDepthAux acc ss := by
  induction ss generalizing acc with
  | nil => rfl
  | cons s ss ih =>
      dsimp only [List.map_cons, dagStepDepthAux]
      have hd : dagStepDepthOne (pref ++ acc) (shiftDAGStep pref.length s) =
          dagStepDepthOne acc s := by
        cases s with
        | axiomClause _ => rfl
        | weaken idx _ =>
            dsimp only [shiftDAGStep, dagStepDepthOne]
            rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
        | resolve _ iL iR _ =>
            dsimp only [shiftDAGStep, dagStepDepthOne]
            rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
                List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
      rw [List.map_cons]
      dsimp only [dagStepDepthAux]
      rw [hd, List.append_assoc]
      exact ih _

private theorem list_foldl_max_ge_mem : ∀ (xs : List Nat) (init x : Nat),
    x ∈ xs → x ≤ xs.foldl max init
  | [], _, _, hx => nomatch hx
  | y :: ys, init, x, hx => by
      dsimp only [List.foldl_cons]
      have hinit : ∀ (zs : List Nat) (a : Nat), a ≤ zs.foldl max a := by
        intro zs
        induction zs with
        | nil => intro a; exact Nat.le_refl a
        | cons z zs ih =>
            intro a
            exact Nat.le_trans (Nat.le_max_left a z) (ih (max a z))
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right init x) (hinit ys (max init x))
      · exact list_foldl_max_ge_mem ys (max init y) x hmem

private theorem list_foldl_max_le_of_all : ∀ (xs : List Nat) (init B : Nat),
    init ≤ B → (∀ x ∈ xs, x ≤ B) → xs.foldl max init ≤ B
  | [], _, _, hi, _ => hi
  | y :: ys, init, B, hi, hall => by
      dsimp only [List.foldl_cons]
      exact list_foldl_max_le_of_all ys (max init y) B
        (Nat.max_le.mpr ⟨hi, hall y List.mem_cons_self⟩)
        (fun x hx => hall x (List.mem_cons_of_mem y hx))

private theorem getLastD_eq_getLast_of_ne_nil {α : Type} (xs : List α) (h : xs ≠ []) (d : α) :
    xs.getLastD d = xs.getLast h := by
  cases xs with
  | nil => exact False.elim (h rfl)
  | cons _ _ => rfl

/-- Final-step depth `dagResDepth π` never exceeds overall maximum step depth `dagResMaxDepth π`. -/
theorem dagResDepth_le_dagResMaxDepth {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) :
    dagResDepth π ≤ dagResMaxDepth π := by
  dsimp only [dagResDepth, dagResMaxDepth, dagStepsMaxDepth]
  have hne : dagStepDepths π.steps ≠ [] := by
    intro h
    have hl := congrArg List.length h
    rw [dagStepDepths_length, List.length_nil] at hl
    exact π.nonempty (List.eq_nil_of_length_eq_zero hl)
  rw [getLastD_eq_getLast_of_ne_nil _ hne 0]
  exact list_foldl_max_ge_mem _ 0 _ (List.getLast_mem hne)

/-- In any valid `DAGResProof`, resolution depth is strictly less than the number of steps
(`dagResDepth π < π.size`). -/
theorem dagResDepth_lt_size {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) :
    dagResDepth π < π.size := by
  have hvalid_lt : ∀ (ss : List (DAGResStep n)) (prev : List (Clause n)) (acc : List Nat),
      prev.length = acc.length →
      dagStepsValid cnf prev ss = true →
      (∀ d ∈ acc, d < acc.length) →
      ∀ d ∈ dagStepDepthAux acc ss, d < (dagStepDepthAux acc ss).length := by
    intro ss
    induction ss with
    | nil => intro _ acc _ _ hacc d hd; exact hacc d hd
    | cons s ss ih =>
        intro prev acc hlen hv hacc d hd
        simp only [dagStepsValid, Bool.and_eq_true] at hv
        dsimp only [dagStepDepthAux] at hd ⊢
        let cur : Nat := dagStepDepthOne acc s
        have hcur_lt : cur < (acc ++ [cur]).length := by
          rw [List.length_append, List.length_singleton]
          cases s with
          | axiomClause _ =>
              dsimp only [cur, dagStepDepthOne]; omega
          | weaken idx c =>
              dsimp only [DAGResStep.isValid] at hv
              dsimp only [cur, dagStepDepthOne]
              cases hg : prev[idx]? with
              | none => rw [hg] at hv; cases hv.1
              | some _ =>
                  have hlt : idx < acc.length := by
                    have := (List.getElem?_eq_some_iff.mp hg).1; omega
                  cases ha : acc[idx]? with
                  | none =>
                      have := List.getElem?_eq_none_iff.mp ha; omega
                  | some v =>
                      have hvlt := hacc v (List.mem_of_getElem? ha)
                      dsimp only [Option.getD]; omega
          | resolve v iL iR c =>
              dsimp only [DAGResStep.isValid] at hv
              dsimp only [cur, dagStepDepthOne]
              cases hgL : prev[iL]? with
              | none => rw [hgL] at hv; cases hv.1
              | some _ =>
                  cases hgR : prev[iR]? with
                  | none => rw [hgL, hgR] at hv; cases hv.1
                  | some _ =>
                      have hltL : iL < acc.length := by
                        have := (List.getElem?_eq_some_iff.mp hgL).1; omega
                      have hltR : iR < acc.length := by
                        have := (List.getElem?_eq_some_iff.mp hgR).1; omega
                      cases haL : acc[iL]? with
                      | none => have := List.getElem?_eq_none_iff.mp haL; omega
                      | some vL =>
                          cases haR : acc[iR]? with
                          | none => have := List.getElem?_eq_none_iff.mp haR; omega
                          | some vR =>
                              have hvL := hacc vL (List.mem_of_getElem? haL)
                              have hvR := hacc vR (List.mem_of_getElem? haR)
                              dsimp only [Option.getD]; omega
        refine ih (prev ++ [s.clause]) (acc ++ [cur])
          (by simp [hlen]) hv.2 ?_ d hd
        intro x hx
        rcases List.mem_append.mp hx with h1 | h2
        · rw [List.length_append, List.length_singleton]; have := hacc x h1; omega
        · rw [List.mem_singleton.mp h2]; exact hcur_lt
  have hne : dagStepDepths π.steps ≠ [] := by
    intro h
    have hl := congrArg List.length h
    rw [dagStepDepths_length, List.length_nil] at hl
    exact π.nonempty (List.eq_nil_of_length_eq_zero hl)
  have hlt := hvalid_lt π.steps [] [] rfl π.valid (fun _ h => nomatch h)
    ((dagStepDepths π.steps).getLast hne) (List.getLast_mem hne)
  dsimp only [dagResDepth, DAGResProof.size]
  rw [getLastD_eq_getLast_of_ne_nil _ hne 0]
  change (dagStepDepths π.steps).getLast hne < (dagStepDepths π.steps).length at hlt
  rwa [dagStepDepths_length] at hlt

/-- Height (longest root-to-leaf resolution chain) of a `TreeResTree n`. -/
def treeResHeight {n : Nat} : TreeResTree n → Nat
  | .leaf _ => 0
  | .resolve _ _ l r => 1 + max (treeResHeight l) (treeResHeight r)

/-- Resolution height of a bundled `TreeResProof cnf`. -/
def treeResProofHeight {n : Nat} {cnf : CNF n} (p : TreeResProof cnf) : Nat :=
  treeResHeight p.tree

/-- Maximum `clauseWidth` across all non-leaf (`.resolve`) nodes of a `TreeResTree n`
(`0` for a leaf). -/
def treeResDerivedWidth {n : Nat} : TreeResTree n → Nat
  | .leaf _ => 0
  | .resolve _ c l r => max (clauseWidth c) (max (treeResDerivedWidth l) (treeResDerivedWidth r))

/-- Falsified-clause search decision tree for `Search(cnf)`, unified with `DPLLRefutation cnf`. -/
abbrev SearchDT {n : Nat} (cnf : CNF n) : Type := DPLLRefutation cnf

/-- Height (worst-case query depth) of a `DPLLTree n`. -/
def searchDTHeight {n : Nat} : DPLLTree n → Nat
  | .falsified _ => 0
  | .branch _ l r => 1 + max (searchDTHeight l) (searchDTHeight r)

/-- Height (worst-case query depth) of a bundled `SearchDT cnf`. -/
def searchDTProofHeight {n : Nat} {cnf : CNF n} (T : SearchDT cnf) : Nat :=
  searchDTHeight T.tree

/-- Operational clause evaluation of a `DPLLTree n` on a total Boolean assignment `a`. -/
def dpllEvalSearch {n : Nat} : DPLLTree n → Assignment n → Clause n
  | .falsified c, _ => c
  | .branch v l r, a => if a v then dpllEvalSearch r a else dpllEvalSearch l a

/-- Number of variable queries made by `DPLLTree` on total assignment `a`. -/
def dpllQuerySteps {n : Nat} : DPLLTree n → Assignment n → Nat
  | .falsified _, _ => 0
  | .branch v l r, a => 1 + if a v then dpllQuerySteps r a else dpllQuerySteps l a

/-- Operational `Search(cnf)` correctness under a partial assignment `ρ`: for every total
extension `a` of `ρ`, `dpllEvalSearch t a` returns a clause `c ∈ cnf` falsified by `a` within
at most `searchDTHeight t` queries. -/
theorem dpllTree_evalSearch_correct {n : Nat} {cnf : CNF n} {ρ : PartialAssign n}
    {t : DPLLTree n} (hv : t.isValid cnf ρ = true) (a : Assignment n)
    (hagree : ∀ v b, ρ v = some b → a v = b) :
    dpllEvalSearch t a ∈ cnf ∧ Clause.eval (dpllEvalSearch t a) a = false ∧
      dpllQuerySteps t a ≤ searchDTHeight t := by
  induction t generalizing ρ with
  | falsified c =>
      simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      dsimp only [dpllEvalSearch, dpllQuerySteps, searchDTHeight]
      refine ⟨hv.1, ?_, Nat.le_refl 0⟩
      cases hce : Clause.eval c a with
      | false => rfl
      | true =>
          obtain ⟨l, hl, hlev⟩ := (Clause.eval_eq_true_iff c a).mp hce
          have hf := (Clause.falsifiedBy_iff ρ c).mp hv.2 l hl
          have ha_l := hagree l.var (!l.sign) hf
          dsimp only [Lit.eval] at hlev
          rw [ha_l] at hlev
          cases hs : l.sign <;>
            simp only [hs, Bool.not_true, Bool.not_false, bne_self_eq_false] at hlev <;>
            cases hlev
  | branch v l r ihL ihR =>
      simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none] at hv
      obtain ⟨⟨_, hlv⟩, hrv⟩ := hv
      have hset : ∀ {b : Bool}, a v = b → ∀ u b', assignSet ρ v b u = some b' → a u = b' := by
        intro b hvb u b' hub
        by_cases hu : u = v
        · subst hu; simp only [assignSet_self, Option.some.injEq] at hub; rw [hvb, hub]
        · rw [assignSet_ne ρ hu] at hub; exact hagree u b' hub
      dsimp only [dpllEvalSearch, dpllQuerySteps, searchDTHeight]
      cases hav : a v with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          obtain ⟨hmem, hfal, hq⟩ := ihL hlv (hset hav)
          exact ⟨hmem, hfal, by omega⟩
      | true =>
          simp only [↓reduceIte]
          obtain ⟨hmem, hfal, hq⟩ := ihR hrv (hset hav)
          exact ⟨hmem, hfal, by omega⟩

/-- Operational `Search(cnf)` correctness for any `T : SearchDT cnf`: on every total assignment `a`,
`T` outputs a falsified clause of `cnf` in at most `searchDTProofHeight T` queries. -/
theorem searchDT_eval_correct {n : Nat} {cnf : CNF n} (T : SearchDT cnf) (a : Assignment n) :
    dpllEvalSearch T.tree a ∈ cnf ∧ Clause.eval (dpllEvalSearch T.tree a) a = false ∧
      dpllQuerySteps T.tree a ≤ searchDTProofHeight T :=
  dpllTree_evalSearch_correct T.valid a (fun _ _ h => by cases h)

/-! ## Section 2: Depth-Preserving Bidirectional Compilers (`DAGRes ↔ TreeRes ↔ SearchDT`) -/

/-- Unfold a single `DAGResStep` against previously unfolded trees `trees`, subsuming redundant
weakening and pivot-absent resolutions so neither height nor width ever increases. -/
def unfoldDAGStep {n : Nat} (trees : List (TreeResTree n)) : DAGResStep n → TreeResTree n
  | .axiomClause c => .leaf c
  | .weaken idx c => (trees[idx]?).getD (.leaf c)
  | .resolve v iL iR c =>
      match trees[iL]?, trees[iR]? with
      | some tL, some tR =>
          if !decide (⟨v, true⟩ ∈ tL.rootClause) then tL
          else if !decide (⟨v, false⟩ ∈ tR.rootClause) then tR
          else .resolve v c tL tR
      | _, _ => .leaf c

/-- Accumulator unfolding a list of `DAGResStep`s into one `TreeResTree n` per step. -/
def unfoldDAGStepsAux {n : Nat} : List (TreeResTree n) → List (DAGResStep n) → List (TreeResTree n)
  | trees, [] => trees
  | trees, s :: ss => unfoldDAGStepsAux (trees ++ [unfoldDAGStep trees s]) ss

/-- Unfolded `TreeResTree` list for `steps : List (DAGResStep n)`. -/
def unfoldDAGSteps {n : Nat} (steps : List (DAGResStep n)) : List (TreeResTree n) :=
  unfoldDAGStepsAux [] steps

private theorem unfoldDAGStepsAux_length {n : Nat} (trees : List (TreeResTree n))
    (ss : List (DAGResStep n)) :
    (unfoldDAGStepsAux trees ss).length = trees.length + ss.length := by
  induction ss generalizing trees with
  | nil => simp [unfoldDAGStepsAux]
  | cons s ss ih =>
      dsimp only [unfoldDAGStepsAux]
      rw [ih, List.length_append, List.length_singleton, List.length_cons]
      omega

private theorem unfoldDAGStepsAux_inv {n : Nat} {cnf : CNF n} {W : Nat} :
    ∀ (ss : List (DAGResStep n)) (prev : List (Clause n)) (depths : List Nat)
      (trees : List (TreeResTree n)),
      prev.length = depths.length →
      trees.length = depths.length →
      dagStepsValid cnf prev ss = true →
      (∀ s ∈ ss, clauseWidth s.clause ≤ W) →
      (∀ (i : Nat) (c : Clause n) (d : Nat) (t : TreeResTree n),
        prev[i]? = some c → depths[i]? = some d → trees[i]? = some t →
        t.isValid cnf = true ∧ treeResHeight t ≤ d ∧ treeResWidth t ≤ W ∧
          (∀ lt ∈ t.rootClause, lt ∈ c)) →
      let prev' := prev ++ ss.map DAGResStep.clause
      let depths' := dagStepDepthAux depths ss
      let trees' := unfoldDAGStepsAux trees ss
      prev'.length = depths'.length ∧ trees'.length = depths'.length ∧
      (∀ (i : Nat) (c : Clause n) (d : Nat) (t : TreeResTree n),
        prev'[i]? = some c → depths'[i]? = some d → trees'[i]? = some t →
        t.isValid cnf = true ∧ treeResHeight t ≤ d ∧ treeResWidth t ≤ W ∧
          (∀ lt ∈ t.rootClause, lt ∈ c))
  | [], prev, depths, trees, hpd, htd, _, _, hinv => by
      simpa [dagStepDepthAux, unfoldDAGStepsAux] using ⟨hpd, htd, hinv⟩
  | s :: ss, prev, depths, trees, hpd, htd, hv, hW, hinv => by
      simp only [dagStepsValid, Bool.and_eq_true] at hv
      let dNew : Nat := dagStepDepthOne depths s
      let tNew : TreeResTree n := unfoldDAGStep trees s
      have hnew : tNew.isValid cnf = true ∧ treeResHeight tNew ≤ dNew ∧ treeResWidth tNew ≤ W ∧
          (∀ lt ∈ tNew.rootClause, lt ∈ s.clause) := by
        have hsW : clauseWidth s.clause ≤ W := hW s List.mem_cons_self
        cases s with
        | axiomClause c =>
            refine ⟨hv.1, Nat.le_refl 0, hsW, fun _ h => h⟩
        | weaken idx c =>
            dsimp only [DAGResStep.isValid] at hv
            rcases hgetP : prev[idx]? with _ | c₀
            · rw [hgetP] at hv; cases hv.1
            · rw [hgetP] at hv
              have hsub : ∀ lt ∈ c₀, lt ∈ c := fun lt hlt =>
                of_decide_eq_true (List.all_eq_true.mp hv.1 lt hlt)
              have hidx_lt : idx < depths.length := by
                have := (List.getElem?_eq_some_iff.mp hgetP).1; omega
              rcases hgetD : depths[idx]? with _ | d₀
              · exact False.elim (by have := List.getElem?_eq_none_iff.mp hgetD; omega)
              · rcases hgetT : trees[idx]? with _ | t₀
                · exact False.elim (by have := List.getElem?_eq_none_iff.mp hgetT; omega)
                · obtain ⟨htv, hth, htw, htsub⟩ := hinv idx c₀ d₀ t₀ hgetP hgetD hgetT
                  dsimp only [tNew, dNew, unfoldDAGStep, dagStepDepthOne, DAGResStep.clause]
                  rw [hgetT, hgetD]
                  exact ⟨htv, hth, htw, fun lt hlt => hsub lt (htsub lt hlt)⟩
        | resolve v iL iR c =>
            dsimp only [DAGResStep.isValid] at hv
            rcases hPL : prev[iL]? with _ | cL
            · rw [hPL] at hv; cases hv.1
            · rcases hPR : prev[iR]? with _ | cR
              · rw [hPL, hPR] at hv; cases hv.1
              · rw [hPL, hPR] at hv
                simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                  Bool.or_eq_true] at hv
                obtain ⟨⟨⟨⟨_, _⟩, hsubL⟩, hsubR⟩, _⟩ := hv
                have hL_lt : iL < depths.length := by
                  have := (List.getElem?_eq_some_iff.mp hPL).1; omega
                have hR_lt : iR < depths.length := by
                  have := (List.getElem?_eq_some_iff.mp hPR).1; omega
                rcases hDL : depths[iL]? with _ | dL
                · exact False.elim (by have := List.getElem?_eq_none_iff.mp hDL; omega)
                · rcases hDR : depths[iR]? with _ | dR
                  · exact False.elim (by have := List.getElem?_eq_none_iff.mp hDR; omega)
                  · rcases hTL : trees[iL]? with _ | tL
                    · exact False.elim (by have := List.getElem?_eq_none_iff.mp hTL; omega)
                    · rcases hTR : trees[iR]? with _ | tR
                      · exact False.elim (by have := List.getElem?_eq_none_iff.mp hTR; omega)
                      · obtain ⟨hLv, hLh, hLw, hLsub⟩ := hinv iL cL dL tL hPL hDL hTL
                        obtain ⟨hRv, hRh, hRw, hRsub⟩ := hinv iR cR dR tR hPR hDR hTR
                        dsimp only [tNew, dNew, unfoldDAGStep, dagStepDepthOne, DAGResStep.clause]
                        rw [hTL, hTR, hDL, hDR]
                        dsimp only [Option.getD]
                        by_cases hmL : ⟨v, true⟩ ∈ tL.rootClause
                        · simp only [decide_eq_true hmL, Bool.not_true, Bool.false_eq_true,
                            ↓reduceIte]
                          by_cases hmR : ⟨v, false⟩ ∈ tR.rootClause
                          · simp only [decide_eq_true hmR, Bool.not_true, Bool.false_eq_true,
                              ↓reduceIte]
                            refine ⟨?_, ?_, ?_, fun _ h => h⟩
                            · simp only [TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq,
                                List.all_eq_true, Bool.or_eq_true, hLv, hRv, hmL, hmR, true_and]
                              exact ⟨fun lt hlt => hsubL lt (hLsub lt hlt),
                                fun lt hlt => hsubR lt (hRsub lt hlt)⟩
                            · dsimp only [treeResHeight]; omega
                            · dsimp only [treeResWidth]
                              exact Nat.max_le.mpr ⟨hsW, Nat.max_le.mpr ⟨hLw, hRw⟩⟩
                          · simp only [decide_eq_false hmR, Bool.not_false, ↓reduceIte]
                            refine ⟨hRv, by omega, hRw, fun lt hlt => ?_⟩
                            rcases hsubR lt (hRsub lt hlt) with rfl | hinc
                            · exact False.elim (hmR hlt)
                            · exact hinc
                        · simp only [decide_eq_false hmL, Bool.not_false, ↓reduceIte]
                          refine ⟨hLv, by omega, hLw, fun lt hlt => ?_⟩
                          rcases hsubL lt (hLsub lt hlt) with rfl | hinc
                          · exact False.elim (hmL hlt)
                          · exact hinc
      have hnext := unfoldDAGStepsAux_inv ss (prev ++ [s.clause]) (depths ++ [dNew])
        (trees ++ [tNew]) (by simp [hpd]) (by simp [htd]) hv.2
        (fun s' hs' => hW s' (List.mem_cons_of_mem s hs')) (by
          intro i c d t hp hd ht
          by_cases hilt : i < depths.length
          · rw [List.getElem?_append_left (by omega)] at hp
            rw [List.getElem?_append_left hilt] at hd
            rw [List.getElem?_append_left (by omega)] at ht
            exact hinv i c d t hp hd ht
          · have hieq : i = depths.length := by
              have h1 := (List.getElem?_eq_some_iff.mp hd).1
              rw [List.length_append, List.length_singleton] at h1
              omega
            subst hieq
            rw [← hpd, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hp
            rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hd
            rw [← htd, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at ht
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hp hd ht
            subst hp; subst hd; subst ht
            exact hnew)
      dsimp only [dNew, tNew] at hnext
      dsimp only [dagStepDepthAux, unfoldDAGStepsAux]
      have hassoc : prev ++ (s :: ss).map DAGResStep.clause =
          prev ++ [s.clause] ++ ss.map DAGResStep.clause := by simp
      rw [hassoc]
      exact hnext

/-- **DAG-to-Tree Resolution Unfolding (`dagResToTreeRes`):**
Unfolds any `DAGResProof cnf` into a valid `TreeResProof cnf` with height `≤ dagResDepth π`
and width `≤ π.width`. -/
def dagResToTreeRes {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) : TreeResProof cnf := by
  let trees := unfoldDAGSteps π.steps
  let cs := π.steps.map DAGResStep.clause
  let ds := dagStepDepths π.steps
  have hinv := unfoldDAGStepsAux_inv (W := π.width) π.steps [] [] [] rfl rfl π.valid
    (fun s hs => clauseWidth_le_dagStepsWidth hs) (fun _ _ _ _ hp => by cases hp)
  have hlenT : trees.length = π.steps.length := by
    dsimp only [trees, unfoldDAGSteps]
    rw [unfoldDAGStepsAux_length, List.length_nil, Nat.zero_add]
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  let idx := π.steps.length - 1
  have hidx_lt_p : idx < cs.length := by dsimp only [cs]; rw [List.length_map]; omega
  have hidx_lt_d : idx < ds.length := by dsimp only [ds]; rw [dagStepDepths_length]; omega
  have hidx_lt_t : idx < trees.length := by omega
  let tLast : TreeResTree n := trees[idx]'hidx_lt_t
  have hlast_clause : cs[idx]? = some [] := by
    rw [List.getElem?_eq_getElem hidx_lt_p]
    dsimp only [cs]
    rw [List.getElem_map]
    have hgl : π.steps[idx]'(by omega) = π.steps.getLast π.nonempty := by
      rw [List.getLast_eq_getElem]
    rw [hgl, π.last_nil]
  have hlast_spec := hinv.2.2 idx [] (ds[idx]'hidx_lt_d) tLast
    (by simpa [cs] using hlast_clause) (List.getElem?_eq_getElem hidx_lt_d)
    (List.getElem?_eq_getElem hidx_lt_t)
  have hnil : tLast.rootClause = [] := by
    cases hrc : tLast.rootClause with
    | nil => rfl
    | cons lt _ =>
        have hm := hlast_spec.2.2.2 lt (by rw [hrc]; exact List.mem_cons_self)
        cases hm
  exact { tree := tLast, valid := hlast_spec.1, root_nil := hnil }

/-- `dagResToTreeRes π` has height at most `dagResDepth π` and width at most `π.width`. -/
theorem dagResToTreeRes_height_and_width_le {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) :
    treeResProofHeight (dagResToTreeRes π) ≤ dagResDepth π ∧
      treeResWidth (dagResToTreeRes π).tree ≤ π.width := by
  let cs := π.steps.map DAGResStep.clause
  let ds := dagStepDepths π.steps
  let trees := unfoldDAGSteps π.steps
  have hinv := unfoldDAGStepsAux_inv (W := π.width) π.steps [] [] [] rfl rfl π.valid
    (fun s hs => clauseWidth_le_dagStepsWidth hs) (fun _ _ _ _ hp => by cases hp)
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  let idx := π.steps.length - 1
  have hidx_lt_p : idx < cs.length := by dsimp only [cs]; rw [List.length_map]; omega
  have hidx_lt_d : idx < ds.length := by dsimp only [ds]; rw [dagStepDepths_length]; omega
  have hidx_lt_t : idx < trees.length := by
    dsimp only [trees, unfoldDAGSteps]; rw [unfoldDAGStepsAux_length, List.length_nil]; omega
  have hlast_clause : cs[idx]? = some [] := by
    rw [List.getElem?_eq_getElem hidx_lt_p]
    dsimp only [cs]
    rw [List.getElem_map]
    have hgl : π.steps[idx]'(by omega) = π.steps.getLast π.nonempty := by
      rw [List.getLast_eq_getElem]
    rw [hgl, π.last_nil]
  have hspec := hinv.2.2 idx [] (ds[idx]'hidx_lt_d) (trees[idx]'hidx_lt_t)
    (by simpa [cs] using hlast_clause) (List.getElem?_eq_getElem hidx_lt_d)
    (List.getElem?_eq_getElem hidx_lt_t)
  have hd_eq : ds[idx]'hidx_lt_d = dagResDepth π := by
    dsimp only [dagResDepth, ds]
    have hne : dagStepDepths π.steps ≠ [] := by
      intro h; dsimp only [ds] at hidx_lt_d; rw [h, List.length_nil] at hidx_lt_d; omega
    rw [getLastD_eq_getLast_of_ne_nil _ hne 0, List.getLast_eq_getElem]
    congr 1
    dsimp only [idx]
    rw [dagStepDepths_length]
  rw [hd_eq] at hspec
  exact ⟨hspec.2.1, hspec.2.2.1⟩

/-- `treeResToDPLL` never increases height: `searchDTHeight (treeResToDPLL t ρ) ≤ treeResHeight t`. -/
theorem treeResToDPLL_height_le {n : Nat} (t : TreeResTree n) (ρ : PartialAssign n) :
    searchDTHeight (treeResToDPLL t ρ) ≤ treeResHeight t := by
  induction t generalizing ρ with
  | leaf _ => exact Nat.le_refl 0
  | resolve v _ l r ihL ihR =>
      dsimp only [treeResToDPLL, treeResHeight]
      cases ρ v with
      | none =>
          dsimp only [searchDTHeight]
          have hL := ihL (assignSet ρ v false)
          have hR := ihR (assignSet ρ v true)
          omega
      | some b =>
          cases b
          · dsimp only; have hL := ihL ρ; omega
          · dsimp only; have hR := ihR ρ; omega

/-- Converting `TreeResProof` to `SearchDT` via `toDPLL` never increases height. -/
theorem treeResToSearchDT_height_le {n : Nat} {cnf : CNF n} (p : TreeResProof cnf) :
    searchDTProofHeight p.toDPLL ≤ treeResProofHeight p :=
  treeResToDPLL_height_le p.tree (emptyAssign n)

/-- `dpllToTreeRes` never increases height: `treeResHeight (dpllToTreeRes d ρ) ≤ searchDTHeight d`. -/
theorem dpllToTreeRes_height_le {n : Nat} (d : DPLLTree n) (ρ : PartialAssign n) :
    treeResHeight (dpllToTreeRes d ρ) ≤ searchDTHeight d := by
  induction d generalizing ρ with
  | falsified _ => exact Nat.le_refl 0
  | branch v l r ihL ihR =>
      dsimp only [dpllToTreeRes, searchDTHeight]
      have hL := ihL (assignSet ρ v false)
      have hR := ihR (assignSet ρ v true)
      split_ifs
      · omega
      · omega
      · dsimp only [treeResHeight]; omega

/-- Converting `SearchDT` to `TreeResProof` via `toTreeRes` never increases height. -/
theorem searchDTToTreeRes_height_le {n : Nat} {cnf : CNF n} (T : SearchDT cnf) :
    treeResProofHeight T.toTreeRes ≤ searchDTProofHeight T :=
  dpllToTreeRes_height_le T.tree (emptyAssign n)

/-- Every clause (both axiom leaves and resolved clauses) in `dpllToTreeRes d ρ` has width at most
`assignCard ρ + searchDTHeight d`. -/
theorem dpllToTreeRes_totalWidth_le {n : Nat} {cnf : CNF n} (d : DPLLTree n) (ρ : PartialAssign n)
    (hv : d.isValid cnf ρ = true) :
    treeResWidth (dpllToTreeRes d ρ) ≤ assignCard ρ + searchDTHeight d := by
  induction d generalizing ρ with
  | falsified c =>
      simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      simpa [dpllToTreeRes, treeResWidth, searchDTHeight] using
        clauseWidth_le_assignCard_of_falsifiedBy hv.2
  | branch v l r ihL ihR =>
      simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none] at hv
      obtain ⟨⟨hnone, hlv⟩, hrv⟩ := hv
      have hL := ihL (assignSet ρ v false) hlv
      have hR := ihR (assignSet ρ v true) hrv
      rw [assignCard_assignSet_of_none hnone false] at hL
      rw [assignCard_assignSet_of_none hnone true] at hR
      have hfull := dpllToTreeRes_valid (.branch v l r) ρ (by
        simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none]
        exact ⟨⟨hnone, hlv⟩, hrv⟩)
      have hroot : clauseWidth (dpllToTreeRes (.branch v l r) ρ).rootClause ≤ assignCard ρ :=
        clauseWidth_le_assignCard_of_falsifiedBy hfull.2
      dsimp only [dpllToTreeRes, searchDTHeight] at hroot ⊢
      split_ifs at hroot ⊢
      · omega
      · omega
      · dsimp only [treeResWidth]
        exact Nat.max_le.mpr ⟨Nat.le_trans hroot (by omega), Nat.max_le.mpr ⟨by omega, by omega⟩⟩

/-- Every resolved clause produced by `dpllToTreeRes d ρ` has width bounded by
`assignCard ρ + searchDTHeight d - 1` (and `0` if `searchDTHeight d = 0`). -/
theorem dpllToTreeRes_derivedWidth_le {n : Nat} {cnf : CNF n} (d : DPLLTree n) (ρ : PartialAssign n)
    (hv : d.isValid cnf ρ = true) :
    treeResDerivedWidth (dpllToTreeRes d ρ) ≤
      if searchDTHeight d = 0 then 0 else assignCard ρ + searchDTHeight d - 1 := by
  induction d generalizing ρ with
  | falsified _ => exact Nat.le_refl 0
  | branch v l r ihL ihR =>
      simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none] at hv
      obtain ⟨⟨hnone, hlv⟩, hrv⟩ := hv
      have hL := ihL (assignSet ρ v false) hlv
      have hR := ihR (assignSet ρ v true) hrv
      rw [assignCard_assignSet_of_none hnone false] at hL
      rw [assignCard_assignSet_of_none hnone true] at hR
      have hbound : ∀ tw hs : Nat,
          tw ≤ (if hs = 0 then 0 else assignCard ρ + 1 + hs - 1) →
          hs ≤ max (searchDTHeight l) (searchDTHeight r) →
          tw ≤ assignCard ρ + (1 + max (searchDTHeight l) (searchDTHeight r)) - 1 := by
        intro tw hs hle hm
        split_ifs at hle <;> omega
      have hLb := hbound _ _ hL (Nat.le_max_left _ _)
      have hRb := hbound _ _ hR (Nat.le_max_right _ _)
      have hne0 : searchDTHeight (.branch v l r) ≠ 0 := by
        dsimp only [searchDTHeight]; omega
      simp only [hne0, ↓reduceIte]
      have hfull := dpllToTreeRes_valid (.branch v l r) ρ (by
        simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none]
        exact ⟨⟨hnone, hlv⟩, hrv⟩)
      have hroot : clauseWidth (dpllToTreeRes (.branch v l r) ρ).rootClause ≤ assignCard ρ :=
        clauseWidth_le_assignCard_of_falsifiedBy hfull.2
      dsimp only [dpllToTreeRes, searchDTHeight] at hroot ⊢
      split_ifs at hroot ⊢
      · exact hLb
      · exact hRb
      · dsimp only [treeResDerivedWidth]
        exact Nat.max_le.mpr ⟨Nat.le_trans hroot (by omega), Nat.max_le.mpr ⟨hLb, hRb⟩⟩

/-- Standard `treeResWidth` of any valid `TreeResTree` is bounded by
`max (treeResDerivedWidth t) (cnfWidth cnf)`. -/
theorem treeResWidth_le_max_derivedWidth_cnfWidth {n : Nat} {cnf : CNF n} (t : TreeResTree n)
    (hv : t.isValid cnf = true) :
    treeResWidth t ≤ max (treeResDerivedWidth t) (cnfWidth cnf) := by
  induction t with
  | leaf c =>
      have hc : c ∈ cnf := of_decide_eq_true hv
      exact Nat.le_trans (clauseWidth_le_cnfWidth hc) (Nat.le_max_right _ _)
  | resolve v c l r ihL ihR =>
      simp only [TreeResTree.isValid, Bool.and_eq_true] at hv
      have hL := ihL hv.1.1.1.1.1
      have hR := ihR hv.1.1.1.1.2
      dsimp only [treeResWidth, treeResDerivedWidth]
      omega

/-- Width bounds for `T.toTreeRes`: derived width `≤ searchDTProofHeight T - 1`, unconditional
total width `≤ searchDTProofHeight T`, and `≤ max (searchDTProofHeight T - 1) (cnfWidth cnf)`. -/
theorem searchDTToTreeRes_width_le {n : Nat} {cnf : CNF n} (T : SearchDT cnf) :
    treeResDerivedWidth T.toTreeRes.tree ≤ searchDTProofHeight T - 1 ∧
      treeResWidth T.toTreeRes.tree ≤ searchDTProofHeight T ∧
      treeResWidth T.toTreeRes.tree ≤ max (searchDTProofHeight T - 1) (cnfWidth cnf) := by
  have hd := dpllToTreeRes_derivedWidth_le T.tree (emptyAssign n) T.valid
  rw [assignCard_emptyAssign, Nat.zero_add] at hd
  have hd' : treeResDerivedWidth T.toTreeRes.tree ≤ searchDTProofHeight T - 1 := by
    dsimp only [DPLLRefutation.toTreeRes, searchDTProofHeight]
    split_ifs at hd with h0
    · omega
    · exact hd
  have htot := dpllToTreeRes_totalWidth_le T.tree (emptyAssign n) T.valid
  rw [assignCard_emptyAssign, Nat.zero_add] at htot
  have hw := treeResWidth_le_max_derivedWidth_cnfWidth T.toTreeRes.tree T.toTreeRes.valid
  exact ⟨hd', htot, by omega⟩

/-- Exact depth profile of `treeResToDAGSteps t`: the final step has depth `treeResHeight t`,
and every step has depth `≤ treeResHeight t`. -/
theorem treeResToDAGSteps_depths_spec {n : Nat} (t : TreeResTree n) :
    let ds := dagStepDepths (treeResToDAGSteps t)
    ds.getLastD 0 = treeResHeight t ∧ ∀ d ∈ ds, d ≤ treeResHeight t := by
  induction t with
  | leaf c =>
      refine ⟨rfl, fun d hd => ?_⟩
      simp only [treeResToDAGSteps, dagStepDepths, dagStepDepthAux, dagStepDepthOne,
        List.nil_append, List.mem_singleton] at hd
      omega
  | resolve v c l r ihL ihR =>
      let sl := treeResToDAGSteps l
      let sr := treeResToDAGSteps r
      let dL := dagStepDepths sl
      let dR := dagStepDepths sr
      let dLR := dL ++ dR
      have hlenL : dL.length = sl.length := dagStepDepths_length sl
      have hlenR : dR.length = sr.length := dagStepDepths_length sr
      have hposL : 0 < sl.length := List.length_pos_of_ne_nil (treeResToDAGSteps_ne_nil l)
      have hposR : 0 < sr.length := List.length_pos_of_ne_nil (treeResToDAGSteps_ne_nil r)
      have hlast_eq : ∀ (xs : List Nat), 0 < xs.length →
          xs[xs.length - 1]? = some (xs.getLastD 0) := by
        intro xs hpos
        have hne : xs ≠ [] := List.ne_nil_of_length_pos hpos
        rw [getLastD_eq_getLast_of_ne_nil xs hne 0, List.getLast_eq_getElem,
          List.getElem?_eq_getElem (by omega)]
      have hgetL : dLR[sl.length - 1]? = some (treeResHeight l) := by
        dsimp only [dLR]
        rw [List.getElem?_append_left (by omega), ← hlenL, hlast_eq dL (by omega), ihL.1]
      have hgetR : dLR[sl.length + sr.length - 1]? = some (treeResHeight r) := by
        dsimp only [dLR]
        have hge : dL.length ≤ sl.length + sr.length - 1 := by omega
        rw [List.getElem?_append_right hge]
        have hsub : sl.length + sr.length - 1 - dL.length = dR.length - 1 := by omega
        rw [hsub, hlast_eq dR (by omega), ihR.1]
      have hds_eq : dagStepDepths (treeResToDAGSteps (.resolve v c l r)) =
          dLR ++ [1 + max (treeResHeight l) (treeResHeight r)] := by
        dsimp only [dagStepDepths, treeResToDAGSteps]
        rw [dagStepDepthAux_append, dagStepDepthAux_append]
        have hsh : dagStepDepthAux (dagStepDepthAux [] sl) (sr.map (shiftDAGStep sl.length)) =
            dLR := by
          have h1 : dagStepDepthAux [] sl = dL ++ [] := by simp [dL, dagStepDepths]
          rw [h1, ← hlenL]
          exact dagStepDepthAux_shift dL [] sr
        rw [hsh]
        dsimp only [dagStepDepthAux, dagStepDepthOne]
        rw [hgetL, hgetR]
        rfl
      dsimp only
      rw [hds_eq]
      refine ⟨?_, ?_⟩
      · rw [getLastD_eq_getLast_of_ne_nil _ (by simp) 0,
          List.getLast_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast_singleton]
        rfl
      · intro d hd
        dsimp only [treeResHeight]
        rcases List.mem_append.mp hd with h12 | h3
        · rcases List.mem_append.mp h12 with h1 | h2
          · have := ihL.2 d h1; omega
          · have := ihR.2 d h2; omega
        · rw [List.mem_singleton.mp h3]

/-- Embedding `TreeResProof` into `DAGResProof` preserves depth and max-depth **exactly**. -/
theorem treeResToDAGRes_depth_eq {n : Nat} {cnf : CNF n} (t : TreeResProof cnf) :
    dagResDepth (treeResToDAGRes t) = treeResProofHeight t ∧
      dagResMaxDepth (treeResToDAGRes t) = treeResProofHeight t := by
  have hspec := treeResToDAGSteps_depths_spec t.tree
  refine ⟨hspec.1, Nat.le_antisymm ?_ ?_⟩
  · exact list_foldl_max_le_of_all _ 0 _ (Nat.zero_le _) hspec.2
  · have h1 : dagResDepth (treeResToDAGRes t) = treeResProofHeight t := hspec.1
    rw [← h1]
    exact dagResDepth_le_dagResMaxDepth (treeResToDAGRes t)

/-- Linearizing a `TreeResTree` preserves derived-clause width (`narrowWidth`). -/
theorem treeResToDAGRes_narrowWidth_le {n : Nat} {cnf : CNF n} (t : TreeResProof cnf) :
    narrowWidth (treeResToDAGRes t) ≤ treeResDerivedWidth t.tree := by
  rw [narrowWidth_le_iff_all_isNarrowStep, List.all_eq_true]
  intro s hs
  rw [isNarrowStep_iff_derivedWidth_le]
  have hgen : ∀ (u : TreeResTree n) (s : DAGResStep n),
      s ∈ treeResToDAGSteps u → stepDerivedWidth s ≤ treeResDerivedWidth u := by
    intro u
    induction u with
    | leaf c =>
        intro s hs
        rw [treeResToDAGSteps, List.mem_singleton] at hs
        subst hs; exact Nat.le_refl 0
    | resolve v c l r ihL ihR =>
        intro s hs
        simp only [treeResToDAGSteps, List.mem_append, List.mem_map, List.mem_singleton] at hs
        dsimp only [treeResDerivedWidth]
        rcases hs with (hl | ⟨s', hs', rfl⟩) | rfl
        · have := ihL s hl; omega
        · have hsh : stepDerivedWidth (shiftDAGStep (treeResToDAGSteps l).length s') =
              stepDerivedWidth s' := by cases s' <;> rfl
          rw [hsh]
          have := ihR s' hs'; omega
        · dsimp only [stepDerivedWidth]; omega
  exact hgen t.tree s hs

/-- Direct `DAGResProof → SearchDT` compiler with height `≤ dagResDepth π`. -/
def dagResToSearchDT {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) : SearchDT cnf :=
  (dagResToTreeRes π).toDPLL

/-- `dagResToSearchDT π` has height at most `dagResDepth π`. -/
theorem dagResToSearchDT_height_le {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) :
    searchDTProofHeight (dagResToSearchDT π) ≤ dagResDepth π :=
  Nat.le_trans (treeResToSearchDT_height_le (dagResToTreeRes π))
    (dagResToTreeRes_height_and_width_le π).1

/-- Direct `SearchDT → DAGResProof` compiler with depth `≤ searchDTProofHeight T`, narrow width
`≤ searchDTProofHeight T - 1`, and standard width `≤ searchDTProofHeight T`. -/
def searchDTToDAGRes {n : Nat} {cnf : CNF n} (T : SearchDT cnf) : DAGResProof cnf :=
  treeResToDAGRes T.toTreeRes

/-- Exact depth, narrow-width, and standard-width bounds for `searchDTToDAGRes T`. -/
theorem searchDTToDAGRes_spec {n : Nat} {cnf : CNF n} (T : SearchDT cnf) :
    dagResDepth (searchDTToDAGRes T) ≤ searchDTProofHeight T ∧
      dagResMaxDepth (searchDTToDAGRes T) ≤ searchDTProofHeight T ∧
      narrowWidth (searchDTToDAGRes T) ≤ searchDTProofHeight T - 1 ∧
      (searchDTToDAGRes T).width ≤ searchDTProofHeight T ∧
      (searchDTToDAGRes T).width ≤ max (searchDTProofHeight T - 1) (cnfWidth cnf) := by
  have hd := treeResToDAGRes_depth_eq T.toTreeRes
  have hh := searchDTToTreeRes_height_le T
  have hw := searchDTToTreeRes_width_le T
  have hnw := treeResToDAGRes_narrowWidth_le T.toTreeRes
  have hdagw : (searchDTToDAGRes T).width = treeResWidth T.toTreeRes.tree :=
    treeResToDAGSteps_width T.toTreeRes.tree
  dsimp only [searchDTToDAGRes]
  exact ⟨by omega, by omega, Nat.le_trans hnw hw.1, hdagw ▸ hw.2.1, hdagw ▸ hw.2.2⟩

/-! ## Section 3: Universal `≤ n` Depth Bound, Completeness, & Exact Choice-Free Minimum Depth -/

/-- Every valid `DPLLTree` under partial assignment `ρ` satisfies
`searchDTHeight d + assignCard ρ ≤ n`. -/
theorem dpllTree_height_add_assignCard_le {n : Nat} {cnf : CNF n} {d : DPLLTree n}
    {ρ : PartialAssign n} (hv : d.isValid cnf ρ = true) :
    searchDTHeight d + assignCard ρ ≤ n := by
  induction d generalizing ρ with
  | falsified _ =>
      simpa [searchDTHeight] using assignCard_le_n ρ
  | branch v l r ihL ihR =>
      simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none] at hv
      obtain ⟨⟨hnone, hlv⟩, hrv⟩ := hv
      have hL := ihL hlv
      have hR := ihR hrv
      rw [assignCard_assignSet_of_none hnone false] at hL
      rw [assignCard_assignSet_of_none hnone true] at hR
      dsimp only [searchDTHeight]
      omega

/-- Every valid `SearchDT cnf` over `n` variables has height at most `n`. -/
theorem searchDT_height_le_n {n : Nat} {cnf : CNF n} (T : SearchDT cnf) :
    searchDTProofHeight T ≤ n := by
  have h := dpllTree_height_add_assignCard_le T.valid
  rw [assignCard_emptyAssign, Nat.add_zero] at h
  exact h

/-- Depth normalization: any `DAGResProof cnf` compiles to a `DAGResProof cnf` of depth
`≤ min (dagResDepth π) n` (in particular `≤ n`). -/
theorem dagRes_normalize_depth {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) :
    ∃ π' : DAGResProof cnf, dagResDepth π' ≤ dagResDepth π ∧ dagResDepth π' ≤ n := by
  let T := dagResToSearchDT π
  let π' := searchDTToDAGRes T
  have h1 := (searchDTToDAGRes_spec T).1
  have h2 := dagResToSearchDT_height_le π
  have h3 := searchDT_height_le_n T
  exact ⟨π', Nat.le_trans h1 h2, Nat.le_trans h1 h3⟩

/-- Complete binary search tree branching on variables `k, k + 1, ..., n - 1` and outputting
the first clause of `cnf` falsified by the resulting total assignment. -/
private def completeDPLLTree {n : Nat} (cnf : CNF n) :
    Nat → Nat → PartialAssign n → DPLLTree n
  | 0, _, ρ =>
      let a : Assignment n := fun v => (ρ v).getD false
      .falsified ((cnf.find? fun c => !Clause.eval c a).getD [])
  | rem + 1, k, ρ =>
      if hk : k < n then
        let v : Fin n := ⟨k, hk⟩
        .branch v
          (completeDPLLTree cnf rem (k + 1) (assignSet ρ v false))
          (completeDPLLTree cnf rem (k + 1) (assignSet ρ v true))
      else
        .falsified []

private theorem completeDPLLTree_spec {n : Nat} (cnf : CNF n) (hunsat : CNF.Unsatisfiable cnf) :
    ∀ (rem k : Nat) (_hkn : rem + k = n) (ρ : PartialAssign n),
      (∀ v : Fin n, v.val < k → (ρ v).isSome = true) →
      (∀ v : Fin n, k ≤ v.val → ρ v = none) →
      (completeDPLLTree cnf rem k ρ).isValid cnf ρ = true ∧
        searchDTHeight (completeDPLLTree cnf rem k ρ) ≤ rem
  | 0, k, hkn, ρ, hlt, _ => by
      dsimp only [completeDPLLTree, searchDTHeight]
      let a : Assignment n := fun v => (ρ v).getD false
      have htotal : ∀ v : Fin n, ρ v = some (a v) := by
        intro v
        have hsome := hlt v (by omega)
        cases hv : ρ v with
        | none => rw [hv] at hsome; cases hsome
        | some b => simp [a, hv]
      have hfal_cnf : cnf.eval a = false := hunsat a
      cases hfind : cnf.find? (fun c => !Clause.eval c a) with
      | none =>
          exfalso
          have hall : CNF.eval cnf a = true := by
            rw [CNF.eval_eq_true_iff]
            intro c hc
            have hno := List.find?_eq_none.mp hfind c hc
            cases hev : Clause.eval c a with
            | true => rfl
            | false => simp [hev] at hno
          rw [hall] at hfal_cnf; cases hfal_cnf
      | some c =>
          dsimp only [Option.getD, DPLLTree.isValid]
          have hmem : c ∈ cnf := List.mem_of_find?_eq_some hfind
          have hc_eval : Clause.eval c a = false := by
            have hp := List.find?_some hfind
            cases hc : Clause.eval c a <;> simp_all
          have hc_fal : Clause.falsifiedBy ρ c = true := by
            rw [Clause.falsifiedBy_iff]
            intro lt hlt_mem
            rw [htotal lt.var]
            have hlt_f : lt.eval a = false := by
              cases hev : lt.eval a with
              | false => rfl
              | true =>
                  have := (Clause.eval_eq_true_iff c a).mpr ⟨lt, hlt_mem, hev⟩
                  rw [this] at hc_eval; cases hc_eval
            dsimp only [Lit.eval] at hlt_f
            cases ha : a lt.var <;> cases hs : lt.sign <;> simp_all
          refine ⟨?_, Nat.le_refl 0⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hmem, hc_fal⟩
  | rem + 1, k, hkn, ρ, hlt, hge => by
      have hk : k < n := by omega
      dsimp only [completeDPLLTree]
      simp only [hk, ↓reduceDIte]
      let v : Fin n := ⟨k, hk⟩
      have hv_none : ρ v = none := hge v (Nat.le_refl k)
      have hstep : ∀ (b : Bool),
          (∀ u : Fin n, u.val < k + 1 → (assignSet ρ v b u).isSome = true) ∧
          (∀ u : Fin n, k + 1 ≤ u.val → assignSet ρ v b u = none) := by
        intro b
        refine ⟨fun u hu => ?_, fun u hu => ?_⟩
        · by_cases huv : u = v
          · subst huv; rw [assignSet_self]; rfl
          · rw [assignSet_ne ρ huv]
            have huv_val : u.val ≠ k := fun h => huv (Fin.ext h)
            exact hlt u (by omega)
        · have huv : u ≠ v := fun h => by
            have := congrArg Fin.val h; dsimp only [v] at this; omega
          rw [assignSet_ne ρ huv]
          exact hge u (by omega)
      have hL := completeDPLLTree_spec cnf hunsat rem (k + 1) (by omega)
        (assignSet ρ v false) (hstep false).1 (hstep false).2
      have hR := completeDPLLTree_spec cnf hunsat rem (k + 1) (by omega)
        (assignSet ρ v true) (hstep true).1 (hstep true).2
      refine ⟨?_, ?_⟩
      · simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none]
        exact ⟨⟨hv_none, hL.1⟩, hR.1⟩
      · dsimp only [searchDTHeight]
        dsimp only [v] at hL hR
        have := hL.2; have := hR.2; omega

/-- Constructive completeness: every unsatisfiable `cnf : CNF n` admits a `SearchDT cnf` of
height at most `n`. -/
def completeSearchDT {n : Nat} (cnf : CNF n) (hunsat : CNF.Unsatisfiable cnf) : SearchDT cnf where
  tree := completeDPLLTree cnf n 0 (emptyAssign n)
  valid := (completeDPLLTree_spec cnf hunsat n 0 (by omega) (emptyAssign n)
    (fun _ h => by omega) (fun _ _ => rfl)).1

/-- Constructive completeness equivalence across `CNF.Unsatisfiable`, `SearchDT`, `TreeResProof`,
and `DAGResProof` (all bounded by depth `≤ n`, `100%` choice-free). -/
theorem unsat_iff_refutable_le_n {n : Nat} (cnf : CNF n) :
    (CNF.Unsatisfiable cnf ↔ Nonempty (SearchDT cnf)) ∧
      (CNF.Unsatisfiable cnf ↔ Nonempty (TreeResProof cnf)) ∧
      (CNF.Unsatisfiable cnf ↔ Nonempty (DAGResProof cnf)) ∧
      (CNF.Unsatisfiable cnf → ∃ π : DAGResProof cnf, dagResDepth π ≤ n) := by
  refine ⟨⟨fun h => ⟨completeSearchDT cnf h⟩, fun ⟨T⟩ => dpll_sound T.valid⟩,
    ⟨fun h => ⟨(completeSearchDT cnf h).toTreeRes⟩, fun ⟨p⟩ => treeRes_sound p.valid p.root_nil⟩,
    ⟨fun h => ⟨searchDTToDAGRes (completeSearchDT cnf h)⟩, fun ⟨π⟩ => dagRes_sound π⟩,
    fun h => ?_⟩
  let T := completeSearchDT cnf h
  exact ⟨searchDTToDAGRes T, Nat.le_trans (searchDTToDAGRes_spec T).1 (searchDT_height_le_n T)⟩

/-- Computable decision procedure testing whether `cnf` admits a valid `DPLLTree` of height `≤ d`
starting from partial assignment `ρ`. -/
def hasSearchDTDepthBoolAux {n : Nat} (cnf : CNF n) (ρ : PartialAssign n) : Nat → Bool
  | 0 => cnf.hasFalsifiedClause ρ
  | d + 1 =>
      cnf.hasFalsifiedClause ρ ||
        (List.finRange n).any fun v =>
          (ρ v).isNone &&
            hasSearchDTDepthBoolAux cnf (assignSet ρ v false) d &&
            hasSearchDTDepthBoolAux cnf (assignSet ρ v true) d

/-- Computable Boolean predicate testing whether `cnf` admits a `SearchDT` of height `≤ d`. -/
def hasSearchDTDepthBool {n : Nat} (cnf : CNF n) (d : Nat) : Bool :=
  hasSearchDTDepthBoolAux cnf (emptyAssign n) d

/-- Computable extractor building a `DPLLTree n` witnessing `hasSearchDTDepthBoolAux = true`. -/
private def extractDPLLTree {n : Nat} (cnf : CNF n) : Nat → PartialAssign n → DPLLTree n
  | 0, ρ => .falsified ((cnf.find? fun c => Clause.falsifiedBy ρ c).getD [])
  | d + 1, ρ =>
      match cnf.find? (fun c => Clause.falsifiedBy ρ c) with
      | some c => .falsified c
      | none =>
          let p : Fin n → Bool := fun v =>
            (ρ v).isNone &&
              hasSearchDTDepthBoolAux cnf (assignSet ρ v false) d &&
              hasSearchDTDepthBoolAux cnf (assignSet ρ v true) d
          match (List.finRange n).find? p with
          | some v =>
              .branch v
                (extractDPLLTree cnf d (assignSet ρ v false))
                (extractDPLLTree cnf d (assignSet ρ v true))
          | none => .falsified []

private theorem extractDPLLTree_spec {n : Nat} (cnf : CNF n) :
    ∀ (d : Nat) (ρ : PartialAssign n),
      hasSearchDTDepthBoolAux cnf ρ d = true →
      (extractDPLLTree cnf d ρ).isValid cnf ρ = true ∧
        searchDTHeight (extractDPLLTree cnf d ρ) ≤ d
  | 0, ρ, h => by
      dsimp only [hasSearchDTDepthBoolAux, CNF.hasFalsifiedClause] at h
      dsimp only [extractDPLLTree]
      cases hf : cnf.find? (fun c => Clause.falsifiedBy ρ c) with
      | some c =>
          dsimp only [Option.getD, DPLLTree.isValid, searchDTHeight]
          refine ⟨?_, Nat.le_refl 0⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨List.mem_of_find?_eq_some hf, List.find?_some hf⟩
      | none =>
          exfalso
          obtain ⟨c, hc_mem, hc_fal⟩ := List.any_eq_true.mp h
          have hno := List.find?_eq_none.mp hf c hc_mem
          rw [hc_fal] at hno; exact hno rfl
  | d + 1, ρ, h => by
      dsimp only [hasSearchDTDepthBoolAux] at h
      dsimp only [extractDPLLTree]
      cases hf : cnf.find? (fun c => Clause.falsifiedBy ρ c) with
      | some c =>
          dsimp only [DPLLTree.isValid, searchDTHeight]
          refine ⟨?_, Nat.zero_le _⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨List.mem_of_find?_eq_some hf, List.find?_some hf⟩
      | none =>
          have hfal : cnf.hasFalsifiedClause ρ = false := by
            cases hc : cnf.hasFalsifiedClause ρ with
            | false => rfl
            | true =>
                exfalso
                obtain ⟨c, hc_mem, hc_fal⟩ := List.any_eq_true.mp hc
                have hno := List.find?_eq_none.mp hf c hc_mem
                rw [hc_fal] at hno; exact hno rfl
          rw [hfal, Bool.false_or] at h
          let p : Fin n → Bool := fun v =>
            (ρ v).isNone &&
              hasSearchDTDepthBoolAux cnf (assignSet ρ v false) d &&
              hasSearchDTDepthBoolAux cnf (assignSet ρ v true) d
          cases hfv : (List.finRange n).find? p with
          | some v =>
              have hp : p v = true := List.find?_some hfv
              dsimp only [p] at hp
              simp only [Bool.and_eq_true] at hp
              have hL := extractDPLLTree_spec cnf d (assignSet ρ v false) hp.1.2
              have hR := extractDPLLTree_spec cnf d (assignSet ρ v true) hp.2
              refine ⟨?_, ?_⟩
              · simp only [DPLLTree.isValid, Bool.and_eq_true]
                exact ⟨⟨hp.1.1, hL.1⟩, hR.1⟩
              · dsimp only [searchDTHeight]
                have := hL.2; have := hR.2; omega
          | none =>
              exfalso
              obtain ⟨v, hv_mem, hv_p⟩ := List.any_eq_true.mp h
              have hno := List.find?_eq_none.mp hfv v hv_mem
              dsimp only [p] at hno
              rw [hv_p] at hno; exact hno rfl

/-- Exact reflection of `hasSearchDTDepthBoolAux` (choice-free). -/
theorem hasSearchDTDepthBoolAux_iff {n : Nat} (cnf : CNF n) (ρ : PartialAssign n) (d : Nat) :
    hasSearchDTDepthBoolAux cnf ρ d = true ↔
      ∃ t : DPLLTree n, t.isValid cnf ρ = true ∧ searchDTHeight t ≤ d := by
  constructor
  · intro h
    have hs := extractDPLLTree_spec cnf d ρ h
    exact ⟨extractDPLLTree cnf d ρ, hs.1, hs.2⟩
  · rintro ⟨t, hv, hh⟩
    induction d generalizing t ρ with
    | zero =>
        cases t with
        | falsified c =>
            simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
            exact List.any_eq_true.mpr ⟨c, hv.1, hv.2⟩
        | branch _ _ _ =>
            dsimp only [searchDTHeight] at hh; omega
    | succ d ih =>
        dsimp only [hasSearchDTDepthBoolAux]
        cases t with
        | falsified c =>
            simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
            have hfal : cnf.hasFalsifiedClause ρ = true := List.any_eq_true.mpr ⟨c, hv.1, hv.2⟩
            rw [hfal, Bool.true_or]
        | branch v l r =>
            simp only [DPLLTree.isValid, Bool.and_eq_true] at hv
            dsimp only [searchDTHeight] at hh
            have hL := ih (assignSet ρ v false) l hv.1.2 (by omega)
            have hR := ih (assignSet ρ v true) r hv.2 (by omega)
            rw [Bool.or_eq_true]
            right
            refine List.any_eq_true.mpr ⟨v, List.mem_finRange v, ?_⟩
            simp only [Bool.and_eq_true]
            exact ⟨⟨hv.1.1, hL⟩, hR⟩

/-- Existence of a `DAGResProof cnf` of depth at most `d`. -/
def HasDAGResDepth {n : Nat} (cnf : CNF n) (d : Nat) : Prop :=
  ∃ π : DAGResProof cnf, dagResDepth π ≤ d

/-- Existence of a `TreeResProof cnf` of height at most `d`. -/
def HasTreeResHeight {n : Nat} (cnf : CNF n) (d : Nat) : Prop :=
  ∃ t : TreeResProof cnf, treeResProofHeight t ≤ d

/-- Existence of a `SearchDT cnf` of height at most `d`. -/
def HasSearchDTHeight {n : Nat} (cnf : CNF n) (d : Nat) : Prop :=
  ∃ T : SearchDT cnf, searchDTProofHeight T ≤ d

/-- **Exact Three-Way Depth Equivalence (`hasDAGResDepth_iff_hasTreeResHeight_iff_hasSearchDTHeight`):**
For every `cnf : CNF n` and depth bound `d : Nat`, existence of a depth-`≤ d` `DAGResProof`,
a height-`≤ d` `TreeResProof`, a height-`≤ d` `SearchDT`, and `hasSearchDTDepthBool cnf d = true`
are all constructively equivalent (`[propext, Quot.sound]`). -/
theorem hasDAGResDepth_iff_hasTreeResHeight_iff_hasSearchDTHeight {n : Nat} (cnf : CNF n)
    (d : Nat) :
    (HasDAGResDepth cnf d ↔ HasTreeResHeight cnf d) ∧
      (HasTreeResHeight cnf d ↔ HasSearchDTHeight cnf d) ∧
      (HasSearchDTHeight cnf d ↔ hasSearchDTDepthBool cnf d = true) := by
  have h1 : HasDAGResDepth cnf d ↔ HasTreeResHeight cnf d := by
    constructor
    · rintro ⟨π, hπ⟩
      exact ⟨dagResToTreeRes π, Nat.le_trans (dagResToTreeRes_height_and_width_le π).1 hπ⟩
    · rintro ⟨t, ht⟩
      exact ⟨treeResToDAGRes t, by rw [(treeResToDAGRes_depth_eq t).1]; exact ht⟩
  have h2 : HasTreeResHeight cnf d ↔ HasSearchDTHeight cnf d := by
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t.toDPLL, Nat.le_trans (treeResToSearchDT_height_le t) ht⟩
    · rintro ⟨T, hT⟩
      exact ⟨T.toTreeRes, Nat.le_trans (searchDTToTreeRes_height_le T) hT⟩
  have h3 : HasSearchDTHeight cnf d ↔ hasSearchDTDepthBool cnf d = true := by
    constructor
    · rintro ⟨T, hT⟩
      exact (hasSearchDTDepthBoolAux_iff cnf (emptyAssign n) d).mpr ⟨T.tree, T.valid, hT⟩
    · intro hb
      obtain ⟨t, hv, hh⟩ := (hasSearchDTDepthBoolAux_iff cnf (emptyAssign n) d).mp hb
      exact ⟨⟨t, hv⟩, hh⟩
  exact ⟨h1, h2, h3⟩

/-- Computable decidability of `HasSearchDTHeight cnf d` (choice-free). -/
instance decidableHasSearchDTHeight {n : Nat} (cnf : CNF n) (d : Nat) :
    Decidable (HasSearchDTHeight cnf d) :=
  decidable_of_iff (hasSearchDTDepthBool cnf d = true)
    (hasDAGResDepth_iff_hasTreeResHeight_iff_hasSearchDTHeight cnf d).2.2.symm

/-- Computable decidability of `HasTreeResHeight cnf d` (choice-free). -/
instance decidableHasTreeResHeight {n : Nat} (cnf : CNF n) (d : Nat) :
    Decidable (HasTreeResHeight cnf d) :=
  decidable_of_iff (HasSearchDTHeight cnf d)
    (hasDAGResDepth_iff_hasTreeResHeight_iff_hasSearchDTHeight cnf d).2.1.symm

/-- Computable decidability of `HasDAGResDepth cnf d` (choice-free). -/
instance decidableHasDAGResDepth {n : Nat} (cnf : CNF n) (d : Nat) :
    Decidable (HasDAGResDepth cnf d) :=
  decidable_of_iff (HasTreeResHeight cnf d)
    (hasDAGResDepth_iff_hasTreeResHeight_iff_hasSearchDTHeight cnf d).1.symm

/-- Least `k < bound` satisfying decidable predicate `P k`, or `0` if none exists (`100%` choice-free). -/
def firstNatTrue (bound : Nat) (P : Nat → Prop) [DecidablePred P] : Nat :=
  ((List.range bound).find? (fun k => decide (P k))).getD 0

private theorem firstNatTrue_congr (bound : Nat) (P Q : Nat → Prop)
    [DecidablePred P] [DecidablePred Q] (hiff : ∀ k, P k ↔ Q k) :
    firstNatTrue bound P = firstNatTrue bound Q := by
  dsimp only [firstNatTrue]
  congr 1
  have hfn : (fun k => decide (P k)) = (fun k => decide (Q k)) := by
    funext k
    by_cases hp : P k
    · rw [decide_eq_true hp, decide_eq_true ((hiff k).mp hp)]
    · rw [decide_eq_false hp, decide_eq_false (fun hq => hp ((hiff k).mpr hq))]
  rw [hfn]

private theorem find?_range_le {bound k m : Nat} {p : Nat → Bool}
    (hf : (List.range bound).find? p = some m) (hk : k < bound) (hpk : p k = true) :
    m ≤ k := by
  have hgen : ∀ (xs : List Nat) (a b : Nat),
      xs.find? p = some a → p b = true →
      (∀ i j, (hi : i < xs.length) → (hj : j < xs.length) → i < j → xs[i] < xs[j]) →
      b ∈ xs → a ≤ b := by
    intro xs
    induction xs with
    | nil => intro _ _ hf; cases hf
    | cons x xs ih =>
        intro a b hf hb hinc hmem
        dsimp only [List.find?_cons] at hf
        cases hx : p x with
        | true =>
            rw [hx] at hf
            have ha : a = x := (Option.some.inj hf).symm
            subst ha
            rcases List.mem_cons.mp hmem with rfl | hrest
            · exact Nat.le_refl _
            · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrest
              have hlt := hinc 0 (j + 1) (by simp) (by simp [hj]) (Nat.succ_pos j)
              simpa using Nat.le_of_lt hlt
        | false =>
            rw [hx] at hf
            rcases List.mem_cons.mp hmem with rfl | hrest
            · rw [hb] at hx; cases hx
            · exact ih a b hf hb (fun i j hi hj hij => by
                have := hinc (i + 1) (j + 1) (by simp [hi]) (by simp [hj]) (by omega)
                simpa using this) hrest
  exact hgen (List.range bound) m k hf hpk
    (fun i j hi hj hij => by simp only [List.getElem_range]; exact hij)
    (List.mem_range.mpr hk)

private theorem firstNatTrue_le_of_holds {bound k : Nat} {P : Nat → Prop} [DecidablePred P]
    (hlt : k < bound) (hk : P k) : firstNatTrue bound P ≤ k := by
  dsimp only [firstNatTrue]
  cases hf : (List.range bound).find? (fun m => decide (P m)) with
  | none =>
      exfalso
      have hno := List.find?_eq_none.mp hf k (List.mem_range.mpr hlt)
      rw [decide_eq_true hk] at hno; exact hno rfl
  | some m =>
      exact find?_range_le hf hlt (decide_eq_true hk)

private theorem firstNatTrue_spec {bound k : Nat} {P : Nat → Prop} [DecidablePred P]
    (hlt : k < bound) (hk : P k) : P (firstNatTrue bound P) := by
  dsimp only [firstNatTrue]
  cases hf : (List.range bound).find? (fun m => decide (P m)) with
  | none =>
      exfalso
      have hno := List.find?_eq_none.mp hf k (List.mem_range.mpr hlt)
      rw [decide_eq_true hk] at hno; exact hno rfl
  | some m =>
      dsimp only [Option.getD]
      exact of_decide_eq_true (List.find?_some (p := fun x => decide (P x)) hf)

private theorem firstNatTrue_lt {bound : Nat} {P : Nat → Prop} [DecidablePred P]
    (hpos : 0 < bound) : firstNatTrue bound P < bound := by
  dsimp only [firstNatTrue]
  cases hf : (List.range bound).find? (fun m => decide (P m)) with
  | none => exact hpos
  | some m => exact List.mem_range.mp (List.mem_of_find?_eq_some hf)

/-- Minimum `dagResDepth` over all `DAGResProof cnf` (`0` if `cnf` is satisfiable; choice-free). -/
def minDAGResDepth {n : Nat} (cnf : CNF n) : Nat :=
  firstNatTrue (n + 1) (HasDAGResDepth cnf)

/-- Minimum `treeResProofHeight` over all `TreeResProof cnf` (`0` if `cnf` is satisfiable; choice-free). -/
def minTreeResHeight {n : Nat} (cnf : CNF n) : Nat :=
  firstNatTrue (n + 1) (HasTreeResHeight cnf)

/-- Minimum `searchDTProofHeight` over all `SearchDT cnf` (`0` if `cnf` is satisfiable; choice-free). -/
def minSearchDTHeight {n : Nat} (cnf : CNF n) : Nat :=
  firstNatTrue (n + 1) (HasSearchDTHeight cnf)

/-- `minDAGResDepth cnf ≤ n` for every `cnf : CNF n`. -/
theorem minDAGResDepth_le_n {n : Nat} (cnf : CNF n) : minDAGResDepth cnf ≤ n :=
  Nat.lt_succ_iff.mp (firstNatTrue_lt (Nat.succ_pos n))

/-- `minDAGResDepth cnf` lower-bounds `dagResDepth π` for every `π : DAGResProof cnf`. -/
theorem minDAGResDepth_le {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) :
    minDAGResDepth cnf ≤ dagResDepth π := by
  obtain ⟨π', hle1, hle2⟩ := dagRes_normalize_depth π
  have h1 : minDAGResDepth cnf ≤ dagResDepth π' :=
    firstNatTrue_le_of_holds (Nat.lt_succ_of_le hle2) ⟨π', Nat.le_refl _⟩
  exact Nat.le_trans h1 hle1

/-- `minTreeResHeight cnf` lower-bounds `treeResProofHeight t` for every `t : TreeResProof cnf`. -/
theorem minTreeResHeight_le {n : Nat} {cnf : CNF n} (t : TreeResProof cnf) :
    minTreeResHeight cnf ≤ treeResProofHeight t := by
  let T := t.toDPLL
  have h1 : treeResProofHeight T.toTreeRes ≤ treeResProofHeight t :=
    Nat.le_trans (searchDTToTreeRes_height_le T) (treeResToSearchDT_height_le t)
  have h2 : treeResProofHeight T.toTreeRes ≤ n :=
    Nat.le_trans (searchDTToTreeRes_height_le T) (searchDT_height_le_n T)
  exact Nat.le_trans (firstNatTrue_le_of_holds (Nat.lt_succ_of_le h2) ⟨T.toTreeRes, Nat.le_refl _⟩) h1

/-- `minSearchDTHeight cnf` lower-bounds `searchDTProofHeight T` for every `T : SearchDT cnf`. -/
theorem minSearchDTHeight_le {n : Nat} {cnf : CNF n} (T : SearchDT cnf) :
    minSearchDTHeight cnf ≤ searchDTProofHeight T :=
  firstNatTrue_le_of_holds (Nat.lt_succ_of_le (searchDT_height_le_n T)) ⟨T, Nat.le_refl _⟩

/-- Whenever `cnf` is refutable, `minDAGResDepth cnf` is attained by some `DAGResProof cnf`. -/
theorem exists_dagResProof_eq_minDAGResDepth {n : Nat} {cnf : CNF n}
    (hne : Nonempty (DAGResProof cnf)) :
    ∃ π : DAGResProof cnf, dagResDepth π = minDAGResDepth cnf := by
  obtain ⟨p0⟩ := hne
  obtain ⟨p1, _, hle_n⟩ := dagRes_normalize_depth p0
  have hspec := firstNatTrue_spec (bound := n + 1) (P := HasDAGResDepth cnf)
    (Nat.lt_succ_of_le hle_n) ⟨p1, Nat.le_refl _⟩
  obtain ⟨pStar, hStar⟩ := hspec
  exact ⟨pStar, Nat.le_antisymm hStar (minDAGResDepth_le pStar)⟩

/-- Whenever `cnf` is refutable, `minTreeResHeight cnf` is attained by some `TreeResProof cnf`. -/
theorem exists_treeResProof_eq_minTreeResHeight {n : Nat} {cnf : CNF n}
    (hne : Nonempty (TreeResProof cnf)) :
    ∃ t : TreeResProof cnf, treeResProofHeight t = minTreeResHeight cnf := by
  obtain ⟨t₀⟩ := hne
  let t₁ := t₀.toDPLL.toTreeRes
  have hle_n : treeResProofHeight t₁ ≤ n :=
    Nat.le_trans (searchDTToTreeRes_height_le t₀.toDPLL) (searchDT_height_le_n t₀.toDPLL)
  have hspec := firstNatTrue_spec (bound := n + 1) (P := HasTreeResHeight cnf)
    (Nat.lt_succ_of_le hle_n) ⟨t₁, Nat.le_refl _⟩
  obtain ⟨tStar, hStar⟩ := hspec
  exact ⟨tStar, Nat.le_antisymm hStar (minTreeResHeight_le tStar)⟩

/-- Whenever `cnf` is refutable, `minSearchDTHeight cnf` is attained by some `SearchDT cnf`. -/
theorem exists_searchDT_eq_minSearchDTHeight {n : Nat} {cnf : CNF n}
    (hne : Nonempty (SearchDT cnf)) :
    ∃ T : SearchDT cnf, searchDTProofHeight T = minSearchDTHeight cnf := by
  obtain ⟨T₀⟩ := hne
  have hspec := firstNatTrue_spec (bound := n + 1) (P := HasSearchDTHeight cnf)
    (Nat.lt_succ_of_le (searchDT_height_le_n T₀)) ⟨T₀, Nat.le_refl _⟩
  obtain ⟨TStar, hStar⟩ := hspec
  exact ⟨TStar, Nat.le_antisymm hStar (minSearchDTHeight_le TStar)⟩

/-- **Exact Choice-Free Resolution Depth = Tree Height = Search Decision Tree Height Equivalence
(`min_dagResDepth_eq_min_treeResHeight_eq_min_searchDTHeight`):**
For every `cnf : CNF n`, `minDAGResDepth cnf = minTreeResHeight cnf = minSearchDTHeight cnf`
(proved strictly within `[propext, Quot.sound]`, zero `Classical.choice`). -/
theorem min_dagResDepth_eq_min_treeResHeight_eq_min_searchDTHeight {n : Nat} (cnf : CNF n) :
    minDAGResDepth cnf = minTreeResHeight cnf ∧
      minTreeResHeight cnf = minSearchDTHeight cnf := by
  refine ⟨firstNatTrue_congr (n + 1) (HasDAGResDepth cnf) (HasTreeResHeight cnf)
      (fun k => (hasDAGResDepth_iff_hasTreeResHeight_iff_hasSearchDTHeight cnf k).1),
    firstNatTrue_congr (n + 1) (HasTreeResHeight cnf) (HasSearchDTHeight cnf)
      (fun k => (hasDAGResDepth_iff_hasTreeResHeight_iff_hasSearchDTHeight cnf k).2.1)⟩

/-! ## Section 4: Size–Depth, Log-Size, Width–Depth, & Atserias–Dalmau Structural Bounds -/

/-- Every `TreeResTree n` has at most `2 ^ treeResHeight t` leaves. -/
theorem treeRes_leaves_le_two_pow_height {n : Nat} (t : TreeResTree n) :
    t.leaves ≤ 2 ^ treeResHeight t := by
  induction t with
  | leaf _ => exact Nat.le_refl 1
  | resolve _ _ l r ihL ihR =>
      dsimp only [TreeResTree.leaves, treeResHeight]
      have h1 : 2 ^ treeResHeight l ≤ 2 ^ max (treeResHeight l) (treeResHeight r) :=
        Nat.pow_le_pow_right Nat.two_pos (Nat.le_max_left _ _)
      have h2 : 2 ^ treeResHeight r ≤ 2 ^ max (treeResHeight l) (treeResHeight r) :=
        Nat.pow_le_pow_right Nat.two_pos (Nat.le_max_right _ _)
      rw [Nat.add_comm 1, Nat.pow_succ]
      omega

/-- Every `TreeResTree n` has strictly fewer than `2 ^ (treeResHeight t + 1)` total nodes. -/
theorem treeRes_size_lt_two_pow_height_succ {n : Nat} (t : TreeResTree n) :
    t.size < 2 ^ (treeResHeight t + 1) := by
  induction t with
  | leaf _ => simp [TreeResTree.size, treeResHeight]
  | resolve _ _ l r ihL ihR =>
      dsimp only [TreeResTree.size, treeResHeight]
      have h1 : 2 ^ (treeResHeight l + 1) ≤ 2 ^ (max (treeResHeight l) (treeResHeight r) + 1) :=
        Nat.pow_le_pow_right Nat.two_pos (Nat.succ_le_succ (Nat.le_max_left _ _))
      have h2 : 2 ^ (treeResHeight r + 1) ≤ 2 ^ (max (treeResHeight l) (treeResHeight r) + 1) :=
        Nat.pow_le_pow_right Nat.two_pos (Nat.succ_le_succ (Nat.le_max_right _ _))
      have hpow : 2 ^ (1 + max (treeResHeight l) (treeResHeight r) + 1) =
          2 * 2 ^ (max (treeResHeight l) (treeResHeight r) + 1) := by
        rw [Nat.add_comm 1 (max _ _), Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      omega

/-- Every `DPLLTree n` has at most `2 ^ searchDTHeight d` leaves. -/
theorem searchDT_leaves_le_two_pow_height {n : Nat} (d : DPLLTree n) :
    d.leaves ≤ 2 ^ searchDTHeight d := by
  induction d with
  | falsified _ => exact Nat.le_refl 1
  | branch _ l r ihL ihR =>
      dsimp only [DPLLTree.leaves, searchDTHeight]
      have h1 : 2 ^ searchDTHeight l ≤ 2 ^ max (searchDTHeight l) (searchDTHeight r) :=
        Nat.pow_le_pow_right Nat.two_pos (Nat.le_max_left _ _)
      have h2 : 2 ^ searchDTHeight r ≤ 2 ^ max (searchDTHeight l) (searchDTHeight r) :=
        Nat.pow_le_pow_right Nat.two_pos (Nat.le_max_right _ _)
      rw [Nat.add_comm 1, Nat.pow_succ]
      omega

/-- Every `DPLLTree n` has strictly fewer than `2 ^ (searchDTHeight d + 1)` total nodes. -/
theorem searchDT_size_lt_two_pow_height_succ {n : Nat} (d : DPLLTree n) :
    d.size < 2 ^ (searchDTHeight d + 1) := by
  induction d with
  | falsified _ => simp [DPLLTree.size, searchDTHeight]
  | branch _ l r ihL ihR =>
      dsimp only [DPLLTree.size, searchDTHeight]
      have h1 : 2 ^ (searchDTHeight l + 1) ≤ 2 ^ (max (searchDTHeight l) (searchDTHeight r) + 1) :=
        Nat.pow_le_pow_right Nat.two_pos (Nat.succ_le_succ (Nat.le_max_left _ _))
      have h2 : 2 ^ (searchDTHeight r + 1) ≤ 2 ^ (max (searchDTHeight l) (searchDTHeight r) + 1) :=
        Nat.pow_le_pow_right Nat.two_pos (Nat.succ_le_succ (Nat.le_max_right _ _))
      have hpow : 2 ^ (1 + max (searchDTHeight l) (searchDTHeight r) + 1) =
          2 * 2 ^ (max (searchDTHeight l) (searchDTHeight r) + 1) := by
        rw [Nat.add_comm 1 (max _ _), Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      omega

/-- Unfolding any `DAGResProof cnf` of depth `d` yields a `TreeResProof cnf` with at most
`2 ^ d` leaves and strictly fewer than `2 ^ (d + 1)` nodes. -/
theorem dagRes_unfold_size_le_two_pow_depth {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) :
    let t := dagResToTreeRes π
    treeResProofHeight t ≤ dagResDepth π ∧
      t.tree.leaves ≤ 2 ^ dagResDepth π ∧
      t.tree.size < 2 ^ (dagResDepth π + 1) := by
  have hh := (dagResToTreeRes_height_and_width_le π).1
  refine ⟨hh,
    Nat.le_trans (treeRes_leaves_le_two_pow_height _) (Nat.pow_le_pow_right Nat.two_pos hh),
    Nat.lt_of_lt_of_le (treeRes_size_lt_two_pow_height_succ _)
      (Nat.pow_le_pow_right Nat.two_pos (Nat.succ_le_succ hh))⟩

private theorem nat_log2_le_of_lt_pow_succ {m k : Nat} (hlt : m < 2 ^ (k + 1)) :
    Nat.log2 m ≤ k := by
  by_cases hm : m = 0
  · subst hm; simp
  · by_contra hgt
    have hk : k + 1 ≤ Nat.log2 m := by omega
    have hpow := Nat.pow_le_pow_right Nat.two_pos hk
    have hle := Nat.log2_self_le hm
    omega

/-- Logarithmic tree-size lower bound on `TreeResTree` height:
`Nat.log2 t.leaves ≤ treeResHeight t` and `Nat.log2 t.size ≤ treeResHeight t`. -/
theorem log2_treeRes_le_height {n : Nat} (t : TreeResTree n) :
    Nat.log2 t.leaves ≤ treeResHeight t ∧ Nat.log2 t.size ≤ treeResHeight t := by
  have h1 : t.leaves < 2 ^ (treeResHeight t + 1) :=
    Nat.lt_of_le_of_lt (treeRes_leaves_le_two_pow_height t)
      (by rw [Nat.pow_succ]; have := Nat.two_pow_pos (treeResHeight t); omega)
  exact ⟨nat_log2_le_of_lt_pow_succ h1,
    nat_log2_le_of_lt_pow_succ (treeRes_size_lt_two_pow_height_succ t)⟩

/-- Logarithmic decision-tree size lower bound on `DPLLTree` height:
`Nat.log2 d.leaves ≤ searchDTHeight d` and `Nat.log2 d.size ≤ searchDTHeight d`. -/
theorem log2_searchDT_le_height {n : Nat} (d : DPLLTree n) :
    Nat.log2 d.leaves ≤ searchDTHeight d ∧ Nat.log2 d.size ≤ searchDTHeight d := by
  have h1 : d.leaves < 2 ^ (searchDTHeight d + 1) :=
    Nat.lt_of_le_of_lt (searchDT_leaves_le_two_pow_height d)
      (by rw [Nat.pow_succ]; have := Nat.two_pow_pos (searchDTHeight d); omega)
  exact ⟨nat_log2_le_of_lt_pow_succ h1,
    nat_log2_le_of_lt_pow_succ (searchDT_size_lt_two_pow_height_succ d)⟩

/-- **Depth Bounds Narrow and Standard Resolution Width (`depth_implies_width_and_narrowWidth`):**
Every `DAGResProof cnf` of depth `d` induces a narrow width-`≤ d - 1` `DAGResProof cnf`
(`HasNarrowWidthRefutation cnf (d - 1)`) and a `DAGResProof cnf` of standard width
`≤ min d (max (d - 1) (cnfWidth cnf))` (hence unconditionally `π'.width ≤ dagResDepth π`). -/
theorem depth_implies_width_and_narrowWidth {n : Nat} {cnf : CNF n} (π : DAGResProof cnf) :
    HasNarrowWidthRefutation cnf (dagResDepth π - 1) ∧
      ∃ π' : DAGResProof cnf,
        dagResDepth π' ≤ dagResDepth π ∧
        narrowWidth π' ≤ dagResDepth π - 1 ∧
        π'.width ≤ dagResDepth π ∧
        π'.width ≤ max (dagResDepth π - 1) (cnfWidth cnf) := by
  let T := dagResToSearchDT π
  let π' := searchDTToDAGRes T
  have hT : searchDTProofHeight T ≤ dagResDepth π := dagResToSearchDT_height_le π
  have hsp := searchDTToDAGRes_spec T
  have hnw : narrowWidth π' ≤ dagResDepth π - 1 := by
    have h1 := hsp.2.2.1; change narrowWidth π' ≤ searchDTProofHeight T - 1 at h1; omega
  have hw1 : π'.width ≤ dagResDepth π := Nat.le_trans hsp.2.2.2.1 hT
  have hw2 : π'.width ≤ max (dagResDepth π - 1) (cnfWidth cnf) := by
    have h1 := hsp.2.2.2.2
    change π'.width ≤ max (searchDTProofHeight T - 1) (cnfWidth cnf) at h1
    omega
  exact ⟨⟨⟨π', hnw⟩⟩, ⟨π', Nat.le_trans hsp.1 hT, hnw, hw1, hw2⟩⟩

/-- **Width Lower Bounds Imply Depth Lower Bounds (`width_lb_implies_depth_lb`):**
1. Unconditionally: if every `DAGResProof cnf` has width `≥ w`, then every `DAGResProof`,
   `TreeResProof`, and `SearchDT` of `cnf` has depth/height `≥ w` (zero `cnfWidth` penalty!).
2. Tight non-trivial regime: if additionally `cnfWidth cnf < w`, then every `DAGResProof`,
   `TreeResProof`, and `SearchDT` of `cnf` has depth/height `≥ w + 1`. -/
theorem width_lb_implies_depth_lb {n : Nat} {cnf : CNF n} {w : Nat}
    (hw : ∀ π : DAGResProof cnf, w ≤ π.width) :
    ((∀ π : DAGResProof cnf, w ≤ dagResDepth π) ∧
      (∀ t : TreeResProof cnf, w ≤ treeResProofHeight t) ∧
      (∀ T : SearchDT cnf, w ≤ searchDTProofHeight T)) ∧
    (cnfWidth cnf < w →
      (∀ π : DAGResProof cnf, w + 1 ≤ dagResDepth π) ∧
      (∀ t : TreeResProof cnf, w + 1 ≤ treeResProofHeight t) ∧
      (∀ T : SearchDT cnf, w + 1 ≤ searchDTProofHeight T)) := by
  have hdag0 : ∀ π : DAGResProof cnf, w ≤ dagResDepth π := by
    intro π
    obtain ⟨_, π', _, _, hπ'w, _⟩ := depth_implies_width_and_narrowWidth π
    exact Nat.le_trans (hw π') hπ'w
  refine ⟨⟨hdag0,
      fun t => by have := hdag0 (treeResToDAGRes t); rwa [(treeResToDAGRes_depth_eq t).1] at this,
      fun T => Nat.le_trans (hdag0 (searchDTToDAGRes T)) (searchDTToDAGRes_spec T).1⟩,
    fun hlt => ?_⟩
  have hdag : ∀ π : DAGResProof cnf, w + 1 ≤ dagResDepth π := by
    intro π
    obtain ⟨_, π', _, _, _, hπ'w⟩ := depth_implies_width_and_narrowWidth π
    have h1 : w ≤ max (dagResDepth π - 1) (cnfWidth cnf) := Nat.le_trans (hw π') hπ'w
    have hpos : 0 < dagResDepth π := by
      by_contra h0
      have hd0 : dagResDepth π = 0 := by omega
      rw [hd0] at h1; omega
    omega
  exact ⟨hdag,
    fun t => by have := hdag (treeResToDAGRes t); rwa [(treeResToDAGRes_depth_eq t).1] at this,
    fun T => Nat.le_trans (hdag (searchDTToDAGRes T)) (searchDTToDAGRes_spec T).1⟩

/-- **Atserias–Dalmau `(k + 1)`-Consistency Implies Resolution Depth `≥ k + 2`
(`kConsistencyFamily_implies_depth_lb`):**
Any `KConsistencyFamily cnf (k + 1)` rules out narrow width-`≤ k` refutations, and therefore forces
every `DAGResProof`, `TreeResProof`, and `SearchDT` of `cnf` to have depth/height `≥ k + 2`. -/
theorem kConsistencyFamily_implies_depth_lb {n k : Nat} {cnf : CNF n}
    (H : KConsistencyFamily cnf (k + 1)) :
    (∀ π : DAGResProof cnf, k + 2 ≤ dagResDepth π) ∧
      (∀ t : TreeResProof cnf, k + 2 ≤ treeResProofHeight t) ∧
      (∀ T : SearchDT cnf, k + 2 ≤ searchDTProofHeight T) := by
  have hno : ¬ HasNarrowWidthRefutation cnf k :=
    kConsistencyFamily_blocks_narrow_refutation H
  have hdag : ∀ π : DAGResProof cnf, k + 2 ≤ dagResDepth π := by
    intro π
    by_contra hlt
    have hle : dagResDepth π - 1 ≤ k := by omega
    obtain ⟨⟨⟨π', hnw⟩⟩, _⟩ := depth_implies_width_and_narrowWidth π
    exact hno ⟨⟨π', Nat.le_trans hnw hle⟩⟩
  exact ⟨hdag,
    fun t => by have := hdag (treeResToDAGRes t); rwa [(treeResToDAGRes_depth_eq t).1] at this,
    fun T => Nat.le_trans (hdag (searchDTToDAGRes T)) (searchDTToDAGRes_spec T).1⟩

end PNP.ResolutionDepthAndSearchTreeCore
