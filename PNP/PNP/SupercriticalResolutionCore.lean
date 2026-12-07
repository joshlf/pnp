/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DAGResolutionWidthSize
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup

/-!
# Width-Constrained Tree-Like Resolution: Depth, Size, and the Critical Threshold

This module sets up the objects needed to state *supercritical* trade-offs between the width and
the depth of tree-like Resolution refutations (in the sense of Razborov, *A New Kind of Tradeoffs
in Propositional Proof Complexity*, J. ACM 63(2), 2016).

1. **Measures.** `resDepth` and `resWidth` measure the depth and the maximal clause width of a
   `TreeResTree`; `leaves_le_two_pow_resDepth` bounds the number of leaves by `2 ^ depth`.
2. **Query trees.** `qtree` turns a decision tree that queries a list of variables into a valid
   tree-like refutation whose clauses are the "memories" of the decision tree
   (`qtree_spec`). This is the tree-like analogue of a Prover strategy that forgets.
3. **The critical threshold.** Every unsatisfiable CNF on `n` variables has a tree-like
   refutation of depth `≤ n`, width `≤ n`, and at most `2 ^ n` leaves
   (`treeRes_critical_upper_bound`). A trade-off is *supercritical* when restricting the width
   pushes the depth above `n` (or the size above `2 ^ n`).
4. **Parity chains.** For a `ParityChainDesign` (blocks `B 0, …, B L` of `k` variables with
   consecutive blocks disjoint), `parityChainCNF` says `⊕ B 0 = 1`, `⊕ B t = 1 → ⊕ B (t+1) = 1`
   and `⊕ B L = 0`. It is unsatisfiable (`parityChainCNF_unsat`) and has a tree-like refutation of
   width `≤ 2k` and depth `≤ (L + 1) k` (`parityChain_narrow_refutation`).
5. **Depth potentials.** A `DepthPotential` is a width-bounded Prover–Adversary invariant; any
   width-`w` refutation has depth at least the potential of the empty clause
   (`DepthPotential.le_resDepth`). The companion module `RazborovHardnessCompressionCore`
   builds such a potential for parity chains over block designs with small pairwise overlaps.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SupercriticalResolutionCore

open PNP.FiniteSearch PNP.PigeonholeTreeResolution PNP.DAGResolutionWidthSize

/-! ## Section 1: Depth and width of tree-like refutations -/

/-- Depth of a tree-like Resolution derivation (a leaf has depth `0`). -/
def resDepth {n : Nat} : TreeResTree n → Nat
  | .leaf _ => 0
  | .resolve _ _ l r => max (resDepth l) (resDepth r) + 1

/-- Width of a tree-like Resolution derivation: the largest `clauseWidth` of any node. -/
def resWidth {n : Nat} : TreeResTree n → Nat
  | .leaf c => clauseWidth c
  | .resolve _ c l r => max (clauseWidth c) (max (resWidth l) (resWidth r))

/-- The root clause of a derivation has width at most the width of the derivation. -/
theorem clauseWidth_root_le_resWidth {n : Nat} (t : TreeResTree n) :
    clauseWidth t.rootClause ≤ resWidth t := by
  cases t with
  | leaf c => exact Nat.le_refl _
  | resolve v c l r => exact Nat.le_max_left _ _

/-- A tree of depth `d` has at most `2 ^ d` leaves. -/
theorem leaves_le_two_pow_resDepth {n : Nat} (t : TreeResTree n) :
    t.leaves ≤ 2 ^ resDepth t := by
  induction t with
  | leaf c => exact Nat.le_refl 1
  | resolve v c l r ihL ihR =>
      simp only [TreeResTree.leaves, resDepth]
      have hl : 2 ^ resDepth l ≤ 2 ^ max (resDepth l) (resDepth r) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_left _ _)
      have hr : 2 ^ resDepth r ≤ 2 ^ max (resDepth l) (resDepth r) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _)
      rw [Nat.pow_succ]
      omega

/-- A tree with `S` leaves has depth at least `log₂ S`. -/
theorem log2_leaves_le_resDepth {n : Nat} (t : TreeResTree n) :
    Nat.log2 t.leaves ≤ resDepth t := by
  have h := leaves_le_two_pow_resDepth t
  have hpos : t.leaves ≠ 0 := Nat.pos_iff_ne_zero.mp (TreeResTree.one_le_leaves t)
  by_contra hlt
  have hlt' : resDepth t < Nat.log2 t.leaves := Nat.lt_of_not_le hlt
  have h2 : 2 ^ Nat.log2 t.leaves ≤ t.leaves := Nat.log2_self_le hpos
  have h3 : 2 ^ (resDepth t + 1) ≤ 2 ^ Nat.log2 t.leaves :=
    Nat.pow_le_pow_right (by decide) hlt'
  rw [Nat.pow_succ] at h3
  have h4 : 0 < 2 ^ resDepth t := Nat.two_pow_pos _
  omega

/-! ## Section 2: Clauses determined by an assignment on a list of variables -/

/-- The clause falsified exactly by `a` on the variables `vs` (one literal per variable). -/
def litsOf {n : Nat} (vs : List (Fin n)) (a : Assignment n) : Clause n :=
  vs.map fun v => ⟨v, !a v⟩

/-- `c` only mentions variables of `S`, each with the sign falsified by `a`. -/
def InBox {n : Nat} (S : List (Fin n)) (a : Assignment n) (c : Clause n) : Prop :=
  ∀ l ∈ c, l.var ∈ S ∧ l.sign = !a l.var

/-- `litsOf vs a` lies in the box of `vs` under `a`. -/
theorem inBox_litsOf {n : Nat} (vs : List (Fin n)) (a : Assignment n) :
    InBox vs a (litsOf vs a) := by
  intro l hl
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
  exact ⟨hv, rfl⟩

/-- `InBox` is monotone in the variable list. -/
theorem InBox.mono {n : Nat} {S T : List (Fin n)} {a : Assignment n} {c : Clause n}
    (h : InBox S a c) (hST : ∀ v ∈ S, v ∈ T) : InBox T a c :=
  fun l hl => ⟨hST _ (h l hl).1, (h l hl).2⟩

/-- `InBox` only depends on `a` on the variables of the box. -/
theorem InBox.congr {n : Nat} {S : List (Fin n)} {a a' : Assignment n} {c : Clause n}
    (h : InBox S a c) (ha : ∀ v ∈ S, a v = a' v) : InBox S a' c :=
  fun l hl => ⟨(h l hl).1, by rw [(h l hl).2, ha _ (h l hl).1]⟩

/-- The assignment `a` falsifies every clause in its box. -/
theorem InBox.eval_false {n : Nat} {S : List (Fin n)} {a : Assignment n} {c : Clause n}
    (h : InBox S a c) : c.eval a = false := by
  simp only [Clause.eval, List.any_eq_false]
  intro l hl
  simp only [Lit.eval, (h l hl).2]
  cases a l.var <;> decide

/-- A clause in the box of `S` has width at most `S.length`. -/
theorem clauseWidth_le_of_inBox {n : Nat} {S : List (Fin n)} {a : Assignment n} {c : Clause n}
    (h : InBox S a c) : clauseWidth c ≤ S.length := by
  have hnd : (dedupLits c).Nodup := nodup_dedupLits c
  have hinj : ∀ x ∈ dedupLits c, ∀ y ∈ dedupLits c, x.var = y.var → x = y := by
    intro x hx y hy hxy
    have hx' := h x (mem_dedupLits.mp hx)
    have hy' := h y (mem_dedupLits.mp hy)
    cases x with
    | mk xv xs =>
      cases y with
      | mk yv ys =>
        simp only at hxy hx' hy'
        subst hxy
        rw [hx'.2, hy'.2]
  have hmap : ((dedupLits c).map Lit.var).Nodup := List.Nodup.map_on hinj hnd
  have hsub : ((dedupLits c).map Lit.var).toFinset ⊆ S.toFinset := by
    intro v hv
    rw [List.mem_toFinset] at hv ⊢
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hv
    exact (h l (mem_dedupLits.mp hl)).1
  have h1 := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hmap, List.length_map] at h1
  exact Nat.le_trans h1 (List.toFinset_card_le S)

/-- A clause in the empty box is empty. -/
theorem eq_nil_of_inBox_nil {n : Nat} {a : Assignment n} {c : Clause n}
    (h : InBox [] a c) : c = [] := by
  cases c with
  | nil => rfl
  | cons l _ => exact absurd (h l List.mem_cons_self).1 (List.not_mem_nil)

/-- Point update of a total assignment. -/
def setVar {n : Nat} (a : Assignment n) (v : Fin n) (b : Bool) : Assignment n :=
  fun u => if u = v then b else a u

/-- Reading the updated variable returns the new value. -/
@[simp] theorem setVar_self {n : Nat} (a : Assignment n) (v : Fin n) (b : Bool) :
    setVar a v b v = b := by
  simp only [setVar, ↓reduceIte]

/-- Reading another variable is unaffected by the update. -/
theorem setVar_ne {n : Nat} (a : Assignment n) {u v : Fin n} (h : u ≠ v) (b : Bool) :
    setVar a v b u = a u := by
  simp only [setVar, h, ↓reduceIte]

/-! ## Section 3: Query trees (Prover strategies with forgetting) -/

/-- Combine two subtrees on pivot `v`: resolve if both contain the pivot, otherwise keep the
subtree that does not mention it (its root is already a sub-clause of the target). -/
def combine {n : Nat} (v : Fin n) (l r : TreeResTree n) : TreeResTree n :=
  if ⟨v, true⟩ ∈ l.rootClause then
    if ⟨v, false⟩ ∈ r.rootClause then
      .resolve v (l.rootClause.filter (fun x => x ≠ ⟨v, true⟩) ++
        r.rootClause.filter (fun x => x ≠ ⟨v, false⟩)) l r
    else r
  else l

/-- Query tree: query the variables `vs` in order (updating `a`), and at every full branch
continue with the derivation `f a`. -/
def qtree {n : Nat} (f : Assignment n → TreeResTree n) :
    List (Fin n) → Assignment n → TreeResTree n
  | [], a => f a
  | v :: vs, a => combine v (qtree f vs (setVar a v false)) (qtree f vs (setVar a v true))

/-- Specification of `combine`: validity, box, width, and depth. -/
theorem combine_spec {n : Nat} (cnf : CNF n) (v : Fin n) (base : List (Fin n))
    (a : Assignment n) (hv : v ∉ base) (W D : Nat) (hW : base.length ≤ W)
    (l r : TreeResTree n)
    (hl : l.isValid cnf = true ∧ InBox (v :: base) (setVar a v false) l.rootClause ∧
      resWidth l ≤ W ∧ resDepth l ≤ D)
    (hr : r.isValid cnf = true ∧ InBox (v :: base) (setVar a v true) r.rootClause ∧
      resWidth r ≤ W ∧ resDepth r ≤ D) :
    (combine v l r).isValid cnf = true ∧ InBox base a (combine v l r).rootClause ∧
      resWidth (combine v l r) ≤ W ∧ resDepth (combine v l r) ≤ D + 1 := by
  obtain ⟨hlv, hlb, hlw, hld⟩ := hl
  obtain ⟨hrv, hrb, hrw, hrd⟩ := hr
  -- literals of a child other than the pivot live in the box of `base` under `a`
  have hrestL : ∀ x ∈ l.rootClause, x ≠ ⟨v, true⟩ → x.var ∈ base ∧ x.sign = !a x.var := by
    intro x hx hne
    obtain ⟨hxv, hxs⟩ := hlb x hx
    have hxne : x.var ≠ v := by
      intro heq
      apply hne
      cases x with
      | mk xv xs =>
        simp only at heq hxs
        subst heq
        rw [hxs, setVar_self]
        rfl
    refine ⟨?_, ?_⟩
    · rcases List.mem_cons.mp hxv with h | h
      · exact absurd h hxne
      · exact h
    · rw [hxs, setVar_ne _ hxne]
  have hrestR : ∀ x ∈ r.rootClause, x ≠ ⟨v, false⟩ → x.var ∈ base ∧ x.sign = !a x.var := by
    intro x hx hne
    obtain ⟨hxv, hxs⟩ := hrb x hx
    have hxne : x.var ≠ v := by
      intro heq
      apply hne
      cases x with
      | mk xv xs =>
        simp only at heq hxs
        subst heq
        rw [hxs, setVar_self]
        rfl
    refine ⟨?_, ?_⟩
    · rcases List.mem_cons.mp hxv with h | h
      · exact absurd h hxne
      · exact h
    · rw [hxs, setVar_ne _ hxne]
  unfold combine
  by_cases hpl : (⟨v, true⟩ : Lit n) ∈ l.rootClause
  · by_cases hpr : (⟨v, false⟩ : Lit n) ∈ r.rootClause
    · simp only [hpl, hpr, ↓reduceIte]
      have hbox : InBox base a (l.rootClause.filter (fun x => x ≠ ⟨v, true⟩) ++
          r.rootClause.filter (fun x => x ≠ ⟨v, false⟩)) := by
        intro x hx
        rcases List.mem_append.mp hx with h | h
        · obtain ⟨hm, hne⟩ := List.mem_filter.mp h
          exact hrestL x hm (of_decide_eq_true hne)
        · obtain ⟨hm, hne⟩ := List.mem_filter.mp h
          exact hrestR x hm (of_decide_eq_true hne)
      refine ⟨?_, hbox, ?_, ?_⟩
      · simp only [TreeResTree.isValid, hlv, hrv, hpl, hpr, decide_true, Bool.and_true,
          Bool.true_and, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        refine ⟨fun x hx => ?_, fun x hx => ?_⟩
        · by_cases hxe : x = ⟨v, true⟩
          · exact Or.inl hxe
          · exact Or.inr (List.mem_append_left _ (List.mem_filter.mpr ⟨hx, decide_eq_true hxe⟩))
        · by_cases hxe : x = ⟨v, false⟩
          · exact Or.inl hxe
          · exact Or.inr (List.mem_append_right _
              (List.mem_filter.mpr ⟨hx, decide_eq_true hxe⟩))
      · simp only [resWidth]
        exact Nat.max_le.mpr ⟨Nat.le_trans (clauseWidth_le_of_inBox hbox) hW,
          Nat.max_le.mpr ⟨hlw, hrw⟩⟩
      · simp only [resDepth]
        exact Nat.succ_le_succ (Nat.max_le.mpr ⟨hld, hrd⟩)
    · simp only [hpl, hpr, ↓reduceIte]
      exact ⟨hrv, fun x hx => hrestR x hx (fun h => hpr (h ▸ hx)), hrw, Nat.le_succ_of_le hrd⟩
  · simp only [hpl, ↓reduceIte]
    exact ⟨hlv, fun x hx => hrestL x hx (fun h => hpl (h ▸ hx)), hlw, Nat.le_succ_of_le hld⟩

/-- **Query-tree specification.** If every leaf continuation `f a'` (for `a'` agreeing with `a`
off `vs`) is valid, lies in the box of `vs ++ base`, and has width `≤ W` and depth `≤ D`, then
`qtree f vs a` is valid, lies in the box of `base`, and has width `≤ W` and depth
`≤ vs.length + D`, provided `base.length + vs.length ≤ W`. -/
theorem qtree_spec {n : Nat} (cnf : CNF n) (f : Assignment n → TreeResTree n) (W D : Nat) :
    ∀ (vs base : List (Fin n)) (a : Assignment n),
      (∀ v ∈ vs, v ∉ base) → vs.Nodup → base.length + vs.length ≤ W →
      (∀ a' : Assignment n, (∀ u, u ∉ vs → a' u = a u) →
        (f a').isValid cnf = true ∧ InBox (vs ++ base) a' (f a').rootClause ∧
        resWidth (f a') ≤ W ∧ resDepth (f a') ≤ D) →
      (qtree f vs a).isValid cnf = true ∧ InBox base a (qtree f vs a).rootClause ∧
        resWidth (qtree f vs a) ≤ W ∧ resDepth (qtree f vs a) ≤ vs.length + D := by
  intro vs
  induction vs with
  | nil =>
      intro base a _ _ _ hf
      obtain ⟨h1, h2, h3, h4⟩ := hf a (fun _ _ => rfl)
      simp only [qtree, List.length_nil, Nat.zero_add]
      exact ⟨h1, by simpa using h2, h3, h4⟩
  | cons v vs ih =>
      intro base a hdisj hnd hlen hf
      have hvb : v ∉ base := hdisj v List.mem_cons_self
      have hvvs : v ∉ vs := (List.nodup_cons.mp hnd).1
      have hnd' : vs.Nodup := (List.nodup_cons.mp hnd).2
      have hdisj' : ∀ u ∈ vs, u ∉ v :: base := by
        intro u hu hmem
        rcases List.mem_cons.mp hmem with h | h
        · exact hvvs (h ▸ hu)
        · exact hdisj u (List.mem_cons_of_mem _ hu) h
      have hlen' : (v :: base).length + vs.length ≤ W := by
        simp only [List.length_cons] at hlen ⊢
        omega
      have hchild : ∀ b : Bool, (qtree f vs (setVar a v b)).isValid cnf = true ∧
          InBox (v :: base) (setVar a v b) (qtree f vs (setVar a v b)).rootClause ∧
          resWidth (qtree f vs (setVar a v b)) ≤ W ∧
          resDepth (qtree f vs (setVar a v b)) ≤ vs.length + D := by
        intro b
        refine ih (v :: base) (setVar a v b) hdisj' hnd' hlen' (fun a' ha' => ?_)
        have hagree : ∀ u, u ∉ v :: vs → a' u = a u := by
          intro u hu
          have hu1 : u ≠ v := fun h => hu (h ▸ List.mem_cons_self)
          have hu2 : u ∉ vs := fun h => hu (List.mem_cons_of_mem _ h)
          rw [ha' u hu2, setVar_ne _ hu1]
        obtain ⟨h1, h2, h3, h4⟩ := hf a' hagree
        refine ⟨h1, h2.mono ?_, h3, h4⟩
        intro u hu
        rcases List.mem_append.mp hu with h | h
        · rcases List.mem_cons.mp h with h' | h'
          · exact List.mem_append_right _ (h' ▸ List.mem_cons_self)
          · exact List.mem_append_left _ h'
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
      have hW : base.length ≤ W := by simp only [List.length_cons] at hlen; omega
      have hc := combine_spec cnf v base a hvb W (vs.length + D) hW _ _ (hchild false)
        (hchild true)
      simp only [qtree, List.length_cons]
      refine ⟨hc.1, hc.2.1, hc.2.2.1, ?_⟩
      have := hc.2.2.2
      omega

/-! ## Section 4: The critical threshold `n` / `2 ^ n` -/

/-- Leaf continuation of the full decision tree: pick a clause of `cnf` falsified by `a`. -/
noncomputable def falsifiedLeaf {n : Nat} (cnf : CNF n) (a : Assignment n) : TreeResTree n :=
  if h : ∃ c ∈ cnf, c.eval a = false then .leaf (Classical.choose h) else .leaf []

/-- A clause falsified by `a` lies in the box of all variables under `a`. -/
theorem inBox_of_eval_false {n : Nat} {c : Clause n} {a : Assignment n} (h : c.eval a = false) :
    InBox (List.finRange n) a c := by
  intro l hl
  refine ⟨List.mem_finRange _, ?_⟩
  simp only [Clause.eval, List.any_eq_false] at h
  have hl' := h l hl
  simp only [Lit.eval] at hl'
  cases hs : l.sign <;> cases ha : a l.var <;> simp_all

/-- **Critical upper bound.** Every unsatisfiable CNF on `n` variables has a tree-like
refutation of depth `≤ n`, width `≤ n`, and at most `2 ^ n` leaves. No formula on `n` variables
needs more when the width is unconstrained. -/
theorem treeRes_critical_upper_bound {n : Nat} {cnf : CNF n} (hu : CNF.Unsatisfiable cnf) :
    ∃ t : TreeResProof cnf, resDepth t.tree ≤ n ∧ resWidth t.tree ≤ n ∧ t.tree.leaves ≤ 2 ^ n := by
  let a0 : Assignment n := fun _ => false
  have hf : ∀ a' : Assignment n, (∀ u, u ∉ List.finRange n → a' u = a0 u) →
      (falsifiedLeaf cnf a').isValid cnf = true ∧
      InBox (List.finRange n ++ []) a' (falsifiedLeaf cnf a').rootClause ∧
      resWidth (falsifiedLeaf cnf a') ≤ n ∧ resDepth (falsifiedLeaf cnf a') ≤ 0 := by
    intro a' _
    have hex : ∃ c ∈ cnf, c.eval a' = false := by
      have h := hu a'
      simp only [CNF.eval, List.all_eq_false] at h
      obtain ⟨c, hc, hce⟩ := h
      exact ⟨c, hc, by simpa using hce⟩
    have hspec := Classical.choose_spec hex
    have hbox : InBox (List.finRange n ++ []) a' (Classical.choose hex) := by
      rw [List.append_nil]; exact inBox_of_eval_false hspec.2
    simp only [falsifiedLeaf, hex, ↓reduceDIte, TreeResTree.isValid, TreeResTree.rootClause,
      resWidth, resDepth]
    refine ⟨decide_eq_true hspec.1, hbox, ?_, Nat.le_refl 0⟩
    have := clauseWidth_le_of_inBox hbox
    simpa using this
  have hq := qtree_spec cnf (falsifiedLeaf cnf) n 0 (List.finRange n) [] a0
    (fun _ _ h => List.not_mem_nil h) (List.nodup_finRange n) (by simp) hf
  obtain ⟨hv, hb, hw, hd⟩ := hq
  refine ⟨⟨qtree (falsifiedLeaf cnf) (List.finRange n) a0, hv, eq_nil_of_inBox_nil hb⟩,
    ?_, hw, ?_⟩
  · simpa using hd
  · have h1 := leaves_le_two_pow_resDepth (qtree (falsifiedLeaf cnf) (List.finRange n) a0)
    have h2 : resDepth (qtree (falsifiedLeaf cnf) (List.finRange n) a0) ≤ n := by simpa using hd
    exact Nat.le_trans h1 (Nat.pow_le_pow_right (by decide) h2)

/-- `F` is refutable in tree-like Resolution with width `≤ w` and depth `≤ D`. -/
def TreeRefutableWD {n : Nat} (cnf : CNF n) (w D : Nat) : Prop :=
  ∃ t : TreeResProof cnf, resWidth t.tree ≤ w ∧ resDepth t.tree ≤ D

/-- Every tree-like refutation of `cnf` of width `≤ w` has depth `> D`. -/
def WidthDepthLB {n : Nat} (cnf : CNF n) (w D : Nat) : Prop :=
  ∀ t : TreeResProof cnf, resWidth t.tree ≤ w → D < resDepth t.tree

/-- Every tree-like refutation of `cnf` of width `≤ w` has more than `S` leaves. -/
def WidthTreeSizeLB {n : Nat} (cnf : CNF n) (w S : Nat) : Prop :=
  ∀ t : TreeResProof cnf, resWidth t.tree ≤ w → S < t.tree.leaves

/-- **Supercritical width–depth trade-off at width `w`:** `cnf` is refutable, but every
refutation of width `≤ w` is deeper than `n`, the depth that suffices for every unsatisfiable
formula on `n` variables once the width is unconstrained (`treeRes_critical_upper_bound`). -/
def SupercriticalDepth {n : Nat} (cnf : CNF n) (w : Nat) : Prop :=
  CNF.Unsatisfiable cnf ∧ WidthDepthLB cnf w n

/-- **Supercritical width–size trade-off at width `w`:** every refutation of width `≤ w` has more
than `2 ^ n` leaves, the size that suffices for every formula on `n` variables. -/
def SupercriticalTreeSize {n : Nat} (cnf : CNF n) (w : Nat) : Prop :=
  CNF.Unsatisfiable cnf ∧ WidthTreeSizeLB cnf w (2 ^ n)

/-- A depth lower bound `D` at width `w` gives a leaf lower bound `> D` only through
`log₂`: if all width-`w` refutations have depth `> D` then none has at most `2 ^ D` leaves
of depth `≤ D`; conversely size bounds above `2 ^ n` force depth above `n`. -/
theorem supercriticalDepth_of_treeSize {n : Nat} {cnf : CNF n} {w : Nat}
    (h : SupercriticalTreeSize cnf w) : SupercriticalDepth cnf w := by
  refine ⟨h.1, fun t ht => ?_⟩
  have h1 := h.2 t ht
  have h2 := leaves_le_two_pow_resDepth t.tree
  by_contra hle
  have h3 : 2 ^ resDepth t.tree ≤ 2 ^ n :=
    Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hle)
  omega

/-- Unconstrained refutations are never supercritical: without a width bound, the critical
upper bound `treeRes_critical_upper_bound` refutes every unsatisfiable formula within depth `n`
and `2 ^ n` leaves, so `SupercriticalDepth cnf w` forces `w < n`. -/
theorem supercriticalDepth_width_lt {n : Nat} {cnf : CNF n} {w : Nat}
    (h : SupercriticalDepth cnf w) : w < n := by
  obtain ⟨t, hd, hw, -⟩ := treeRes_critical_upper_bound h.1
  by_contra hle
  exact absurd (h.2 t (Nat.le_trans hw (Nat.le_of_not_lt hle))) (Nat.not_lt.mpr hd)

/-! ## Section 5: Parity chains over block designs -/

/-- A chain of `L + 1` blocks of `k` distinct variables each, with consecutive blocks disjoint. -/
structure ParityChainDesign where
  -- Number of variables.
  n : Nat
  -- Block size.
  k : Nat
  -- Index of the last block.
  L : Nat
  -- The blocks `B 0, B 1, …` (only `t ≤ L` is used).
  block : Nat → List (Fin n)
  -- Blocks have no repeated variables.
  nodup : ∀ t, (block t).Nodup
  -- Blocks have exactly `k` variables.
  length_eq : ∀ t, (block t).length = k
  -- Consecutive blocks are disjoint.
  consec_disjoint : ∀ t, ∀ v ∈ block t, v ∉ block (t + 1)

/-- Parity (`⊕`) of `a` on the list of variables `B`. -/
def blockPar {n : Nat} (a : Assignment n) (B : List (Fin n)) : Bool :=
  B.foldr (fun v acc => xor (a v) acc) false

/-- `blockPar` only depends on `a` on the block. -/
theorem blockPar_congr {n : Nat} {a a' : Assignment n} :
    ∀ {B : List (Fin n)}, (∀ v ∈ B, a v = a' v) → blockPar a B = blockPar a' B
  | [], _ => rfl
  | v :: B, h => by
      simp only [blockPar, List.foldr_cons]
      have ih := blockPar_congr (B := B) (fun u hu => h u (List.mem_cons_of_mem _ hu))
      simp only [blockPar] at ih
      rw [h v List.mem_cons_self, ih]

/-- All sign patterns on the variables `vs`: the clauses `litsOf vs a`. -/
def allSignClauses {n : Nat} : List (Fin n) → List (Clause n)
  | [] => [[]]
  | v :: vs => (allSignClauses vs).flatMap fun c => [⟨v, true⟩ :: c, ⟨v, false⟩ :: c]

/-- Every `litsOf vs a` is one of the sign patterns on `vs`. -/
theorem litsOf_mem_allSignClauses {n : Nat} (a : Assignment n) :
    ∀ vs : List (Fin n), litsOf vs a ∈ allSignClauses vs
  | [] => List.mem_singleton.mpr rfl
  | v :: vs => by
      simp only [allSignClauses, litsOf, List.map_cons, List.mem_flatMap]
      refine ⟨litsOf vs a, litsOf_mem_allSignClauses a vs, ?_⟩
      cases a v <;> simp [litsOf]

/-- Every sign pattern on a duplicate-free `vs` is `litsOf vs a` for some assignment `a`. -/
theorem exists_litsOf_of_mem_allSignClauses {n : Nat} :
    ∀ (vs : List (Fin n)), vs.Nodup → ∀ c ∈ allSignClauses vs, ∃ a, c = litsOf vs a
  | [], _, c, hc => ⟨fun _ => false, List.mem_singleton.mp hc⟩
  | v :: vs, hnd, c, hc => by
      simp only [allSignClauses, List.mem_flatMap, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false] at hc
      obtain ⟨c', hc', hcc⟩ := hc
      obtain ⟨a, rfl⟩ := exists_litsOf_of_mem_allSignClauses vs (List.nodup_cons.mp hnd).2 c' hc'
      have hvvs : v ∉ vs := (List.nodup_cons.mp hnd).1
      have hsame : ∀ b, litsOf vs (setVar a v b) = litsOf vs a := by
        intro b
        simp only [litsOf]
        refine List.map_congr_left (fun u hu => ?_)
        have : u ≠ v := fun h => hvvs (h ▸ hu)
        rw [setVar_ne _ this]
      rcases hcc with rfl | rfl
      · refine ⟨setVar a v false, ?_⟩
        simp only [litsOf, List.map_cons, setVar_self]
        exact congrArg _ (hsame false).symm
      · refine ⟨setVar a v true, ?_⟩
        simp only [litsOf, List.map_cons, setVar_self]
        exact congrArg _ (hsame true).symm

/-- The assignment read off a clause: `v ↦ false` iff the positive literal of `v` occurs. -/
def clauseAssign {n : Nat} (c : Clause n) : Assignment n :=
  fun v => if (⟨v, true⟩ : Lit n) ∈ c then false else true

/-- On the variables of `vs`, `clauseAssign (litsOf vs a)` agrees with `a`. -/
theorem clauseAssign_litsOf {n : Nat} (vs : List (Fin n)) (a : Assignment n) :
    ∀ v ∈ vs, clauseAssign (litsOf vs a) v = a v := by
  intro v hv
  simp only [clauseAssign]
  by_cases hm : (⟨v, true⟩ : Lit n) ∈ litsOf vs a
  · simp only [hm, ↓reduceIte]
    obtain ⟨u, _, hu⟩ := List.mem_map.mp hm
    simp only [Lit.mk.injEq] at hu
    obtain ⟨rfl, hs⟩ := hu
    cases h : a u <;> simp_all
  · simp only [hm, ↓reduceIte]
    cases h : a v
    · exact absurd (List.mem_map.mpr ⟨v, hv, by simp [h]⟩) hm
    · rfl

namespace ParityChainDesign

variable (P : ParityChainDesign)

/-- Initial clauses: `⊕ B 0 = 1`. -/
def initClauses : CNF P.n :=
  (allSignClauses (P.block 0)).filter fun c => blockPar (clauseAssign c) (P.block 0) = false

/-- Step clauses: `⊕ B t = 1 → ⊕ B (t+1) = 1`. -/
def stepClauses (t : Nat) : CNF P.n :=
  (allSignClauses (P.block t ++ P.block (t + 1))).filter fun c =>
    blockPar (clauseAssign c) (P.block t) = true &&
      blockPar (clauseAssign c) (P.block (t + 1)) = false

/-- Final clauses: `⊕ B L = 0`. -/
def finalClauses : CNF P.n :=
  (allSignClauses (P.block P.L)).filter fun c => blockPar (clauseAssign c) (P.block P.L) = true

/-- **The parity chain CNF** of a design. -/
def cnf : CNF P.n :=
  P.initClauses ++ (List.range P.L).flatMap P.stepClauses ++ P.finalClauses

/-- Consecutive blocks concatenate to a duplicate-free list. -/
theorem nodup_append_succ (t : Nat) : (P.block t ++ P.block (t + 1)).Nodup :=
  List.nodup_append.mpr ⟨P.nodup t, P.nodup (t + 1),
    fun u hu _ hv huv => P.consec_disjoint t u hu (huv ▸ hv)⟩

/-- `litsOf (B 0) a` is an initial clause when `⊕ B 0 = 0` under `a`. -/
theorem litsOf_mem_init (a : Assignment P.n) (h : blockPar a (P.block 0) = false) :
    litsOf (P.block 0) a ∈ P.cnf := by
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.mpr
    ⟨litsOf_mem_allSignClauses a _, ?_⟩))
  rw [blockPar_congr (clauseAssign_litsOf _ a), h]
  rfl

/-- `litsOf (B t ++ B (t+1)) a` is a step clause when `t < L` and the parities are `1, 0`. -/
theorem litsOf_mem_step (a : Assignment P.n) {t : Nat} (ht : t < P.L)
    (h1 : blockPar a (P.block t) = true) (h2 : blockPar a (P.block (t + 1)) = false) :
    litsOf (P.block t ++ P.block (t + 1)) a ∈ P.cnf := by
  refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨t, List.mem_range.mpr ht, List.mem_filter.mpr ⟨litsOf_mem_allSignClauses a _, ?_⟩⟩))
  have e1 : blockPar (clauseAssign (litsOf (P.block t ++ P.block (t + 1)) a)) (P.block t) =
      blockPar a (P.block t) :=
    blockPar_congr fun v hv => clauseAssign_litsOf _ a v (List.mem_append_left _ hv)
  have e2 : blockPar (clauseAssign (litsOf (P.block t ++ P.block (t + 1)) a))
      (P.block (t + 1)) = blockPar a (P.block (t + 1)) :=
    blockPar_congr fun v hv => clauseAssign_litsOf _ a v (List.mem_append_right _ hv)
  rw [e1, e2, h1, h2]
  rfl

/-- `litsOf (B L) a` is a final clause when `⊕ B L = 1` under `a`. -/
theorem litsOf_mem_final (a : Assignment P.n) (h : blockPar a (P.block P.L) = true) :
    litsOf (P.block P.L) a ∈ P.cnf := by
  refine List.mem_append_right _ (List.mem_filter.mpr ⟨litsOf_mem_allSignClauses a _, ?_⟩)
  rw [blockPar_congr (clauseAssign_litsOf _ a), h]
  rfl

/-- **Unsatisfiability of parity chains.** -/
theorem cnf_unsat : CNF.Unsatisfiable P.cnf := by
  intro a
  by_contra hne
  have hsat : P.cnf.eval a = true := by simpa using hne
  have hall : ∀ c ∈ P.cnf, c.eval a = true := by
    intro c hc
    simp only [CNF.eval, List.all_eq_true] at hsat
    exact hsat c hc
  have hpar : ∀ t, t ≤ P.L → blockPar a (P.block t) = true := by
    intro t
    induction t with
    | zero =>
        intro _
        by_contra h0
        have h0' : blockPar a (P.block 0) = false := by simpa using h0
        have := hall _ (P.litsOf_mem_init a h0')
        rw [(inBox_litsOf _ a).eval_false] at this
        cases this
    | succ t ih =>
        intro ht
        by_contra h1
        have h1' : blockPar a (P.block (t + 1)) = false := by simpa using h1
        have := hall _ (P.litsOf_mem_step a (by omega) (ih (by omega)) h1')
        rw [(inBox_litsOf _ a).eval_false] at this
        cases this
  have := hall _ (P.litsOf_mem_final a (hpar P.L (Nat.le_refl _)))
  rw [(inBox_litsOf _ a).eval_false] at this
  cases this

/-- Trees deriving the clauses of `⊕ B t = 1` by walking the chain forward. -/
def chainTree : Nat → Assignment P.n → TreeResTree P.n
  | 0, a => .leaf (litsOf (P.block 0) a)
  | t + 1, a => qtree (fun a' => if blockPar a' (P.block t) = true then
      .leaf (litsOf (P.block t ++ P.block (t + 1)) a') else chainTree t a') (P.block t) a

/-- Specification of `chainTree`: valid, in the box of `B t`, width `≤ 2k`, depth `≤ t k`. -/
theorem chainTree_spec : ∀ t, t ≤ P.L → ∀ a : Assignment P.n,
    blockPar a (P.block t) = false →
    (P.chainTree t a).isValid P.cnf = true ∧ InBox (P.block t) a (P.chainTree t a).rootClause ∧
      resWidth (P.chainTree t a) ≤ 2 * P.k ∧ resDepth (P.chainTree t a) ≤ t * P.k := by
  intro t
  induction t with
  | zero =>
      intro _ a ha
      simp only [chainTree, TreeResTree.isValid, TreeResTree.rootClause, resWidth, resDepth]
      refine ⟨decide_eq_true (P.litsOf_mem_init a ha), inBox_litsOf _ a, ?_, Nat.zero_le _⟩
      have := clauseWidth_le_of_inBox (inBox_litsOf (P.block 0) a)
      rw [P.length_eq] at this
      omega
  | succ t ih =>
      intro ht a ha
      have hdisj : ∀ v ∈ P.block t, v ∉ P.block (t + 1) := P.consec_disjoint t
      have hlen : (P.block (t + 1)).length + (P.block t).length ≤ 2 * P.k := by
        rw [P.length_eq, P.length_eq]; omega
      have hq := qtree_spec P.cnf (fun a' => if blockPar a' (P.block t) = true then
          .leaf (litsOf (P.block t ++ P.block (t + 1)) a') else P.chainTree t a')
        (2 * P.k) (t * P.k) (P.block t) (P.block (t + 1)) a hdisj (P.nodup t) hlen ?_
      · obtain ⟨h1, h2, h3, h4⟩ := hq
        refine ⟨h1, h2, h3, ?_⟩
        rw [P.length_eq] at h4
        simp only [chainTree]
        rw [Nat.succ_mul]
        omega
      · intro a' ha'
        have hagree : blockPar a' (P.block (t + 1)) = blockPar a (P.block (t + 1)) :=
          blockPar_congr fun v hv => ha' v (fun h => hdisj v h hv)
        by_cases hp : blockPar a' (P.block t) = true
        · simp only [hp, ↓reduceIte, TreeResTree.isValid, TreeResTree.rootClause, resWidth,
            resDepth]
          refine ⟨decide_eq_true (P.litsOf_mem_step a' (by omega) hp (hagree.trans ha)),
            inBox_litsOf _ a', ?_, Nat.zero_le _⟩
          have := clauseWidth_le_of_inBox (inBox_litsOf (P.block t ++ P.block (t + 1)) a')
          rw [List.length_append, P.length_eq, P.length_eq] at this
          omega
        · have hp' : blockPar a' (P.block t) = false := by simpa using hp
          simp only [hp, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨h1, h2, h3, h4⟩ := ih (by omega) a' hp'
          exact ⟨h1, h2.mono fun v hv => List.mem_append_left _ hv, h3, h4⟩

/-- The final query tree on `B L`. -/
def chainRefutationTree : TreeResTree P.n :=
  qtree (fun a' => if blockPar a' (P.block P.L) = true then .leaf (litsOf (P.block P.L) a')
    else P.chainTree P.L a') (P.block P.L) (fun _ => false)

/-- **Narrow refutation of parity chains.** `parityChainCNF` has a tree-like refutation of width
`≤ 2k` and depth `≤ (L + 1) k`. -/
theorem narrow_refutation : ∃ t : TreeResProof P.cnf,
    resWidth t.tree ≤ 2 * P.k ∧ resDepth t.tree ≤ (P.L + 1) * P.k := by
  have hq := qtree_spec P.cnf (fun a' => if blockPar a' (P.block P.L) = true then
      .leaf (litsOf (P.block P.L) a') else P.chainTree P.L a')
    (2 * P.k) (P.L * P.k) (P.block P.L) [] (fun _ => false) (fun _ _ h => List.not_mem_nil h)
    (P.nodup P.L) (by rw [P.length_eq]; simp; omega) ?_
  · obtain ⟨h1, h2, h3, h4⟩ := hq
    refine ⟨⟨_, h1, eq_nil_of_inBox_nil h2⟩, h3, ?_⟩
    rw [P.length_eq] at h4
    dsimp only
    rw [Nat.succ_mul]
    omega
  · intro a' _
    by_cases hp : blockPar a' (P.block P.L) = true
    · simp only [hp, ↓reduceIte, TreeResTree.isValid, TreeResTree.rootClause, resWidth,
        resDepth, List.append_nil]
      refine ⟨decide_eq_true (P.litsOf_mem_final a' hp), inBox_litsOf _ a', ?_, Nat.zero_le _⟩
      have := clauseWidth_le_of_inBox (inBox_litsOf (P.block P.L) a')
      rw [P.length_eq] at this
      omega
    · have hp' : blockPar a' (P.block P.L) = false := by simpa using hp
      simp only [hp, Bool.false_eq_true, ↓reduceIte, List.append_nil]
      exact P.chainTree_spec P.L (Nat.le_refl _) a' hp'

/-- Every clause of the parity chain CNF is `litsOf` of a block or of two consecutive blocks,
with the parities of an initial, step, or final clause. -/
theorem mem_cnf_cases {c : Clause P.n} (hc : c ∈ P.cnf) :
    (∃ a, c = litsOf (P.block 0) a ∧ blockPar a (P.block 0) = false) ∨
    (∃ t a, t < P.L ∧ c = litsOf (P.block t ++ P.block (t + 1)) a ∧
      blockPar a (P.block t) = true ∧ blockPar a (P.block (t + 1)) = false) ∨
    (∃ a, c = litsOf (P.block P.L) a ∧ blockPar a (P.block P.L) = true) := by
  simp only [cnf, List.mem_append, List.mem_flatMap, List.mem_range] at hc
  rcases hc with (hc | ⟨t, ht, hc⟩) | hc
  · obtain ⟨hm, hp⟩ := List.mem_filter.mp hc
    obtain ⟨a, rfl⟩ := exists_litsOf_of_mem_allSignClauses _ (P.nodup 0) _ hm
    refine Or.inl ⟨a, rfl, ?_⟩
    have := of_decide_eq_true hp
    rwa [blockPar_congr (clauseAssign_litsOf _ a)] at this
  · obtain ⟨hm, hp⟩ := List.mem_filter.mp hc
    obtain ⟨a, rfl⟩ := exists_litsOf_of_mem_allSignClauses _ (P.nodup_append_succ t) _ hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    refine Or.inr (Or.inl ⟨t, a, ht, rfl, ?_, ?_⟩)
    · rw [← hp.1]
      exact (blockPar_congr fun v hv => clauseAssign_litsOf _ a v (List.mem_append_left _ hv)).symm
    · rw [← hp.2]
      exact (blockPar_congr fun v hv =>
        clauseAssign_litsOf _ a v (List.mem_append_right _ hv)).symm
  · obtain ⟨hm, hp⟩ := List.mem_filter.mp hc
    obtain ⟨a, rfl⟩ := exists_litsOf_of_mem_allSignClauses _ (P.nodup P.L) _ hm
    refine Or.inr (Or.inr ⟨a, rfl, ?_⟩)
    have := of_decide_eq_true hp
    rwa [blockPar_congr (clauseAssign_litsOf _ a)] at this

end ParityChainDesign

/-! ## Section 6: Depth potentials (width-bounded Prover–Adversary invariants) -/

/-- A **depth potential** for refutations of `cnf` of width `≤ w`: a family of predicates
`G p c` ("the Adversary can survive `p` more queries from memory `c`") that is downward closed
under forgetting, vanishes on axioms, and loses at most one unit per query. -/
structure DepthPotential {n : Nat} (cnf : CNF n) (w : Nat) where
  -- The invariant.
  G : Nat → Clause n → Prop
  -- Positive potential is impossible on an axiom.
  leaf : ∀ p c, c ∈ cnf → G (p + 1) c → False
  -- Forgetting literals preserves the invariant.
  anti : ∀ p c c', (∀ l ∈ c', l ∈ c) → G p c → G p c'
  -- A query of a fresh variable from a memory of width `≤ w` costs at most one unit.
  query : ∀ p c v, clauseWidth c ≤ w → (⟨v, true⟩ : Lit n) ∉ c → (⟨v, false⟩ : Lit n) ∉ c →
    G (p + 1) c → G p (⟨v, true⟩ :: c) ∨ G p (⟨v, false⟩ :: c)

/-- **Potential method.** In every valid derivation of width `≤ w`, the potential of the root
clause is at most the depth. -/
theorem DepthPotential.le_resDepth {n : Nat} {cnf : CNF n} {w : Nat} (Φ : DepthPotential cnf w) :
    ∀ (t : TreeResTree n), t.isValid cnf = true → resWidth t ≤ w →
      ∀ p, Φ.G p t.rootClause → p ≤ resDepth t := by
  intro t
  induction t with
  | leaf c =>
      intro hv _ p hp
      cases p with
      | zero => exact Nat.le_refl 0
      | succ q => exact absurd (Φ.leaf q c (of_decide_eq_true hv) hp) id
  | resolve v c l r ihL ihR =>
      intro hv hw p hp
      simp only [TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true] at hv
      obtain ⟨⟨⟨⟨⟨hlv, hrv⟩, _⟩, _⟩, hsubL⟩, hsubR⟩ := hv
      simp only [resWidth] at hw
      have hcw : clauseWidth c ≤ w := Nat.le_trans (Nat.le_max_left _ _) hw
      have hlw : resWidth l ≤ w :=
        Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hw
      have hrw : resWidth r ≤ w :=
        Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hw
      simp only [TreeResTree.rootClause] at hp
      simp only [resDepth]
      cases p with
      | zero => exact Nat.zero_le _
      | succ q =>
          by_cases hpos : (⟨v, true⟩ : Lit n) ∈ c
          · have hsub : ∀ x ∈ l.rootClause, x ∈ c := by
              intro x hx
              rcases hsubL x hx with h | h
              · exact h ▸ hpos
              · exact h
            have := ihL hlv hlw (q + 1) (Φ.anti _ _ _ hsub hp)
            have := Nat.le_max_left (resDepth l) (resDepth r)
            omega
          · by_cases hneg : (⟨v, false⟩ : Lit n) ∈ c
            · have hsub : ∀ x ∈ r.rootClause, x ∈ c := by
                intro x hx
                rcases hsubR x hx with h | h
                · exact h ▸ hneg
                · exact h
              have := ihR hrv hrw (q + 1) (Φ.anti _ _ _ hsub hp)
              have := Nat.le_max_right (resDepth l) (resDepth r)
              omega
            · rcases Φ.query q c v hcw hpos hneg hp with h | h
              · have hsub : ∀ x ∈ l.rootClause, x ∈ ⟨v, true⟩ :: c := by
                  intro x hx
                  rcases hsubL x hx with h' | h'
                  · exact h' ▸ List.mem_cons_self
                  · exact List.mem_cons_of_mem _ h'
                have := ihL hlv hlw q (Φ.anti _ _ _ hsub h)
                have := Nat.le_max_left (resDepth l) (resDepth r)
                omega
              · have hsub : ∀ x ∈ r.rootClause, x ∈ ⟨v, false⟩ :: c := by
                  intro x hx
                  rcases hsubR x hx with h' | h'
                  · exact h' ▸ List.mem_cons_self
                  · exact List.mem_cons_of_mem _ h'
                have := ihR hrv hrw q (Φ.anti _ _ _ hsub h)
                have := Nat.le_max_right (resDepth l) (resDepth r)
                omega

/-- Potential method for refutations: if the empty clause has potential `p`, every refutation
of width `≤ w` has depth `≥ p`. -/
theorem DepthPotential.refutation_depth {n : Nat} {cnf : CNF n} {w : Nat}
    (Φ : DepthPotential cnf w) {p : Nat} (hp : Φ.G p []) (t : TreeResProof cnf)
    (hw : resWidth t.tree ≤ w) : p ≤ resDepth t.tree :=
  Φ.le_resDepth t.tree t.valid hw p (t.root_nil ▸ hp)

end PNP.SupercriticalResolutionCore
