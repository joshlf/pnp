/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.IwamaNagao14TEPRoboCore
import PNP.TreeEvalCatalyticSpace
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Iwama–Nagao (STACS '14) Read-Once & Height-3 Tree Evaluation Lower Bounds

Main formalization module (zero direct `import Mathlib.*`) completing:
- **Cut configurations & `Lemma 4` (`in14_lemma4_cutConfig_card`):** at most `k ^ (2 ^ h - h)` leaf
  assignments map to any fixed cut configuration `c : CutConfig h k` along root-to-leaf path `j`.
- **Last-leaf state invariance (`lastLeafState_ccPerm_eq`):** for any `IsLeafReadOnceTEPDBP B`
  solving `FT_{h+1}(k)` (`2 ≤ k`), any two leaf assignments routed through the same last-leaf state
  `s` induce identical root-to-leaf permutation products (`ccPerm f j c₁ = ccPerm f j c₂`).
- **`Lemma 5` (`in14_lemma5_bad_fpart_card`):** when `k` is prime, at most `(k / k!) * |LegalFPart|`
  `f`-parts witness two distinct cut configurations at the same last-leaf state, uniformly across
  both left (`colPerm`) and right (`rowPerm`) directions (`[E-IN14-1]`, `[E-IN14-2]`).
- **`Lemma 6` & `Lemma 7` (`in14_lemma6_good_fpart_exists`, `in14_lemma7_last_leaf_states_lb`):**
  for prime `k` satisfying `k! > k ^ (3 * h + 1)`, at least `k ^ h` leaf-reading states are needed.
- **`Theorem 8` (`in14_theorem8_ro_bp_lb_h2`, `in14_theorem8_ro_bp_lb`, `in14_theorem8_all_heights`):**
  every `IsReadOnceTEPDBP` solving `FT_H(k)` needs `≥ k ^ H` second-leaf states (`H = 2` for all
  `k ≥ 2`; `H ≥ 3` for prime `k` with `k! > k ^ (3 * H - 5)`, e.g. `H = 3 ⇒ k = 7`, `H = 4 ⇒ k = 11`).
- **`Theorem 9` (`in14_theorem9_general_bp_lb`):** general unrestricted BPs for `FT_3(k)` (`2 ≤ k`)
  require `≥ k ^ 2 * (k + 1) > k ^ 3` non-sink states (`[P2-IN14-K1]`, `[P2-IN14-RO-SCOPE]`).
- **Errata bundle, Cook–Mertz catalytic-space contrast, and non-relativizing / non-naturalizing /
  bounded-arithmetic barrier bridges & isolated `GrandBarrierSynthesis` capstone.**

Primary source:
Kazuo Iwama and Atsuki Nagao, *Read-Once Branching Programs for Tree Evaluation Problems*,
STACS 2014, LIPIcs Vol. 25, pp. 409–420, https://doi.org/10.4230/LIPIcs.STACS.2014.409 .
-/

namespace PNP.IwamaNagao14TEPBPLowerBoundTheorem

open PNP.IwamaNagao14TEPRoboCore

/-! ## Section 1: Cut Configurations (`CC`), `Lemma 4`, and Last-Leaf States -/

/-- Legal `f`-part assigning a constrained Latin-square gate `f u ∈ \mathcal{F}_k` to every
internal node `u : InternalNode h`. -/
abbrev LegalFPart (h k : Nat) : Type := InternalNode h → ConstrainedMatrix k

/-- Legal `l`-part assigning a value `l j ∈ Fin k` to every leaf `j : LeafNode h`. -/
abbrev LeafAssign (h k : Nat) : Type := LeafNode h → Fin k

/-- Cut configuration (`CC`) along a root-to-leaf path: one `Fin k` value for each of the
`h` off-path sibling subtrees (`H - 1` entries for `FT_H(k)` with `H = h + 1`). -/
abbrev CutConfig (h k : Nat) : Type := Fin h → Fin k

/-- Assemble an unrestricted `FTInstance h k` from `(f, l)`. -/
def instOf {h k : Nat} (f : LegalFPart h k) (l : LeafAssign h k) : FTInstance h k where
  gate u := (f u).mat
  leaf := l

/-- Path internal node at depth `t : Fin h` along root-to-leaf path `j : LeafNode h`. -/
def pathNode {h : Nat} (j : LeafNode h) (t : Fin h) : InternalNode h :=
  ⟨t, fun i => j ⟨i.1, Nat.lt_trans i.isLt t.isLt⟩⟩

/-- Sibling subtree root prefix at depth `t.1 + 1` off the root-to-leaf path `j`. -/
def sibPrefix {h : Nat} (j : LeafNode h) (t : Fin h) : Fin (t.1 + 1) → Bool :=
  Fin.snoc (α := fun _ => Bool) (fun i : Fin t.1 => j ⟨i.1, Nat.lt_trans i.isLt t.isLt⟩) !(j t)

/-- Designated canonical leaf inside the depth-`t` sibling subtree of `j`: differs from `j`
exclusively at depth `t`. -/
def sibLeaf {h : Nat} (j : LeafNode h) (t : Fin h) : LeafNode h :=
  fun i => if i = t then !(j t) else j i

/-- Exact `CutConfig h k` vector `CC(f, l, j)` recording the evaluation of each off-path
sibling subtree along leaf `j`. -/
noncomputable def cutConfig {h k : Nat} (f : LegalFPart h k) (l : LeafAssign h k)
    (j : LeafNode h) : CutConfig h k :=
  fun t => evalAux (instOf f l) (h - (t.1 + 1)) (t.1 + 1) (by omega) (sibPrefix j t)

/-- Subtree prefix matching predicate: `p` agrees with the first `d` coordinates of `j`. -/
private def subPrefixMatch {h d : Nat} (hd : d ≤ h) (j : LeafNode h) (p : Fin d → Bool) : Prop :=
  ∀ t : Fin d, p t = j ⟨t.1, Nat.lt_of_lt_of_le t.isLt hd⟩

/-- Boolean decision procedure for `subPrefixMatch`. -/
private def subPrefixMatchB {h d : Nat} (hd : d ≤ h) (j : LeafNode h) (p : Fin d → Bool) : Bool :=
  (List.finRange d).all fun t => p t == j ⟨t.1, Nat.lt_of_lt_of_le t.isLt hd⟩

private theorem subPrefixMatchB_eq_true {h d : Nat} (hd : d ≤ h) (j : LeafNode h)
    (p : Fin d → Bool) :
    subPrefixMatchB hd j p = true ↔ subPrefixMatch hd j p := by
  simp [subPrefixMatchB, subPrefixMatch, List.all_eq_true]

/-- Subtree single-leaf sensitivity for `evalAux`: two legal instances agreeing on all gates and
on all leaves below `p` except `j₀` must differ at `evalAux ... p` whenever `I₁.leaf j₀ ≠ I₂.leaf j₀`. -/
private theorem evalAux_subtree_single_leaf_flip {h k : Nat}
    (f : LegalFPart h k) (I₁ I₂ : FTInstance h k)
    (hg₁ : I₁.gate = fun u => (f u).mat)
    (hg₂ : I₂.gate = fun u => (f u).mat)
    (j₀ : LeafNode h)
    (hother : ∀ j : LeafNode h, j ≠ j₀ → I₁.leaf j = I₂.leaf j)
    (hdiff : I₁.leaf j₀ ≠ I₂.leaf j₀) :
    ∀ (r d : Nat) (hdr : d + r = h) (p : Fin d → Bool),
      (subPrefixMatch (by omega) j₀ p → evalAux I₁ r d hdr p ≠ evalAux I₂ r d hdr p) ∧
      (¬ subPrefixMatch (by omega) j₀ p → evalAux I₁ r d hdr p = evalAux I₂ r d hdr p)
  | 0, d, hdr, p => by
      subst hdr
      simp only [evalAux]
      constructor
      · intro hp
        have hpj : p = j₀ := funext fun t => by simpa using hp t
        simpa [hpj] using hdiff
      · intro hnp
        apply hother
        intro heq
        apply hnp
        intro t
        simpa using congrFun heq t
  | r + 1, d, hdr, p => by
      have ihL := evalAux_subtree_single_leaf_flip f I₁ I₂ hg₁ hg₂ j₀ hother hdiff
        r (d + 1) (by omega) (Fin.snoc p false)
      have ihR := evalAux_subtree_single_leaf_flip f I₁ I₂ hg₁ hg₂ j₀ hother hdiff
        r (d + 1) (by omega) (Fin.snoc p true)
      simp only [evalAux, hg₁, hg₂]
      let u : InternalNode h := ⟨⟨d, by omega⟩, p⟩
      constructor
      · intro hp
        cases hdir : j₀ ⟨d, by omega⟩
        · have hpL : subPrefixMatch (by omega) j₀ (Fin.snoc p false) := fun t => by
            induction t using Fin.lastCases with
            | last => simp [Fin.snoc, hdir]
            | cast t' => simpa [Fin.snoc] using hp t'
          have hnpR : ¬ subPrefixMatch (by omega) j₀ (Fin.snoc p true) := fun h => by
            have hl := h (Fin.last d); simp [Fin.snoc, hdir] at hl
          rw [ihR.2 hnpR]
          intro heq
          change (f u).colPerm _ _ = (f u).colPerm _ _ at heq
          exact ihL.1 hpL (((f u).colPerm _).injective heq)
        · have hpR : subPrefixMatch (by omega) j₀ (Fin.snoc p true) := fun t => by
            induction t using Fin.lastCases with
            | last => simp [Fin.snoc, hdir]
            | cast t' => simpa [Fin.snoc] using hp t'
          have hnpL : ¬ subPrefixMatch (by omega) j₀ (Fin.snoc p false) := fun h => by
            have hl := h (Fin.last d); simp [Fin.snoc, hdir] at hl
          rw [ihL.2 hnpL]
          intro heq
          exact ihR.1 hpR ((f u).rowPerm _ |>.injective heq)
      · intro hnp
        have hnpL : ¬ subPrefixMatch (by omega) j₀ (Fin.snoc p false) := fun h =>
          hnp fun t => by simpa [Fin.snoc] using h t.castSucc
        have hnpR : ¬ subPrefixMatch (by omega) j₀ (Fin.snoc p true) := fun h =>
          hnp fun t => by simpa [Fin.snoc] using h t.castSucc
        rw [ihL.2 hnpL, ihR.2 hnpR]

/-- Sibling-subtree equality modulo a single designated leaf `sibLeaf j t₀`: if `l₁` and `l₂`
agree on all leaves below `sibPrefix j t₀` except possibly `sibLeaf j t₀`, then matching
subtree evaluations imply `l₁ (sibLeaf j t₀) = l₂ (sibLeaf j t₀)`. -/
private theorem evalAux_sibPrefix_eq_of_off {h k : Nat} (f : LegalFPart h k)
    (l₁ l₂ : LeafAssign h k) (j : LeafNode h) (t₀ : Fin h)
    (hoff : ∀ l : LeafNode h, l ≠ sibLeaf j t₀ →
      subPrefixMatch (by omega : t₀.1 + 1 ≤ h) l (sibPrefix j t₀) → l₁ l = l₂ l)
    (hc : evalAux (instOf f l₁) (h - (t₀.1 + 1)) (t₀.1 + 1) (by omega) (sibPrefix j t₀) =
          evalAux (instOf f l₂) (h - (t₀.1 + 1)) (t₀.1 + 1) (by omega) (sibPrefix j t₀)) :
    l₁ (sibLeaf j t₀) = l₂ (sibLeaf j t₀) := by
  have ht₀ : t₀.1 + 1 ≤ h := t₀.isLt
  have ht₀_eq : t₀.1 + 1 + (h - (t₀.1 + 1)) = h := Nat.add_sub_of_le ht₀
  let lMid : LeafAssign h k := fun x =>
    if subPrefixMatchB ht₀ x (sibPrefix j t₀) then l₂ x else l₁ x
  have hc_mid : evalAux (instOf f l₁) (h - (t₀.1 + 1)) (t₀.1 + 1) ht₀_eq (sibPrefix j t₀) =
      evalAux (instOf f lMid) (h - (t₀.1 + 1)) (t₀.1 + 1) ht₀_eq (sibPrefix j t₀) := by
    have heq2 : evalAux (instOf f lMid) (h - (t₀.1 + 1)) (t₀.1 + 1) ht₀_eq (sibPrefix j t₀) =
        evalAux (instOf f l₂) (h - (t₀.1 + 1)) (t₀.1 + 1) ht₀_eq (sibPrefix j t₀) := by
      have hgen : ∀ (r d : Nat) (hdr : d + r = h) (p : Fin d → Bool),
          (∀ x : LeafNode h, subPrefixMatch (by omega) x p → lMid x = l₂ x) →
          evalAux (instOf f lMid) r d hdr p = evalAux (instOf f l₂) r d hdr p := by
        intro r
        induction r with
        | zero =>
            intro d hdr p hx
            subst hdr
            simp only [evalAux, instOf]
            exact hx _ (fun t => rfl)
        | succ r ih =>
            intro d hdr p hx
            have hg1 : (instOf f lMid).gate = fun u => (f u).mat := rfl
            have hg2 : (instOf f l₂).gate = fun u => (f u).mat := rfl
            simp only [evalAux, hg1, hg2]
            have ihL := ih (d + 1) (by omega) (Fin.snoc p false) fun x hxp =>
              hx x fun t => by simpa [Fin.snoc] using hxp t.castSucc
            have ihR := ih (d + 1) (by omega) (Fin.snoc p true) fun x hxp =>
              hx x fun t => by simpa [Fin.snoc] using hxp t.castSucc
            rw [ihL, ihR]
      apply hgen
      intro x hx
      have hxb : subPrefixMatchB ht₀ x (sibPrefix j t₀) = true :=
        (subPrefixMatchB_eq_true ht₀ x (sibPrefix j t₀)).mpr hx
      simp [lMid, hxb]
    exact hc.trans heq2.symm
  by_contra hdiff
  have hsib_sub : subPrefixMatch ht₀ (sibLeaf j t₀) (sibPrefix j t₀) := by
    intro i
    simp only [sibPrefix]
    induction i using Fin.lastCases with
    | last => simp [Fin.snoc, sibLeaf]
    | cast i' =>
        have hne : (⟨i'.1, Nat.lt_trans i'.isLt t₀.isLt⟩ : Fin h) ≠ t₀ := by
          intro h
          have hval := congrArg Fin.val h
          dsimp only at hval
          omega
        simp [Fin.snoc, sibLeaf, hne]
  have hsib_b : subPrefixMatchB ht₀ (sibLeaf j t₀) (sibPrefix j t₀) = true :=
    (subPrefixMatchB_eq_true ht₀ (sibLeaf j t₀) (sibPrefix j t₀)).mpr hsib_sub
  have hdiff_mid : (instOf f l₁).leaf (sibLeaf j t₀) ≠ (instOf f lMid).leaf (sibLeaf j t₀) := by
    simp only [instOf, lMid, hsib_b, ↓reduceIte]
    exact hdiff
  have hother : ∀ x : LeafNode h, x ≠ sibLeaf j t₀ →
      (instOf f l₁).leaf x = (instOf f lMid).leaf x := by
    intro x hx
    dsimp only [instOf, lMid]
    cases hb : subPrefixMatchB ht₀ x (sibPrefix j t₀)
    · rfl
    · have hxsub : subPrefixMatch ht₀ x (sibPrefix j t₀) :=
        (subPrefixMatchB_eq_true ht₀ x (sibPrefix j t₀)).mp hb
      simp [hoff x hx hxsub]
  have hflip := (evalAux_subtree_single_leaf_flip f (instOf f l₁) (instOf f lMid)
    rfl rfl (sibLeaf j t₀) hother hdiff_mid (h - (t₀.1 + 1)) (t₀.1 + 1) ht₀_eq
    (sibPrefix j t₀)).1 hsib_sub
  exact hflip hc_mid

/-- `sibLeaf j` is injective on `Fin h`. -/
theorem sibLeaf_injective {h : Nat} (j : LeafNode h) : Function.Injective (sibLeaf j) := by
  intro t₁ t₂ heq
  by_contra hne
  have hval := congrFun heq t₁
  simp only [sibLeaf, ↓reduceIte, hne] at hval
  cases hj : j t₁ <;> simp [hj] at hval

/-- `cutConfig f l j` is independent of `l j` (since `j` lies outside every sibling subtree). -/
theorem cutConfig_update_self {h k : Nat} (f : LegalFPart h k) (l : LeafAssign h k)
    (j : LeafNode h) (v : Fin k) :
    cutConfig f (Function.update l j v) j = cutConfig f l j := by
  funext t
  dsimp only [cutConfig]
  have hgen : ∀ (r d : Nat) (hdr : d + r = h) (p : Fin d → Bool),
      ¬ subPrefixMatch (by omega) j p →
      evalAux (instOf f (Function.update l j v)) r d hdr p =
        evalAux (instOf f l) r d hdr p := by
    intro r
    induction r with
    | zero =>
        intro d hdr p hnp
        subst hdr
        simp only [evalAux, instOf]
        have hj_ne : (fun i : Fin d => p ⟨i.1, i.isLt⟩) ≠ j := fun heq =>
          hnp fun i => congrFun heq i
        simp [Function.update, hj_ne]
    | succ r ih =>
        intro d hdr p hnp
        have hg1 : (instOf f (Function.update l j v)).gate = fun u => (f u).mat := rfl
        have hg2 : (instOf f l).gate = fun u => (f u).mat := rfl
        simp only [evalAux, hg1, hg2]
        have hnpL : ¬ subPrefixMatch (by omega) j (Fin.snoc p false) := fun h =>
          hnp fun i => by simpa [Fin.snoc] using h i.castSucc
        have hnpR : ¬ subPrefixMatch (by omega) j (Fin.snoc p true) := fun h =>
          hnp fun i => by simpa [Fin.snoc] using h i.castSucc
        rw [ih (d + 1) (by omega) (Fin.snoc p false) hnpL,
          ih (d + 1) (by omega) (Fin.snoc p true) hnpR]
  apply hgen
  intro hsub
  have hlast := hsub (Fin.last t.1)
  simp only [sibPrefix, Fin.snoc_last] at hlast
  cases hj : j t <;> simp [hj] at hlast

/-- **`Lemma 4` (Cut-Configuration Fiber Bound):**
For every `h k : Nat`, `f : LegalFPart h k`, leaf `j : LeafNode h`, and cut configuration
`c : CutConfig h k`, at most `k ^ (2 ^ h - h)` leaf assignments `l : LeafAssign h k` satisfy
`cutConfig f l j = c`. -/
theorem in14_lemma4_cutConfig_card {h k : Nat} (f : LegalFPart h k) (j : LeafNode h)
    (c : CutConfig h k) :
    (Finset.univ.filter fun l : LeafAssign h k => cutConfig f l j = c).card ≤ k ^ (2 ^ h - h) := by
  let freeSet : Finset (LeafNode h) := Finset.univ \ (Finset.univ.image (sibLeaf j))
  let FreeLeaf := { x : LeafNode h // x ∈ freeSet }
  let S := Finset.univ.filter fun l : LeafAssign h k => cutConfig f l j = c
  let proj : LeafAssign h k → (FreeLeaf → Fin k) := fun l x => l x.1
  have hinj : Set.InjOn proj (S : Set (LeafAssign h k)) := by
    intro l₁ hl₁ l₂ hl₂ hproj
    have hc₁ : cutConfig f l₁ j = c := (Finset.mem_filter.mp (Finset.mem_coe.mp hl₁)).2
    have hc₂ : cutConfig f l₂ j = c := (Finset.mem_filter.mp (Finset.mem_coe.mp hl₂)).2
    have hfree : ∀ x : LeafNode h, (∀ t : Fin h, x ≠ sibLeaf j t) → l₁ x = l₂ x := by
      intro x hx
      have hx_mem : x ∈ freeSet := Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ _, by simpa [Finset.mem_image, eq_comm] using hx⟩
      exact congrFun hproj ⟨x, hx_mem⟩
    have hsib : ∀ t₀ : Fin h, l₁ (sibLeaf j t₀) = l₂ (sibLeaf j t₀) := by
      intro t₀
      apply evalAux_sibPrefix_eq_of_off f l₁ l₂ j t₀
      · intro x hx hsub
        by_cases hmem : ∃ t : Fin h, x = sibLeaf j t
        · obtain ⟨t, rfl⟩ := hmem
          have hne : t ≠ t₀ := fun heq => hx (congrArg (sibLeaf j) heq)
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
          · have hst := hsub ⟨t.1, Nat.lt_succ_of_lt hlt⟩
            have hsn : sibPrefix j t₀ ⟨t.1, Nat.lt_succ_of_lt hlt⟩ = j t := by
              dsimp only [sibPrefix]
              rw [show (⟨t.1, Nat.lt_succ_of_lt hlt⟩ : Fin (t₀.1 + 1)) =
                  (⟨t.1, hlt⟩ : Fin t₀.1).castSucc from rfl, Fin.snoc_castSucc]
            have hsib_val : sibLeaf j t
                ⟨(⟨t.1, Nat.lt_succ_of_lt hlt⟩ : Fin (t₀.1 + 1)).1,
                  Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hlt) t₀.isLt⟩ = !(j t) := by
              dsimp only [sibLeaf]
              split_ifs with hif
              · rfl
              · exfalso; apply hif; ext; rfl
            rw [hsn, hsib_val] at hst
            cases hj : j t <;> simp [hj] at hst
          · have hst := hsub (Fin.last t₀.1)
            have hne_t : t₀ ≠ t := fun h => by rw [h] at hgt; exact Nat.lt_irrefl _ hgt
            have hsn : sibPrefix j t₀ (Fin.last t₀.1) = !(j t₀) := Fin.snoc_last _ _
            have hsib_val : sibLeaf j t
                ⟨(Fin.last t₀.1).1, Nat.lt_of_lt_of_le (Fin.last t₀.1).isLt t₀.isLt⟩ = j t₀ := by
              dsimp only [sibLeaf]
              split_ifs with hif
              · exfalso
                exact hne_t (by ext; simpa using congrArg Fin.val hif)
              · rfl
            rw [hsn, hsib_val] at hst
            cases hj : j t₀ <;> simp [hj] at hst
        · push Not at hmem
          exact hfree x hmem
      · exact (congrFun hc₁ t₀).trans (congrFun hc₂ t₀).symm
    funext x
    by_cases hmem : ∃ t : Fin h, x = sibLeaf j t
    · obtain ⟨t, rfl⟩ := hmem; exact hsib t
    · push Not at hmem; exact hfree x hmem
  have hle : S.card ≤ Fintype.card (FreeLeaf → Fin k) := by
    have hinj' := Finset.card_le_card_of_injOn proj (fun _ _ => Finset.mem_univ _) hinj
    simpa [Finset.card_univ] using hinj'
  have hcard_free : Fintype.card FreeLeaf = 2 ^ h - h := by
    have hcard_im : (Finset.univ.image (sibLeaf j)).card = h := by
      rw [Finset.card_image_of_injective _ (sibLeaf_injective j), Finset.card_univ, Fintype.card_fin]
    have hcard_sdiff : freeSet.card = 2 ^ h - h := by
      have hunion : freeSet ∪ Finset.univ.image (sibLeaf j) = Finset.univ := by
        dsimp only [freeSet]
        exact Finset.sdiff_union_of_subset (Finset.subset_univ _)
      have hdisj : Disjoint freeSet (Finset.univ.image (sibLeaf j)) :=
        disjoint_sdiff_self_left
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, hcard_im] at hsum
      omega
    rw [Fintype.card_coe, hcard_sdiff]
  rw [Fintype.card_fun, hcard_free, Fintype.card_fin] at hle
  exact hle

/-- Single-step path permutation along leaf `j` at depth `t : Fin h` given cut config `c`:
uses `rowPerm` when `j t = true` and `colPerm` when `j t = false` (`[E-IN14-1]`). -/
noncomputable def stepPerm {h k : Nat} (f : LegalFPart h k) (j : LeafNode h)
    (c : CutConfig h k) (t : Fin h) : Equiv.Perm (Fin k) :=
  (f (pathNode j t)).slicePerm (j t) (c t)

/-- Recursive root-to-leaf permutation product along suffix depths `[d, h)`. -/
noncomputable def ccPermAux {h k : Nat} (f : LegalFPart h k) (j : LeafNode h)
    (c : CutConfig h k) : (r d : Nat) → d + r = h → Equiv.Perm (Fin k)
  | 0, _, _ => 1
  | r + 1, d, hdr =>
      stepPerm f j c ⟨d, by omega⟩ * ccPermAux f j c r (d + 1) (by omega)

/-- Full root-to-leaf permutation induced by `(f, j, c)`. -/
noncomputable def ccPerm {h k : Nat} (f : LegalFPart h k) (j : LeafNode h)
    (c : CutConfig h k) : Equiv.Perm (Fin k) :=
  ccPermAux f j c h 0 (Nat.zero_add h)

/-- Prefix product of `stepPerm` over depths `[0, d)`. -/
noncomputable def ccPermPrefix {h k : Nat} (f : LegalFPart h k) (j : LeafNode h)
    (c : CutConfig h k) : (d : Nat) → d ≤ h → Equiv.Perm (Fin k)
  | 0, _ => 1
  | d + 1, hd =>
      ccPermPrefix f j c d (by omega) * stepPerm f j c ⟨d, hd⟩

/-- Suffix product of `stepPerm` over depths `(i, h)`. -/
noncomputable def ccPermSuffix {h k : Nat} (f : LegalFPart h k) (j : LeafNode h)
    (c : CutConfig h k) (i : Fin h) : Equiv.Perm (Fin k) :=
  ccPermAux f j c (h - (i.1 + 1)) (i.1 + 1) (by omega)

/-- Factorization `ccPerm f j c = ccPermPrefix * stepPerm i * ccPermSuffix i` for any `i : Fin h`. -/
theorem ccPerm_split {h k : Nat} (f : LegalFPart h k) (j : LeafNode h)
    (c : CutConfig h k) (i : Fin h) :
    ccPerm f j c =
      ccPermPrefix f j c i.1 (Nat.le_of_lt i.isLt) *
      stepPerm f j c i *
      ccPermSuffix f j c i := by
  have hgen : ∀ (d : Nat) (hd : d ≤ h) (r : Nat) (hdr : d + r = h),
      ccPerm f j c = ccPermPrefix f j c d hd * ccPermAux f j c r d hdr := by
    intro d
    induction d with
    | zero =>
        intro hd r hdr
        have hr : r = h := by omega
        subst hr
        simp [ccPerm, ccPermPrefix]
    | succ d ih =>
        intro hd r hdr
        have ih_prev := ih (by omega) (r + 1) (by omega)
        rw [ih_prev]
        simp only [ccPermPrefix, ccPermAux, mul_assoc]
  have hsp := hgen i.1 (Nat.le_of_lt i.isLt) (h - i.1) (by omega)
  rw [hsp]
  have hstep : ccPermAux f j c (h - i.1) i.1 (by omega) =
      stepPerm f j c i * ccPermSuffix f j c i := by
    have hrec : h - i.1 = (h - (i.1 + 1)) + 1 := by have := i.isLt; omega
    have haux : ccPermAux f j c (h - i.1) i.1 (by omega) =
        ccPermAux f j c ((h - (i.1 + 1)) + 1) i.1 (by omega) := by
      congr 1
    rw [haux, ccPermAux]
    rfl
  rw [hstep, mul_assoc]

/-- Prefix product `ccPermPrefix` depends only on `c t` for `t.1 < d`. -/
theorem ccPermPrefix_congr_cutConfig {h k : Nat} (f : LegalFPart h k) (j : LeafNode h)
    (c₁ c₂ : CutConfig h k) (d : Nat) (hd : d ≤ h)
    (hagree : ∀ t : Fin h, t.1 < d → c₁ t = c₂ t) :
    ccPermPrefix f j c₁ d hd = ccPermPrefix f j c₂ d hd := by
  induction d with
  | zero => rfl
  | succ d ih =>
      simp only [ccPermPrefix]
      rw [ih (by omega) (fun t ht => hagree t (Nat.lt_succ_of_lt ht))]
      have hst : stepPerm f j c₁ ⟨d, hd⟩ = stepPerm f j c₂ ⟨d, hd⟩ := by
        simp [stepPerm, hagree ⟨d, hd⟩ (Nat.lt_succ_self d)]
      rw [hst]

/-- `ccPermPrefix` is invariant under changing `f` at `pathNode j i` when `d ≤ i.1`. -/
theorem ccPermPrefix_congr_f_lt {h k : Nat} (f₁ f₂ : LegalFPart h k) (j : LeafNode h)
    (c : CutConfig h k) (d : Nat) (hd : d ≤ h)
    (hagree : ∀ t : Fin h, t.1 < d → f₁ (pathNode j t) = f₂ (pathNode j t)) :
    ccPermPrefix f₁ j c d hd = ccPermPrefix f₂ j c d hd := by
  induction d with
  | zero => rfl
  | succ d ih =>
      simp only [ccPermPrefix]
      rw [ih (by omega) (fun t ht => hagree t (Nat.lt_succ_of_lt ht))]
      have hst : stepPerm f₁ j c ⟨d, hd⟩ = stepPerm f₂ j c ⟨d, hd⟩ := by
        simp [stepPerm, hagree ⟨d, hd⟩ (Nat.lt_succ_self d)]
      rw [hst]

/-- `ccPermSuffix` depends only on `f (pathNode j t)` for `i.1 < t.1`. -/
theorem ccPermSuffix_congr_f_gt {h k : Nat} (f₁ f₂ : LegalFPart h k) (j : LeafNode h)
    (c : CutConfig h k) (i : Fin h)
    (hagree : ∀ t : Fin h, i.1 < t.1 → f₁ (pathNode j t) = f₂ (pathNode j t)) :
    ccPermSuffix f₁ j c i = ccPermSuffix f₂ j c i := by
  have hgen : ∀ (r d : Nat) (hdr : d + r = h),
      (∀ t : Fin h, d ≤ t.1 → f₁ (pathNode j t) = f₂ (pathNode j t)) →
      ccPermAux f₁ j c r d hdr = ccPermAux f₂ j c r d hdr := by
    intro r
    induction r with
    | zero => intro _ _ _; rfl
    | succ r ih =>
        intro d hdr hf
        simp only [ccPermAux]
        have hst : stepPerm f₁ j c ⟨d, by omega⟩ = stepPerm f₂ j c ⟨d, by omega⟩ := by
          simp [stepPerm, hf ⟨d, by omega⟩ (le_refl d)]
        rw [hst, ih (d + 1) (by omega) (fun t ht => hf t (Nat.le_of_succ_le ht))]
  exact hgen (h - (i.1 + 1)) (i.1 + 1) (by omega) (fun t ht => hagree t ht)

/-- Path evaluation identity (`evalFT_eq_ccPerm`): for any legal `(f, l)` and leaf `j`,
`evalFT (instOf f l) = ccPerm f j (cutConfig f l j) (l j)`. -/
theorem evalFT_eq_ccPerm {h k : Nat} (f : LegalFPart h k) (l : LeafAssign h k)
    (j : LeafNode h) :
    evalFT (instOf f l) = ccPerm f j (cutConfig f l j) (l j) := by
  have hgen : ∀ (r d : Nat) (hdr : d + r = h),
      evalAux (instOf f l) r d hdr (fun i : Fin d => j ⟨i.1, by omega⟩) =
        ccPermAux f j (cutConfig f l j) r d hdr (l j) := by
    intro r
    induction r with
    | zero =>
        intro d hdr
        subst hdr
        simp only [evalAux, instOf, ccPermAux, Equiv.Perm.one_apply]
    | succ r ih =>
        intro d hdr
        have hg_inst : (instOf f l).gate = fun u => (f u).mat := rfl
        simp only [evalAux, hg_inst, ccPermAux, Equiv.Perm.mul_apply]
        have hL_p : Fin.snoc (α := fun _ => Bool) (fun i : Fin d => j ⟨i.1, by omega⟩) false =
            fun i : Fin (d + 1) =>
              if j ⟨d, by omega⟩ = false then j ⟨i.1, by omega⟩
              else sibPrefix j ⟨d, by omega⟩ i := by
          ext i
          induction i using Fin.lastCases with
          | last =>
              cases hj : j ⟨d, by omega⟩ <;> simp [Fin.snoc, sibPrefix, hj]
          | cast i' => simp [Fin.snoc, sibPrefix]
        have hR_p : Fin.snoc (α := fun _ => Bool) (fun i : Fin d => j ⟨i.1, by omega⟩) true =
            fun i : Fin (d + 1) =>
              if j ⟨d, by omega⟩ = true then j ⟨i.1, by omega⟩
              else sibPrefix j ⟨d, by omega⟩ i := by
          ext i
          induction i using Fin.lastCases with
          | last =>
              cases hj : j ⟨d, by omega⟩ <;> simp [Fin.snoc, sibPrefix, hj]
          | cast i' => simp [Fin.snoc, sibPrefix]
        cases hdir : j ⟨d, by omega⟩
        · have hL_ev : evalAux (instOf f l) r (d + 1) (by omega)
              (Fin.snoc (fun i : Fin d => j ⟨i.1, by omega⟩) false) =
              ccPermAux f j (cutConfig f l j) r (d + 1) (by omega) (l j) := by
            have hsn : Fin.snoc (α := fun _ => Bool) (fun i : Fin d => j ⟨i.1, by omega⟩) false =
                fun i : Fin (d + 1) => j ⟨i.1, by omega⟩ := by
              rw [hL_p]; simp [hdir]
            rw [hsn]
            exact ih (d + 1) (by omega)
          have hR_ev : evalAux (instOf f l) r (d + 1) (by omega)
              (Fin.snoc (fun i : Fin d => j ⟨i.1, by omega⟩) true) =
              cutConfig f l j ⟨d, by omega⟩ := by
            have hsn : Fin.snoc (α := fun _ => Bool) (fun i : Fin d => j ⟨i.1, by omega⟩) true =
                sibPrefix j ⟨d, by omega⟩ := by
              rw [hR_p]; simp [hdir]
            rw [hsn]
            dsimp only [cutConfig]
            have hr_eq : r = h - (d + 1) := by omega
            subst hr_eq
            rfl
          rw [hL_ev, hR_ev]
          change (f (pathNode j ⟨d, by omega⟩)).mat
              (ccPermAux f j (cutConfig f l j) r (d + 1) (by omega) (l j))
              (cutConfig f l j ⟨d, by omega⟩) =
            stepPerm f j (cutConfig f l j) ⟨d, by omega⟩
              (ccPermAux f j (cutConfig f l j) r (d + 1) (by omega) (l j))
          simp [stepPerm, hdir, ConstrainedMatrix.slicePerm]
        · have hL_ev : evalAux (instOf f l) r (d + 1) (by omega)
              (Fin.snoc (fun i : Fin d => j ⟨i.1, by omega⟩) false) =
              cutConfig f l j ⟨d, by omega⟩ := by
            have hsn : Fin.snoc (α := fun _ => Bool) (fun i : Fin d => j ⟨i.1, by omega⟩) false =
                sibPrefix j ⟨d, by omega⟩ := by
              rw [hL_p]; simp [hdir]
            rw [hsn]
            dsimp only [cutConfig]
            have hr_eq : r = h - (d + 1) := by omega
            subst hr_eq
            rfl
          have hR_ev : evalAux (instOf f l) r (d + 1) (by omega)
              (Fin.snoc (fun i : Fin d => j ⟨i.1, by omega⟩) true) =
              ccPermAux f j (cutConfig f l j) r (d + 1) (by omega) (l j) := by
            have hsn : Fin.snoc (α := fun _ => Bool) (fun i : Fin d => j ⟨i.1, by omega⟩) true =
                fun i : Fin (d + 1) => j ⟨i.1, by omega⟩ := by
              rw [hR_p]; simp [hdir]
            rw [hsn]
            exact ih (d + 1) (by omega)
          rw [hL_ev, hR_ev]
          change (f (pathNode j ⟨d, by omega⟩)).mat
              (cutConfig f l j ⟨d, by omega⟩)
              (ccPermAux f j (cutConfig f l j) r (d + 1) (by omega) (l j)) =
            stepPerm f j (cutConfig f l j) ⟨d, by omega⟩
              (ccPermAux f j (cutConfig f l j) r (d + 1) (by omega) (l j))
          simp [stepPerm, hdir, ConstrainedMatrix.slicePerm]
  have h0 : (fun i : Fin 0 => j ⟨i.1, by omega⟩) = Fin.elim0 :=
    funext fun i => Fin.elim0 i
  have hg := hgen h 0 (Nat.zero_add h)
  rw [h0] at hg
  exact hg

/-- Recursive computation of the last leaf-reading state along `B.execTraceFrom I s`, given
existence of at least one leaf-reading state reachable from `s` on `I`. -/
noncomputable def lastLeafStateAux {h k : Nat} (B : TEPDBP h k) (I : FTInstance h k)
    (s : Fin B.numStates)
    (hle : ∃ q ∈ B.execTraceFrom I s, B.isLeafState q = true) : Fin B.numStates :=
  if hnxt : ∃ q ∈ B.execTraceFrom I (B.next s (queryVal I (B.label s))), B.isLeafState q = true
  then
    have _hr : B.rank (B.next s (queryVal I (B.label s))) < B.rank s := by
      by_cases hs : B.isSink s = true
      · rw [B.execTraceFrom_of_sink I hs] at hle
        rcases hle with ⟨_, hm, _⟩
        cases hm
      · exact B.rank_lt s (Bool.eq_false_iff.mpr hs) _
    lastLeafStateAux B I (B.next s (queryVal I (B.label s))) hnxt
  else s
termination_by B.rank s

/-- Prefix choice sequence leading from `s` to `lastLeafStateAux B I s hle`. -/
noncomputable def lastLeafPrefChoices {h k : Nat} (B : TEPDBP h k) (I : FTInstance h k)
    (s : Fin B.numStates)
    (hle : ∃ q ∈ B.execTraceFrom I s, B.isLeafState q = true) : List (Fin k) :=
  if hnxt : ∃ q ∈ B.execTraceFrom I (B.next s (queryVal I (B.label s))), B.isLeafState q = true
  then
    have _hr : B.rank (B.next s (queryVal I (B.label s))) < B.rank s := by
      by_cases hs : B.isSink s = true
      · rw [B.execTraceFrom_of_sink I hs] at hle
        rcases hle with ⟨_, hm, _⟩
        cases hm
      · exact B.rank_lt s (Bool.eq_false_iff.mpr hs) _
    queryVal I (B.label s) ::
      lastLeafPrefChoices B I (B.next s (queryVal I (B.label s))) hnxt
  else []
termination_by B.rank s

/-- Decomposition of `execTraceFrom` and `execChoicesFrom` at `lastLeafStateAux`. -/
theorem lastLeafStateAux_spec {h k : Nat} (B : TEPDBP h k) (I : FTInstance h k)
    (s : Fin B.numStates)
    (hle : ∃ q ∈ B.execTraceFrom I s, B.isLeafState q = true) :
    let q_last := lastLeafStateAux B I s hle
    let vs_pre := lastLeafPrefChoices B I s hle
    B.isLeafState q_last = true ∧
    B.isSink q_last = false ∧
    B.stepTrace s vs_pre = q_last ∧
    (∀ q ∈ B.execTraceFrom I (B.next q_last (queryVal I (B.label q_last))),
      B.isLeafState q = false) ∧
    B.execChoicesFrom I s = vs_pre ++
      queryVal I (B.label q_last) :: B.execChoicesFrom I (B.next q_last (queryVal I (B.label q_last))) := by
  have hs : B.isSink s = false := by
    by_contra hst
    have hst' : B.isSink s = true := Bool.eq_true_of_not_eq_false hst
    rw [B.execTraceFrom_of_sink I hst'] at hle
    rcases hle with ⟨_, hm, _⟩
    cases hm
  by_cases hnxt : ∃ q ∈ B.execTraceFrom I (B.next s (queryVal I (B.label s))), B.isLeafState q = true
  · have _hr : B.rank (B.next s (queryVal I (B.label s))) < B.rank s := B.rank_lt s hs _
    have ih := lastLeafStateAux_spec B I (B.next s (queryVal I (B.label s))) hnxt
    have hl : lastLeafStateAux B I s hle =
        lastLeafStateAux B I (B.next s (queryVal I (B.label s))) hnxt := by
      conv_lhs => unfold lastLeafStateAux
      simp [hnxt]
    have hp : lastLeafPrefChoices B I s hle =
        queryVal I (B.label s) ::
          lastLeafPrefChoices B I (B.next s (queryVal I (B.label s))) hnxt := by
      conv_lhs => unfold lastLeafPrefChoices
      simp [hnxt]
    dsimp only at ih ⊢
    rw [hl, hp]
    refine ⟨ih.1, ih.2.1, ?_, ih.2.2.2.1, ?_⟩
    · simp only [TEPDBP.stepTrace, hs, Bool.false_eq_true, ↓reduceIte]
      exact ih.2.2.1
    · conv_lhs => unfold TEPDBP.execChoicesFrom
      simp only [hs, Bool.false_eq_true, ↓reduceDIte, List.cons_append]
      exact congrArg (queryVal I (B.label s) :: ·) ih.2.2.2.2
  · have hl : lastLeafStateAux B I s hle = s := by
      conv_lhs => unfold lastLeafStateAux
      simp [hnxt]
    have hp : lastLeafPrefChoices B I s hle = [] := by
      conv_lhs => unfold lastLeafPrefChoices
      simp [hnxt]
    dsimp only
    rw [hl, hp]
    have hs_leaf : B.isLeafState s = true := by
      rcases hle with ⟨q, hmem, hql⟩
      rw [B.execTraceFrom_of_not_sink I hs] at hmem
      rcases List.mem_cons.mp hmem with rfl | htail
      · exact hql
      · exfalso
        exact hnxt ⟨q, htail, hql⟩
    have hnone : ∀ q ∈ B.execTraceFrom I (B.next s (queryVal I (B.label s))),
        B.isLeafState q = false := by
      intro q hq
      cases hql : B.isLeafState q
      · rfl
      · exfalso; exact hnxt ⟨q, hq, hql⟩
    refine ⟨hs_leaf, hs, rfl, hnone, ?_⟩
    conv_lhs => unfold TEPDBP.execChoicesFrom
    simp [hs]
termination_by B.rank s

/-- Following any prefix `vs_pre` whose queried labels agree between `I₁` and `I₂` produces
the exact same `execChoicesFrom` prefix and reaches the same state. -/
private theorem execChoicesFrom_prefix_agree {h k : Nat} (B : TEPDBP h k)
    (I₁ I₂ : FTInstance h k) :
    ∀ (vs_pre vs_suf : List (Fin k)) (s : Fin B.numStates),
      B.execChoicesFrom I₁ s = vs_pre ++ vs_suf →
      B.isSink (B.stepTrace s vs_pre) = false →
      (∀ q ∈ (B.traceStatesFrom s vs_pre).dropLast,
        queryVal I₁ (B.label q) = queryVal I₂ (B.label q)) →
      B.execChoicesFrom I₂ s = vs_pre ++ B.execChoicesFrom I₂ (B.stepTrace s vs_pre)
  | [], _, s, _, _, _ => by
      simp [TEPDBP.stepTrace]
  | v :: vs_pre, vs_suf, s, heqc, hns_end, hagree => by
      have hs : B.isSink s = false := by
        by_contra hst
        have hst' : B.isSink s = true := Bool.eq_true_of_not_eq_false hst
        have hnil : B.execChoicesFrom I₁ s = [] := by
          unfold TEPDBP.execChoicesFrom; simp [hst']
        rw [hnil] at heqc
        cases heqc
      have hns_end' : B.isSink (B.stepTrace (B.next s v) vs_pre) = false := by
        simpa [TEPDBP.stepTrace, hs] using hns_end
      have heq_head : queryVal I₁ (B.label s) = v ∧
          B.execChoicesFrom I₁ (B.next s v) = vs_pre ++ vs_suf := by
        conv_lhs at heqc => unfold TEPDBP.execChoicesFrom
        simp only [hs, Bool.false_eq_true, ↓reduceDIte, List.cons_append, List.cons.injEq] at heqc
        rcases heqc with ⟨hv, htl⟩
        refine ⟨hv, ?_⟩
        rw [← hv]
        exact htl
      have hmem_s : s ∈ (B.traceStatesFrom s (v :: vs_pre)).dropLast := by
        simp only [TEPDBP.traceStatesFrom, hs, Bool.false_eq_true, ↓reduceIte]
        cases htr : B.traceStatesFrom (B.next s v) vs_pre with
        | nil =>
            exfalso
            cases vs_pre with
            | nil =>
                simp only [TEPDBP.stepTrace] at hns_end'
                simp [TEPDBP.traceStatesFrom, hns_end'] at htr
            | cons v' vs' =>
                have hns2 : B.isSink (B.next s v) = false := by
                  by_contra hst2
                  have hst2' : B.isSink (B.next s v) = true := Bool.eq_true_of_not_eq_false hst2
                  have hnil : B.execChoicesFrom I₁ (B.next s v) = [] := by
                    unfold TEPDBP.execChoicesFrom; simp [hst2']
                  rw [hnil] at heq_head
                  cases heq_head.2
                simp [TEPDBP.traceStatesFrom, hns2] at htr
        | cons a tl =>
            rw [List.dropLast_cons_of_ne_nil (by simp)]
            exact List.mem_cons_self
      have hq_eq : queryVal I₂ (B.label s) = v :=
        (hagree s hmem_s).symm.trans heq_head.1
      have htail_agree : ∀ q ∈ (B.traceStatesFrom (B.next s v) vs_pre).dropLast,
          queryVal I₁ (B.label q) = queryVal I₂ (B.label q) := by
        intro q hq
        apply hagree
        simp only [TEPDBP.traceStatesFrom, hs, Bool.false_eq_true, ↓reduceIte]
        have hne : B.traceStatesFrom (B.next s v) vs_pre ≠ [] := by
          intro hnil; rw [hnil] at hq; cases hq
        rw [List.dropLast_cons_of_ne_nil hne]
        exact List.mem_cons_of_mem s hq
      have ih := execChoicesFrom_prefix_agree B I₁ I₂ vs_pre vs_suf (B.next s v)
        heq_head.2 hns_end' htail_agree
      conv_lhs => unfold TEPDBP.execChoicesFrom
      simp only [hs, Bool.false_eq_true, ↓reduceDIte, hq_eq, TEPDBP.stepTrace, List.cons_append]
      exact congrArg (v :: ·) ih

/-- Existence of a leaf-reading state on `B.execTraceFrom (instOf f l) B.start` for `2 ≤ k`. -/
theorem exists_leafState_in_exec {h k : Nat} (hk : 2 ≤ k) (B : TEPDBP h k) (hsol : B.SolvesAll)
    (f : LegalFPart h k) (l : LeafAssign h k) :
    ∃ q ∈ B.execTraceFrom (instOf f l) B.start, B.isLeafState q = true := by
  let j₀ : LeafNode h := fun _ => false
  obtain ⟨q, hq_mem, hq_lbl⟩ := (in14_lemma2_mandatory_labels hk B hsol).2 f l j₀
  have hns : B.isSink q = false := B.not_isSink_of_mem_execTraceFrom (instOf f l) hq_mem
  exact ⟨q, hq_mem, by simp [TEPDBP.isLeafState, hns, hq_lbl]⟩

/-- The unique last leaf-reading state reached by `B` on `(f, l)` (`2 ≤ k`, `B.SolvesAll`). -/
noncomputable def lastLeafState {h k : Nat} (hk : 2 ≤ k) (B : TEPDBP h k) (hsol : B.SolvesAll)
    (f : LegalFPart h k) (l : LeafAssign h k) : Fin B.numStates :=
  lastLeafStateAux B (instOf f l) B.start (exists_leafState_in_exec hk B hsol f l)

/-- `lastLeafState` is always a non-sink leaf-reading state. -/
theorem lastLeafState_isLeafState {h k : Nat} (hk : 2 ≤ k) (B : TEPDBP h k) (hsol : B.SolvesAll)
    (f : LegalFPart h k) (l : LeafAssign h k) :
    B.isLeafState (lastLeafState hk B hsol f l) = true :=
  (lastLeafStateAux_spec B (instOf f l) B.start (exists_leafState_in_exec hk B hsol f l)).1

/-- **Last-Leaf Cut-Configuration Equivariance (`Lemma 5` Bridge):**
For any `IsLeafReadOnceTEPDBP B` solving `FT_{h+1}(k)` (`2 ≤ k`), if `(f, l₁)` and `(f, l₂)`
share the same last leaf-reading state `s` (`B.label s = .leaf j`), then their root-to-leaf
permutation products are equal: `ccPerm f j (cutConfig f l₁ j) = ccPerm f j (cutConfig f l₂ j)`. -/
theorem lastLeafState_ccPerm_eq {h k : Nat} (hk : 2 ≤ k) (B : TEPDBP h k)
    (hsol : B.SolvesAll) (hro : IsLeafReadOnceTEPDBP B)
    (f : LegalFPart h k) (l₁ l₂ : LeafAssign h k)
    (s : Fin B.numStates) (j : LeafNode h) (hlbl : B.label s = .leaf j)
    (hs₁ : lastLeafState hk B hsol f l₁ = s)
    (hs₂ : lastLeafState hk B hsol f l₂ = s) :
    ccPerm f j (cutConfig f l₁ j) = ccPerm f j (cutConfig f l₂ j) := by
  have hk1 : 1 ≤ k := by omega
  let l₀ : LeafAssign h k := fun _ => ⟨0, hk1⟩
  have hsingle : ∀ (l : LeafAssign h k) (hs_eq : lastLeafState hk B hsol f l = s) (x : Fin k),
      ccPerm f j (cutConfig f l j) x =
        B.sinkOut (runToSinkFrom B (instOf f l₀) (B.next s x)) := by
    intro l hs_eq x
    let I := instOf f l
    let l' := Function.update l j x
    let I' := instOf f l'
    have hsp := lastLeafStateAux_spec B I B.start (exists_leafState_in_exec hk B hsol f l)
    dsimp only [lastLeafState] at hs_eq
    rw [hs_eq] at hsp
    rcases hsp with ⟨_, hs_ns, hstep, hno_leaf_after, hchoices⟩
    let vs_pre := lastLeafPrefChoices B I B.start (exists_leafState_in_exec hk B hsol f l)
    have hpre_sub : List.Sublist ((B.traceStatesFrom B.start vs_pre).dropLast ++ [s])
        (B.execTraceFrom I B.start) := by
      have hst_not_sink : B.isSink (B.stepTrace B.start vs_pre) = false := by
        rw [hstep]; exact hs_ns
      have happ := B.traceStatesFrom_append_of_not_sink vs_pre [] B.start hst_not_sink
      have htr_pre : B.traceStatesFrom B.start vs_pre =
          (B.traceStatesFrom B.start vs_pre).dropLast ++ [s] := by
        rw [List.append_nil, hstep] at happ
        simpa [TEPDBP.traceStatesFrom, hs_ns] using happ
      rw [← htr_pre, ← B.traceStatesFrom_execChoicesFrom, hchoices]
      have hpref_sub : ∀ (p q : List (Fin k)) (st : Fin B.numStates),
          List.Sublist (B.traceStatesFrom st p) (B.traceStatesFrom st (p ++ q)) := by
        intro p
        induction p with
        | nil =>
            intro q st
            cases hst0 : B.isSink st
            · simp only [TEPDBP.traceStatesFrom, List.nil_append, hst0, Bool.false_eq_true, ↓reduceIte]
              cases q <;> simp [TEPDBP.traceStatesFrom, hst0]
            · simp [TEPDBP.traceStatesFrom, hst0]
        | cons a tl ih =>
            intro q st
            cases hst0 : B.isSink st
            · simp only [List.cons_append, TEPDBP.traceStatesFrom, hst0, Bool.false_eq_true, ↓reduceIte]
              exact List.Sublist.cons_cons _ (ih q (B.next st a))
            · simp [TEPDBP.traceStatesFrom, hst0]
      exact hpref_sub vs_pre
        (queryVal I (B.label s) :: B.execChoicesFrom I (B.next s (queryVal I (B.label s))))
        B.start
    have hpre_no_j : ∀ q ∈ (B.traceStatesFrom B.start vs_pre).dropLast, B.label q ≠ .leaf j := by
      intro q hq heq_lbl
      have hnd_full := hro (B.execChoicesFrom I B.start)
      rw [B.traceStatesFrom_execChoicesFrom] at hnd_full
      have hnd_pre : (((B.traceStatesFrom B.start vs_pre).dropLast ++ [s]).filterMap
          (fun st => leafLabelOpt (B.label st))).Nodup :=
        hnd_full.sublist (List.Sublist.filterMap _ hpre_sub)
      simp only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil, hlbl, leafLabelOpt]
        at hnd_pre
      have hj_in_pre : j ∈ (B.traceStatesFrom B.start vs_pre).dropLast.filterMap
          (fun st => leafLabelOpt (B.label st)) := by
        exact List.mem_filterMap.mpr ⟨q, hq, by simp [heq_lbl, leafLabelOpt]⟩
      rw [List.nodup_append] at hnd_pre
      exact hnd_pre.2.2 j hj_in_pre j (List.mem_cons_self) rfl
    have hpre_agree : ∀ q ∈ (B.traceStatesFrom B.start vs_pre).dropLast,
        queryVal I (B.label q) = queryVal I' (B.label q) := by
      intro q hq
      cases hql : B.label q with
      | internal _ _ _ => rfl
      | leaf j' =>
          have hne : j' ≠ j := fun h => hpre_no_j q hq (by rw [hql, h])
          dsimp only [queryVal, I, I', l', instOf]
          rw [Function.update_of_ne hne]
    have hch' : B.execChoicesFrom I' B.start = vs_pre ++ x :: B.execChoicesFrom I' (B.next s x) := by
      have hex := execChoicesFrom_prefix_agree B I I' vs_pre
        (queryVal I (B.label s) :: B.execChoicesFrom I (B.next s (queryVal I (B.label s))))
        B.start hchoices (by rw [hstep]; exact hs_ns) hpre_agree
      rw [hstep] at hex
      have hsx : B.isSink s = false := hs_ns
      have hx_step : B.execChoicesFrom I' s =
          x :: B.execChoicesFrom I' (B.next s x) := by
        conv_lhs => unfold TEPDBP.execChoicesFrom
        have hqx : queryVal I' (B.label s) = x := by
          dsimp only [queryVal, I', l', instOf]
          rw [hlbl]
          exact Function.update_self j x l
        simp [hsx, hqx]
      rw [hx_step] at hex
      exact hex
    have hall_pre_leaves : ∀ j' : LeafNode h, j' ≠ j →
        ∃ q ∈ (B.traceStatesFrom B.start vs_pre).dropLast, B.label q = .leaf j' := by
      intro j' hj'
      obtain ⟨q, hq_mem, hq_lbl⟩ := (in14_lemma2_mandatory_labels hk B hsol).2 f l j'
      change q ∈ B.execTraceFrom I B.start at hq_mem
      rw [← B.traceStatesFrom_execChoicesFrom, hchoices] at hq_mem
      have hst_ns : B.isSink (B.stepTrace B.start vs_pre) = false := by rw [hstep]; exact hs_ns
      have happ := B.traceStatesFrom_append_of_not_sink vs_pre
        (queryVal I (B.label s) :: B.execChoicesFrom I (B.next s (queryVal I (B.label s))))
        B.start hst_ns
      rw [happ, hstep] at hq_mem
      simp only [TEPDBP.traceStatesFrom, hs_ns, Bool.false_eq_true, ↓reduceIte,
        B.traceStatesFrom_execChoicesFrom] at hq_mem
      rcases List.mem_append.mp hq_mem with hq_pre | hq_tail
      · exact ⟨q, hq_pre, hq_lbl⟩
      · rcases List.mem_cons.mp hq_tail with rfl | hq_after
        · exfalso; exact hj' (NodeLabel.leaf.inj (hq_lbl.symm.trans hlbl))
        · exfalso
          have hnl := hno_leaf_after q hq_after
          have hns_q := B.not_isSink_of_mem_execTraceFrom I hq_after
          simp [TEPDBP.isLeafState, hns_q, hq_lbl] at hnl
    have hno_leaf_I' : ∀ q ∈ B.execTraceFrom I' (B.next s x), B.isLeafState q = false := by
      intro q hq
      cases hql : B.label q with
      | internal _ _ _ => simp [TEPDBP.isLeafState, hql]
      | leaf j' =>
          exfalso
          have htr' : B.execTraceFrom I' B.start =
              (B.traceStatesFrom B.start vs_pre).dropLast ++ s :: B.execTraceFrom I' (B.next s x) := by
            rw [← B.traceStatesFrom_execChoicesFrom, hch']
            have hst_ns : B.isSink (B.stepTrace B.start vs_pre) = false := by rw [hstep]; exact hs_ns
            have happ := B.traceStatesFrom_append_of_not_sink vs_pre
              (x :: B.execChoicesFrom I' (B.next s x)) B.start hst_ns
            rw [happ, hstep]
            simp [TEPDBP.traceStatesFrom, hs_ns, B.traceStatesFrom_execChoicesFrom]
          have hnd_I' := hro (B.execChoicesFrom I' B.start)
          rw [B.traceStatesFrom_execChoicesFrom, htr', List.filterMap_append, List.filterMap_cons,
            hlbl, leafLabelOpt, List.nodup_append] at hnd_I'
          by_cases hjj : j' = j
          · subst hjj
            have hnd_s := hnd_I'.2.1
            simp only [List.nodup_cons] at hnd_s
            exact hnd_s.1 (List.mem_filterMap.mpr ⟨q, hq, by simp [hql, leafLabelOpt]⟩)
          · obtain ⟨q0, hq0_pre, hq0_lbl⟩ := hall_pre_leaves j' hjj
            have h1 : j' ∈ ((B.traceStatesFrom B.start vs_pre).dropLast).filterMap
                (fun st => leafLabelOpt (B.label st)) :=
              List.mem_filterMap.mpr ⟨q0, hq0_pre, by simp [hq0_lbl, leafLabelOpt]⟩
            have h2 : j' ∈ j :: (B.execTraceFrom I' (B.next s x)).filterMap
                (fun st => leafLabelOpt (B.label st)) :=
              List.mem_cons_of_mem j (List.mem_filterMap.mpr ⟨q, hq, by simp [hql, leafLabelOpt]⟩)
            exact hnd_I'.2.2 j' h1 j' h2 rfl
    have hrun_next : runToSinkFrom B I' (B.next s x) = runToSinkFrom B (instOf f l₀) (B.next s x) := by
      refine B.runToSink_congr_execTrace I' (instOf f l₀) (B.next s x) fun q hq => ?_
      have hnl := hno_leaf_I' q hq
      have hns_q := B.not_isSink_of_mem_execTraceFrom I' hq
      cases hql : B.label q with
      | internal _ _ _ => rfl
      | leaf j' => simp [TEPDBP.isLeafState, hns_q, hql] at hnl
    have hrun_full : runToSinkFrom B I' B.start = runToSinkFrom B (instOf f l₀) (B.next s x) := by
      rw [← B.stepTrace_execChoicesFrom I' B.start, hch']
      have happ_step : ∀ (p₁ p₂ : List (Fin k)) (st : Fin B.numStates),
          B.stepTrace st (p₁ ++ p₂) = B.stepTrace (B.stepTrace st p₁) p₂ := by
        intro p₁
        induction p₁ with
        | nil => intro _ _; rfl
        | cons a tl ih =>
            intro p₂ st
            cases hst0 : B.isSink st
            · simp only [List.cons_append, TEPDBP.stepTrace, hst0, Bool.false_eq_true, ↓reduceIte]
              exact ih p₂ (B.next st a)
            · simp only [List.cons_append, TEPDBP.stepTrace, hst0, ↓reduceIte]
              cases p₂ <;> simp [TEPDBP.stepTrace, hst0]
      rw [happ_step, hstep]
      simp only [TEPDBP.stepTrace, hs_ns, Bool.false_eq_true, ↓reduceIte,
        B.stepTrace_execChoicesFrom I' (B.next s x)]
      exact hrun_next
    calc ccPerm f j (cutConfig f l j) x
        = ccPerm f j (cutConfig f l' j) (l' j) := by
            have hl'j : l' j = x := by simp [l']
            rw [hl'j]
            dsimp only [l']
            rw [cutConfig_update_self f l j x]
      _ = evalFT I' := (evalFT_eq_ccPerm f l' j).symm
      _ = B.eval I' := (hsol I').symm
      _ = B.sinkOut (runToSinkFrom B (instOf f l₀) (B.next s x)) := congrArg B.sinkOut hrun_full
  exact Equiv.Perm.ext fun x => (hsingle l₁ hs₁ x).trans (hsingle l₂ hs₂ x).symm

/-! ## Section 2: `Lemma 5`, `Lemma 6`, `Lemma 7`, `Theorem 8`, and `Theorem 9` -/

/-- Set of `f`-parts for which some leaf assignments `(l₁, l₂)` both reach last-leaf state `s`
with cut configurations `c₁` and `c₂`. -/
noncomputable def badFParts {h k : Nat} (hk : 2 ≤ k) (B : TEPDBP h k) (hsol : B.SolvesAll)
    (s : Fin B.numStates) (c₁ c₂ : CutConfig h k) : Finset (LegalFPart h k) :=
  Finset.univ.filter fun f =>
    ∃ (j : LeafNode h) (l₁ l₂ : LeafAssign h k),
      B.label s = .leaf j ∧
      lastLeafState hk B hsol f l₁ = s ∧
      lastLeafState hk B hsol f l₂ = s ∧
      cutConfig f l₁ j = c₁ ∧
      cutConfig f l₂ j = c₂

/-- Elementary `h ≤ 2 ^ h` helper (for `2 ^ h - h + h = 2 ^ h`). -/
theorem nat_le_two_pow : ∀ h : Nat, h ≤ 2 ^ h
  | 0 => by decide
  | h + 1 => by
      have ih := nat_le_two_pow h
      have hp : 1 ≤ 2 ^ h := Nat.one_le_two_pow
      rw [Nat.pow_succ]
      omega

/-- **`Lemma 5` (Uniform Prime Conjugacy Counting Bound, `[E-IN14-1]`, `[E-IN14-2]`):**
For `Nat.Prime k`, any state `s`, and distinct cut configurations `c₁ ≠ c₂ : CutConfig h k` (`1 ≤ h`),
at most `k / k!` fraction of all `LegalFPart h k` lie in `badFParts B s c₁ c₂`:
`Nat.factorial k * (badFParts hk B hsol s c₁ c₂).card ≤ k * Fintype.card (LegalFPart h k)`. -/
theorem in14_lemma5_bad_fpart_card {h k : Nat} (hp : Nat.Prime k) (_hh : 1 ≤ h)
    (B : TEPDBP h k) (hsol : B.SolvesAll) (hro : IsLeafReadOnceTEPDBP B)
    (s : Fin B.numStates) (c₁ c₂ : CutConfig h k) (hc_ne : c₁ ≠ c₂) :
    Nat.factorial k * (badFParts hp.two_le B hsol s c₁ c₂).card ≤
      k * Fintype.card (LegalFPart h k) := by
  let S := badFParts hp.two_le B hsol s c₁ c₂
  by_cases hs_leaf : ∃ j : LeafNode h, B.label s = .leaf j
  · obtain ⟨j, hj⟩ := hs_leaf
    have hex_diff : ∃ i : Fin h, c₁ i ≠ c₂ i := by
      by_contra hall
      push Not at hall
      exact hc_ne (funext hall)
    let diffSet := Finset.univ.filter fun i : Fin h => c₁ i ≠ c₂ i
    have hdiff_ne : diffSet.Nonempty := by
      obtain ⟨i, hi⟩ := hex_diff
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let i₀ : Fin h := diffSet.min' hdiff_ne
    have hi₀_diff : c₁ i₀ ≠ c₂ i₀ := (Finset.mem_filter.mp (Finset.min'_mem diffSet hdiff_ne)).2
    have hi₀_min : ∀ t : Fin h, t.1 < i₀.1 → c₁ t = c₂ t := by
      intro t ht
      by_contra hne
      have hmem : t ∈ diffSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      have hle : i₀ ≤ t := Finset.min'_le diffSet t hmem
      have hle' : i₀.1 ≤ t.1 := hle
      omega
    let u₀ : InternalNode h := pathNode j i₀
    let Rest := { u : InternalNode h // u ≠ u₀ } → ConstrainedMatrix k
    let decomp : LegalFPart h k ≃ Rest × ConstrainedMatrix k :=
      { toFun := fun f => (fun u => f u.1, f u₀)
        invFun := fun pr u => if hu : u = u₀ then pr.2 else pr.1 ⟨u, hu⟩
        left_inv := fun f => by
          funext u
          dsimp only
          split_ifs with hu
          · subst hu; rfl
          · rfl
        right_inv := fun ⟨r, m⟩ => by
          ext u
          · dsimp only
            split_ifs with h
            · exact absurd h u.2
            · rfl
          · dsimp only
            split_ifs with h
            · rfl
            · exact absurd rfl h }
    have hpath_ne : ∀ t : Fin h, t ≠ i₀ → pathNode j t ≠ u₀ := by
      intro t hne heq
      have hf : t = i₀ := Fin.ext (by simpa [pathNode, u₀] using congrArg (fun x => x.1.val) heq)
      exact hne hf
    have hbad_fiber : ∀ r : Rest,
        (Finset.univ.filter fun m : ConstrainedMatrix k =>
          decomp.symm (r, m) ∈ S).card ≤ Nat.factorial (k - 1) * k := by
      intro r
      let fStub : LegalFPart h k := decomp.symm (r, addMatrix hp.pos)
      let R₁ := ccPermSuffix fStub j c₁ i₀
      let R₂ := ccPermSuffix fStub j c₂ i₀
      let δ_star : Equiv.Perm (Fin k) := R₁ * R₂⁻¹
      have hsub : (Finset.univ.filter fun m : ConstrainedMatrix k => decomp.symm (r, m) ∈ S) ⊆
          (Finset.univ.filter fun m : ConstrainedMatrix k =>
            m.slicePerm (j i₀) (c₁ i₀) * δ_star = m.slicePerm (j i₀) (c₂ i₀)) := by
        intro m hm
        have hmS : decomp.symm (r, m) ∈ S := (Finset.mem_filter.mp hm).2
        simp only [S, badFParts, Finset.mem_filter, Finset.mem_univ, true_and] at hmS
        obtain ⟨j', l₁, l₂, hj', hs₁, hs₂, hc₁, hc₂⟩ := hmS
        have hjeq : j = j' := NodeLabel.leaf.inj (hj.symm.trans hj')
        rw [← hjeq] at hc₁ hc₂
        let f := decomp.symm (r, m)
        have hcc := lastLeafState_ccPerm_eq hp.two_le B hsol hro f l₁ l₂ s j hj hs₁ hs₂
        rw [hc₁, hc₂, ccPerm_split f j c₁ i₀, ccPerm_split f j c₂ i₀] at hcc
        have hpre : ccPermPrefix f j c₁ i₀.1 (Nat.le_of_lt i₀.isLt) =
            ccPermPrefix f j c₂ i₀.1 (Nat.le_of_lt i₀.isLt) :=
          ccPermPrefix_congr_cutConfig f j c₁ c₂ i₀.1 (Nat.le_of_lt i₀.isLt) hi₀_min
        rw [hpre] at hcc
        have hcc2 : stepPerm f j c₁ i₀ * ccPermSuffix f j c₁ i₀ =
            stepPerm f j c₂ i₀ * ccPermSuffix f j c₂ i₀ :=
          mul_left_cancel (by simpa only [mul_assoc] using hcc)
        have hsuf₁ : ccPermSuffix f j c₁ i₀ = R₁ :=
          ccPermSuffix_congr_f_gt f fStub j c₁ i₀ fun t ht => by
            have hne : t ≠ i₀ := Fin.ne_of_gt ht
            simp [f, fStub, decomp, hpath_ne t hne]
        have hsuf₂ : ccPermSuffix f j c₂ i₀ = R₂ :=
          ccPermSuffix_congr_f_gt f fStub j c₂ i₀ fun t ht => by
            have hne : t ≠ i₀ := Fin.ne_of_gt ht
            simp [f, fStub, decomp, hpath_ne t hne]
        rw [hsuf₁, hsuf₂] at hcc2
        have hfu : f u₀ = m := by simp [f, decomp]
        have hfu' : f (pathNode j i₀) = m := hfu
        have hst₁ : stepPerm f j c₁ i₀ = m.slicePerm (j i₀) (c₁ i₀) := by
          simp only [stepPerm, hfu']
        have hst₂ : stepPerm f j c₂ i₀ = m.slicePerm (j i₀) (c₂ i₀) := by
          simp only [stepPerm, hfu']
        rw [hst₁, hst₂] at hcc2
        have hmul : m.slicePerm (j i₀) (c₁ i₀) * (R₁ * R₂⁻¹) = m.slicePerm (j i₀) (c₂ i₀) := by
          rw [← mul_assoc, hcc2, mul_assoc, mul_inv_cancel, mul_one]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmul⟩
      exact le_trans (Finset.card_le_card hsub)
        (card_constrainedMatrix_slicePerm_eq_le hp (j i₀) (c₁ i₀) (c₂ i₀) hi₀_diff δ_star)
    have hS_le : S.card ≤ Fintype.card Rest * (Nat.factorial (k - 1) * k) := by
      let T := Finset.univ.sigma fun r : Rest =>
        Finset.univ.filter fun m : ConstrainedMatrix k => decomp.symm (r, m) ∈ S
      have hST : S.card ≤ T.card := by
        refine Finset.card_le_card_of_injOn (fun f => ⟨(decomp f).1, (decomp f).2⟩)
          (fun f hf => ?_) (fun f₁ _ f₂ _ h => ?_)
        · have hfS : f ∈ S := Finset.mem_coe.mp hf
          simp only [Finset.mem_coe, T, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter,
            true_and]
          simpa [decomp.left_inv f] using hfS
        · exact decomp.injective (Prod.ext (congrArg Sigma.fst h) (congrArg Sigma.snd h))
      have hT_card : T.card ≤ Fintype.card Rest * (Nat.factorial (k - 1) * k) := by
        rw [Finset.card_sigma]
        calc ∑ r : Rest, (Finset.univ.filter fun m => decomp.symm (r, m) ∈ S).card
            ≤ ∑ _ : Rest, (Nat.factorial (k - 1) * k) :=
                Finset.sum_le_sum fun r _ => hbad_fiber r
          _ = Fintype.card Rest * (Nat.factorial (k - 1) * k) := by
                simp [Finset.sum_const, smul_eq_mul]
      exact le_trans hST hT_card
    have hcard_legal : Fintype.card (LegalFPart h k) =
        Fintype.card Rest * (Nat.factorial k * Nat.factorial (k - 1)) := by
      rw [Fintype.card_congr decomp, Fintype.card_prod, card_constrainedMatrix hp.pos]
    calc Nat.factorial k * S.card
        ≤ Nat.factorial k * (Fintype.card Rest * (Nat.factorial (k - 1) * k)) :=
            Nat.mul_le_mul_left _ hS_le
      _ = k * (Fintype.card Rest * (Nat.factorial k * Nat.factorial (k - 1))) := by ring
      _ = k * Fintype.card (LegalFPart h k) := by rw [hcard_legal]
  · have hS_empty : S = ∅ := by
      refine Finset.eq_empty_iff_forall_notMem.mpr fun f hf => ?_
      simp only [S, badFParts, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      rcases hf with ⟨j, _, _, hlbl, _⟩
      exact hs_leaf ⟨j, hlbl⟩
    change Nat.factorial k * S.card ≤ _
    rw [hS_empty]
    simp

/-- **`Lemma 6` (Existence of Good `f`-Part `f₀`, `[P2-IN14-HSHIFT]`):**
If `1 ≤ h`, `Nat.Prime k`, `B : TEPDBP h k` solves `FT_{h+1}(k)` with `IsLeafReadOnceTEPDBP B`,
`B.leafStateCount < k ^ h`, and `k ^ (3 * h + 1) < Nat.factorial k` (note `3 * h + 1 = 3 * H - 2`
for `H = h + 1`), then there exists `f₀ : LegalFPart h k` such that at EVERY leaf-reading state
`s` of `B`, all `(f₀, l)` reaching last-leaf state `s` share the same cut configuration. -/
theorem in14_lemma6_good_fpart_exists {h k : Nat} (hh : 1 ≤ h) (hp : Nat.Prime k)
    (B : TEPDBP h k) (hsol : B.SolvesAll) (hro : IsLeafReadOnceTEPDBP B)
    (hlt : B.leafStateCount < k ^ h)
    (hprime_thresh : k ^ (3 * h + 1) < Nat.factorial k) :
    ∃ f₀ : LegalFPart h k, ∀ (s : Fin B.numStates) (j : LeafNode h) (l₁ l₂ : LeafAssign h k),
      B.label s = .leaf j →
      lastLeafState hp.two_le B hsol f₀ l₁ = s →
      lastLeafState hp.two_le B hsol f₀ l₂ = s →
      cutConfig f₀ l₁ j = cutConfig f₀ l₂ j := by
  let S_leaf := Finset.univ.filter fun s : Fin B.numStates => B.isLeafState s = true
  let CC := (Finset.univ : Finset (CutConfig h k))
  let BadAll : Finset (LegalFPart h k) :=
    S_leaf.biUnion fun s =>
      CC.biUnion fun c₁ =>
        (CC.filter fun c₂ => c₁ ≠ c₂).biUnion fun c₂ =>
          badFParts hp.two_le B hsol s c₁ c₂
  have hmul_bound :
      Nat.factorial k * BadAll.card ≤
        (S_leaf.card * k ^ (2 * h + 1)) * Fintype.card (LegalFPart h k) := by
    have hstep1 : Nat.factorial k * BadAll.card ≤
        ∑ s ∈ S_leaf, ∑ c₁ ∈ CC, ∑ c₂ ∈ CC.filter (fun c₂ => c₁ ≠ c₂),
          Nat.factorial k * (badFParts hp.two_le B hsol s c₁ c₂).card := by
      have hbi := Finset.card_biUnion_le (s := S_leaf)
        (t := fun s => CC.biUnion fun c₁ =>
          (CC.filter fun c₂ => c₁ ≠ c₂).biUnion fun c₂ => badFParts hp.two_le B hsol s c₁ c₂)
      have h1 := Nat.mul_le_mul_left (Nat.factorial k) hbi
      rw [Finset.mul_sum] at h1
      refine le_trans h1 (Finset.sum_le_sum fun s _ => ?_)
      have hbi2 := Finset.card_biUnion_le (s := CC)
        (t := fun c₁ => (CC.filter fun c₂ => c₁ ≠ c₂).biUnion fun c₂ =>
          badFParts hp.two_le B hsol s c₁ c₂)
      have h2 := Nat.mul_le_mul_left (Nat.factorial k) hbi2
      rw [Finset.mul_sum] at h2
      refine le_trans h2 (Finset.sum_le_sum fun c₁ _ => ?_)
      have hbi3 := Finset.card_biUnion_le (s := CC.filter fun c₂ => c₁ ≠ c₂)
        (t := fun c₂ => badFParts hp.two_le B hsol s c₁ c₂)
      have h3 := Nat.mul_le_mul_left (Nat.factorial k) hbi3
      rw [Finset.mul_sum] at h3
      exact h3
    have hstep2 :
        (∑ s ∈ S_leaf, ∑ c₁ ∈ CC, ∑ c₂ ∈ CC.filter (fun c₂ => c₁ ≠ c₂),
          Nat.factorial k * (badFParts hp.two_le B hsol s c₁ c₂).card) ≤
        ∑ _ ∈ S_leaf, ∑ _ ∈ CC, ∑ _ ∈ CC, k * Fintype.card (LegalFPart h k) := by
      refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun c₁ _ => ?_
      have hsub := Finset.sum_le_sum (s := CC.filter fun c₂ => c₁ ≠ c₂)
        (fun c₂ hc₂ => in14_lemma5_bad_fpart_card hp hh B hsol hro s c₁ c₂
          (Finset.mem_filter.mp hc₂).2)
      refine le_trans hsub ?_
      exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hcc_card : CC.card = k ^ h := by
      simp [CC, CutConfig, Finset.card_univ, Fintype.card_fin]
    have heval_sum :
        (∑ _ ∈ S_leaf, ∑ _ ∈ CC, ∑ _ ∈ CC, k * Fintype.card (LegalFPart h k)) =
        (S_leaf.card * k ^ (2 * h + 1)) * Fintype.card (LegalFPart h k) := by
      simp only [Finset.sum_const, smul_eq_mul, hcc_card]
      have hexp : k ^ (2 * h + 1) = k ^ h * (k ^ h * k) := by
        rw [Nat.pow_add, Nat.pow_one, show 2 * h = h + h by omega, Nat.pow_add, Nat.mul_assoc]
      calc S_leaf.card * (k ^ h * (k ^ h * (k * Fintype.card (LegalFPart h k))))
          = S_leaf.card * (k ^ h * (k ^ h * k)) * Fintype.card (LegalFPart h k) := by ring
        _ = S_leaf.card * k ^ (2 * h + 1) * Fintype.card (LegalFPart h k) := by rw [← hexp]
    exact le_trans (le_trans hstep1 hstep2) (le_of_eq heval_sum)
  have hpos_legal : 0 < Fintype.card (LegalFPart h k) := by
    have hne : Nonempty (LegalFPart h k) := ⟨fun _ => addMatrix hp.pos⟩
    exact Fintype.card_pos
  have hlt_left : (S_leaf.card * k ^ (2 * h + 1)) * Fintype.card (LegalFPart h k) <
      Nat.factorial k * Fintype.card (LegalFPart h k) := by
    have hpow_mul : k ^ h * k ^ (2 * h + 1) = k ^ (3 * h + 1) := by
      rw [← Nat.pow_add, show h + (2 * h + 1) = 3 * h + 1 by omega]
    have hk_pow_pos : 0 < k ^ (2 * h + 1) := Nat.pow_pos hp.pos
    have h1 : S_leaf.card * k ^ (2 * h + 1) < k ^ (3 * h + 1) := by
      calc S_leaf.card * k ^ (2 * h + 1)
          < k ^ h * k ^ (2 * h + 1) := Nat.mul_lt_mul_of_pos_right hlt hk_pow_pos
        _ = k ^ (3 * h + 1) := hpow_mul
    have h2 : S_leaf.card * k ^ (2 * h + 1) < Nat.factorial k := lt_trans h1 hprime_thresh
    exact Nat.mul_lt_mul_of_pos_right h2 hpos_legal
  have hbad_lt : BadAll.card < Fintype.card (LegalFPart h k) :=
    Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hmul_bound hlt_left)
  obtain ⟨f₀, hf₀⟩ := exists_not_mem_finset_of_card_lt BadAll hbad_lt
  refine ⟨f₀, fun s j l₁ l₂ hlbl hs₁ hs₂ => ?_⟩
  by_contra hne
  apply hf₀
  simp only [BadAll, Finset.mem_biUnion, Finset.mem_filter, CC, Finset.mem_univ, true_and]
  have hs_leaf : s ∈ S_leaf := by
    simp only [S_leaf, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [← hs₁]
    exact lastLeafState_isLeafState hp.two_le B hsol f₀ l₁
  exact ⟨s, hs_leaf, cutConfig f₀ l₁ j, cutConfig f₀ l₂ j, hne,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j, l₁, l₂, hlbl, hs₁, hs₂, rfl, rfl⟩⟩⟩

/-- **`Lemma 7` (Leaf-Reading State Lower Bound for `FT_{h+1}(k)`):**
If `1 ≤ h`, `Nat.Prime k`, `k ^ (3 * h + 1) < Nat.factorial k`, and `B : TEPDBP h k` solves
`FT_{h+1}(k)` with `IsLeafReadOnceTEPDBP B`, then `k ^ h ≤ B.leafStateCount`. -/
theorem in14_lemma7_last_leaf_states_lb {h k : Nat} (hh : 1 ≤ h) (hp : Nat.Prime k)
    (B : TEPDBP h k) (hsol : B.SolvesAll) (hro : IsLeafReadOnceTEPDBP B)
    (hprime_thresh : k ^ (3 * h + 1) < Nat.factorial k) :
    k ^ h ≤ B.leafStateCount := by
  by_contra hlt_not
  have hlt : B.leafStateCount < k ^ h := Nat.lt_of_not_le hlt_not
  obtain ⟨f₀, hf₀⟩ := in14_lemma6_good_fpart_exists hh hp B hsol hro hlt hprime_thresh
  let S_leaf := Finset.univ.filter fun s : Fin B.numStates => B.isLeafState s = true
  have hfib_le : ∀ s ∈ S_leaf,
      (Finset.univ.filter fun l : LeafAssign h k =>
        lastLeafState hp.two_le B hsol f₀ l = s).card ≤ k ^ (2 ^ h - h) := by
    intro s hs
    let fib := Finset.univ.filter fun l : LeafAssign h k => lastLeafState hp.two_le B hsol f₀ l = s
    by_cases hne : fib.Nonempty
    · obtain ⟨l_rep, hl_rep⟩ := hne
      have hs_eq : lastLeafState hp.two_le B hsol f₀ l_rep = s := (Finset.mem_filter.mp hl_rep).2
      have hleaf_s : B.isLeafState s = true := (Finset.mem_filter.mp hs).2
      have hlbl_leaf : ∃ j : LeafNode h, B.label s = .leaf j := by
        cases hlbl : B.label s with
        | leaf j => exact ⟨j, rfl⟩
        | internal _ _ _ => simp [TEPDBP.isLeafState, hlbl] at hleaf_s
      obtain ⟨j, hj⟩ := hlbl_leaf
      have hsub : fib ⊆
          Finset.univ.filter fun l : LeafAssign h k => cutConfig f₀ l j = cutConfig f₀ l_rep j := by
        intro l hl
        have hl_eq : lastLeafState hp.two_le B hsol f₀ l = s := (Finset.mem_filter.mp hl).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf₀ s j l l_rep hj hl_eq hs_eq⟩
      exact le_trans (Finset.card_le_card hsub) (in14_lemma4_cutConfig_card f₀ j _)
    · have heq : fib = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      change fib.card ≤ _
      rw [heq, Finset.card_empty]
      exact Nat.zero_le _
  have hcard_leaf : Fintype.card (LeafAssign h k) = k ^ (2 ^ h) := by
    simp [LeafAssign, Fintype.card_bool, Fintype.card_fin]
  have htotal : k ^ (2 ^ h) ≤ B.leafStateCount * k ^ (2 ^ h - h) := by
    have hfib_sum : (Finset.univ : Finset (LeafAssign h k)).card =
        ∑ s ∈ S_leaf,
          (Finset.univ.filter fun l : LeafAssign h k =>
            lastLeafState hp.two_le B hsol f₀ l = s).card :=
      Finset.card_eq_sum_card_fiberwise (fun l _ => Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lastLeafState_isLeafState hp.two_le B hsol f₀ l⟩))
    calc k ^ (2 ^ h)
        = (Finset.univ : Finset (LeafAssign h k)).card := by rw [Finset.card_univ, hcard_leaf]
      _ = ∑ s ∈ S_leaf,
            (Finset.univ.filter fun l : LeafAssign h k =>
              lastLeafState hp.two_le B hsol f₀ l = s).card := hfib_sum
      _ ≤ ∑ _ ∈ S_leaf, k ^ (2 ^ h - h) := Finset.sum_le_sum hfib_le
      _ = B.leafStateCount * k ^ (2 ^ h - h) := by
            rw [Finset.sum_const, smul_eq_mul]
            rfl
  have hsplit : k ^ (2 ^ h) = k ^ h * k ^ (2 ^ h - h) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' (nat_le_two_pow h)]
  rw [hsplit] at htotal
  have hle_count : k ^ h ≤ B.leafStateCount :=
    Nat.le_of_mul_le_mul_right htotal (Nat.pow_pos hp.pos)
  exact hlt_not hle_count

/-- **`Theorem 8` Base Case (`H = 2`, `FT_2(k)`, all `k ≥ 2`, `[P2-IN14-HSHIFT]`):**
For every `2 ≤ k`, any `TEPDBP 1 k` (read-once or even general!) solving `FT_2(k)` needs at least
`k ^ 2` second-leaf-reading states (by `Lemma 2(1)` on the unique root internal node). -/
theorem in14_theorem8_ro_bp_lb_h2 {k : Nat} (hk : 2 ≤ k) (B : TEPDBP 1 k) (hsol : B.SolvesAll) :
    k ^ 2 ≤ B.secondLeafStateCount ∧ k ^ 2 ≤ B.nonSinkCount := by
  let S_sec := Finset.univ.filter fun s : Fin B.numStates => B.isSecondLeafState s = true
  let u₀ : InternalNode 1 := ⟨Fin.last 0, Fin.elim0⟩
  have hex : ∀ p : Fin k × Fin k, ∃ s : Fin B.numStates,
      B.isSink s = false ∧ B.label s = .internal u₀ p.1 p.2 := fun p =>
    (in14_lemma2_mandatory_labels hk B hsol).1 u₀ p.1 p.2
  let fMap : Fin k × Fin k → Fin B.numStates := fun p => (hex p).choose
  have hcard : k ^ 2 ≤ S_sec.card := by
    have hinj : Set.InjOn fMap (Finset.univ : Finset (Fin k × Fin k)) := by
      rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
      have h1 := (hex (a₁, b₁)).choose_spec.2
      have h2 := (hex (a₂, b₂)).choose_spec.2
      change B.label (fMap (a₁, b₁)) = .internal u₀ a₁ b₁ at h1
      change B.label (fMap (a₂, b₂)) = .internal u₀ a₂ b₂ at h2
      rw [heq, h2] at h1
      injection h1 with _ ha hb
      exact Prod.ext ha.symm hb.symm
    have hmem : ∀ p ∈ (Finset.univ : Finset (Fin k × Fin k)), fMap p ∈ S_sec := by
      intro p _
      have hsp := (hex p).choose_spec
      dsimp only [S_sec, fMap]
      simp [TEPDBP.isSecondLeafState, hsp.1, hsp.2, u₀]
    have hle := Finset.card_le_card_of_injOn fMap (fun p hp => Finset.mem_coe.mpr (hmem p hp)) hinj
    simpa [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq] using hle
  exact ⟨hcard, le_trans hcard B.secondLeafStateCount_le_nonSink.1⟩

/-- **`Theorem 8` Main Height `H ≥ 3` (`[P2-IN14-HSHIFT]`, `[P2-IN14-RO-SCOPE]`):**
For `H = h + 2 ≥ 3` (`1 ≤ h`, `paperHeight (h + 1) = h + 2`), prime `k` satisfying
`k ^ (3 * (h + 2) - 5) < Nat.factorial k` (i.e. `k ^ (3 * h + 1) < k!`), and ANY full
syntactically read-once branching program `IsReadOnceTEPDBP B` (`B : TEPDBP (h + 1) k`) solving
`FT_H(k)`, `B` requires at least `k ^ (h + 2) = k ^ H` second-leaf-reading states (and total
non-sink states). -/
theorem in14_theorem8_ro_bp_lb {h k : Nat} (hh : 1 ≤ h) (hp : Nat.Prime k)
    (hprime_thresh : k ^ (3 * (h + 2) - 5) < Nat.factorial k)
    (B : TEPDBP (h + 1) k) (hsol : B.SolvesAll) (hro : IsReadOnceTEPDBP B) :
    k ^ (h + 2) ≤ B.secondLeafStateCount ∧ k ^ (h + 2) ≤ B.nonSinkCount := by
  have hthresh' : k ^ (3 * h + 1) < Nat.factorial k := by
    have heq : 3 * (h + 2) - 5 = 3 * h + 1 := by omega
    rwa [heq] at hprime_thresh
  obtain ⟨B', hsol', hred, hro'⟩ :=
    in14_lemma3_secondLeaf_reduction hp.pos ⟨0, hp.pos⟩ B hsol
  have hro_sub : IsReadOnceTEPDBP B' := hro' hro
  have hleaf_lb : k ^ h ≤ B'.leafStateCount :=
    in14_lemma7_last_leaf_states_lb hh hp B' hsol' hro_sub.isLeafReadOnce hthresh'
  have hsec : k ^ (h + 2) ≤ B.secondLeafStateCount := by
    have hpow : k ^ (h + 2) = k ^ 2 * k ^ h := by
      rw [← Nat.pow_add, Nat.add_comm 2 h]
    rw [hpow]
    exact le_trans (Nat.mul_le_mul_left (k ^ 2) hleaf_lb) hred
  exact ⟨hsec, le_trans hsec B.secondLeafStateCount_le_nonSink.1⟩

/-- Unified `Theorem 8` across ALL heights `H ≥ 2` (`H = 2` via `Lemma 2(1)` for all `k ≥ 2`;
`H ≥ 3` via `Lemmas 3–7` for primes `k` with `k! > k ^ (3 * H - 5)`). -/
theorem in14_theorem8_all_heights :
    (∀ {k : Nat}, 2 ≤ k → ∀ B : TEPDBP 1 k, B.SolvesAll →
      k ^ paperHeight 1 ≤ B.secondLeafStateCount ∧ k ^ paperHeight 1 ≤ B.nonSinkCount) ∧
    (∀ {h k : Nat}, 1 ≤ h → Nat.Prime k →
      k ^ (3 * paperHeight (h + 1) - 5) < Nat.factorial k →
      ∀ B : TEPDBP (h + 1) k, B.SolvesAll → IsReadOnceTEPDBP B →
        k ^ paperHeight (h + 1) ≤ B.secondLeafStateCount ∧
        k ^ paperHeight (h + 1) ≤ B.nonSinkCount) := by
  refine ⟨fun hk B hsol => ?_, fun {h k} hh hp hth B hsol hro => ?_⟩
  · simpa [paperHeight] using in14_theorem8_ro_bp_lb_h2 hk B hsol
  · have hH : paperHeight (h + 1) = h + 2 := rfl
    rw [hH] at hth ⊢
    exact in14_theorem8_ro_bp_lb hh hp hth B hsol hro

/-- Exact certified prime thresholds for `Theorem 8` at heights `H = 3, 4, 5, 6, 7`
(`k! > k ^ (3 * H - 5)`): `H=3 ⇒ k=7`, `H=4 ⇒ k=11`, `H=5 ⇒ k=17`, `H=6 ⇒ k=19`, `H=7 ⇒ k=23`. -/
theorem in14_theorem8_prime_thresholds :
    (Nat.Prime 7 ∧ 7 ^ (3 * 3 - 5) < Nat.factorial 7) ∧
    (Nat.Prime 11 ∧ 11 ^ (3 * 4 - 5) < Nat.factorial 11) ∧
    (Nat.Prime 17 ∧ 17 ^ (3 * 5 - 5) < Nat.factorial 17) ∧
    (Nat.Prime 19 ∧ 19 ^ (3 * 6 - 5) < Nat.factorial 19) ∧
    (Nat.Prime 23 ∧ 23 ^ (3 * 7 - 5) < Nat.factorial 23) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **`Theorem 9` Packaged General BP Lower Bound (`FT_3(k)` & `FT_2(k)`, `[P2-IN14-K1]`):**
For every `2 ≤ k`:
1. Any general (unrestricted) BP solving `FT_2(k)` needs `≥ k + 1` leaf-reading states.
2. Any general (unrestricted) BP solving `FT_3(k)` needs `≥ k ^ 2 * (k + 1)` second-leaf states
   (hence `≥ k ^ 3 + k ^ 2` total non-sink states), holding in particular for `IsReadOnceTEPDBP`. -/
theorem in14_theorem9_general_bp_lb :
    (∀ {k : Nat}, 2 ≤ k → ∀ B : TEPDBP 1 k, B.SolvesAll → k + 1 ≤ B.leafStateCount) ∧
    (∀ {k : Nat}, 2 ≤ k → ∀ B : TEPDBP 2 k, B.SolvesAll →
      k ^ 2 * (k + 1) ≤ B.secondLeafStateCount ∧ k ^ 3 + k ^ 2 ≤ B.nonSinkCount) ∧
    (∀ {k : Nat}, 2 ≤ k → ∀ B : TEPDBP 2 k, B.SolvesAll → IsReadOnceTEPDBP B →
      k ^ 2 * (k + 1) ≤ B.secondLeafStateCount ∧ k ^ 3 + k ^ 2 ≤ B.nonSinkCount) :=
  ⟨fun hk B hsol => ft2_general_bp_lb hk B hsol,
   fun hk B hsol => in14_theorem9_ft3_general_bp_lb hk B hsol,
   fun hk B hsol _ => in14_theorem9_ft3_general_bp_lb hk B hsol⟩

/-! ## Section 3: Errata Regression Bundle, Catalytic-Space Contrast & Barrier Bridges -/

/-- **Complete Errata & P2 Regression Bundle (`[E-IN14-1..4]`, `[P2-IN14-*]`):**
1. `[P2-IN14-K1]`: `k = 1` admits a trivial `1`-state constant sink BP with `0` non-sink states.
2. `[P2-IN14-HSHIFT]` & `[E-IN14-4]`: `H = 2` holds unconditionally (`2 ≤ k`); `H = 3..7` hold at
   smallest primes `7, 11, 17, 19, 23` using `Lemma 3` (fixing paper's `"Lemma 4"` typo).
3. `[P2-IN14-RO-SCOPE]`: weaker `IsLeafReadOnceTEPDBP` fails to survive `Lemma 3`'s second-leaf
   collapse, demonstrating why full `IsReadOnceTEPDBP` is needed in `Theorem 8`.
4. `[E-IN14-1]` & `[E-IN14-2]`: `ConstrainedMatrix k` obeys BOTH row and column cyclic-shift
   symmetries, and prime `k` is sharp (`k = 4, 6` break `Lemma 5`'s `≤ k` bound). -/
theorem in14_errata_regression_bundle :
    (∀ h : Nat, ∃ B : TEPDBP h 1,
      B.SolvesAll ∧ B.numStates = 1 ∧ B.nonSinkCount = 0 ∧ B.leafStateCount = 0) ∧
    ((∀ {k : Nat}, 2 ≤ k → ∀ B : TEPDBP 1 k, B.SolvesAll → k ^ 2 ≤ B.secondLeafStateCount) ∧
      (Nat.Prime 7 ∧ 7 ^ (3 * 3 - 5) < Nat.factorial 7) ∧
      (Nat.Prime 11 ∧ 11 ^ (3 * 4 - 5) < Nat.factorial 11)) ∧
    (∃ B : TEPDBP 2 2,
      IsLeafReadOnceTEPDBP B ∧ ¬ IsReadOnceTEPDBP B ∧
      let relabel : NodeLabel 2 2 → NodeLabel 1 2 := fun
        | .internal u x y =>
            if hd : u.1.val < 1 then .internal ⟨⟨u.1.val, hd⟩, u.2⟩ x y
            else .leaf (fun t => u.2 ⟨t.1, by have := u.1.isLt; omega⟩)
        | .leaf j => .leaf (Fin.init j)
      ∃ vs : List (Fin 2),
        ¬ (((B.traceStatesFrom B.start vs).map (relabel ∘ B.label)).filterMap leafLabelOpt).Nodup) ∧
    ((∀ {k : Nat} (X : ConstrainedMatrix k) (dir : Bool) (a b : Fin k),
        ∃ d : Fin k, X.slicePerm dir b = addPerm d * X.slicePerm dir a) ∧
      ((4 < (Finset.univ.filter fun π : Equiv.Perm (Fin 4) =>
          π * addPerm ⟨2, by decide⟩ = addPerm ⟨2, by decide⟩ * π).card) ∧
        (6 * Nat.factorial 5 < 48 * Nat.factorial 4))) :=
  ⟨in14_k1_trivial_bp,
   ⟨fun hk B hsol => (in14_theorem8_ro_bp_lb_h2 hk B hsol).1,
     in14_theorem8_prime_thresholds.1, in14_theorem8_prime_thresholds.2.1⟩,
   leafReadOnce_not_preserved_by_lemma3,
   ⟨fun X dir a b => ⟨_, (ConstrainedMatrix.slicePerm_cyclic X dir a b).1⟩,
     composite_lemma5_counterexamples⟩⟩

/-- **Iwama–Nagao BP Lower Bounds vs. Cook–Mertz Catalytic Space (`TreeEvalCatalyticSpace`):**
Pairs the read-once (`Theorem 8`) and general (`Theorem 9`) deterministic branching-program space
lower bounds over `FTInstance h k` with Cook–Mertz reversible catalytic simulation on the exact
canonical `TreeEvalBits 2 h b := I.toTreeEvalBits hk hb` tree (and multi-block waypoint
simulation `catalytic_treeEval_block_simulation`):
- Read-once BPs over `FT_{h+2}(k)` need `≥ k ^ (h + 2)` second-leaf states (and general BPs
  for `FT_3(k)` need `≥ k ^ 2 * (k + 1)`), giving `Ω((h + 2) log k)` register bits in branching
  programs;
- By contrast, Cook–Mertz catalytic evaluation computes every coordinate bit of `I.toTreeEvalBits`
  reversibly over `2 * b + 1` registers in `Fin q` (`q > 2 * b`) while restoring all catalytic
  registers verbatim (`CatComputesAndRestores`), and compresses multi-block TM simulation strictly
  below clean pebbling (`catBitDecompTotalBits < pebbleCleanBits`). -/
theorem in14_vs_catalytic_treeEval_contrast
    {h k b q : Nat} (hk : 2 ≤ k) (hb : k ≤ 2 ^ b)
    (hq : PNP.TreeEvalCatalyticSpace.IsPrimeModulus q) (hDq : 2 * b < q)
    (I : FTInstance h k) (r : Fin b) :
    ((∀ B : TEPDBP 2 k, B.SolvesAll → k ^ 2 * (k + 1) ≤ B.secondLeafStateCount) ∧
      (1 ≤ h → ∀ {p : Nat}, Nat.Prime p →
        p ^ (3 * (h + 2) - 5) < Nat.factorial p →
        ∀ B : TEPDBP (h + 1) p, B.SolvesAll → IsReadOnceTEPDBP B →
          p ^ (h + 2) ≤ B.secondLeafStateCount)) ∧
    (PNP.TreeEvalCatalyticSpace.evalTree (I.toTreeEvalBits (by omega) hb) =
        liftFinPow2 hb (evalFT I) ∧
      let L := PNP.TreeEvalCatalyticSpace.primeFieldLagrange q (2 * b) hq hDq
      PNP.TreeEvalCatalyticSpace.CatComputesAndRestores L.toCatRing
        (PNP.TreeEvalCatalyticSpace.compileCatRoot L
          (PNP.TreeEvalCatalyticSpace.bitTreeCoordToPolyTree L.toCatRing
            (I.toTreeEvalBits (by omega) hb) r))
        (if Nat.testBit (PNP.TreeEvalCatalyticSpace.evalTree (I.toTreeEvalBits (by omega) hb)).val r.val
          then L.one else L.zero)) ∧
    (∀ (p : BinaryMachine.Program) (S k_blk d_blk L_blk q_blk : Nat) (hk_blk : 1 ≤ k_blk)
        (cs : Fin (k_blk ^ d_blk + 1) → BinaryMachine.Config),
        (∀ j, (cs j).1 ≤ p.length) →
        (∀ j, PNP.SATTimeSpaceTradeoff.SpaceBounded S (cs j)) →
        ∀ (hq_blk : PNP.TreeEvalCatalyticSpace.IsPrimeModulus q_blk)
          (hDq_blk : k_blk * PNP.TreeEvalCatalyticSpace.blockSummaryBits p.length S < q_blk),
      let Lr := PNP.TreeEvalCatalyticSpace.primeFieldLagrange q_blk
        (k_blk * PNP.TreeEvalCatalyticSpace.blockSummaryBits p.length S) hq_blk hDq_blk
      let Tb := PNP.TreeEvalCatalyticSpace.blockCheckBitTree p S k_blk d_blk L_blk hk_blk cs
      let prog := PNP.TreeEvalCatalyticSpace.compileCatRoot Lr
        (PNP.TreeEvalCatalyticSpace.bitTreeCoordToPolyTree Lr.toCatRing Tb
          ⟨0, by unfold PNP.TreeEvalCatalyticSpace.blockSummaryBits; omega⟩)
      PNP.TreeEvalCatalyticSpace.CatComputesAndRestores Lr.toCatRing prog
        (if (PNP.TreeEvalCatalyticSpace.evalTree
              (PNP.TreeEvalCatalyticSpace.blockCheckTree p S k_blk d_blk L_blk hk_blk cs)).valid
          then Lr.one else Lr.zero)) := by
  refine ⟨⟨fun B hsol => (in14_theorem9_ft3_general_bp_lb hk B hsol).1,
      fun hh {p} hp hth B hsol hro => (in14_theorem8_ro_bp_lb hh hp hth B hsol hro).1⟩,
    ⟨evalTree_toTreeEvalBits I (by omega) hb,
      PNP.TreeEvalCatalyticSpace.compileBitTreeCoord_computesAndRestores
        hq hDq (I.toTreeEvalBits (by omega) hb) r⟩,
    fun p S k_blk d_blk L_blk q_blk hk_blk cs hpc hsb hq_blk hDq_blk =>
      (PNP.TreeEvalCatalyticSpace.catalytic_treeEval_block_simulation
        p S k_blk d_blk L_blk q_blk hk_blk cs hpc hsb hq_blk hDq_blk).1⟩

/-- **Consistency-Free Barrier Bridges (Algebrization, Natural Proofs, Bounded Arithmetic):**
Connects Iwama–Nagao's concrete branching-program lower bounds directly to the repository's three
non-consistency-assumptive complexity-barrier pillars:
1. Aaronson–Wigderson Algebrization (`algebrization_prevents_p_eq_np_and_p_neq_np`);
2. Razborov–Rudich Natural Proofs (`razborov_rudich_natural_proofs_barrier`);
3. Pich's `VTC⁰` & `VNC¹` KPT Bounded-Arithmetic Unprovability. -/
theorem in14_barrier_separation_bridges :
    ((∀ {k : Nat}, 2 ≤ k → ∀ B : TEPDBP 2 k, B.SolvesAll →
        k ^ 2 * (k + 1) ≤ B.secondLeafStateCount) ∧
      (∀ {h k : Nat}, 1 ≤ h → Nat.Prime k → k ^ (3 * (h + 2) - 5) < Nat.factorial k →
        ∀ B : TEPDBP (h + 1) k, B.SolvesAll → IsReadOnceTEPDBP B →
          k ^ (h + 2) ≤ B.secondLeafStateCount)) ∧
    (((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA (PNP.AlgebrizationBarrier.algExtOracle
          PNP.AlgebrizationBarrier.algFixOracle) L →
        PNP.OracleComplexityClasses.InPA (PNP.AlgebrizationBarrier.algExtOracle
          PNP.AlgebrizationBarrier.algFixOracle) L) ∧
        PNP.OracleComplexityClasses.InPA (PNP.AlgebrizationBarrier.algExtOracle
          PNP.SelfReduciblePSPACE.bstarQBF)
          (PNP.SelfReduciblePSPACE.qbfOracleSatBool PNP.SelfReduciblePSPACE.bstarQBF)) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S))) ∧
    (∀ {cVar xVar wVar : Nat}, cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
      ∀ {nTerm sTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm},
      nTerm.hasStrVar cVar = false → sTerm.hasStrVar cVar = false →
      nTerm.hasStrVar xVar = false → sTerm.hasStrVar xVar = false →
      nTerm.hasStrVar wVar = false → sTerm.hasStrVar wVar = false →
      ∀ (f : PNP.ParisWilkieAC0FregeIndependence.Word → Bool)
        (fBit : PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form),
      fBit.hasStrVar cVar = false → fBit.hasStrVar wVar = false →
      ∀ (ρ : Nat → Nat → Nat) (s : Nat → Nat),
      (∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0) →
      (∀ n, nTerm.eval (ρ n) (fun _ => []) = n) →
      (∀ n, sTerm.eval (ρ n) (fun _ => []) = s n) →
      (∀ n, 1 ≤ s n) →
      (∀ n (x : PNP.ParisWilkieAC0FregeIndependence.Word),
        PNP.ParisWilkieAC0FregeIndependence.satSigmaB0
          (ρ n) (PNP.ParisWilkieAC0FregeIndependence.updateEnv (fun _ => []) xVar x) fBit = f x) →
      PNP.PichVTC0AndVNC1Unprovability.NC1RefutationResistant f s →
      IsEmpty (PNP.VTC0AndVNC1KPTWitnessing.SecondOrderKPTProof .vnc1
        [(cVar, PNP.SecondOrderBoundedArith.circuitEncLenTerm nTerm sTerm)]
        [PNP.SecondOrderBoundedArith.circuitWellFormedForm cVar nTerm sTerm
          (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
        [PNP.VTC0AndVNC1KPTWitnessing.circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit])) := by
  refine ⟨⟨fun hk B hsol => (in14_theorem9_ft3_general_bp_lb hk B hsol).1,
      fun hh hp hth B hsol hro => (in14_theorem8_ro_bp_lb hh hp hth B hsol hro).1⟩,
    ⟨PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np.1,
     fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P⟩,
    fun {cVar xVar wVar} hcx hcw hxw {nTerm sTerm} hc_n hc_s hx_n hx_s hw_n hw_s f fBit
        hfc hfw ρ s hPoly hn hs hpos hf hRes =>
      PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant
        hcx hcw hxw hc_n hc_s hx_n hx_s hw_n hw_s f fBit hfc hfw ρ s hPoly hn hs hpos hf hRes⟩

/-- **Isolated `GrandBarrierSynthesis` Capstone (`[Entailment.Consistent Peano]`):**
The ONLY theorem in the Iwama–Nagao formalization taking `FFL.Entailment.Consistent Peano`:
combines the four-barrier-and-escape-route synthesis (`GrandBarrierSynthesis`), the three classical
barriers (`AlgebrizationBarrier`), and Iwama–Nagao's `Theorem 8` & `Theorem 9` lower bounds on
tree-evaluation branching programs alongside Cook–Mertz reversible catalytic space simulation. -/
theorem in14_grand_barrier_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ {k : Nat}, 2 ≤ k → ∀ B : TEPDBP 2 k, B.SolvesAll →
        k ^ 2 * (k + 1) ≤ B.secondLeafStateCount) ∧
      (∀ {h k : Nat}, 1 ≤ h → Nat.Prime k → k ^ (3 * (h + 2) - 5) < Nat.factorial k →
        ∀ B : TEPDBP (h + 1) k, B.SolvesAll → IsReadOnceTEPDBP B →
          k ^ (h + 2) ≤ B.secondLeafStateCount)) ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊬
      PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
          PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
          PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    (∀ {h k b q : Nat} (hk : 2 ≤ k) (hb : k ≤ 2 ^ b)
        (hq : PNP.TreeEvalCatalyticSpace.IsPrimeModulus q) (hDq : 2 * b < q)
        (I : FTInstance h k) (r : Fin b),
      let L := PNP.TreeEvalCatalyticSpace.primeFieldLagrange q (2 * b) hq hDq
      PNP.TreeEvalCatalyticSpace.CatComputesAndRestores L.toCatRing
        (PNP.TreeEvalCatalyticSpace.compileCatRoot L
          (PNP.TreeEvalCatalyticSpace.bitTreeCoordToPolyTree L.toCatRing
            (I.toTreeEvalBits (by omega) hb) r))
        (if Nat.testBit (PNP.TreeEvalCatalyticSpace.evalTree (I.toTreeEvalBits (by omega) hb)).val r.val
          then L.one else L.zero)) := by
  have hgrand := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  have h3 := PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
  refine ⟨⟨fun hk B hsol => (in14_theorem9_ft3_general_bp_lb hk B hsol).1,
      fun hh hp hth B hsol hro => (in14_theorem8_ro_bp_lb hh hp hth B hsol hro).1⟩,
    hgrand.1.1.2.2.2.2.2.2,
    h3.2.1.1,
    fun hk hb hq hDq I r =>
      PNP.TreeEvalCatalyticSpace.compileBitTreeCoord_computesAndRestores
        hq hDq (I.toTreeEvalBits (by omega) hb) r⟩

end PNP.IwamaNagao14TEPBPLowerBoundTheorem
