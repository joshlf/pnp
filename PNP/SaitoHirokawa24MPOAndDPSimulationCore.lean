/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Huet80AbstractRewritingCore
import PNP.SaitoHirokawa24TermsAndSemLabCore

/-!
# Saito–Hirokawa (FSCD 2024) Module 2: Multiset Path Orders and Dependency Pair Simulation

This module builds the zero-Mathlib multiset-extension, multiset path order (MPO), and dependency
pair (DP) simulation layer of Teppei Saito and Nao Hirokawa, *"Simulating Dependency Pairs by
Semantic Labeling"* (*9th International Conference on Formal Structures for Computation and
Deduction (FSCD 2024)*, LIPIcs Vol. 299, Art. 13, pp. 13:1–13:20,
`doi:10.4230/LIPIcs.FSCD.2024.13`):

1. **Multiset Extensions & Zantema's Semantic Labeling (§2–§3):** Generalized multiset extensions
   `MulRel` (`MulWeak`, `MulStrict`), local composition `mulRel_comp_local`, constructive `Acc`
   well-foundedness `wf_mulStrict`, and **Corollary 9** (`corollary9_zantema_semantic_labeling`).
2. **Multiset Path Orders (§2, Definition 4 & Theorem 5):** Mutually recursive MPO `(mpoGe, mpoGt)`
   via a strictly positive pair-list witness, closure under substitutions and contexts,
   size-inductive transitivity/compatibility `mpo_trans_bool`, direct `Acc` well-foundedness
   `wf_mpoGt` for arbitrary well-founded quasi-precedence pairs, and **Theorem 5**
   (`theorem5_mpo_monotoneReductionPair`).
3. **Dependency Pairs & DP Simulation (§4, Definitions 10, 15, 17; Lemmas 18, 20; Proposition 19;
   Theorems 11, 21; Corollary 13):** Marked signatures `MarkedSym`, `dpRules` / `dpTRS`,
   `A`-induced labeling and precedence, minimalistic relations `precGt` / `precGe`, **Lemma 18**,
   **Proposition 19**, **Lemma 20**, **Theorem 21** (using `decRulesRel` restricted to symbols with
   non-trivial label sets so constructor identity rules are excluded), and full bidirectional
   proofs of **Corollary 13** and **Theorem 11**.
4. **Reusable Order & Arity Helpers:** `natRankOrderPair` (well-founded rank order pairs) and
   `wellArity_app1` / `wellArity_app2` for downstream examples and witness modules.
-/

set_option autoImplicit false

namespace PNP.SaitoHirokawa24MPOAndDPSimulationCore

open PNP.Huet80AbstractRewritingCore
open PNP.SaitoHirokawa24TermsAndSemLabCore

/-! ## Section 1: Multiset Extensions and Corollary 9 -/

/-- Generalized multiset extension of `(Rge, Rgt)` over lists up to permutation (§2).
When `strict = true`, requires the strictly dominating multiset component `xs'` to be non-empty. -/
def MulRel {α : Type} (strict : Bool) (Rge Rgt : α → α → Prop) (xs ys : List α) : Prop :=
  ∃ (ps : List (α × α)) (xs' ys' : List α),
    xs.Perm (ps.map Prod.fst ++ xs') ∧
    ys.Perm (ps.map Prod.snd ++ ys') ∧
    (∀ p ∈ ps, Rge p.1 p.2) ∧
    (∀ y ∈ ys', ∃ x ∈ xs', Rgt x y) ∧
    (strict = true → xs' ≠ [])

/-- Weak multiset extension `X ≳^mul Y`. -/
abbrev MulWeak {α : Type} (Rge Rgt : α → α → Prop) : List α → List α → Prop :=
  MulRel false Rge Rgt

/-- Strict multiset extension `X >^mul Y`. -/
abbrev MulStrict {α : Type} (Rge Rgt : α → α → Prop) : List α → List α → Prop :=
  MulRel true Rge Rgt

/-- `MulRel` is invariant under list permutations on both sides. -/
theorem MulRel.of_perm {α : Type} {b : Bool} {Rge Rgt : α → α → Prop}
    {xs₁ xs₂ ys₁ ys₂ : List α} (hx : xs₁.Perm xs₂) (hy : ys₁.Perm ys₂)
    (h : MulRel b Rge Rgt xs₁ ys₁) : MulRel b Rge Rgt xs₂ ys₂ := by
  rcases h with ⟨ps, xs', ys', h1, h2, h3, h4, h5⟩
  exact ⟨ps, xs', ys', hx.symm.trans h1, hy.symm.trans h2, h3, h4, h5⟩

/-- Monotonicity of `MulRel` in the underlying relations and strictness flag. -/
theorem MulRel.mono {α : Type} {b₁ b₂ : Bool} {Rge₁ Rgt₁ Rge₂ Rgt₂ : α → α → Prop}
    {xs ys : List α}
    (hge : ∀ x y, Rge₁ x y → Rge₂ x y) (hgt : ∀ x y, Rgt₁ x y → Rgt₂ x y)
    (hb : b₂ = true → b₁ = true) (h : MulRel b₁ Rge₁ Rgt₁ xs ys) :
    MulRel b₂ Rge₂ Rgt₂ xs ys := by
  rcases h with ⟨ps, xs', ys', h1, h2, h3, h4, h5⟩
  refine ⟨ps, xs', ys', h1, h2, fun p hp => hge _ _ (h3 p hp), ?_, fun hb2 => h5 (hb hb2)⟩
  intro y hy; rcases h4 y hy with ⟨x, hx, hxy⟩; exact ⟨x, hx, hgt _ _ hxy⟩

/-- Every strict multiset relation implies the corresponding weak one. -/
theorem MulRel.toWeak {α : Type} {b : Bool} {Rge Rgt : α → α → Prop} {xs ys : List α}
    (h : MulRel b Rge Rgt xs ys) : MulWeak Rge Rgt xs ys :=
  h.mono (fun _ _ h => h) (fun _ _ h => h) (fun h => by cases h)

/-- Reflexivity of `MulWeak` on lists whose elements are `Rge`-reflexive. -/
theorem mulWeak_refl {α : Type} {Rge Rgt : α → α → Prop} {xs : List α}
    (hrefl : ∀ x ∈ xs, Rge x x) : MulWeak Rge Rgt xs xs := by
  refine ⟨xs.map (fun x => (x, x)), [], [], ?_, ?_, ?_, (fun _ h => by cases h), (fun h => by cases h)⟩
  · simp [List.map_map, Function.comp_def, List.map_id']
  · simp [List.map_map, Function.comp_def, List.map_id']
  · intro p hp; rw [List.mem_map] at hp; rcases hp with ⟨x, hx, rfl⟩; exact hrefl x hx

/-- Pointwise `ListRel Rge` implies `MulWeak Rge Rgt`. -/
theorem mulWeak_of_listRel {α : Type} {Rge Rgt : α → α → Prop} {xs ys : List α}
    (h : ListRel Rge xs ys) : MulWeak Rge Rgt xs ys := by
  induction h with
  | nil =>
    exact ⟨[], [], [], .refl _, .refl _, (fun _ hm => by cases hm),
      (fun _ hm => by cases hm), (fun hb => by cases hb)⟩
  | cons hr _ ih =>
    rcases ih with ⟨ps, xs', ys', h1, h2, h3, h4, _⟩
    refine ⟨(_, _) :: ps, xs', ys', h1.cons _, h2.cons _, ?_, h4, (fun hb => by cases hb)⟩
    intro p hp; cases hp with | head => exact hr | tail _ hm => exact h3 p hm

/-- Helper permutation `(a ++ b) ++ (c ++ d) ~ (a ++ c) ++ (b ++ d)`. -/
private theorem perm_interchange {α : Type} (a b c d : List α) :
    ((a ++ b) ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := by
  simp only [List.append_assoc]
  refine (List.Perm.refl a).append ?_
  rw [← List.append_assoc b, ← List.append_assoc c]
  exact List.perm_append_comm.append (List.Perm.refl d)

/-- Append compatibility for `MulRel`: combining `b₁` and `b₂` yields `b₁ || b₂`. -/
theorem MulRel.append {α : Type} {b₁ b₂ : Bool} {Rge Rgt : α → α → Prop}
    {xs₁ ys₁ xs₂ ys₂ : List α}
    (h1 : MulRel b₁ Rge Rgt xs₁ ys₁) (h2 : MulRel b₂ Rge Rgt xs₂ ys₂) :
    MulRel (b₁ || b₂) Rge Rgt (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  rcases h1 with ⟨ps₁, xs₁', ys₁', hx1, hy1, hp1, hd1, hb1⟩
  rcases h2 with ⟨ps₂, xs₂', ys₂', hx2, hy2, hp2, hd2, hb2⟩
  refine ⟨ps₁ ++ ps₂, xs₁' ++ xs₂', ys₁' ++ ys₂', ?_, ?_, ?_, ?_, ?_⟩
  · simpa [List.map_append] using (hx1.append hx2).trans (perm_interchange _ _ _ _)
  · simpa [List.map_append] using (hy1.append hy2).trans (perm_interchange _ _ _ _)
  · intro p hp; rw [List.mem_append] at hp; exact hp.elim (hp1 p) (hp2 p)
  · intro y hy; rw [List.mem_append] at hy
    rcases hy with hy1' | hy2'
    · rcases hd1 y hy1' with ⟨x, hx, hxy⟩; exact ⟨x, List.mem_append_left _ hx, hxy⟩
    · rcases hd2 y hy2' with ⟨x, hx, hxy⟩; exact ⟨x, List.mem_append_right _ hx, hxy⟩
  · intro hb hnil
    rw [List.append_eq_nil_iff] at hnil
    cases b₁ <;> cases b₂
    · cases hb
    · exact hb2 rfl hnil.2
    · exact hb1 rfl hnil.1
    · exact hb1 rfl hnil.1

/-- Embedding a `MulRel` comparison inside a surrounding list context `l ++ _ ++ r`. -/
theorem MulRel.append_ctx {α : Type} {b : Bool} {Rge Rgt : α → α → Prop}
    (hrefl : ∀ x, Rge x x) (l r : List α) {xs ys : List α} (h : MulRel b Rge Rgt xs ys) :
    MulRel b Rge Rgt (l ++ xs ++ r) (l ++ ys ++ r) := by
  have h1 := (mulWeak_refl (Rge := Rge) (Rgt := Rgt) (fun x _ => hrefl x) (xs := l)).append h
  have h2 := h1.append (mulWeak_refl (Rge := Rge) (Rgt := Rgt) (fun x _ => hrefl x) (xs := r))
  simpa only [Bool.false_or, Bool.or_false, List.append_assoc] using h2

/-- Singleton weak multiset comparison. -/
theorem mulWeak_singleton {α : Type} {Rge Rgt : α → α → Prop} {x y : α} (h : Rge x y) :
    MulWeak Rge Rgt [x] [y] :=
  ⟨[(x, y)], [], [], .refl _, .refl _,
    (fun p hp => by cases hp with | head => exact h | tail _ hm => cases hm),
    (fun _ hm => by cases hm), (fun hb => by cases hb)⟩

/-- Singleton strict multiset comparison. -/
theorem mulStrict_singleton {α : Type} {Rge Rgt : α → α → Prop} {x y : α} (h : Rgt x y) :
    MulStrict Rge Rgt [x] [y] :=
  ⟨[], [x], [y], .refl _, .refl _, (fun _ hm => by cases hm),
    (fun z hz => by cases hz with | head => exact ⟨x, by simp, h⟩ | tail _ hm => cases hm),
    (fun _ hnil => by cases hnil)⟩

/-- A single element strictly dominating every element of `ys` yields `MulStrict [x] ys`. -/
theorem mulStrict_singleton_list {α : Type} {Rge Rgt : α → α → Prop} {x : α} {ys : List α}
    (h : ∀ y ∈ ys, Rgt x y) : MulStrict Rge Rgt [x] ys :=
  ⟨[], [x], ys, .refl _, .refl _, (fun _ hm => by cases hm),
    (fun y hy => ⟨x, by simp, h y hy⟩), (fun _ hnil => by cases hnil)⟩

/-- Local transitivity and compatibility of `MulRel`, requiring transitivity/compatibility only on
elements actually occurring in `xs`, `ys`, and `zs`. -/
theorem mulRel_comp_local {α : Type} {b₁ b₂ : Bool} {Rge Rgt : α → α → Prop} {xs ys zs : List α}
    (hge_ge : ∀ x ∈ xs, ∀ y ∈ ys, ∀ z ∈ zs, Rge x y → Rge y z → Rge x z)
    (hge_gt : ∀ x ∈ xs, ∀ y ∈ ys, ∀ z ∈ zs, Rge x y → Rgt y z → Rgt x z)
    (hgt_ge : ∀ x ∈ xs, ∀ y ∈ ys, ∀ z ∈ zs, Rgt x y → Rge y z → Rgt x z)
    (hgt_gt : ∀ x ∈ xs, ∀ y ∈ ys, ∀ z ∈ zs, Rgt x y → Rgt y z → Rgt x z)
    (h1 : MulRel b₁ Rge Rgt xs ys) (h2 : MulRel b₂ Rge Rgt ys zs) :
    MulRel (b₁ || b₂) Rge Rgt xs zs := by
  rcases h1 with ⟨ps₁, xs₁', ys₁', hx1, hy1, hp1, hd1, hb1⟩
  rcases h2 with ⟨ps₂, xs₂', ys₂', hy2, hz2, hp2, hd2, hb2⟩
  rcases perm_four_way_split ps₁ ys₁' ps₂ xs₂' (hy1.symm.trans hy2) with
    ⟨ps₁₂, ps₁B, ps₂B, ys₁B, hps1, hps2, hys1, hxs2⟩
  refine ⟨ps₁₂.map (fun t => (t.1, t.2.2)), ps₁B.map Prod.fst ++ xs₁', ps₂B.map Prod.snd ++ ys₂',
    ?_, ?_, ?_, ?_, ?_⟩
  · have hm := (hps1.map Prod.fst).append (List.Perm.refl xs₁')
    rw [List.map_append, List.map_map, List.append_assoc] at hm
    exact hx1.trans (by simpa [List.map_map, Function.comp_def] using hm)
  · have hm := (hps2.map Prod.snd).append (List.Perm.refl ys₂')
    rw [List.map_append, List.map_map, List.append_assoc] at hm
    exact hz2.trans (by simpa [List.map_map, Function.comp_def] using hm)
  · intro p hp; rw [List.mem_map] at hp; rcases hp with ⟨⟨a, b, c⟩, ht, rfl⟩
    have hab_m : (a, b) ∈ ps₁ := hps1.mem_iff.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨_, ht, rfl⟩))
    have hbc_m : (b, c) ∈ ps₂ := hps2.mem_iff.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨_, ht, rfl⟩))
    exact hge_ge a (hx1.mem_iff.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨_, hab_m, rfl⟩)))
      b (hy1.mem_iff.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨_, hab_m, rfl⟩)))
      c (hz2.mem_iff.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨_, hbc_m, rfl⟩))) (hp1 _ hab_m) (hp2 _ hbc_m)
  · intro z hz; rw [List.mem_append] at hz
    rcases hz with hz_ps2B | hz_ys2'
    · rw [List.mem_map] at hz_ps2B; rcases hz_ps2B with ⟨⟨b, c⟩, hbcB, rfl⟩
      have hbc2 : (b, c) ∈ ps₂ := hps2.mem_iff.mpr (List.mem_append_right _ hbcB)
      have hb_ys1 : b ∈ ys₁' := hys1.mem_iff.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨_, hbcB, rfl⟩))
      rcases hd1 b hb_ys1 with ⟨a, ha_xs1, hab⟩
      exact ⟨a, List.mem_append_right _ ha_xs1,
        hgt_ge a (hx1.mem_iff.mpr (List.mem_append_right _ ha_xs1))
          b (hy1.mem_iff.mpr (List.mem_append_right _ hb_ys1))
          c (hz2.mem_iff.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨_, hbc2, rfl⟩))) hab (hp2 _ hbc2)⟩
    · rcases hd2 z hz_ys2' with ⟨b, hb_xs2, hbz⟩
      have hb : b ∈ ys := hy2.mem_iff.mpr (List.mem_append_right _ hb_xs2)
      have hc : z ∈ zs := hz2.mem_iff.mpr (List.mem_append_right _ hz_ys2')
      rcases List.mem_append.mp (hxs2.mem_iff.mp hb_xs2) with hb_ps1B | hb_ys1B
      · rw [List.mem_map] at hb_ps1B; rcases hb_ps1B with ⟨⟨a, b'⟩, habB, rfl⟩
        have hab1 : (a, b') ∈ ps₁ := hps1.mem_iff.mpr (List.mem_append_right _ habB)
        exact ⟨a, List.mem_append_left _ (List.mem_map.mpr ⟨_, habB, rfl⟩),
          hge_gt a (hx1.mem_iff.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨_, hab1, rfl⟩)))
            b' hb z hc (hp1 _ hab1) hbz⟩
      · have hb_ys1 : b ∈ ys₁' := hys1.mem_iff.mpr (List.mem_append_right _ hb_ys1B)
        rcases hd1 b hb_ys1 with ⟨a, ha_xs1, hab⟩
        exact ⟨a, List.mem_append_right _ ha_xs1,
          hgt_gt a (hx1.mem_iff.mpr (List.mem_append_right _ ha_xs1)) b hb z hc hab hbz⟩
  · intro hb hnil; rw [List.append_eq_nil_iff, List.map_eq_nil_iff] at hnil
    rcases hnil with ⟨hps1B, hxs1⟩
    cases b₁ with
    | true => exact hb1 rfl hxs1
    | false =>
      cases b₂ with
      | false => cases hb
      | true =>
        cases hys1B_eq : ys₁B with
        | nil =>
          subst hps1B; subst hys1B_eq
          have hlen := hxs2.length_eq; simp only [List.map_nil, List.append_nil, List.length_nil] at hlen
          exact hb2 rfl (List.eq_nil_of_length_eq_zero hlen)
        | cons y _ =>
          rcases hd1 y (hys1.mem_iff.mpr (List.mem_append_right _ (by simp [hys1B_eq]))) with ⟨_, hx, _⟩
          rw [hxs1] at hx; cases hx

/-- Global composition of `MulRel` over any `OrderPair`. -/
theorem mulRel_comp {α : Type} (O : OrderPair α) {b₁ b₂ : Bool} {xs ys zs : List α}
    (h1 : MulRel b₁ O.ge O.gt xs ys) (h2 : MulRel b₂ O.ge O.gt ys zs) :
    MulRel (b₁ || b₂) O.ge O.gt xs zs :=
  mulRel_comp_local
    (fun _ _ _ _ _ _ h1 h2 => O.ge_trans h1 h2)
    (fun _ _ _ _ _ _ h1 h2 => O.ge_gt_trans h1 h2)
    (fun _ _ _ _ _ _ h1 h2 => O.gt_ge_trans h1 h2)
    (fun _ _ _ _ _ _ h1 h2 => O.gt_trans h1 h2) h1 h2

/-- Splitting a list into two permutation parts according to a pointwise disjunction. -/
private theorem split_perm_or {α : Type} {P Q : α → Prop} (ys : List α)
    (h : ∀ y ∈ ys, P y ∨ Q y) :
    ∃ ysA ysB, ys.Perm (ysA ++ ysB) ∧ (∀ y ∈ ysA, P y) ∧ (∀ y ∈ ysB, Q y) := by
  induction ys with
  | nil => exact ⟨[], [], .refl _, (fun _ hm => by cases hm), (fun _ hm => by cases hm)⟩
  | cons y ys ih =>
    rcases ih (fun z hz => h z (by simp [hz])) with ⟨ysA, ysB, hperm, hA, hB⟩
    rcases h y (by simp) with hy | hy
    · refine ⟨y :: ysA, ysB, hperm.cons y, fun z hz => ?_, hB⟩
      cases hz with | head => exact hy | tail _ hm => exact hA z hm
    · refine ⟨ysA, y :: ysB, (hperm.cons y).trans List.perm_middle.symm, hA, fun z hz => ?_⟩
      cases hz with | head => exact hy | tail _ hm => exact hB z hm

/-- Constructive `Acc` well-foundedness of `MulStrict O.ge O.gt` for every well-founded order pair
`O` (§2, Thiemann–Allais–Nagele generalized multiset order). -/
theorem wf_mulStrict {α : Type} (O : OrderPair α) (hWF : O.WellFounded) :
    WellFounded (fun ys xs : List α => MulStrict O.ge O.gt xs ys) := by
  let AccM : List α → Prop := Acc (fun ys xs => MulStrict O.ge O.gt xs ys)
  have hAcc_perm : ∀ {xs ys}, xs.Perm ys → AccM xs → AccM ys := fun hperm hacc =>
    Acc.intro _ (fun zs hzs => hacc.inv (hzs.of_perm hperm.symm (.refl _)))
  have hAcc_weak : ∀ {xs ys}, MulWeak O.ge O.gt xs ys → AccM xs → AccM ys := fun hweak hacc =>
    Acc.intro _ (fun zs hzs => hacc.inv (by simpa using mulRel_comp O hweak hzs))
  have hAcc_nil : AccM [] := Acc.intro [] (fun _ ⟨_, _, _, hperm, _, _, _, hne⟩ =>
    False.elim (ne_nil_of_perm_append_right hperm (hne rfl) rfl))
  have hGood : ∀ a : α, ∀ xs, AccM xs → ∀ a', O.ge a a' → AccM (a' :: xs) := by
    intro a
    refine WellFounded.induction
      (C := fun a => ∀ xs, AccM xs → ∀ a', O.ge a a' → AccM (a' :: xs)) hWF a ?_
    intro a ih_a xs hxs
    induction hxs with
    | intro xs hacc_xs ih_xs =>
      intro a' ha'
      refine Acc.intro (a' :: xs) (fun ys hstep => ?_)
      rcases hstep with ⟨ps, xs', ys', hperm_x, hperm_y, hps, hdom, hne⟩
      have ha'_mem : a' ∈ ps.map Prod.fst ++ xs' := hperm_x.mem_iff.mp (by simp)
      rw [List.mem_append] at ha'_mem
      rcases ha'_mem with ha'_ps | ha'_xs'
      · rw [List.mem_map] at ha'_ps; rcases ha'_ps with ⟨⟨a'', b'⟩, hp_mem, ha_eq⟩
        dsimp at ha_eq; subst ha_eq
        rcases perm_cons_of_mem hp_mem with ⟨ps₁, hps_perm⟩
        have hxs_perm : xs.Perm (ps₁.map Prod.fst ++ xs') :=
          (hperm_x.trans (by simpa using (hps_perm.map Prod.fst).append (List.Perm.refl xs'))).cons_inv
        have hys_p : (ps.map Prod.snd ++ ys').Perm (b' :: (ps₁.map Prod.snd ++ ys')) := by
          simpa using (hps_perm.map Prod.snd).append (List.Perm.refl ys')
        have hys_perm : (b' :: (ps₁.map Prod.snd ++ ys')).Perm ys := hys_p.symm.trans hperm_y.symm
        have hstep_xs : MulStrict O.ge O.gt xs (ps₁.map Prod.snd ++ ys') :=
          ⟨ps₁, xs', ys', hxs_perm, .refl _,
            fun p hp => hps p (hps_perm.mem_iff.mpr (by simp [hp])), hdom, hne⟩
        exact hAcc_perm hys_perm
          (ih_xs (ps₁.map Prod.snd ++ ys') hstep_xs b' (O.ge_trans ha' (hps _ hp_mem)))
      · rcases perm_cons_of_mem ha'_xs' with ⟨xs₁', hxs'_perm⟩
        have hxs_perm : xs.Perm (ps.map Prod.fst ++ xs₁') :=
          (hperm_x.trans (((List.Perm.refl _).append hxs'_perm).trans List.perm_middle)).cons_inv
        have hdom_or : ∀ y ∈ ys', O.gt a' y ∨ ∃ x ∈ xs₁', O.gt x y := by
          intro y hy; rcases hdom y hy with ⟨x, hx, hxy⟩
          cases hxs'_perm.mem_iff.mp hx with
          | head => exact Or.inl hxy
          | tail _ hm => exact Or.inr ⟨x, hm, hxy⟩
        rcases split_perm_or ys' hdom_or with ⟨ysA, ysB, hys'_perm, hA, hB⟩
        let zs := ps.map Prod.snd ++ ysB
        have hAcc_zs : AccM zs := hAcc_weak
          ⟨ps, xs₁', ysB, hxs_perm, .refl _, hps, hB, (fun hb => by cases hb)⟩ (Acc.intro xs hacc_xs)
        have hAcc_app : ∀ ws, (∀ w ∈ ws, O.gt a w) → AccM (ws ++ zs) := by
          intro ws; induction ws with
          | nil => intro _; exact hAcc_zs
          | cons w ws ihw =>
            intro hw; exact ih_a w (hw w (by simp)) (ws ++ zs)
              (ihw (fun u hu => hw u (by simp [hu]))) w (O.ge_refl w)
        have hswap : (ysA ++ (ps.map Prod.snd ++ ysB)).Perm (ps.map Prod.snd ++ (ysA ++ ysB)) := by
          rw [← List.append_assoc, ← List.append_assoc]
          exact List.perm_append_comm.append (List.Perm.refl ysB)
        have hys_perm : (ysA ++ zs).Perm ys :=
          (hswap.trans ((List.Perm.refl _).append hys'_perm.symm)).trans hperm_y.symm
        exact hAcc_perm hys_perm (hAcc_app ysA (fun w hw => O.ge_gt_trans ha' (hA w hw)))
  refine ⟨fun xs => ?_⟩
  induction xs with
  | nil => exact hAcc_nil
  | cons x xs ih => exact hGood x xs ih x (O.ge_refl x)

/-- Multiset order pair `(MulWeak O.ge O.gt, MulStrict O.ge O.gt)` for a well-founded order pair. -/
def mulOrderPairOfWF {α : Type} (O : OrderPair α) (hWF : O.WellFounded) : OrderPair (List α) where
  ge := MulWeak O.ge O.gt
  gt := MulStrict O.ge O.gt
  ge_refl := fun _ => mulWeak_refl (fun x _ => O.ge_refl x)
  ge_trans := fun h1 h2 => by simpa using mulRel_comp O h1 h2
  gt_irrefl := fun xs => WellFounded.induction
    (C := fun a => ¬ MulStrict O.ge O.gt a a) (wf_mulStrict O hWF) xs (fun a ih haa => ih a haa haa)
  gt_trans := fun h1 h2 => by simpa using mulRel_comp O h1 h2
  ge_gt_trans := fun h1 h2 => by simpa using mulRel_comp O h1 h2
  gt_ge_trans := fun h1 h2 => by simpa using mulRel_comp O h1 h2

/-- Multiset of all function-symbol labels occurring in a labeled term. -/
def termLabels {F V A : Type} {alg : OrderedAlgebra F A} {L : Labeling alg} :
    Term (LabSym L) V → List A
  | .var _ => []
  | .app ls ts => ls.label :: ts.flatMap termLabels

/-- Simplification equation for `termLabels` on variables. -/
@[simp] theorem termLabels_var {F V A : Type} {alg : OrderedAlgebra F A} {L : Labeling alg} (x : V) :
    termLabels (L := L) (.var x) = [] := by simp [termLabels]

/-- Simplification equation for `termLabels` on applications. -/
@[simp] theorem termLabels_app {F V A : Type} {alg : OrderedAlgebra F A} {L : Labeling alg}
    (ls : LabSym L) (ts : List (Term (LabSym L) V)) :
    termLabels (.app ls ts) = ls.label :: ts.flatMap termLabels := by simp [termLabels]

/-- Context monotonicity of `MulStrict` under `termLabels`. -/
theorem termLabels_ctx_mulStrict {F V A : Type} {alg : OrderedAlgebra F A} {L : Labeling alg}
    (c : Ctx (LabSym L) V) {s t : Term (LabSym L) V}
    (h : MulStrict alg.ord.ge alg.ord.gt (termLabels s) (termLabels t)) :
    MulStrict alg.ord.ge alg.ord.gt (termLabels (c.fill s)) (termLabels (c.fill t)) := by
  induction c with
  | hole => exact h
  | app ls l c' r ih =>
    simp only [Ctx.fill, termLabels_app, List.flatMap_append, List.flatMap_cons]
    have h1 := MulRel.append_ctx alg.ord.ge_refl (ls.label :: l.flatMap termLabels)
      (r.flatMap termLabels) ih
    simpa [List.append_assoc] using h1

/-- Every strict decreasing-rule step strictly decreases `termLabels` in `MulStrict`. -/
theorem decRulesRel_gt_terminating {F A : Type} {ar : F → Nat} (alg : OrderedAlgebra F A)
    (hWF : alg.ord.WellFounded) (L : Labeling alg) :
    TerminatingWF (labArity ar) (decRulesRel ar L alg.ord.gt) := by
  refine Subrelation.wf
    (r := InvImage (fun ys xs => MulStrict alg.ord.ge alg.ord.gt xs ys) termLabels)
    (fun {t s} h => ?_) (InvImage.wf termLabels (wf_mulStrict alg.ord hWF))
  rcases h with ⟨_, ⟨rl, c, σ, ⟨f, a, b, ha, hb, _, hgt, rfl⟩, rfl, rfl⟩⟩
  apply termLabels_ctx_mulStrict
  simp only [Term.subst_app, termLabels_app]
  have h1 := MulRel.append_ctx alg.ord.ge_refl []
    (((varTermList (ar f)).map (Term.subst σ)).flatMap termLabels)
    (mulStrict_singleton (Rge := alg.ord.ge) hgt)
  simpa using h1

/-- Well-arity relative termination with respect to `trsEmpty` equals ordinary termination. -/
theorem relTerminatingWF_empty_iff {F V : Type} (ar : F → Nat) (R : TRS F V) :
    RelTerminatingWF ar R trsEmpty ↔ TerminatingWF ar R := by
  have heq : ∀ x y : Term F V, RelStepWF ar R trsEmpty x y ↔ StepWF ar R x y := by
    intro x y
    have hstar : ∀ {a b : Term F V}, RedStar (StepWF ar trsEmpty) a b → a = b := by
      intro a b h; induction h with
      | refl => rfl
      | tail _ hstep _ => rcases hstep with ⟨_, ⟨_, _, _, hfalse, _, _⟩⟩; exact False.elim hfalse
    constructor
    · rintro ⟨x', y', h1, h2, h3⟩; rw [hstar h1, ← hstar h3]; exact h2
    · intro h; exact ⟨x, y, RedStar.refl x, h, RedStar.refl y⟩
  exact ⟨fun h => Subrelation.wf (fun hxy => (heq _ _).mpr hxy) h,
         fun h => Subrelation.wf (fun hxy => (heq _ _).mp hxy) h⟩

/-- **Corollary 9 (Saito–Hirokawa 2024, §3; Zantema 1995, Theorem 8):**
For a valid well-arity TRS `R`, weakly monotone well-founded partial-order algebra `(A, ≥, >)`,
`R ⊆ ≥_A`, and weakly monotone `L`, `R` is terminating iff `R_lab ∪ Dec'(>)` is terminating. -/
theorem corollary9_zantema_semantic_labeling {F A : Type} {ar : F → Nat}
    (alg : OrderedAlgebra F A) (hWF : alg.ord.WellFounded)
    (hPO : ∀ a b, alg.ord.ge a b ↔ a = b ∨ alg.ord.gt a b)
    (L : Labeling alg) {R : TRS F Nat}
    (hRval : R.IsValid) (hRwar : R.WellArity ar) (hR : TRSOrients R (algGe alg)) :
    TerminatingWF ar R ↔
      TerminatingWF (labArity ar) (trsUnion (labelTRS alg L R) (decRulesRel ar L alg.ord.gt)) := by
  have h7 := theorem7_geser_semantic_labeling alg L hRval hRwar (S := trsEmpty)
    (fun _ h => False.elim h) (fun _ h => False.elim h) hR (fun _ h => False.elim h)
  rw [relTerminatingWF_empty_iff] at h7
  have hStarEq : ∀ u v : Term (LabSym L) Nat,
      RedStar (StepWF (labArity ar) (trsUnion (labelTRS alg L trsEmpty) (decRulesRel ar L alg.ord.ge))) u v ↔
      RedStar (StepWF (labArity ar) (decRulesRel ar L alg.ord.gt)) u v := by
    intro u v; constructor
    · intro h; induction h with
      | refl => exact RedStar.refl _
      | tail _ hstep ih =>
        rcases hstep with ⟨hwf, ⟨rl, c, σ, ⟨_, _, hf, _⟩ | ⟨f, a, b, ha, hb, hnt, hge, rfl⟩, rfl, rfl⟩⟩
        · exact False.elim hf
        · rcases (hPO a b).mp hge with rfl | hgt
          · exact ih
          · exact RedStar.tail ih ⟨hwf, ⟨_, c, σ, ⟨f, a, b, ha, hb, hnt, hgt, rfl⟩, rfl, rfl⟩⟩
    · intro h; refine RedStar.mono (fun x y hs => ?_) h
      rcases hs with ⟨hwf, ⟨_, c, σ, ⟨f, a, b, ha, hb, hnt, hgt, rfl⟩, rfl, rfl⟩⟩
      exact ⟨hwf, ⟨_, c, σ, Or.inr ⟨f, a, b, ha, hb, hnt, (hPO a b).mpr (Or.inr hgt), rfl⟩, rfl, rfl⟩⟩
  have hRelEq : RelTerminatingWF (labArity ar) (labelTRS alg L R)
      (trsUnion (labelTRS alg L trsEmpty) (decRulesRel ar L alg.ord.ge)) ↔
      RelTerminatingWF (labArity ar) (labelTRS alg L R) (decRulesRel ar L alg.ord.gt) :=
    ⟨fun h => Subrelation.wf (fun ⟨u', v', h1, h2, h3⟩ =>
        ⟨u', v', (hStarEq _ _).mpr h1, h2, (hStarEq _ _).mpr h3⟩) h,
     fun h => Subrelation.wf (fun ⟨u', v', h1, h2, h3⟩ =>
        ⟨u', v', (hStarEq _ _).mp h1, h2, (hStarEq _ _).mp h3⟩) h⟩
  have hUnionEq : ∀ u v : Term (LabSym L) Nat,
      StepWF (labArity ar) (trsUnion (labelTRS alg L R) (decRulesRel ar L alg.ord.gt)) u v ↔
      (StepWF (labArity ar) (labelTRS alg L R) u v ∨ StepWF (labArity ar) (decRulesRel ar L alg.ord.gt) u v) := by
    intro u v; constructor
    · rintro ⟨hwf, ⟨rl, c, σ, hr | hd, rfl, rfl⟩⟩
      · exact Or.inl ⟨hwf, ⟨rl, c, σ, hr, rfl, rfl⟩⟩
      · exact Or.inr ⟨hwf, ⟨rl, c, σ, hd, rfl, rfl⟩⟩
    · rintro (⟨hwf, ⟨rl, c, σ, hr, rfl, rfl⟩⟩ | ⟨hwf, ⟨rl, c, σ, hd, rfl, rfl⟩⟩)
      · exact ⟨hwf, ⟨rl, c, σ, Or.inl hr, rfl, rfl⟩⟩
      · exact ⟨hwf, ⟨rl, c, σ, Or.inr hd, rfl, rfl⟩⟩
  have hStepUnion : TerminatingWF (labArity ar) (trsUnion (labelTRS alg L R) (decRulesRel ar L alg.ord.gt)) ↔
      Noetherian (fun u v => StepWF (labArity ar) (labelTRS alg L R) u v ∨
        StepWF (labArity ar) (decRulesRel ar L alg.ord.gt) u v) :=
    ⟨fun h => Subrelation.wf (fun hxy => (hUnionEq _ _).mpr hxy) h,
     fun h => Subrelation.wf (fun hxy => (hUnionEq _ _).mp hxy) h⟩
  rw [h7, hRelEq, hStepUnion, noetherian_union_iff]
  exact ⟨fun h => ⟨h, decRulesRel_gt_terminating alg hWF L⟩, fun h => h.1⟩

/-! ## Section 2: Multiset Path Orders (Definition 4 and Theorem 5) -/

/-- Mutually recursive Multiset Path Order (MPO) induced by a precedence pair `P : OrderPair F`
(§2, Definition 4): `Mpo P false` is `≿_mpo` and `Mpo P true` is `≻_mpo`. The multiset comparison
in `mulEq` uses an explicit pair list `ds` to preserve strict positivity in Lean 4's kernel. -/
inductive Mpo {F V : Type} (P : OrderPair F) : Bool → Term F V → Term F V → Prop where
  | varRefl (x : V) : Mpo P false (.var x) (.var x)
  | subterm {b : Bool} {f : F} {ss : List (Term F V)} {s t : Term F V} :
      s ∈ ss → Mpo P false s t → Mpo P b (.app f ss) t
  | precGt {b : Bool} {f g : F} {ss ts : List (Term F V)} :
      P.gt f g → (∀ t ∈ ts, Mpo P true (.app f ss) t) → Mpo P b (.app f ss) (.app g ts)
  | mulEq {b : Bool} {f g : F} {ss ts : List (Term F V)}
      (ps ds : List (Term F V × Term F V)) (ss' : List (Term F V)) :
      P.ge f g →
      ss.Perm (ps.map Prod.fst ++ ss') →
      ts.Perm (ps.map Prod.snd ++ ds.map Prod.snd) →
      (∀ p ∈ ps, Mpo P false p.1 p.2) →
      (∀ q ∈ ds, q.1 ∈ ss') →
      (∀ q ∈ ds, Mpo P true q.1 q.2) →
      (b = true → ss' ≠ []) →
      Mpo P b (.app f ss) (.app g ts)

/-- Weak Multiset Path Order `s ≿_mpo t`. -/
abbrev mpoGe {F V : Type} (P : OrderPair F) : Term F V → Term F V → Prop := Mpo P false

/-- Strict Multiset Path Order `s ≻_mpo t`. -/
abbrev mpoGt {F V : Type} (P : OrderPair F) : Term F V → Term F V → Prop := Mpo P true

/-- Weakening `Mpo P b s t` to `Mpo P false s t`. -/
theorem Mpo.toWeak {F V : Type} {P : OrderPair F} {b : Bool} {s t : Term F V}
    (h : Mpo P b s t) : Mpo P false s t := by
  cases h with
  | varRefl x => exact .varRefl x
  | subterm hm hs => exact .subterm hm hs
  | precGt hfg hts => exact .precGt hfg hts
  | mulEq ps ds ss' hfg hss hts hps hdm hdg _ =>
    exact .mulEq ps ds ss' hfg hss hts hps hdm hdg (fun hb => by cases hb)

/-- Lifting a strict `Mpo P true s t` to any strictness flag `b`. -/
theorem Mpo.of_true {F V : Type} {P : OrderPair F} {b : Bool} {s t : Term F V}
    (h : Mpo P true s t) : Mpo P b s t := by
  cases b with | false => exact h.toWeak | true => exact h

/-- Constructing `Mpo.mulEq` directly from a `MulRel` multiset comparison. -/
theorem Mpo.of_mulRel {F V : Type} {P : OrderPair F} {b : Bool} {f g : F}
    {ss ts : List (Term F V)} (hfg : P.ge f g)
    (hmul : MulRel b (mpoGe P) (mpoGt P) ss ts) : Mpo P b (.app f ss) (.app g ts) := by
  rcases hmul with ⟨ps, ss', ts', hss, hts, hps, hdom, hb⟩
  rcases exists_pairList_of_forall_exists
      (P := fun x y => x ∈ ss' ∧ Mpo P true x y) hdom with ⟨ds, hds_map, hds⟩
  exact .mulEq ps ds ss' hfg hss (hds_map ▸ hts) hps (fun q hq => (hds q hq).1)
    (fun q hq => (hds q hq).2) hb

/-- Extracting `MulRel` from `Mpo.mulEq` data. -/
theorem mulRel_of_mulEq_data {F V : Type} {P : OrderPair F} {b : Bool}
    {ss ts : List (Term F V)} {ps ds : List (Term F V × Term F V)} {ss' : List (Term F V)}
    (hss : ss.Perm (ps.map Prod.fst ++ ss'))
    (hts : ts.Perm (ps.map Prod.snd ++ ds.map Prod.snd))
    (hps : ∀ p ∈ ps, Mpo P false p.1 p.2)
    (hdm : ∀ q ∈ ds, q.1 ∈ ss') (hdg : ∀ q ∈ ds, Mpo P true q.1 q.2)
    (hb : b = true → ss' ≠ []) : MulRel b (mpoGe P) (mpoGt P) ss ts :=
  ⟨ps, ss', ds.map Prod.snd, hss, hts, hps, fun y hy => by
    rw [List.mem_map] at hy; rcases hy with ⟨q, hq, rfl⟩; exact ⟨q.1, hdm q hq, hdg q hq⟩, hb⟩

/-- Reflexivity of `mpoGe P`. -/
theorem mpo_refl {F V : Type} (P : OrderPair F) (t : Term F V) : mpoGe P t t := by
  induction t using Term.ind with
  | hvar x => exact .varRefl x
  | happ f ts ih => exact Mpo.of_mulRel (P.ge_refl f) (mulWeak_refl ih)

/-- Weak subterm property of `mpoGe`: `s ▷= t → s ≿_mpo t`. -/
theorem mpo_of_subterm {F V : Type} (P : OrderPair F) {s t : Term F V} (h : Subterm s t) :
    mpoGe P s t := by
  rcases h with ⟨c, rfl⟩
  induction c with
  | hole => exact mpo_refl P t
  | app f l c' r ih => exact .subterm (by simp) ih

/-- Strict subterm property of `mpoGt`: `s ▷ t → s ≻_mpo t`. -/
theorem mpo_of_strictSubterm {F V : Type} (P : OrderPair F) {s t : Term F V}
    (h : StrictSubterm s t) : mpoGt P s t := by
  rcases h with ⟨c, hne, rfl⟩
  cases c with
  | hole => exact False.elim (hne rfl)
  | app f l c' r => exact .subterm (by simp) (mpo_of_subterm P ⟨c', rfl⟩)

/-- Closure of `Mpo` under substitutions. -/
theorem mpo_subst {F V : Type} (P : OrderPair F) (σ : Subst F V) :
    ∀ {b} {s t : Term F V}, Mpo P b s t → Mpo P b (s.subst σ) (t.subst σ) := by
  suffices ∀ n b (s t : Term F V), s.size + t.size ≤ n →
      Mpo P b s t → Mpo P b (s.subst σ) (t.subst σ) by
    intro b s t h; exact this (s.size + t.size) b s t (Nat.le_refl _) h
  intro n; induction n with
  | zero => intro b s t hsz _; have := s.size_pos; omega
  | succ n ih =>
    intro b s t hsz h
    cases h with
    | varRefl x => simp only [Term.subst_var]; exact mpo_refl P (σ x)
    | @subterm _ f ss u _ hu hst =>
      simp only [Term.subst_app]
      have hu_lt := Term.size_lt_app (f := f) hu
      exact .subterm (List.mem_map_of_mem hu) (ih false u t (by omega) hst)
    | @precGt _ f g ss ts hfg hts =>
      simp only [Term.subst_app]
      refine .precGt hfg (fun v hv => ?_)
      rw [List.mem_map] at hv; rcases hv with ⟨u, hu, rfl⟩
      have hu_lt := Term.size_lt_app (f := g) hu
      simpa only [Term.subst_app] using ih true (.app f ss) u (by omega) (hts u hu)
    | @mulEq _ f g ss ts ps ds ss' hfg hss hts hps hdm hdg hb =>
      simp only [Term.subst_app]
      refine .mulEq (ps.map (fun p => (p.1.subst σ, p.2.subst σ)))
        (ds.map (fun q => (q.1.subst σ, q.2.subst σ))) (ss'.map (Term.subst σ)) hfg ?_ ?_ ?_ ?_ ?_ ?_
      · simpa [List.map_append, List.map_map, Function.comp_def] using hss.map (Term.subst σ)
      · simpa [List.map_append, List.map_map, Function.comp_def] using hts.map (Term.subst σ)
      · intro p hp; rw [List.mem_map] at hp; rcases hp with ⟨q, hq, rfl⟩
        have hq1 : q.1 ∈ ss := hss.mem_iff.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨q, hq, rfl⟩))
        have hq2 : q.2 ∈ ts := hts.mem_iff.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨q, hq, rfl⟩))
        have h1 := Term.size_lt_app (f := f) hq1; have h2 := Term.size_lt_app (f := g) hq2
        exact ih false q.1 q.2 (by omega) (hps q hq)
      · intro q hq; rw [List.mem_map] at hq; rcases hq with ⟨q', hq', rfl⟩
        exact List.mem_map_of_mem (hdm q' hq')
      · intro q hq; rw [List.mem_map] at hq; rcases hq with ⟨q', hq', rfl⟩
        have hq1 : q'.1 ∈ ss := hss.mem_iff.mpr (List.mem_append_right _ (hdm q' hq'))
        have hq2 : q'.2 ∈ ts := hts.mem_iff.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨q', hq', rfl⟩))
        have h1 := Term.size_lt_app (f := f) hq1; have h2 := Term.size_lt_app (f := g) hq2
        exact ih true q'.1 q'.2 (by omega) (hdg q' hq')
      · intro hb' hnil; rw [List.map_eq_nil_iff] at hnil; exact hb hb' hnil

/-- One-layer context closure of `Mpo`. -/
theorem mpo_ctx_step {F V : Type} (P : OrderPair F) (f : F) (l r : List (Term F V))
    {b : Bool} {s t : Term F V} (h : Mpo P b s t) :
    Mpo P b (.app f (l ++ s :: r)) (.app f (l ++ t :: r)) := by
  have hsingle : MulRel b (mpoGe P) (mpoGt P) [s] [t] := by
    cases b with | false => exact mulWeak_singleton h | true => exact mulStrict_singleton h
  simpa [List.append_assoc] using Mpo.of_mulRel (P.ge_refl f) (MulRel.append_ctx (mpo_refl P) l r hsingle)

/-- Closure of `Mpo` under arbitrary contexts. -/
theorem mpo_ctx {F V : Type} (P : OrderPair F) (c : Ctx F V) {b : Bool} {s t : Term F V}
    (h : Mpo P b s t) : Mpo P b (c.fill s) (c.fill t) := by
  induction c with | hole => exact h | app f l c' r ih => exact mpo_ctx_step P f l r ih

/-- Unified transitivity and compatibility of `Mpo`: `Mpo P b₁ s t → Mpo P b₂ t u → Mpo P (b₁ || b₂) s u`. -/
theorem mpo_trans_bool {F V : Type} (P : OrderPair F) :
    ∀ {b₁ b₂} {s t u : Term F V}, Mpo P b₁ s t → Mpo P b₂ t u → Mpo P (b₁ || b₂) s u := by
  suffices ∀ n b₁ b₂ (s t u : Term F V), s.size + t.size + u.size ≤ n →
      Mpo P b₁ s t → Mpo P b₂ t u → Mpo P (b₁ || b₂) s u by
    intro b₁ b₂ s t u h1 h2; exact this (s.size + t.size + u.size) b₁ b₂ s t u (Nat.le_refl _) h1 h2
  intro n; induction n with
  | zero => intro _ _ s _ _ hsz _ _; have := s.size_pos; omega
  | succ n ih =>
    intro b₁ b₂ s t u hsz h1 h2
    cases h1 with
    | varRefl x => simpa using h2
    | @subterm _ f ss s' _ hs' hs't =>
      have hlt := Term.size_lt_app (f := f) hs'
      exact .subterm hs' (ih false b₂ s' t u (by omega) hs't h2).toWeak
    | @precGt _ f g ss ts hfg hts =>
      cases h2 with
      | @subterm _ _ _ t' _ ht' ht'u =>
        have hlt := Term.size_lt_app (f := g) ht'
        exact (by simpa using ih true false (.app f ss) t' u (by omega) (hts t' ht') ht'u :
          Mpo P true _ _).of_true
      | @precGt _ _ h _ us hgh hus =>
        refine .precGt (P.gt_trans hfg hgh) (fun u' hu' => ?_)
        have hlt := Term.size_lt_app (f := h) hu'
        simpa using ih b₁ true (.app f ss) (.app g ts) u' (by omega) (.precGt hfg hts) (hus u' hu')
      | @mulEq _ _ h _ us ps ds ts' hgh hts_p hus_p hps hdm hdg _ =>
        refine .precGt (P.gt_ge_trans hfg hgh) (fun u' hu' => ?_)
        have hu'_lt := Term.size_lt_app (f := h) hu'
        have hu'_mem := hus_p.mem_iff.mp hu'
        rw [List.mem_append] at hu'_mem
        rcases hu'_mem with hu'_ps | hu'_ds
        · rw [List.mem_map] at hu'_ps; rcases hu'_ps with ⟨⟨t', v⟩, hp, hv⟩
          dsimp at hv; subst hv
          have ht'_mem : t' ∈ ts := hts_p.mem_iff.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨(t', v), hp, rfl⟩))
          have ht'_lt := Term.size_lt_app (f := g) ht'_mem
          simpa using ih true false (.app f ss) t' v (by omega) (hts t' ht'_mem) (hps _ hp)
        · rw [List.mem_map] at hu'_ds; rcases hu'_ds with ⟨⟨t', v⟩, hq, hv⟩
          dsimp at hv; subst hv
          have ht'_mem : t' ∈ ts := hts_p.mem_iff.mpr (List.mem_append_right _ (hdm _ hq))
          have ht'_lt := Term.size_lt_app (f := g) ht'_mem
          simpa using ih true true (.app f ss) t' v (by omega) (hts t' ht'_mem) (hdg _ hq)
    | @mulEq _ f g ss ts ps₁ ds₁ ss₁' hfg hss₁ hts₁ hps₁ hdm₁ hdg₁ hb₁ =>
      cases h2 with
      | @subterm _ _ _ t' _ ht' ht'u =>
        have ht'_lt := Term.size_lt_app (f := g) ht'
        have ht'_mem := hts₁.mem_iff.mp ht'
        rw [List.mem_append] at ht'_mem
        rcases ht'_mem with ht'_ps | ht'_ds
        · rw [List.mem_map] at ht'_ps; rcases ht'_ps with ⟨⟨s', v⟩, hp, hv⟩
          dsimp at hv; subst hv
          have hs'_mem : s' ∈ ss := hss₁.mem_iff.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨(s', v), hp, rfl⟩))
          have hs'_lt := Term.size_lt_app (f := f) hs'_mem
          exact .subterm hs'_mem (ih false false s' v u (by omega) (hps₁ _ hp) ht'u).toWeak
        · rw [List.mem_map] at ht'_ds; rcases ht'_ds with ⟨⟨s', v⟩, hq, hv⟩
          dsimp at hv; subst hv
          have hs'_mem : s' ∈ ss := hss₁.mem_iff.mpr (List.mem_append_right _ (hdm₁ _ hq))
          have hs'_lt := Term.size_lt_app (f := f) hs'_mem
          exact .subterm hs'_mem (ih true false s' v u (by omega) (hdg₁ _ hq) ht'u).toWeak
      | @precGt _ _ h _ us hgh hus =>
        refine .precGt (P.ge_gt_trans hfg hgh) (fun u' hu' => ?_)
        have hu'_lt := Term.size_lt_app (f := h) hu'
        simpa using ih b₁ true (.app f ss) (.app g ts) u' (by omega)
          (.mulEq ps₁ ds₁ ss₁' hfg hss₁ hts₁ hps₁ hdm₁ hdg₁ hb₁) (hus u' hu')
      | @mulEq _ _ h _ us ps₂ ds₂ ts₂' hgh hts₂ hus₂ hps₂ hdm₂ hdg₂ hb₂ =>
        have hcomp := mulRel_comp_local
          (fun x hx y hy z hz hxy hyz => by
            have := Term.size_lt_app (f := f) hx; have := Term.size_lt_app (f := g) hy
            have := Term.size_lt_app (f := h) hz; exact ih false false x y z (by omega) hxy hyz)
          (fun x hx y hy z hz hxy hyz => by
            have := Term.size_lt_app (f := f) hx; have := Term.size_lt_app (f := g) hy
            have := Term.size_lt_app (f := h) hz; simpa using ih false true x y z (by omega) hxy hyz)
          (fun x hx y hy z hz hxy hyz => by
            have := Term.size_lt_app (f := f) hx; have := Term.size_lt_app (f := g) hy
            have := Term.size_lt_app (f := h) hz; simpa using ih true false x y z (by omega) hxy hyz)
          (fun x hx y hy z hz hxy hyz => by
            have := Term.size_lt_app (f := f) hx; have := Term.size_lt_app (f := g) hy
            have := Term.size_lt_app (f := h) hz; simpa using ih true true x y z (by omega) hxy hyz)
          (mulRel_of_mulEq_data hss₁ hts₁ hps₁ hdm₁ hdg₁ hb₁)
          (mulRel_of_mulEq_data hts₂ hus₂ hps₂ hdm₂ hdg₂ hb₂)
        exact Mpo.of_mulRel (P.ge_trans hfg hgh) hcomp

/-- Lifting a `MulStrict` relation on `Subtype.val` images back to `List { x // Q x }`. -/
private theorem lift_mulStrict_subtype {α : Type} {Q : α → Prop} {Rge Rgt : α → α → Prop}
    {as bs : List { x : α // Q x }}
    (hmul : MulStrict Rge Rgt (as.map Subtype.val) (bs.map Subtype.val)) :
    MulStrict (fun a b : { x // Q x } => Rge a.1 b.1) (fun a b => Rgt a.1 b.1) as bs := by
  have hsub_all : ∀ {ks : List { x // Q x }} {ws : List α},
      (ks.map Subtype.val).Perm ws →
      ∃ ks' : List { x // Q x }, ks.Perm ks' ∧ ks'.map Subtype.val = ws := by
    intro ks ws hp; induction ws generalizing ks with
    | nil =>
      cases ks with
      | nil => exact ⟨[], .refl _, rfl⟩
      | cons _ _ => exact False.elim (by have := hp.length_eq; simp at this)
    | cons w ws ihw =>
      have hw_m : w ∈ ks.map Subtype.val := hp.mem_iff.mpr (by simp)
      rw [List.mem_map] at hw_m; rcases hw_m with ⟨a, ha, rfl⟩
      rcases perm_cons_of_mem ha with ⟨ks₁, hks₁⟩
      rcases ihw (((hks₁.map Subtype.val).symm.trans hp).cons_inv) with ⟨ks₂, hks₂, hmap₂⟩
      exact ⟨a :: ks₂, hks₁.trans (hks₂.cons a), by simp [hmap₂]⟩
  have hlift_perm : ∀ {ls : List { x // Q x }} {us vs : List α},
      (ls.map Subtype.val).Perm (us ++ vs) →
      ∃ ls1 ls2 : List { x // Q x }, ls.Perm (ls1 ++ ls2) ∧
        ls1.map Subtype.val = us ∧ ls2.map Subtype.val = vs := by
    intro ls us vs hperm
    rcases hsub_all hperm with ⟨ks', hks', hmap⟩
    refine ⟨ks'.take us.length, ks'.drop us.length,
      by simpa [List.take_append_drop] using hks',
      by rw [List.map_take, hmap, List.take_left],
      by rw [List.map_drop, hmap, List.drop_left]⟩
  rcases hmul with ⟨ps', xs', ys', h1, h2, h3, h4, h5⟩
  rcases hlift_perm h1 with ⟨as1, as2, has_p, has1_m, has2_m⟩
  rcases hlift_perm h2 with ⟨bs1, bs2, hbs_p, hbs1_m, hbs2_m⟩
  have hlen1 : as1.length = ps'.length := by have := congrArg List.length has1_m; simpa using this
  have hlen2 : bs1.length = ps'.length := by have := congrArg List.length hbs1_m; simpa using this
  let psAcc := List.zip as1 bs1
  refine ⟨psAcc, as2, bs2,
    by rw [List.map_fst_zip (by omega)]; exact has_p,
    by rw [List.map_snd_zip (by omega)]; exact hbs_p, ?_, ?_,
    fun _ hnil => h5 rfl (by rw [← has2_m, hnil]; rfl)⟩
  · intro p hp; rw [List.mem_iff_getElem] at hp; rcases hp with ⟨i, hi, rfl⟩
    have hi1 : i < as1.length := by simp [psAcc] at hi; omega
    have hi2 : i < bs1.length := by omega
    have hi3 : i < ps'.length := by omega
    have hfst : (as1[i]).1 = (ps'[i]).1 := by
      have := congrArg (fun l => l[i]?) has1_m; simp [hi1, hi3] at this; exact this
    have hsnd : (bs1[i]).1 = (ps'[i]).2 := by
      have := congrArg (fun l => l[i]?) hbs1_m; simp [hi2, hi3] at this; exact this
    simp only [psAcc, List.getElem_zip, hfst, hsnd]; exact h3 _ (List.getElem_mem hi3)
  · intro y hy
    have hy_m : y.1 ∈ ys' := by rw [← hbs2_m]; exact List.mem_map_of_mem hy
    rcases h4 y.1 hy_m with ⟨x, hx, hxy⟩
    rw [← has2_m, List.mem_map] at hx; rcases hx with ⟨a, ha, rfl⟩
    exact ⟨a, ha, hxy⟩

/-- Constructive `Acc` well-foundedness of `mpoGt P` for any well-founded precedence pair `P`
(§2, Theorem 5). -/
theorem wf_mpoGt {F V : Type} (P : OrderPair F) (hWF : P.WellFounded) :
    WellFounded (fun t s : Term F V => mpoGt P s t) := by
  have hAcc_weak : ∀ {s t : Term F V}, mpoGe P s t →
      Acc (fun y x => mpoGt P x y) s → Acc (fun y x => mpoGt P x y) t := fun hst hs =>
    Acc.intro _ (fun u htu => hs.inv (by simpa using mpo_trans_bool P hst htu))
  let OAcc : OrderPair { t : Term F V // Acc (fun y x => mpoGt P x y) t } := {
    ge := fun a b => mpoGe P a.1 b.1
    gt := fun a b => mpoGt P a.1 b.1
    ge_refl := fun a => mpo_refl P a.1
    ge_trans := fun h1 h2 => mpo_trans_bool P h1 h2
    gt_irrefl := fun a => by
      have h : ∀ x : Term F V, Acc (fun y x => mpoGt P x y) x → ¬ mpoGt P x x := fun x hx => by
        induction hx with | intro x _ ih => exact fun hxx => ih x hxx hxx
      exact h a.1 a.2
    gt_trans := fun h1 h2 => by simpa using mpo_trans_bool P h1 h2
    ge_gt_trans := fun h1 h2 => by simpa using mpo_trans_bool P h1 h2
    gt_ge_trans := fun h1 h2 => by simpa using mpo_trans_bool P h1 h2
  }
  have hWFAcc : OAcc.WellFounded := by
    refine ⟨fun a => ?_⟩
    have hlift : ∀ x, Acc (fun y x => mpoGt P x y) x →
        ∀ (ha : Acc (fun y x => mpoGt P x y) x),
          Acc (fun b a : { t : Term F V // Acc (fun y x => mpoGt P x y) t } => OAcc.gt a b) ⟨x, ha⟩ := by
      intro x hx; induction hx with
      | intro x _ ih =>
        intro ha
        exact Acc.intro (⟨x, ha⟩ : { t : Term F V // Acc (fun y x => mpoGt P x y) t })
          (fun b hxb => ih b.1 hxb b.2)
    exact hlift a.1 a.2 a.2
  have hWFMul := wf_mulStrict OAcc hWFAcc
  have hGood : ∀ f : F, ∀ (as : List { t : Term F V // Acc (fun y x => mpoGt P x y) t }) (g : F),
      P.ge f g → Acc (fun y x => mpoGt P x y) (.app g (as.map Subtype.val)) := by
    intro f
    refine WellFounded.induction
      (C := fun f => ∀ (as : List { t : Term F V // Acc (fun y x => mpoGt P x y) t }) (g : F),
        P.ge f g → Acc (fun y x => mpoGt P x y) (.app g (as.map Subtype.val))) hWF f ?_
    intro f ih_f as
    refine WellFounded.induction
      (C := fun as => ∀ g : F, P.ge f g →
        Acc (fun y x => mpoGt P x y) (.app g (as.map Subtype.val))) hWFMul as ?_
    intro as ih_as g hfg
    refine Acc.intro (Term.app g (as.map Subtype.val)) (fun t hstep => ?_)
    induction t using Term.ind with
    | hvar x =>
      cases hstep with
      | subterm hm hst =>
        rw [List.mem_map] at hm; rcases hm with ⟨a, _, rfl⟩; exact hAcc_weak hst a.2
    | happ h ts ih_t =>
      cases hstep with
      | subterm hm hst =>
        rw [List.mem_map] at hm; rcases hm with ⟨a, _, rfl⟩; exact hAcc_weak hst a.2
      | precGt hgh hts =>
        let bs := ts.pmap Subtype.mk (fun u hu => ih_t u hu (hts u hu))
        have hbs_map : bs.map Subtype.val = ts := by simp [bs, List.map_pmap]
        rw [← hbs_map]; exact ih_f h (P.ge_gt_trans hfg hgh) bs h (P.ge_refl h)
      | mulEq ps ds ss' hgh hss hts hps hdm hdg hne =>
        have hts_acc : ∀ u ∈ ts, Acc (fun y x => mpoGt P x y) u := by
          intro u hu; have hu_m := hts.mem_iff.mp hu; rw [List.mem_append] at hu_m
          rcases hu_m with hu_ps | hu_ds
          · rw [List.mem_map] at hu_ps; rcases hu_ps with ⟨p, hp, rfl⟩
            have hp1 : p.1 ∈ as.map Subtype.val :=
              hss.mem_iff.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
            rw [List.mem_map] at hp1; rcases hp1 with ⟨a, _, ha_eq⟩
            exact hAcc_weak (ha_eq.symm ▸ hps p hp) a.2
          · rw [List.mem_map] at hu_ds; rcases hu_ds with ⟨q, hq, rfl⟩
            have hq1 : q.1 ∈ as.map Subtype.val := hss.mem_iff.mpr (List.mem_append_right _ (hdm q hq))
            rw [List.mem_map] at hq1; rcases hq1 with ⟨a, _, ha_eq⟩
            exact a.2.inv (ha_eq.symm ▸ hdg q hq)
        let bs := ts.pmap Subtype.mk hts_acc
        have hbs_map : bs.map Subtype.val = ts := by simp [bs, List.map_pmap]
        have hmul_val : MulStrict (mpoGe P) (mpoGt P) (as.map Subtype.val) (bs.map Subtype.val) := by
          rw [hbs_map]; exact mulRel_of_mulEq_data hss hts hps hdm hdg hne
        rw [← hbs_map]
        exact ih_as bs (lift_mulStrict_subtype hmul_val) h (P.ge_trans hfg hgh)
  refine ⟨fun t => ?_⟩
  induction t using Term.ind with
  | hvar x => exact Acc.intro (Term.var x) (fun y h => by cases h)
  | happ f ts ih =>
    let as := ts.pmap Subtype.mk ih
    have has_map : as.map Subtype.val = ts := by simp [as, List.map_pmap]
    rw [← has_map]; exact hGood f as f (P.ge_refl f)

/-- Irreflexivity of `mpoGt P` for any well-founded precedence pair `P`. -/
theorem mpoGt_irrefl {F V : Type} (P : OrderPair F) (hWF : P.WellFounded) (t : Term F V) :
    ¬ mpoGt P t t :=
  WellFounded.induction (C := fun a => ¬ mpoGt P a a) (wf_mpoGt P hWF) t (fun a ih haa => ih a haa haa)

/-- **Theorem 5 (Saito–Hirokawa 2024, §2):** For every well-founded precedence pair `P`,
the induced multiset path order `(≿_mpo, ≻_mpo)` is a monotone reduction pair. -/
def theorem5_mpo_monotoneReductionPair {F V : Type} (P : OrderPair F) (hWF : P.WellFounded) :
    MonotoneReductionPair F V where
  ord := {
    ge := mpoGe P
    gt := mpoGt P
    ge_refl := mpo_refl P
    ge_trans := fun h1 h2 => mpo_trans_bool P h1 h2
    gt_irrefl := mpoGt_irrefl P hWF
    gt_trans := fun h1 h2 => by simpa using mpo_trans_bool P h1 h2
    ge_gt_trans := fun h1 h2 => by simpa using mpo_trans_bool P h1 h2
    gt_ge_trans := fun h1 h2 => by simpa using mpo_trans_bool P h1 h2
  }
  wf := wf_mpoGt P hWF
  ge_ctx := fun c _ _ h => mpo_ctx P c h
  gt_ctx := fun c _ _ h => mpo_ctx P c h
  ge_subst := fun σ _ _ h => mpo_subst P σ h
  gt_subst := fun σ _ _ h => mpo_subst P σ h

/-! ## Section 3: Dependency Pairs and DP Simulation (§4) -/

/-- List of all subterms of a term (useful for finite enumeration of dependency pairs). -/
def subterms {F V : Type} : Term F V → List (Term F V)
  | .var x => [.var x]
  | .app f ts => .app f ts :: ts.flatMap subterms

/-- Simplification equation for `subterms` on variables. -/
@[simp] theorem subterms_var {F V : Type} (x : V) :
    subterms (F := F) (.var x) = [.var x] := by simp [subterms]

/-- Simplification equation for `subterms` on applications. -/
@[simp] theorem subterms_app {F V : Type} (f : F) (ts : List (Term F V)) :
    subterms (.app f ts) = .app f ts :: ts.flatMap subterms := by simp [subterms]

/-- Every subterm `t` of `s` occurs in `subterms s`. -/
theorem mem_subterms_of_subterm {F V : Type} {s t : Term F V} (h : Subterm s t) :
    t ∈ subterms s := by
  rcases h with ⟨c, rfl⟩
  induction c with
  | hole => cases t <;> simp [Ctx.fill]
  | app f l c' r ih =>
    simp only [Ctx.fill, subterms_app, List.mem_cons, List.mem_flatMap]
    exact Or.inr ⟨c'.fill t, by simp, ih⟩

/-- Marked signature `F ∪ F♯` adjoining a fresh marked copy `f♯` for every `f ∈ F`. -/
inductive MarkedSym (F : Type) : Type where
  | orig : F → MarkedSym F
  | mark : F → MarkedSym F
  deriving DecidableEq

/-- Arity function extended to `MarkedSym F`. -/
def markedArity {F : Type} (ar : F → Nat) : MarkedSym F → Nat
  | .orig f => ar f
  | .mark f => ar f

/-- Embedding `T(F, V) → T(F ∪ F♯, V)` preserving all symbols as unmarked `.orig`. -/
def liftOrig {F V : Type} : Term F V → Term (MarkedSym F) V
  | .var x => .var x
  | .app f ts => .app (.orig f) (ts.map liftOrig)

/-- Simplification equation for `liftOrig` on variables. -/
@[simp] theorem liftOrig_var {F V : Type} (x : V) :
    liftOrig (F := F) (.var x) = .var x := by simp [liftOrig]

/-- Simplification equation for `liftOrig` on applications. -/
@[simp] theorem liftOrig_app {F V : Type} (f : F) (ts : List (Term F V)) :
    liftOrig (.app f ts) = .app (.orig f) (ts.map liftOrig) := by simp [liftOrig]

/-- Marking the root function symbol of a term (`t♯`). -/
def markRoot {F V : Type} : Term F V → Term (MarkedSym F) V
  | .var x => .var x
  | .app f ts => .app (.mark f) (ts.map liftOrig)

/-- Restricting a `(MarkedSym F)`-algebra to the unmarked signature `F`. -/
def origAlg {F A : Type} (alg : OrderedAlgebra (MarkedSym F) A) : OrderedAlgebra F A where
  default := alg.default
  interp := fun f as => alg.interp (.orig f) as
  ord := alg.ord
  weakMono := fun f _ _ hrel => alg.weakMono (.orig f) hrel

/-- Evaluation in `origAlg alg` coincides with evaluating `liftOrig` in `alg`. -/
theorem eval_origAlg {F V A : Type} (alg : OrderedAlgebra (MarkedSym F) A)
    (α : V → A) (t : Term F V) :
    eval (origAlg alg) α t = eval alg α (liftOrig t) := by
  induction t using Term.ind with
  | hvar x => simp
  | happ f ts ih =>
    simp only [eval_app, liftOrig_app, List.map_map, origAlg]
    exact congrArg (alg.interp (.orig f)) (List.map_congr_left (fun u hu => ih u hu))

/-- Evaluation of `markRoot (.app f ts)` uses the marked interpretation `f♯_A`. -/
theorem eval_markRoot_app {F V A : Type} (alg : OrderedAlgebra (MarkedSym F) A)
    (α : V → A) (f : F) (ts : List (Term F V)) :
    eval alg α (markRoot (.app f ts)) = alg.interp (.mark f) (ts.map (eval (origAlg alg) α)) := by
  simp only [markRoot, eval_app, List.map_map]
  exact congrArg (alg.interp (.mark f)) (List.map_congr_left (fun u _ => (eval_origAlg alg α u).symm))

/-- Lifting a TRS over `F` to `MarkedSym F` via `liftOrig`. -/
def liftTRS {F V : Type} (R : TRS F V) : TRS (MarkedSym F) V :=
  fun rl' => ∃ rl, R rl ∧ rl' = ⟨liftOrig rl.lhs, liftOrig rl.rhs⟩

/-- `TRSOrients (liftTRS R) (algGe alg)` is equivalent to `TRSOrients R (algGe (origAlg alg))`. -/
theorem trsOrients_liftTRS_algGe_iff {F V A : Type} (alg : OrderedAlgebra (MarkedSym F) A)
    (R : TRS F V) :
    TRSOrients (liftTRS R) (algGe alg) ↔ TRSOrients R (algGe (origAlg alg)) := by
  constructor
  · intro h rl hrl α; rw [eval_origAlg, eval_origAlg]
    exact h ⟨liftOrig rl.lhs, liftOrig rl.rhs⟩ ⟨rl, hrl, rfl⟩ α
  · rintro h rl' ⟨rl, hrl, rfl⟩ α; rw [← eval_origAlg, ← eval_origAlg]; exact h rl hrl α

/-- Defined symbols `D_R = { f | f(t₁,...,tₙ) → r ∈ R }` (§4). -/
def definedSyms {F V : Type} (R : TRS F V) (f : F) : Prop :=
  ∃ rl, R rl ∧ rl.lhs.root? = some f

/-- Constructor symbols `C_R = F \ D_R` (§4). -/
def ctorSyms {F V : Type} (R : TRS F V) (f : F) : Prop := ¬ definedSyms R f

/-- **Definition 10 (Saito–Hirokawa 2024, §4):** Generalized dependency pairs
`DP_G(R) = { ℓ♯ → t♯ | ℓ → r ∈ R, r ▷= t, root(ℓ), root(t) ∈ G, ¬(ℓ ▷ t) }`. -/
def dpRules {F V : Type} (G : F → Prop) (R : TRS F V) : TRS (MarkedSym F) V :=
  fun dp => ∃ (rl : Rule F V) (f g : F) (ls ts : List (Term F V)),
    R rl ∧ rl.lhs = .app f ls ∧ Subterm rl.rhs (.app g ts) ∧
    G f ∧ G g ∧ ¬ StrictSubterm rl.lhs (.app g ts) ∧
    dp = ⟨markRoot rl.lhs, markRoot (.app g ts)⟩

/-- Standard dependency pairs `DP(R) := DP_{D_R}(R)` (§4). -/
abbrev dpTRS {F V : Type} (R : TRS F V) : TRS (MarkedSym F) V := dpRules (definedSyms R) R

/-- **Definition 15 (Saito–Hirokawa 2024, §4):** The `A`-induced semantic labeling `L_A`. -/
def aInducedLabeling {F A : Type} (D : F → Prop) [DecidablePred D]
    (alg : OrderedAlgebra (MarkedSym F) A) : Labeling (origAlg alg) where
  labels := fun f a => if D f then True else a = alg.default
  labFn := fun f as => if D f then alg.interp (.mark f) as else alg.default
  labFn_mem := fun f _ => by by_cases h : D f <;> simp [h]
  weakMono := fun f _ _ hrel => by
    by_cases h : D f
    · simp only [h, ite_true]; exact alg.weakMono (.mark f) hrel
    · simp only [h, ite_false]; exact alg.ord.ge_refl alg.default

/-- Every non-trivially labeled symbol in `aInducedLabeling D alg` belongs to `D`. -/
theorem aInducedLabeling_nontrivial_mem {F A : Type} {D : F → Prop} [DecidablePred D]
    {alg : OrderedAlgebra (MarkedSym F) A} {f : F}
    (hnt : NontrivialLabel ((aInducedLabeling D alg).labels f)) : D f := by
  by_cases h : D f
  · exact h
  · rcases hnt with ⟨a, b, ha, hb, hab⟩
    simp only [aInducedLabeling, h, ite_false] at ha hb
    exact False.elim (hab (ha.trans hb.symm))

/-- **Definition 15 (Saito–Hirokawa 2024, §4):** The `A`-induced precedence pair `(≿, ≻)`. -/
def aInducedPrec {F A : Type} (D : F → Prop) [DecidablePred D]
    (alg : OrderedAlgebra (MarkedSym F) A) :
    OrderPair (LabSym (aInducedLabeling D alg)) where
  ge := fun x y => (D x.sym ∧ D y.sym ∧ alg.ord.ge x.label y.label) ∨ ¬ D y.sym
  gt := fun x y => (D x.sym ∧ D y.sym ∧ alg.ord.gt x.label y.label) ∨ (D x.sym ∧ ¬ D y.sym)
  ge_refl := fun x => by by_cases h : D x.sym; exact Or.inl ⟨h, h, alg.ord.ge_refl _⟩; exact Or.inr h
  ge_trans := fun hxy hyz => by
    rcases hyz with ⟨hy, hz, hyz⟩ | hnz
    · rcases hxy with ⟨hx, _, hxy⟩ | hny
      · exact Or.inl ⟨hx, hz, alg.ord.ge_trans hxy hyz⟩
      · exact False.elim (hny hy)
    · exact Or.inr hnz
  gt_irrefl := fun _ hx => by
    rcases hx with ⟨_, _, hgt⟩ | ⟨hd, hnd⟩; exact alg.ord.gt_irrefl _ hgt; exact hnd hd
  gt_trans := fun hxy hyz => by
    rcases hyz with ⟨hy, hz, hyz⟩ | ⟨hy, hnz⟩
    · rcases hxy with ⟨hx, _, hxy⟩ | ⟨_, hny⟩
      · exact Or.inl ⟨hx, hz, alg.ord.gt_trans hxy hyz⟩
      · exact False.elim (hny hy)
    · rcases hxy with ⟨hx, _, _⟩ | ⟨_, hny⟩; exact Or.inr ⟨hx, hnz⟩; exact False.elim (hny hy)
  ge_gt_trans := fun hxy hyz => by
    rcases hyz with ⟨hy, hz, hyz⟩ | ⟨hy, hnz⟩
    · rcases hxy with ⟨hx, _, hxy⟩ | hny
      · exact Or.inl ⟨hx, hz, alg.ord.ge_gt_trans hxy hyz⟩
      · exact False.elim (hny hy)
    · rcases hxy with ⟨hx, _, _⟩ | hny; exact Or.inr ⟨hx, hnz⟩; exact False.elim (hny hy)
  gt_ge_trans := fun hxy hyz => by
    rcases hyz with ⟨hy, hz, hyz⟩ | hnz
    · rcases hxy with ⟨hx, _, hxy⟩ | ⟨_, hny⟩
      · exact Or.inl ⟨hx, hz, alg.ord.gt_ge_trans hxy hyz⟩
      · exact False.elim (hny hy)
    · rcases hxy with ⟨hx, _, _⟩ | ⟨hx, _⟩ <;> exact Or.inr ⟨hx, hnz⟩

/-- Well-foundedness of `aInducedPrec D alg` whenever `alg.ord` is well-founded (Theorem 21(2)). -/
theorem aInducedPrec_wf {F A : Type} (D : F → Prop) [DecidablePred D]
    (alg : OrderedAlgebra (MarkedSym F) A) (hWF : alg.ord.WellFounded) :
    (aInducedPrec D alg).WellFounded := by
  let R := fun y x : LabSym (aInducedLabeling D alg) => (aInducedPrec D alg).gt x y
  have hctor : ∀ x : LabSym (aInducedLabeling D alg), ¬ D x.sym → Acc R x := fun x hnx =>
    Acc.intro x (fun _ hxy => by rcases hxy with ⟨hx, _, _⟩ | ⟨hx, _⟩ <;> exact False.elim (hnx hx))
  have hdef : ∀ a : A, ∀ x : LabSym (aInducedLabeling D alg), x.label = a → Acc R x := by
    intro a
    refine WellFounded.induction
      (C := fun a => ∀ x : LabSym (aInducedLabeling D alg), x.label = a → Acc R x) hWF a ?_
    intro a ih x hxa; refine Acc.intro x (fun y hxy => ?_)
    rcases hxy with ⟨_, _, hgt⟩ | ⟨_, hny⟩
    · exact ih y.label (hxa ▸ hgt) y rfl
    · exact hctor y hny
  exact ⟨fun x => hdef x.label x rfl⟩

/-- **Definition 17 (Saito–Hirokawa 2024, §4):** Minimalistic strict precedence relation `≻_G`. -/
inductive precGt {F V : Type} (P : OrderPair F) (G : F → Prop) : Term F V → Term F V → Prop where
  | subterm {f : F} {ss : List (Term F V)} {t : Term F V} :
      ¬ G f → StrictSubterm (.app f ss) t → precGt P G (.app f ss) t
  | prec {f g : F} {ss ts : List (Term F V)} :
      ¬ G f → P.gt f g → (∀ t ∈ ts, precGt P G (.app f ss) t) →
      precGt P G (.app f ss) (.app g ts)

/-- **Definition 17 (Saito–Hirokawa 2024, §4):** Minimalistic weak precedence relation `≿_G`. -/
def precGe {F V : Type} (P : OrderPair F) (G : F → Prop) (s t : Term F V) : Prop :=
  ∃ (f g : F) (ts : List (Term F V)), ¬ G f ∧ P.ge f g ∧ s = .app f ts ∧ t = .app g ts

/-- **Lemma 18 (Saito–Hirokawa 2024, §4):** `s ≻_G t → s ≻_mpo t` and `s ≿_G t → s ≿_mpo t`. -/
theorem lemma18_prec_implies_mpo {F V : Type} (P : OrderPair F) (G : F → Prop) :
    (∀ {s t : Term F V}, precGt P G s t → mpoGt P s t) ∧
    (∀ {s t : Term F V}, precGe P G s t → mpoGe P s t) := by
  constructor
  · intro s t h; induction t using Term.ind with
    | hvar x => cases h with | subterm _ hsub => exact mpo_of_strictSubterm P hsub
    | happ g ts ih =>
      cases h with
      | subterm _ hsub => exact mpo_of_strictSubterm P hsub
      | prec _ hfg hts => exact .precGt hfg (fun u hu => ih u hu (hts u hu))
  · rintro s t ⟨f, g, ts, _, hfg, rfl, rfl⟩
    exact Mpo.of_mulRel hfg (mulWeak_refl (fun u _ => mpo_refl P u))

/-- **Proposition 19 (Saito–Hirokawa 2024, §4):** For a well-founded precedence pair `P` and
subset `G ⊆ F`, if `R ⊆ ≻_G` and `S ⊆ ≿_G` then `R / S` is relatively terminating. -/
theorem proposition19_prec_relTerminating {F V : Type} (P : OrderPair F) (hWF : P.WellFounded)
    (G : F → Prop) {R S : TRS F V}
    (hR : TRSOrients R (precGt P G)) (hS : TRSOrients S (precGe P G)) :
    RelTerminating R S :=
  (proposition3_relTerminating_iff R S).mpr
    ⟨theorem5_mpo_monotoneReductionPair P hWF,
     fun rl hrl => (lemma18_prec_implies_mpo P G).2 (hS rl hrl),
     fun rl hrl => (lemma18_prec_implies_mpo P G).1 (hR rl hrl)⟩

/-- Well-arity version of **Proposition 19 (Saito–Hirokawa 2024, §4)**. -/
theorem proposition19_prec_relTerminatingWF {F V : Type} {ar : F → Nat}
    (P : OrderPair F) (hWF : P.WellFounded) (G : F → Prop) {R S : TRS F V}
    (hRval : R.IsValid) (hRwar : R.WellArity ar)
    (hSval : S.IsValid) (hSwar : S.WellArity ar)
    (hR : TRSOrients R (precGt P G)) (hS : TRSOrients S (precGe P G)) :
    RelTerminatingWF ar R S :=
  (proposition3_relTerminatingWF_iff hRval hRwar hSval hSwar).mpr
    ⟨(theorem5_mpo_monotoneReductionPair P hWF).toWF ar,
     fun rl hrl => (lemma18_prec_implies_mpo P G).2 (hS rl hrl),
     fun rl hrl => (lemma18_prec_implies_mpo P G).1 (hR rl hrl)⟩

/-- `labTerm` preserves strict subterms. -/
theorem labTerm_strictSubterm {F V A : Type} (alg : OrderedAlgebra F A) (L : Labeling alg)
    (α : V → A) {s t : Term F V} (h : StrictSubterm s t) :
    StrictSubterm (labTerm alg L α s) (labTerm alg L α t) := by
  rcases h with ⟨c, hne, rfl⟩
  cases c with
  | hole => exact False.elim (hne rfl)
  | app f l c' r =>
    have hsub : ∀ (d : Ctx F V), Subterm (labTerm alg L α (d.fill t)) (labTerm alg L α t) := by
      intro d; induction d with
      | hole => exact Subterm.refl _
      | app g l' d' r' ih =>
        simp only [Ctx.fill, labTerm_app, List.map_append, List.map_cons]
        exact Subterm.trans ⟨.app _ (l'.map (labTerm alg L α)) .hole (r'.map (labTerm alg L α)), rfl⟩ ih
    simp only [Ctx.fill, labTerm_app, List.map_append, List.map_cons]
    exact strictSubterm_app_iff.mpr ⟨labTerm alg L α (c'.fill t), by simp, hsub c'⟩

/-- **Lemma 20 (Saito–Hirokawa 2024, §4):** If `DP(R) ⊆ >_A`, then under the `A`-induced
labeling and precedence with `G = C_R`, every rule `ℓ → r ∈ R`, subterm `t` of `r`, and
assignment `α` satisfy `lab(ℓ, α) ≻_G lab(t, α)`. -/
theorem lemma20_dp_lab_precGt {F A : Type} (alg : OrderedAlgebra (MarkedSym F) A)
    {R : TRS F Nat} [DecidablePred (definedSyms R)]
    (hRval : R.IsValid) (hDP : TRSOrients (dpTRS R) (algGt alg))
    {rl : Rule F Nat} (hrl : R rl) {t : Term F Nat} (hsub : Subterm rl.rhs t) (α : Nat → A) :
    precGt (aInducedPrec (definedSyms R) alg) (fun ls => ctorSyms R ls.sym)
      (labTerm (origAlg alg) (aInducedLabeling (definedSyms R) alg) α rl.lhs)
      (labTerm (origAlg alg) (aInducedLabeling (definedSyms R) alg) α t) := by
  let L := aInducedLabeling (definedSyms R) alg
  let P := aInducedPrec (definedSyms R) alg
  let G := fun ls : LabSym L => ctorSyms R ls.sym
  cases hl : rl.lhs with
  | var x => have := (hRval rl hrl).1; simp [hl, Term.isVar] at this
  | app f ls =>
    have hf_def : definedSyms R f := ⟨rl, hrl, by simp [hl, Term.root?]⟩
    have hf_nG : ¬ G ⟨f, L.labFn f (ls.map (eval (origAlg alg) α)), L.labFn_mem f _⟩ :=
      fun hc => hc hf_def
    suffices ∀ u, Subterm rl.rhs u →
        precGt P G (labTerm (origAlg alg) L α (.app f ls)) (labTerm (origAlg alg) L α u) from
      this t hsub
    intro u
    induction u using Term.ind with
    | hvar x =>
      intro hsub_x
      have hvar_r : rl.rhs.hasVar x := by
        rcases hsub_x with ⟨c, heq⟩; rw [heq]; clear heq
        induction c with
        | hole => simp [Ctx.fill, Term.hasVar]
        | app g l c' r ih =>
          simp only [Ctx.fill, Term.hasVar, Term.varList_app, List.flatMap_append, List.flatMap_cons,
            List.mem_append]
          exact Or.inr (Or.inl ih)
      have hvar_l : (Term.app f ls).hasVar x := hl ▸ (hRval rl hrl).2 x hvar_r
      have hss_lab := labTerm_strictSubterm (origAlg alg) L α (strictSubterm_var_of_hasVar hvar_l)
      simp only [labTerm_app] at hss_lab ⊢
      exact .subterm hf_nG hss_lab
    | happ g ts ih =>
      intro hsub_g
      by_cases hst : StrictSubterm (.app f ls) (.app g ts)
      · have hss_lab := labTerm_strictSubterm (origAlg alg) L α hst
        simp only [labTerm_app] at hss_lab ⊢; exact .subterm hf_nG hss_lab
      · have hargs : ∀ v ∈ ts.map (labTerm (origAlg alg) L α),
            precGt P G (labTerm (origAlg alg) L α (.app f ls)) v := by
          intro v hv; rw [List.mem_map] at hv; rcases hv with ⟨w, hw, rfl⟩
          exact ih w hw (Subterm.trans hsub_g (strictSubterm_app_iff.mpr ⟨w, hw, Subterm.refl w⟩).toSubterm)
        simp only [labTerm_app] at hargs ⊢
        by_cases hg_def : definedSyms R g
        · have hdp_mem : dpTRS R ⟨markRoot rl.lhs, markRoot (.app g ts)⟩ :=
            ⟨rl, f, g, ls, ts, hrl, hl, hsub_g, hf_def, hg_def, hl ▸ hst, rfl⟩
          have hgt_dp := hDP _ hdp_mem α
          rw [hl, eval_markRoot_app, eval_markRoot_app] at hgt_dp
          exact .prec hf_nG
            (Or.inl ⟨hf_def, hg_def, by simpa [L, aInducedLabeling, hf_def, hg_def] using hgt_dp⟩) hargs
        · exact .prec hf_nG (Or.inr ⟨hf_def, hg_def⟩) hargs

/-- **Theorem 21 (Saito–Hirokawa 2024, §4; with repaired `Dec'(≳)`):**
For valid `R` and weakly monotone well-founded `alg` with `G = C_R`:
(1) `L_A` is weakly monotone, (2) `(≿, ≻)` is well-founded, (3) `DP(R) ⊆ >_A → R_lab ⊆ ≻_G`,
and (4) `Dec'(≳) ⊆ ≿_G`. -/
theorem theorem21_dp_simulation {F A : Type} {ar : F → Nat}
    (alg : OrderedAlgebra (MarkedSym F) A) (hWF : alg.ord.WellFounded)
    {R : TRS F Nat} [DecidablePred (definedSyms R)] (hRval : R.IsValid) :
    let L := aInducedLabeling (definedSyms R) alg
    let P := aInducedPrec (definedSyms R) alg
    let G := fun ls : LabSym L => ctorSyms R ls.sym
    (∀ (f : F) {xs ys : List A}, ListRel alg.ord.ge xs ys →
      alg.ord.ge (L.labFn f xs) (L.labFn f ys)) ∧
    P.WellFounded ∧
    (TRSOrients (dpTRS R) (algGt alg) → TRSOrients (labelTRS (origAlg alg) L R) (precGt P G)) ∧
    TRSOrients (decRulesRel ar L alg.ord.ge) (precGe P G) := by
  refine ⟨fun f _ _ h => (aInducedLabeling (definedSyms R) alg).weakMono f h,
    aInducedPrec_wf (definedSyms R) alg hWF, ?_, ?_⟩
  · rintro hDP rl' ⟨rl, α, hrl, rfl⟩
    exact lemma20_dp_lab_precGt alg hRval hDP hrl (Subterm.refl rl.rhs) α
  · rintro rl ⟨f, a, b, ha, hb, hnt, hge, rfl⟩
    have hf : definedSyms R f := aInducedLabeling_nontrivial_mem hnt
    exact ⟨⟨f, a, ha⟩, ⟨f, b, hb⟩, varTermList (ar f),
      fun hc => hc hf, Or.inl ⟨hf, hf, hge⟩, rfl, rfl⟩

/-- Auxiliary relative-step plus subterm relation used by `wfTermAlg`. -/
private def wfTermQ {F : Type} (ar : F → Nat) (R S : TRS F Nat) : ARS (Term F Nat) :=
  fun x y => ∃ u, RelStepWF ar R S x u ∧ Subterm u y

/-- Well-foundedness of `wfTermQ` whenever `R / S` is well-arity relatively terminating. -/
private theorem wfTermQ_noetherian {F : Type} (ar : F → Nat) {R S : TRS F Nat}
    (hRval : R.IsValid) (hRwar : R.WellArity ar)
    (hSval : S.IsValid) (hSwar : S.WellArity ar)
    (hTerm : RelTerminatingWF ar R S) : Noetherian (wfTermQ ar R S) := by
  have hrel_pres : ∀ {x y}, RelStepWF ar R S x y → y.WellArity ar := by
    rintro x y ⟨_, _, _, h2, h3⟩
    have ht' := Step.preserves_wellArity hRval hRwar h2.1 h2.2
    induction h3 with
    | refl => exact ht'
    | tail _ hs ih => exact Step.preserves_wellArity hSval hSwar ih hs.2
  have hacc : ∀ x, Acc (fun b a => RelStepWF ar R S a b) x →
      x.WellArity ar → ∀ y, Subterm x y → Acc (fun b a => wfTermQ ar R S a b) y := by
    intro x hx; induction hx with
    | intro x _ ih =>
      intro hx_wf y ⟨c, heq⟩; subst heq
      rcases Ctx.wellArity_of_fill hx_wf with ⟨hc, _⟩
      refine Acc.intro y (fun z ⟨v, hyv, hvz⟩ => ?_)
      have hstep := RelStepWF.ctx hc hyv
      exact ih (c.fill v) hstep (hrel_pres hstep) z (Subterm.trans ⟨c, rfl⟩ hvz)
  refine ⟨fun x => ?_⟩
  by_cases hwf : x.WellArity ar
  · exact hacc x (hTerm.apply x) hwf x (Subterm.refl x)
  · exact Acc.intro x (fun _ ⟨_, ⟨_, _, h1, h2, _⟩, _⟩ => by
      rcases h1.cases_head with rfl | ⟨_, hs, _⟩
      · exact False.elim (hwf h2.1)
      · exact False.elim (hwf hs.1))

/-- Constructor helper for `wfTermAlg` preserving well-arity on matching argument lists. -/
private def wfTermMkApp {F : Type} (ar : F → Nat) (f : F)
    (as : List { t : Term F Nat // t.WellArity ar }) : { t : Term F Nat // t.WellArity ar } :=
  if h : as.length = ar f then
    ⟨.app f (as.map Subtype.val), .app (by simp [h]) (fun u hu => by
      rw [List.mem_map] at hu; rcases hu with ⟨a, _, rfl⟩; exact a.2)⟩
  else ⟨.var 0, .var 0⟩

/-- Value projection of `wfTermMkApp` when argument arity matches `ar f`. -/
private theorem wfTermMkApp_val {F : Type} (ar : F → Nat) (f : F)
    (as : List { t : Term F Nat // t.WellArity ar }) (h : as.length = ar f) :
    (wfTermMkApp ar f as).1 = .app f (as.map Subtype.val) := by
  simp [wfTermMkApp, h]

/-- Constructive well-arity term algebra used for the completeness ("only if") direction of
Corollary 13 and Theorem 23. -/
def wfTermAlg {F : Type} (ar : F → Nat) {R S : TRS F Nat}
    (hRval : R.IsValid) (hRwar : R.WellArity ar)
    (hSval : S.IsValid) (hSwar : S.WellArity ar)
    (hTerm : RelTerminatingWF ar R S) :
    OrderedAlgebra (MarkedSym F) { t : Term F Nat // t.WellArity ar } where
  default := ⟨.var 0, .var 0⟩
  interp := fun ms as => match ms with | .orig f => wfTermMkApp ar f as | .mark f => wfTermMkApp ar f as
  ord := {
    ge := fun a b => RedStar (fun x y => StepWF ar R x y ∨ StepWF ar S x y) a.1 b.1
    gt := fun a b => RedPlus (wfTermQ ar R S) a.1 b.1
    ge_refl := fun a => RedStar.refl a.1
    ge_trans := fun h1 h2 => RedStar.trans h1 h2
    gt_irrefl := fun a => WellFounded.induction
      (C := fun x => ¬ RedPlus (wfTermQ ar R S) x x)
      (noetherian_redPlus (wfTermQ_noetherian ar hRval hRwar hSval hSwar hTerm)) a.1
      (fun x ih hxx => ih x hxx hxx)
    gt_trans := fun h1 h2 => RedPlus.trans h1 h2
    ge_gt_trans := fun {x y z} hxy hyz => by
      have hge_Q : ∀ {a b c}, (StepWF ar R a b ∨ StepWF ar S a b) → wfTermQ ar R S b c →
          RedPlus (wfTermQ ar R S) a c := by
        rintro a b c (hr | hs) ⟨u, ⟨s', t', h1, h2, h3⟩, huz⟩
        · exact RedPlus.tail
            (RedPlus.single ⟨b, ⟨a, b, RedStar.refl a, hr, RedStar.refl b⟩, Subterm.refl b⟩)
            ⟨u, ⟨s', t', h1, h2, h3⟩, huz⟩
        · exact RedPlus.single ⟨u, ⟨s', t', RedStar.head hs h1, h2, h3⟩, huz⟩
      refine RedStar.induction_head
        (P := fun a b => RedPlus (wfTermQ ar R S) b z.1 → RedPlus (wfTermQ ar R S) a z.1)
        (fun _ h => h) (fun hstep _ ih hbz => ?_) hxy hyz
      rcases redPlus_cases_head (ih hbz) with ⟨w, hbw, hwz⟩
      rcases redStar_iff_eq_or_redPlus.mp hwz with rfl | hp
      · exact hge_Q hstep hbw
      · exact RedPlus.trans (hge_Q hstep hbw) hp
    gt_ge_trans := fun {x y z} hxy hyz => by
      have hrel_pres : ∀ {a b}, RelStepWF ar R S a b → b.WellArity ar := by
        rintro a b ⟨_, _, _, h2, h3⟩
        have ht' := Step.preserves_wellArity hRval hRwar h2.1 h2.2
        induction h3 with
        | refl => exact ht'
        | tail _ hs ih => exact Step.preserves_wellArity hSval hSwar ih hs.2
      have hQ_ge : ∀ {a b c}, wfTermQ ar R S a b → (StepWF ar R b c ∨ StepWF ar S b c) →
          RedPlus (wfTermQ ar R S) a c := by
        rintro a b c ⟨u, hau, ⟨ctx, rfl⟩⟩ (hr | hs)
        · rcases Ctx.wellArity_of_fill (hrel_pres hau) with ⟨hc, _⟩
          exact RedPlus.tail (RedPlus.single ⟨ctx.fill b, hau, Subterm.refl _⟩)
            ⟨ctx.fill c, ⟨ctx.fill b, ctx.fill c, RedStar.refl _, StepWF.ctx hc hr, RedStar.refl _⟩, ⟨ctx, rfl⟩⟩
        · rcases Ctx.wellArity_of_fill (hrel_pres hau) with ⟨hc, _⟩
          rcases hau with ⟨s', t', h1, h2, h3⟩
          exact RedPlus.single ⟨ctx.fill c, ⟨s', t', h1, h2, RedStar.tail h3 (StepWF.ctx hc hs)⟩, ⟨ctx, rfl⟩⟩
      suffices ∀ {a b c}, RedPlus (wfTermQ ar R S) a b →
          RedStar (fun u v => StepWF ar R u v ∨ StepWF ar S u v) b c → RedPlus (wfTermQ ar R S) a c from
        this hxy hyz
      intro a b c hab hbc; induction hbc with
      | refl => exact hab
      | tail _ hstep ih =>
        cases ih with
        | single hq => exact hQ_ge hq hstep
        | tail hp hq => exact RedPlus.trans hp (hQ_ge hq hstep)
  }
  weakMono := fun ms xs ys hrel => by
    let geStep : ARS (Term F Nat) := fun x y => StepWF ar R x y ∨ StepWF ar S x y
    have hge_ctx : ∀ {c : Ctx F Nat} {x y}, c.WellArity ar →
        RedStar geStep x y → RedStar geStep (c.fill x) (c.fill y) := by
      intro c x y hc h; induction h with
      | refl => exact RedStar.refl _
      | tail _ hs ih =>
        exact RedStar.tail ih (hs.elim (fun hr => Or.inl (StepWF.ctx hc hr))
          (fun hs' => Or.inr (StepWF.ctx hc hs')))
    have hmk : ∀ f : F, RedStar geStep (wfTermMkApp ar f xs).1 (wfTermMkApp ar f ys).1 := by
      intro f; have hlen := hrel.length_eq
      by_cases h : xs.length = ar f
      · have h' : ys.length = ar f := by omega
        simp only [wfTermMkApp, h, h', dite_true]
        suffices ∀ (l xs' ys' : List { t : Term F Nat // t.WellArity ar }), l.length + xs'.length = ar f →
            ListRel (fun a b => RedStar geStep a.1 b.1) xs' ys' →
            RedStar geStep (.app f (l.map Subtype.val ++ xs'.map Subtype.val))
              (.app f (l.map Subtype.val ++ ys'.map Subtype.val)) by
          simpa using this [] xs ys (by simpa using h) hrel
        intro l xs' ys' hl hlr; induction hlr generalizing l with
        | nil => exact RedStar.refl _
        | @cons a b as bs hab _ ih =>
          have hc : (Ctx.app f (l.map Subtype.val) .hole (as.map Subtype.val)).WellArity ar :=
            .app (by simp at hl ⊢; omega)
              (fun u hu => by rw [List.mem_map] at hu; rcases hu with ⟨v, _, rfl⟩; exact v.2)
              .hole
              (fun u hu => by rw [List.mem_map] at hu; rcases hu with ⟨v, _, rfl⟩; exact v.2)
          have h1 := hge_ctx hc hab; simp only [Ctx.fill] at h1
          have h2 := ih (l ++ [b]) (by simp at hl ⊢; omega)
          simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
            List.singleton_append] at h2
          exact RedStar.trans h1 h2
      · have h' : ¬ ys.length = ar f := by omega
        simp only [wfTermMkApp, h, h', dite_false]; exact RedStar.refl _
    cases ms <;> exact hmk _

/-- Well-foundedness of `wfTermAlg`. -/
theorem wfTermAlg_wf {F : Type} (ar : F → Nat) {R S : TRS F Nat}
    (hRval : R.IsValid) (hRwar : R.WellArity ar)
    (hSval : S.IsValid) (hSwar : S.WellArity ar)
    (hTerm : RelTerminatingWF ar R S) :
    (wfTermAlg ar hRval hRwar hSval hSwar hTerm).ord.WellFounded :=
  InvImage.wf Subtype.val (noetherian_redPlus (wfTermQ_noetherian ar hRval hRwar hSval hSwar hTerm))

/-- Evaluation of any well-arity term in `origAlg (wfTermAlg ...)` equals substitution. -/
theorem eval_wfTermAlg {F : Type} (ar : F → Nat) {R S : TRS F Nat}
    (hRval : R.IsValid) (hRwar : R.WellArity ar)
    (hSval : S.IsValid) (hSwar : S.WellArity ar)
    (hTerm : RelTerminatingWF ar R S)
    (α : Nat → { t : Term F Nat // t.WellArity ar }) {t : Term F Nat} (ht : t.WellArity ar) :
    (eval (origAlg (wfTermAlg ar hRval hRwar hSval hSwar hTerm)) α t).1 =
      t.subst (fun x => (α x).1) := by
  induction t using Term.ind with
  | hvar x => simp
  | happ f ts ih =>
    cases ht with
    | app hlen hts =>
      simp only [eval_app, Term.subst_app]
      change (wfTermMkApp ar f (ts.map (eval (origAlg (wfTermAlg ar hRval hRwar hSval hSwar hTerm)) α))).1 = _
      rw [wfTermMkApp_val ar f _ (by simpa using hlen), List.map_map]
      exact congrArg (Term.app f) (List.map_congr_left (fun u hu => ih u hu (hts u hu)))

/-- `wfTermAlg` weakly orients `R` and `S` and strictly orients `DP(R)`. -/
theorem wfTermAlg_orients {F : Type} (ar : F → Nat) {R S : TRS F Nat}
    (hRval : R.IsValid) (hRwar : R.WellArity ar)
    (hSval : S.IsValid) (hSwar : S.WellArity ar)
    (hTerm : RelTerminatingWF ar R S) :
    let alg := wfTermAlg ar hRval hRwar hSval hSwar hTerm
    TRSOrients R (algGe (origAlg alg)) ∧
    TRSOrients S (algGe (origAlg alg)) ∧
    TRSOrients (dpTRS R) (algGt alg) := by
  let alg := wfTermAlg ar hRval hRwar hSval hSwar hTerm
  refine ⟨?_, ?_, ?_⟩
  · intro rl hrl α
    change RedStar (fun x y => StepWF ar R x y ∨ StepWF ar S x y)
      (eval (origAlg alg) α rl.lhs).1 (eval (origAlg alg) α rl.rhs).1
    rw [eval_wfTermAlg ar hRval hRwar hSval hSwar hTerm α (hRwar rl hrl).1,
        eval_wfTermAlg ar hRval hRwar hSval hSwar hTerm α (hRwar rl hrl).2]
    exact RedStar.single (Or.inl ⟨Term.subst_wellArity (hRwar rl hrl).1 (fun x _ => (α x).2),
      ⟨rl, .hole, fun x => (α x).1, hrl, rfl, rfl⟩⟩)
  · intro rl hrl α
    change RedStar (fun x y => StepWF ar R x y ∨ StepWF ar S x y)
      (eval (origAlg alg) α rl.lhs).1 (eval (origAlg alg) α rl.rhs).1
    rw [eval_wfTermAlg ar hRval hRwar hSval hSwar hTerm α (hSwar rl hrl).1,
        eval_wfTermAlg ar hRval hRwar hSval hSwar hTerm α (hSwar rl hrl).2]
    exact RedStar.single (Or.inr ⟨Term.subst_wellArity (hSwar rl hrl).1 (fun x _ => (α x).2),
      ⟨rl, .hole, fun x => (α x).1, hrl, rfl, rfl⟩⟩)
  · rintro dp ⟨rl, f, g, ls, ts, hrl, hlhs, hsub, _, _, _, rfl⟩ α
    change RedPlus (wfTermQ ar R S)
      (eval alg α (markRoot rl.lhs)).1 (eval alg α (markRoot (.app g ts))).1
    have hlhs_wf : (Term.app f ls).WellArity ar := hlhs ▸ (hRwar rl hrl).1
    have ht_wf : (Term.app g ts).WellArity ar := Subterm.wellArity (hRwar rl hrl).2 hsub
    have hmark_eq : ∀ {h : F} {us : List (Term F Nat)}, (Term.app h us).WellArity ar →
        (eval alg α (markRoot (.app h us))).1 = (Term.app h us).subst (fun x => (α x).1) := by
      intro h us hus; rw [eval_markRoot_app]
      cases hus with
      | app hlen hus_wf =>
        simp only [Term.subst_app]
        change (wfTermMkApp ar h (us.map (eval (origAlg alg) α))).1 = _
        rw [wfTermMkApp_val ar h _ (by simpa using hlen), List.map_map]
        exact congrArg (Term.app h) (List.map_congr_left (fun u hu =>
          eval_wfTermAlg ar hRval hRwar hSval hSwar hTerm α (hus_wf u hu)))
    rw [hlhs, hmark_eq hlhs_wf, hmark_eq ht_wf]
    have hstep_R : StepWF ar R ((Term.app f ls).subst (fun x => (α x).1))
        (rl.rhs.subst (fun x => (α x).1)) :=
      ⟨Term.subst_wellArity hlhs_wf (fun x _ => (α x).2),
       ⟨rl, .hole, fun x => (α x).1, hrl, by rw [hlhs]; rfl, rfl⟩⟩
    exact RedPlus.single ⟨rl.rhs.subst (fun x => (α x).1),
      ⟨_, _, RedStar.refl _, hstep_R, RedStar.refl _⟩, Subterm.subst _ hsub⟩

/-- **Corollary 13 (Saito–Hirokawa 2024, §4):** A valid well-arity TRS `R` is terminating iff
`R ⊆ ≳_A` and `DP(R) ⊆ >_A` for some weakly monotone well-founded `(MarkedSym F)`-algebra. -/
theorem corollary13_dp_algebra_iff {F : Type} {ar : F → Nat} {R : TRS F Nat}
    (hRval : R.IsValid) (hRwar : R.WellArity ar) :
    TerminatingWF ar R ↔
      ∃ (A : Type) (alg : OrderedAlgebra (MarkedSym F) A),
        alg.ord.WellFounded ∧ TRSOrients R (algGe (origAlg alg)) ∧ TRSOrients (dpTRS R) (algGt alg) := by
  have hEmptyVal : (trsEmpty (F := F) (V := Nat)).IsValid := fun _ h => False.elim h
  have hEmptyWar : (trsEmpty (F := F) (V := Nat)).WellArity ar := fun _ h => False.elim h
  have hEmptyOri : ∀ (A : Type) (alg : OrderedAlgebra F A),
      TRSOrients (trsEmpty (F := F) (V := Nat)) (algGe alg) := fun _ _ _ h => False.elim h
  constructor
  · intro hTerm
    have hRel := (relTerminatingWF_empty_iff ar R).mpr hTerm
    refine ⟨{ t : Term F Nat // t.WellArity ar },
      wfTermAlg ar hRval hRwar hEmptyVal hEmptyWar hRel,
      wfTermAlg_wf ar hRval hRwar hEmptyVal hEmptyWar hRel,
      (wfTermAlg_orients ar hRval hRwar hEmptyVal hEmptyWar hRel).1,
      (wfTermAlg_orients ar hRval hRwar hEmptyVal hEmptyWar hRel).2.2⟩
  · rintro ⟨A, alg, hWF, hR, hDP⟩
    letI : DecidablePred (definedSyms R) := fun f => Classical.propDecidable (definedSyms R f)
    let L := aInducedLabeling (definedSyms R) alg
    let P := aInducedPrec (definedSyms R) alg
    let G := fun ls : LabSym L => ctorSyms R ls.sym
    have h21 := theorem21_dp_simulation (ar := ar) alg hWF hRval
    have hRelLab : RelTerminatingWF (labArity ar) (labelTRS (origAlg alg) L R)
        (trsUnion (labelTRS (origAlg alg) L trsEmpty) (decRulesRel ar L alg.ord.ge)) := by
      refine proposition19_prec_relTerminatingWF P h21.2.1 G
        (labelTRS_isValid _ _ hRval) (labelTRS_wellArity _ _ hRwar)
        (fun rl hrl => hrl.elim (fun ⟨_, _, hf, _⟩ => False.elim hf) (decRulesRel_isValid ar L _ rl))
        (fun rl hrl => hrl.elim (fun ⟨_, _, hf, _⟩ => False.elim hf) (decRulesRel_wellArity ar L _ rl))
        (h21.2.2.1 hDP) ?_
      rintro rl (⟨_, _, hf, _⟩ | hd)
      · exact False.elim hf
      · exact h21.2.2.2 rl hd
    have h7 := (theorem7_geser_semantic_labeling (origAlg alg) L hRval hRwar
      hEmptyVal hEmptyWar hR (hEmptyOri A (origAlg alg))).mpr hRelLab
    exact (relTerminatingWF_empty_iff ar R).mp h7

/-- Term algebra induced by a `ReductionPair (MarkedSym F) Nat` (§4, p. 13:7). -/
def reductionPairTermAlg {F : Type} (M : ReductionPair (MarkedSym F) Nat) :
    OrderedAlgebra (MarkedSym F) (Term (MarkedSym F) Nat) where
  default := .var 0
  interp := fun f ts => .app f ts
  ord := M.ord
  weakMono := fun f {xs ys} hrel => by
    suffices ∀ (l : List (Term (MarkedSym F) Nat)) {xs' ys'},
        ListRel M.ord.ge xs' ys' → M.ord.ge (.app f (l ++ xs')) (.app f (l ++ ys')) by
      simpa using this [] hrel
    intro l xs' ys' hlr; induction hlr generalizing l with
    | nil => exact M.ord.ge_refl _
    | @cons a b as bs hab _ ih =>
      have h1 := M.ge_ctx (.app f l .hole as) hab; simp only [Ctx.fill] at h1
      have h2 := ih (l ++ [b]); simp only [List.append_assoc, List.singleton_append] at h2
      exact M.ord.ge_trans h1 h2

/-- Evaluation in `reductionPairTermAlg M` coincides with substitution. -/
theorem eval_reductionPairTermAlg {F : Type} (M : ReductionPair (MarkedSym F) Nat)
    (α : Subst (MarkedSym F) Nat) (t : Term (MarkedSym F) Nat) :
    eval (reductionPairTermAlg M) α t = t.subst α := by
  induction t using Term.ind with
  | hvar x => simp
  | happ f ts ih =>
    simp only [eval_app, Term.subst_app, reductionPairTermAlg]
    exact congrArg (Term.app f) (List.map_congr_left (fun u hu => ih u hu))

/-- **Theorem 11 (Saito–Hirokawa 2024, §4; Arts–Giesl 2000; Giesl–Thiemann–Schneider-Kamp 2005):**
A valid well-arity TRS `R` is terminating iff there exists a reduction pair `(≳, >)` on
`Term (MarkedSym F) Nat` with `R ⊆ ≳` and `DP(R) ⊆ >`. -/
theorem theorem11_dp_reductionPair_iff {F : Type} {ar : F → Nat} {R : TRS F Nat}
    (hRval : R.IsValid) (hRwar : R.WellArity ar) :
    TerminatingWF ar R ↔
      ∃ M : ReductionPair (MarkedSym F) Nat,
        TRSOrients (liftTRS R) M.ord.ge ∧ TRSOrients (dpTRS R) M.ord.gt := by
  rw [corollary13_dp_algebra_iff hRval hRwar]
  constructor
  · rintro ⟨A, alg, hWF, hR, hDP⟩
    exact ⟨orderedAlgebra_reductionPair alg hWF, (trsOrients_liftTRS_algGe_iff alg R).mpr hR, hDP⟩
  · rintro ⟨M, hR, hDP⟩
    refine ⟨Term (MarkedSym F) Nat, reductionPairTermAlg M, M.wf, ?_, ?_⟩
    · exact (trsOrients_liftTRS_algGe_iff (reductionPairTermAlg M) R).mp (fun rl hrl α => by
        rw [eval_reductionPairTermAlg, eval_reductionPairTermAlg]; exact M.ge_subst α (hR rl hrl))
    · intro dp hdp α
      rw [eval_reductionPairTermAlg, eval_reductionPairTermAlg]; exact M.gt_subst α (hDP dp hdp)

/-! ## Section 4: Reusable Rank Order Pair and Arity Helpers -/

/-- Order pair on `α` induced by a `Nat`-valued rank (`rank y ≤ rank x`, `rank y < rank x`). -/
def natRankOrderPair {α : Type} (rank : α → Nat) : OrderPair α where
  ge := fun x y => rank y ≤ rank x
  gt := fun x y => rank y < rank x
  ge_refl := fun _ => Nat.le_refl _
  ge_trans := fun h1 h2 => Nat.le_trans h2 h1
  gt_irrefl := fun _ => Nat.lt_irrefl _
  gt_trans := fun h1 h2 => Nat.lt_trans h2 h1
  ge_gt_trans := fun h1 h2 => Nat.lt_of_lt_of_le h2 h1
  gt_ge_trans := fun h1 h2 => Nat.lt_of_le_of_lt h2 h1

/-- Every `natRankOrderPair` is well-founded. -/
theorem natRankOrderPair_wf {α : Type} (rank : α → Nat) : (natRankOrderPair rank).WellFounded :=
  InvImage.wf rank Nat.lt_wfRel.wf

/-- Helper for nullary `Term.WellArity`. -/
theorem wellArity_app0 {F V : Type} {ar : F → Nat} {f : F} (hf : ar f = 0) :
    (Term.app (V := V) f []).WellArity ar :=
  .app (by simp [hf]) (fun _ h => by cases h)

/-- Helper for unary `Term.WellArity`. -/
theorem wellArity_app1 {F V : Type} {ar : F → Nat} {f : F} {t : Term F V}
    (hf : ar f = 1) (ht : t.WellArity ar) : (Term.app f [t]).WellArity ar :=
  .app (by simp [hf]) (fun u hu => by cases hu with | head => exact ht | tail _ h => cases h)

/-- Helper for binary `Term.WellArity`. -/
theorem wellArity_app2 {F V : Type} {ar : F → Nat} {f : F} {t₁ t₂ : Term F V}
    (hf : ar f = 2) (h1 : t₁.WellArity ar) (h2 : t₂.WellArity ar) :
    (Term.app f [t₁, t₂]).WellArity ar :=
  .app (by simp [hf]) (fun u hu => by
    cases hu with | head => exact h1 | tail _ hu2 => cases hu2 with | head => exact h2 | tail _ h => cases h)

end PNP.SaitoHirokawa24MPOAndDPSimulationCore
