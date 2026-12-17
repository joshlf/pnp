/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic

/-!
# Directed Hypergraphs, Condition LCR-hyper, and Menger's Theorem (Khan and Vaidya 2021)

The graph-theoretic core of:
- Muhammad Samir Khan and Nitin H. Vaidya, *"Byzantine Consensus with Local Multicast
  Channels"*, DISC 2021, LIPIcs **209**, Art. 26, `doi:10.4230/LIPIcs.DISC.2021.26`; full version
  *"Byzantine Consensus in Directed Hypergraphs"*, `arXiv:2109.01205v1`.

## Main Contents

1. **Menger's theorem** (`menger`, `fan_menger`): the vertex form, proved from scratch by Göring's
   induction on the number of edges. The paper cites it as a textbook result.
2. **Conditions per digraph** (`DLCR`, `DAB`): the left-centre-right condition and the
   propagation condition for a digraph with a distinguished node set, and their equivalence
   `dlcr_iff_dab` (Theorem 7.3), plus the restriction lemma `dlcr_restrict` (Lemma 7.5).
3. **Directed hypergraphs** (`DHyp`): the split model `G.split X a` of the family `Λ_F(G)` on
   `V × Bool`, condition LCR-hyper (`LCRHyper`), condition AB-hyper (`ABHyper`), and
   `lcrHyper_iff_abHyper`.
4. **The source component** (`DHyp.source`) of `G - F`: Lemma 7.4 (`source_reach`) and
   Lemma 7.6 (`source_propagates`).
-/

set_option autoImplicit false

namespace PNP.KhanV21HypergraphModelCore

section Digraph

variable {W : Type} [DecidableEq W]

-- FROZEN
/-- A path for the relation `r`: a nonempty list of pairwise distinct nodes in which each node is
related to its successor. -/
def IsPathR (r : W → W → Prop) (p : List W) : Prop :=
  p ≠ [] ∧ p.Nodup ∧ p.IsChain r

-- FROZEN
/-- An `A`–`B` path in the digraph with edge set `D`: a path whose first node is in `A` and whose
last node is in `B`. -/
def IsABPath (D : Finset (W × W)) (A B : Finset W) (p : List W) : Prop :=
  IsPathR (fun x y => (x, y) ∈ D) p ∧ (∃ a ∈ A, p.head? = some a) ∧ (∃ b ∈ B, p.getLast? = some b)

-- FROZEN
/-- `S` separates `A` from `B` in `D`: every `A`–`B` path meets `S`. -/
def Separates (D : Finset (W × W)) (A B S : Finset W) : Prop :=
  ∀ p, IsABPath D A B p → ∃ x ∈ p, x ∈ S

-- FROZEN
/-- A linkage: a finite family of pairwise node-disjoint `A`–`B` paths. -/
def IsLinkage (D : Finset (W × W)) (A B : Finset W) (P : Finset (List W)) : Prop :=
  (∀ p ∈ P, IsABPath D A B p) ∧ ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ x ∈ p, x ∉ q

/-! ### List helpers -/

omit [DecidableEq W] in
/-- A list whose `head?` is `some s` is `s` followed by its tail. -/
theorem eq_cons_of_head? {l : List W} {s : W} (h : l.head? = some s) : l = s :: l.tail := by
  cases l with
  | nil => simp at h
  | cons a l => simp at h; subst h; rfl

omit [DecidableEq W] in
/-- The node reported by `head?` is a node of the list. -/
theorem mem_of_head?_eq {l : List W} {s : W} (h : l.head? = some s) : s ∈ l :=
  List.mem_of_mem_head? h

omit [DecidableEq W] in
/-- Appending to a nonempty list does not change its first node. -/
theorem head?_append_of_ne_nil {l l' : List W} (h : l ≠ []) : (l ++ l').head? = l.head? := by
  cases l with
  | nil => exact absurd rfl h
  | cons a l => rfl

omit [DecidableEq W] in
/-- Prepending a node to a nonempty list does not change its last node. -/
theorem getLast?_cons_of_ne_nil {a : W} {l : List W} (h : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by
  cases l with
  | nil => exact absurd rfl h
  | cons b l => exact List.getLast?_cons_cons

omit [DecidableEq W] in
/-- Gluing a chain ending at `s` to a chain starting at `s`, sharing `s` once, gives a chain. -/
theorem isChain_append_of_getLast (r : W → W → Prop) {p t : List W} {s : W}
    (hp : p.IsChain r) (hs : p.getLast? = some s) (ht : (s :: t).IsChain r) :
    (p ++ t).IsChain r := by
  rw [List.isChain_cons] at ht
  refine List.IsChain.append hp ht.2 ?_
  intro x hx y hy
  rw [hs] at hx
  cases hx
  exact ht.1 y hy

omit [DecidableEq W] in
/-- The last node of `p ++ t`, where `p` ends at `s`, is the last node of `s :: t`. -/
theorem getLast?_append_of_getLast {p t : List W} {s b : W} (hs : p.getLast? = some s)
    (hb : (s :: t).getLast? = some b) : (p ++ t).getLast? = some b := by
  cases t with
  | nil => simp at hb; subst hb; simpa using hs
  | cons c t => rw [List.getLast?_append_cons]; rw [List.getLast?_cons_cons] at hb; exact hb

/-- Splitting a list at its first node in `X`. -/
theorem exists_first_mem (X : Finset W) (l : List W) (h : ∃ z ∈ l, z ∈ X) :
    ∃ l₁ z l₂, l = l₁ ++ z :: l₂ ∧ z ∈ X ∧ ∀ w ∈ l₁, w ∉ X := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases ha : a ∈ X
    · exact ⟨[], a, l, rfl, ha, by simp⟩
    · obtain ⟨z, hz, hzX⟩ := h
      have hz' : z ∈ l := by
        rcases List.mem_cons.1 hz with rfl | hz
        · exact absurd hzX ha
        · exact hz
      obtain ⟨l₁, z', l₂, rfl, hz'X, hl₁⟩ := ih ⟨z, hz', hzX⟩
      refine ⟨a :: l₁, z', l₂, rfl, hz'X, ?_⟩
      intro w hw
      rcases List.mem_cons.1 hw with rfl | hw
      · exact ha
      · exact hl₁ w hw

/-- Splitting a list at its last node in `Y`. -/
theorem exists_last_mem (Y : Finset W) (l : List W) (h : ∃ z ∈ l, z ∈ Y) :
    ∃ l₁ z l₂, l = l₁ ++ z :: l₂ ∧ z ∈ Y ∧ ∀ w ∈ l₂, w ∉ Y := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases hl : ∃ z ∈ l, z ∈ Y
    · obtain ⟨l₁, z, l₂, rfl, hzY, hl₂⟩ := ih hl
      exact ⟨a :: l₁, z, l₂, rfl, hzY, hl₂⟩
    · obtain ⟨z, hz, hzY⟩ := h
      refine ⟨[], a, l, rfl, ?_, fun w hw hwY => hl ⟨w, hw, hwY⟩⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hzY
      · exact absurd ⟨z, hz, hzY⟩ hl

/-- Walk shortcutting (same statement as `exists_path_of_walk`, proved early for reuse). -/
theorem exists_path_of_walk_aux (r : W → W → Prop) (l : List W) (hl : l ≠ [])
    (hc : l.IsChain r) :
    ∃ p, IsPathR r p ∧ p.head? = l.head? ∧ p.getLast? = l.getLast? ∧ ∀ x ∈ p, x ∈ l := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a l ih =>
    by_cases hl0 : l = []
    · subst hl0
      exact ⟨[a], ⟨by simp, by simp, List.isChain_singleton a⟩, rfl, rfl, fun x hx => hx⟩
    · rw [List.isChain_cons] at hc
      obtain ⟨p, ⟨hpne, hpn, hpc⟩, hph, hpl, hpsub⟩ := ih hl0 hc.2
      by_cases ha : a ∈ p
      · obtain ⟨s, t, rfl⟩ := List.append_of_mem ha
        refine ⟨a :: t, ⟨by simp, hpn.of_append_right, hpc.right_of_append⟩, rfl, ?_, ?_⟩
        · rw [getLast?_cons_of_ne_nil hl0, ← hpl, List.getLast?_append_cons]
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · simp
          · exact List.mem_cons_of_mem a
              (hpsub x (List.mem_append_right s (List.mem_cons_of_mem a hx)))
      · refine ⟨a :: p, ⟨by simp, List.nodup_cons.2 ⟨ha, hpn⟩, ?_⟩, rfl, ?_, ?_⟩
        · rw [List.isChain_cons]
          refine ⟨fun y hy => hc.1 y ?_, hpc⟩
          rw [← hph]; exact hy
        · rw [getLast?_cons_of_ne_nil hl0, getLast?_cons_of_ne_nil hpne, hpl]
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · simp
          · exact List.mem_cons_of_mem a (hpsub x hx)

/-! ### Edge deletion -/

/-- A chain for `D` whose nodes other than the last avoid `e.1` is a chain for `D.erase e`. -/
theorem isChain_erase_of_fst (D : Finset (W × W)) (e : W × W) (l₁ : List W) (z : W)
    (h : (l₁ ++ [z]).IsChain (fun u v => (u, v) ∈ D)) (he : e.1 ∉ l₁) :
    (l₁ ++ [z]).IsChain (fun u v => (u, v) ∈ D.erase e) := by
  induction l₁ with
  | nil => exact List.isChain_singleton z
  | cons a l₁ ih =>
    rw [List.cons_append, List.isChain_cons] at h ⊢
    refine ⟨fun y hy => Finset.mem_erase.2 ⟨?_, h.1 y hy⟩,
      ih h.2 (fun h' => he (List.mem_cons_of_mem a h'))⟩
    intro hae; apply he; rw [← hae]; simp

/-- A chain for `D` whose nodes other than the first avoid `e.2` is a chain for `D.erase e`. -/
theorem isChain_erase_of_snd (D : Finset (W × W)) (e : W × W) (z : W) (l₂ : List W)
    (h : (z :: l₂).IsChain (fun u v => (u, v) ∈ D)) (he : e.2 ∉ l₂) :
    (z :: l₂).IsChain (fun u v => (u, v) ∈ D.erase e) := by
  induction l₂ generalizing z with
  | nil => exact List.isChain_singleton z
  | cons b l₂ ih =>
    rw [List.isChain_cons_cons] at h ⊢
    refine ⟨Finset.mem_erase.2 ⟨?_, h.1⟩, ih b h.2 (fun h' => he (List.mem_cons_of_mem b h'))⟩
    intro hzb; apply he; rw [← hzb]; simp

/-- A path for `D` that is not a chain for `D.erase e` traverses `e`, so it contains both ends
of `e`, and these are distinct. -/
theorem uses_edge (D : Finset (W × W)) (e : W × W) (l : List W)
    (h : l.IsChain (fun u v => (u, v) ∈ D))
    (hn : ¬ l.IsChain (fun u v => (u, v) ∈ D.erase e)) (hl : l.Nodup) :
    e.1 ∈ l ∧ e.2 ∈ l ∧ e.1 ≠ e.2 := by
  induction l with
  | nil => exact absurd List.isChain_nil hn
  | cons a l ih =>
    rw [List.isChain_cons] at h hn
    rw [List.nodup_cons] at hl
    by_cases hc : l.IsChain (fun u v => (u, v) ∈ D.erase e)
    · cases l with
      | nil => exact absurd ⟨by simp, hc⟩ hn
      | cons b l =>
        have hab : (a, b) ∈ D := h.1 b rfl
        have hne : (a, b) = e := by
          by_contra hne
          exact hn ⟨fun y hy => by
            cases hy; exact Finset.mem_erase.2 ⟨hne, hab⟩, hc⟩
        subst hne
        refine ⟨by simp, by simp, ?_⟩
        intro hab'
        apply hl.1
        simp only at hab'
        rw [hab']; simp
    · obtain ⟨h1, h2, h3⟩ := ih h.2 hc hl.2
      exact ⟨List.mem_cons_of_mem a h1, List.mem_cons_of_mem a h2, h3⟩

omit [DecidableEq W] in
/-- Paths survive enlarging the edge set. -/
theorem isABPath_mono {D D' : Finset (W × W)} (h : D ⊆ D') {A B : Finset W} {p : List W}
    (hp : IsABPath D A B p) : IsABPath D' A B p :=
  ⟨⟨hp.1.1, hp.1.2.1, hp.1.2.2.imp (fun _ _ huv => h huv)⟩, hp.2⟩

omit [DecidableEq W] in
/-- Linkages survive enlarging the edge set. -/
theorem isLinkage_mono {D D' : Finset (W × W)} (h : D ⊆ D') {A B : Finset W}
    {P : Finset (List W)} (hP : IsLinkage D A B P) : IsLinkage D' A B P :=
  ⟨fun p hp => isABPath_mono h (hP.1 p hp), hP.2⟩

/-! ### Separators -/

/-- With no edges, `A ∩ B` separates and the one-node paths on `A ∩ B` form a linkage. -/
theorem menger_empty (A B : Finset W) :
    ∃ S P, Separates (∅ : Finset (W × W)) A B S ∧ IsLinkage ∅ A B P ∧ S.card ≤ P.card := by
  refine ⟨A ∩ B, (A ∩ B).image (fun a => [a]), ?_, ⟨?_, ?_⟩, ?_⟩
  · intro p hp
    obtain ⟨⟨hne, -, hc⟩, ⟨a, ha, hpa⟩, ⟨b, hb, hpb⟩⟩ := hp
    rcases p with _ | ⟨c, _ | ⟨d, q⟩⟩
    · exact absurd rfl hne
    · simp at hpa hpb
      subst hpa; subst hpb
      exact ⟨c, by simp, Finset.mem_inter.2 ⟨ha, hb⟩⟩
    · rw [List.isChain_cons_cons] at hc
      simp at hc
  · intro p hp
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨ha, hb⟩ := Finset.mem_inter.1 ha
    exact ⟨⟨by simp, by simp, List.isChain_singleton a⟩, ⟨a, ha, rfl⟩, ⟨a, hb, rfl⟩⟩
  · intro p hp q hq hpq x hx hxq
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hq
    simp at hx hxq
    subst hx; subst hxq
    exact hpq rfl
  · rw [Finset.card_image_of_injOn]
    intro a _ b _ hab
    simpa using hab

omit [DecidableEq W] in
/-- Every pair of node sets has a separator of minimum size. -/
theorem exists_min_separator (D : Finset (W × W)) (A B : Finset W) :
    ∃ S0, Separates D A B S0 ∧ ∀ T, Separates D A B T → S0.card ≤ T.card := by
  classical
  have hex : ∃ n, ∃ S, Separates D A B S ∧ S.card = n := by
    refine ⟨A.card, A, ?_, rfl⟩
    intro p hp
    obtain ⟨a, ha, hpa⟩ := hp.2.1
    exact ⟨a, mem_of_head?_eq hpa, ha⟩
  obtain ⟨S0, hS0, hc⟩ := Nat.find_spec hex
  exact ⟨S0, hS0, fun T hT => hc ▸ Nat.find_min' hex ⟨T, hT, rfl⟩⟩

/-- Göring's prefix step: if `X ∋ e.1` separates `A` from `B` in `D`, then every `A`–`X`
separator in `D.erase e` separates `A` from `B` in `D` (cut each path at its first `X` node). -/
theorem separates_of_prefix (D : Finset (W × W)) (e : W × W) (A B X T : Finset W)
    (hX : Separates D A B X) (hx : e.1 ∈ X) (hT : Separates (D.erase e) A X T) :
    Separates D A B T := by
  intro p hp
  obtain ⟨l₁, z, l₂, rfl, hzX, hl₁⟩ := exists_first_mem X _ (hX _ hp)
  obtain ⟨⟨-, hnd, hc⟩, ⟨a, ha, hpa⟩, -⟩ := hp
  have heq : l₁ ++ z :: l₂ = (l₁ ++ [z]) ++ l₂ := by simp
  rw [heq] at hnd hc hpa
  rw [head?_append_of_ne_nil (by simp)] at hpa
  obtain ⟨u, hu, huT⟩ := hT (l₁ ++ [z])
    ⟨⟨by simp, hnd.of_append_left,
      isChain_erase_of_fst D e l₁ z hc.left_of_append (fun h => hl₁ _ h hx)⟩,
      ⟨a, ha, hpa⟩, ⟨z, hzX, List.getLast?_concat⟩⟩
  exact ⟨u, by rw [heq]; exact List.mem_append_left _ hu, huT⟩

/-- Göring's suffix step: if `Y ∋ e.2` separates `A` from `B` in `D`, then every `Y`–`B`
separator in `D.erase e` separates `A` from `B` in `D` (cut each path at its last `Y` node). -/
theorem separates_of_suffix (D : Finset (W × W)) (e : W × W) (A B Y T : Finset W)
    (hY : Separates D A B Y) (hy : e.2 ∈ Y) (hT : Separates (D.erase e) Y B T) :
    Separates D A B T := by
  intro p hp
  obtain ⟨l₁, z, l₂, rfl, hzY, hl₂⟩ := exists_last_mem Y _ (hY _ hp)
  obtain ⟨⟨-, hnd, hc⟩, -, ⟨b, hb, hpb⟩⟩ := hp
  rw [List.getLast?_append_cons] at hpb
  obtain ⟨u, hu, huT⟩ := hT (z :: l₂)
    ⟨⟨by simp, hnd.of_append_right,
      isChain_erase_of_snd D e z l₂ hc.right_of_append (fun h => hl₂ _ h hy)⟩,
      ⟨z, hzY, rfl⟩, ⟨b, hb, hpb⟩⟩
  exact ⟨u, List.mem_append_right _ hu, huT⟩

/-- A linkage into `X` with at least `|X|` paths ends at every node of `X`. -/
theorem linkage_cover_last (D : Finset (W × W)) (A X : Finset W) (P : Finset (List W))
    (hP : IsLinkage D A X P) (hc : X.card ≤ P.card) :
    ∀ s ∈ X, ∃ p ∈ P, p.getLast? = some s := by
  have hne : ∀ p ∈ P, p ≠ [] := fun p hp => (hP.1 p hp).1.1
  have hf : ∀ p (hp : p ∈ P), p.getLast (hne p hp) ∈ X := by
    intro p hp
    obtain ⟨b, hb, hpb⟩ := (hP.1 p hp).2.2
    rw [List.getLast?_eq_some_getLast (hne p hp)] at hpb
    cases hpb
    exact hb
  have hinj : ∀ p q (hp : p ∈ P) (hq : q ∈ P),
      p.getLast (hne p hp) = q.getLast (hne q hq) → p = q := by
    intro p q hp hq hpq
    by_contra hne'
    exact hP.2 p hp q hq hne' _ (List.getLast_mem _) (by rw [hpq]; exact List.getLast_mem _)
  intro s hs
  obtain ⟨p, hp, hps⟩ := Finset.surj_on_of_inj_on_of_card_le
    (fun p hp => p.getLast (hne p hp)) hf hinj hc s hs
  exact ⟨p, hp, by rw [hps]; exact List.getLast?_eq_some_getLast _⟩

/-- A linkage out of `Y` with at least `|Y|` paths starts at every node of `Y`. -/
theorem linkage_cover_head (D : Finset (W × W)) (Y B : Finset W) (P : Finset (List W))
    (hP : IsLinkage D Y B P) (hc : Y.card ≤ P.card) :
    ∀ s ∈ Y, ∃ p ∈ P, p.head? = some s := by
  have hne : ∀ p ∈ P, p ≠ [] := fun p hp => (hP.1 p hp).1.1
  have hf : ∀ p (hp : p ∈ P), p.head (hne p hp) ∈ Y := by
    intro p hp
    obtain ⟨b, hb, hpb⟩ := (hP.1 p hp).2.1
    rw [List.head?_eq_some_head (hne p hp)] at hpb
    cases hpb
    exact hb
  have hinj : ∀ p q (hp : p ∈ P) (hq : q ∈ P),
      p.head (hne p hp) = q.head (hne q hq) → p = q := by
    intro p q hp hq hpq
    by_contra hne'
    exact hP.2 p hp q hq hne' _ (List.head_mem _) (by rw [hpq]; exact List.head_mem _)
  intro s hs
  obtain ⟨p, hp, hps⟩ := Finset.surj_on_of_inj_on_of_card_le
    (fun p hp => p.head (hne p hp)) hf hinj hc s hs
  exact ⟨p, hp, by rw [hps]; exact List.head?_eq_some_head _⟩

/-- In a linkage that ends at every node of `X`, each path meets `X` only at its last node. -/
theorem linkage_meets_last (D : Finset (W × W)) (A X : Finset W) (P : Finset (List W))
    (hP : IsLinkage D A X P) (hcov : ∀ s ∈ X, ∃ p ∈ P, p.getLast? = some s) :
    ∀ p ∈ P, ∀ u ∈ p, u ∈ X → p.getLast? = some u := by
  intro p hp u hu huX
  obtain ⟨p', hp', hpu⟩ := hcov u huX
  by_cases h : p = p'
  · subst h; exact hpu
  · exact absurd hu (hP.2 p' hp' p hp (Ne.symm h) u (List.mem_of_getLast? hpu))

/-- In a linkage that starts at every node of `Y`, each path meets `Y` only at its first node. -/
theorem linkage_meets_head (D : Finset (W × W)) (Y B : Finset W) (P : Finset (List W))
    (hP : IsLinkage D Y B P) (hcov : ∀ s ∈ Y, ∃ p ∈ P, p.head? = some s) :
    ∀ p ∈ P, ∀ u ∈ p, u ∈ Y → p.head? = some u := by
  intro p hp u hu huY
  obtain ⟨p', hp', hpu⟩ := hcov u huY
  by_cases h : p = p'
  · subst h; exact hpu
  · exact absurd hu (hP.2 p' hp' p hp (Ne.symm h) u (mem_of_head?_eq hpu))

/-- An `A`–`X` path meeting `X` only at its end and a `Y`–`B` path meeting `Y` only at its start
can share only nodes of an `A`–`B` separator `S ⊆ X ∩ Y`: otherwise the walk through a shared
node outside `S` would contain an `A`–`B` path avoiding `S`. -/
theorem meet_mem (D : Finset (W × W)) (A B X Y S : Finset W) (hS : Separates D A B S)
    (hSX : S ⊆ X) (hSY : S ⊆ Y) (p q : List W)
    (hp : IsABPath D A X p) (hq : IsABPath D Y B q)
    (hpX : ∀ u ∈ p, u ∈ X → p.getLast? = some u)
    (hqY : ∀ u ∈ q, u ∈ Y → q.head? = some u) (z : W) (hzp : z ∈ p) (hzq : z ∈ q) :
    z ∈ S := by
  by_contra hzS
  obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem hzp
  obtain ⟨q₁, q₂, rfl⟩ := List.append_of_mem hzq
  obtain ⟨⟨-, hpn, hpc⟩, ⟨a, ha, hpa⟩, -⟩ := hp
  obtain ⟨⟨-, hqn, hqc⟩, -, ⟨b, hb, hqb⟩⟩ := hq
  have hpeq : p₁ ++ z :: p₂ = (p₁ ++ [z]) ++ p₂ := by simp
  have hqeq : q₁ ++ z :: q₂ = (q₁ ++ [z]) ++ q₂ := by simp
  have hpc' : (p₁ ++ [z]).IsChain (fun u v => (u, v) ∈ D) := by
    rw [hpeq] at hpc; exact hpc.left_of_append
  have hw : (p₁ ++ z :: q₂).IsChain (fun u v => (u, v) ∈ D) := by
    have := isChain_append_of_getLast _ hpc' List.getLast?_concat hqc.right_of_append
    simpa using this
  obtain ⟨w, hwp, hwh, hwl, hwsub⟩ := exists_path_of_walk_aux _ (p₁ ++ z :: q₂) (by simp) hw
  have hwa : w.head? = some a := by
    rw [hwh, ← hpa, hpeq, show p₁ ++ z :: q₂ = (p₁ ++ [z]) ++ q₂ by simp,
      head?_append_of_ne_nil (l := p₁ ++ [z]) (l' := q₂) (by simp),
      head?_append_of_ne_nil (l := p₁ ++ [z]) (l' := p₂) (by simp)]
  have hwb : w.getLast? = some b := by
    rw [hwl, List.getLast?_append_cons]; rw [List.getLast?_append_cons] at hqb; exact hqb
  obtain ⟨u, hu, huS⟩ := hS w ⟨hwp, ⟨a, ha, hwa⟩, ⟨b, hb, hwb⟩⟩
  rcases List.mem_append.1 (hwsub u hu) with hu1 | hu2
  · have hl := hpX u (List.mem_append_left _ hu1) (hSX huS)
    rw [List.getLast?_append_cons] at hl
    exact (List.nodup_append.1 hpn).2.2 u hu1 u (List.mem_of_getLast? hl) rfl
  · rcases List.mem_cons.1 hu2 with rfl | hu2
    · exact hzS huS
    · have hh := hqY u (List.mem_append_right _ (List.mem_cons_of_mem _ hu2)) (hSY huS)
      rw [hqeq, head?_append_of_ne_nil (by simp)] at hh
      rw [hqeq] at hqn
      exact (List.nodup_append.1 hqn).2.2 u (mem_of_head?_eq hh) u hu2 rfl

/-- Gluing: `A`–`s` paths `pp s` and `s`–`B` paths `qq s`, for `s ∈ X`, that are disjoint
except where they must meet, glue to a linkage with `|X|` paths. -/
theorem glue (D : Finset (W × W)) (A B X : Finset W) (pp qq : W → List W)
    (hp : ∀ s ∈ X, IsPathR (fun u v => (u, v) ∈ D) (pp s) ∧ (∃ a ∈ A, (pp s).head? = some a) ∧
      (pp s).getLast? = some s)
    (hq : ∀ s ∈ X, IsPathR (fun u v => (u, v) ∈ D) (qq s) ∧ (qq s).head? = some s ∧
      ∃ b ∈ B, (qq s).getLast? = some b)
    (hpp : ∀ s ∈ X, ∀ t ∈ X, s ≠ t → ∀ z ∈ pp s, z ∉ pp t)
    (hqq : ∀ s ∈ X, ∀ t ∈ X, s ≠ t → ∀ z ∈ qq s, z ∉ qq t)
    (hpq : ∀ s ∈ X, ∀ t ∈ X, ∀ z ∈ pp s, z ∉ (qq t).tail) :
    ∃ P, IsLinkage D A B P ∧ X.card ≤ P.card := by
  have hmem : ∀ s ∈ X, s ∈ pp s := fun s hs => List.mem_of_getLast? (hp s hs).2.2
  have hinj : Set.InjOn (fun s => pp s ++ (qq s).tail) X := by
    intro s hs t ht hst
    by_contra hne
    have h' : s ∈ pp s ++ (qq s).tail := List.mem_append_left _ (hmem s hs)
    have h'' : s ∈ pp t ++ (qq t).tail := by
      have hst' : pp s ++ (qq s).tail = pp t ++ (qq t).tail := hst
      rwa [hst'] at h'
    rcases List.mem_append.1 h'' with h | h
    · exact hpp s hs t ht hne s (hmem s hs) h
    · exact hpq s hs t ht s (hmem s hs) h
  refine ⟨X.image (fun s => pp s ++ (qq s).tail), ⟨?_, ?_⟩, ?_⟩
  · intro g hg
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨⟨hpne, hpn, hpc⟩, ⟨a, ha, hpa⟩, hpl⟩ := hp s hs
    obtain ⟨⟨-, hqn, hqc⟩, hqh, ⟨b, hb, hqb⟩⟩ := hq s hs
    have hqe := eq_cons_of_head? hqh
    rw [hqe] at hqn hqc hqb
    refine ⟨⟨by simp [hpne], List.nodup_append.2 ⟨hpn, (List.nodup_cons.1 hqn).2,
      fun u hu v hv huv => hpq s hs s hs u hu (huv ▸ hv)⟩,
      isChain_append_of_getLast _ hpc hpl hqc⟩, ⟨a, ha, ?_⟩,
      ⟨b, hb, getLast?_append_of_getLast hpl hqb⟩⟩
    rw [head?_append_of_ne_nil hpne, hpa]
  · intro g hg g' hg' hne z hz hz'
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hg
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hg'
    have hst : s ≠ t := fun h => hne (h ▸ rfl)
    rcases List.mem_append.1 hz with h1 | h1 <;> rcases List.mem_append.1 hz' with h2 | h2
    · exact hpp s hs t ht hst z h1 h2
    · exact hpq s hs t ht z h1 h2
    · exact hpq t ht s hs z h2 h1
    · exact hqq s hs t ht hst z (List.mem_of_mem_tail h1) (List.mem_of_mem_tail h2)
  · rw [Finset.card_image_of_injOn hinj]

/-- Menger's theorem by induction on the number of edges (Göring's proof). -/
theorem menger_card (n : ℕ) : ∀ (D : Finset (W × W)) (A B : Finset W), D.card = n →
    ∃ S P, Separates D A B S ∧ IsLinkage D A B P ∧ S.card ≤ P.card := by
  induction n with
  | zero =>
    intro D A B hD
    rw [Finset.card_eq_zero.1 hD]
    exact menger_empty A B
  | succ n ih =>
    intro D A B hD
    obtain ⟨⟨x, y⟩, he⟩ : D.Nonempty := by rw [← Finset.card_pos, hD]; omega
    have hD' : (D.erase (x, y)).card = n := by rw [Finset.card_erase_of_mem he, hD]; rfl
    have hsub : D.erase (x, y) ⊆ D := Finset.erase_subset _ _
    obtain ⟨S0, hS0, hmin⟩ := exists_min_separator D A B
    obtain ⟨S', P', hS', hP', hcard'⟩ := ih (D.erase (x, y)) A B hD'
    by_cases hk : S0.card ≤ P'.card
    · exact ⟨S0, P', hS0, isLinkage_mono hsub hP', hk⟩
    have hns : ¬ Separates D A B S' := fun h => hk (le_trans (hmin S' h) hcard')
    have hex : ∃ p, IsABPath D A B p ∧ ∀ u ∈ p, u ∉ S' := by
      by_contra hc
      apply hns
      intro p hp
      by_contra hp'
      exact hc ⟨p, hp, fun u hu huS => hp' ⟨u, hu, huS⟩⟩
    obtain ⟨p0, hp0, hp0S⟩ := hex
    have hnc : ¬ p0.IsChain (fun u v => (u, v) ∈ D.erase (x, y)) := fun hc => by
      obtain ⟨u, hu, huS⟩ := hS' p0 ⟨⟨hp0.1.1, hp0.1.2.1, hc⟩, hp0.2⟩
      exact hp0S u hu huS
    obtain ⟨hx0, hy0, hxy⟩ := uses_edge D (x, y) p0 hp0.1.2.2 hnc hp0.1.2.1
    have hxS : x ∉ S' := hp0S x hx0
    have hyS : y ∉ S' := hp0S y hy0
    have hxy : x ≠ y := hxy
    -- `X = S' ∪ {x}` and `Y = S' ∪ {y}` separate `A` from `B` in `D`.
    have hXsep : Separates D A B (insert x S') := by
      intro p hp
      by_cases hc : p.IsChain (fun u v => (u, v) ∈ D.erase (x, y))
      · obtain ⟨u, hu, huS⟩ := hS' p ⟨⟨hp.1.1, hp.1.2.1, hc⟩, hp.2⟩
        exact ⟨u, hu, Finset.mem_insert_of_mem huS⟩
      · exact ⟨x, (uses_edge D (x, y) p hp.1.2.2 hc hp.1.2.1).1, Finset.mem_insert_self x S'⟩
    have hYsep : Separates D A B (insert y S') := by
      intro p hp
      by_cases hc : p.IsChain (fun u v => (u, v) ∈ D.erase (x, y))
      · obtain ⟨u, hu, huS⟩ := hS' p ⟨⟨hp.1.1, hp.1.2.1, hc⟩, hp.2⟩
        exact ⟨u, hu, Finset.mem_insert_of_mem huS⟩
      · exact ⟨y, (uses_edge D (x, y) p hp.1.2.2 hc hp.1.2.1).2.1, Finset.mem_insert_self y S'⟩
    have hXc : (insert x S').card = S'.card + 1 := Finset.card_insert_of_notMem hxS
    have hYc : (insert y S').card = S'.card + 1 := Finset.card_insert_of_notMem hyS
    obtain ⟨T1, P1, hT1, hP1, hc1⟩ := ih (D.erase (x, y)) A (insert x S') hD'
    obtain ⟨T2, P2, hT2, hP2, hc2⟩ := ih (D.erase (x, y)) (insert y S') B hD'
    have h1 : S0.card ≤ T1.card := hmin T1
      (separates_of_prefix D (x, y) A B _ T1 hXsep (Finset.mem_insert_self x S') hT1)
    have h2 : S0.card ≤ T2.card := hmin T2
      (separates_of_suffix D (x, y) A B _ T2 hYsep (Finset.mem_insert_self y S') hT2)
    have hcov1 := linkage_cover_last _ A _ P1 hP1 (by omega)
    have hcov2 := linkage_cover_head _ _ B P2 hP2 (by omega)
    have hpX := linkage_meets_last _ A _ P1 hP1 hcov1
    have hqY := linkage_meets_head _ _ B P2 hP2 hcov2
    have hmeet : ∀ p ∈ P1, ∀ q ∈ P2, ∀ z ∈ p, z ∈ q → z ∈ S' :=
      fun p hp q hq z hzp hzq => meet_mem _ A B _ _ S' hS' (Finset.subset_insert _ _)
        (Finset.subset_insert _ _) p q (hP1.1 p hp) (hP2.1 q hq) (hpX p hp) (hqY q hq) z hzp hzq
    -- Choose the `A`–`s` path and the `s`–`B` path for every `s`.
    have hpp : ∀ s, ∃ p, s ∈ insert x S' → p ∈ P1 ∧ p.getLast? = some s := fun s => by
      by_cases hs : s ∈ insert x S'
      · obtain ⟨p, hp, hps⟩ := hcov1 s hs; exact ⟨p, fun _ => ⟨hp, hps⟩⟩
      · exact ⟨[], fun h => absurd h hs⟩
    have hqq : ∀ s, ∃ q, s ∈ insert y S' → q ∈ P2 ∧ q.head? = some s := fun s => by
      by_cases hs : s ∈ insert y S'
      · obtain ⟨q, hq, hqs⟩ := hcov2 s hs; exact ⟨q, fun _ => ⟨hq, hqs⟩⟩
      · exact ⟨[], fun h => absurd h hs⟩
    choose pp hpp using hpp
    choose q0 hq0 using hqq
    have hyY : y ∈ insert y S' := Finset.mem_insert_self y S'
    have hSY : ∀ s ∈ S', s ∈ insert y S' := fun s hs => Finset.mem_insert_of_mem hs
    have hSX : ∀ s ∈ S', s ∈ insert x S' := fun s hs => Finset.mem_insert_of_mem hs
    have hxX : x ∈ insert x S' := Finset.mem_insert_self x S'
    have hXS : ∀ s ∈ insert x S', s ≠ x → s ∈ S' := fun s hs hsx => by
      rcases Finset.mem_insert.1 hs with h | h
      · exact absurd h hsx
      · exact h
    -- The path `q0 y` avoids `x`.
    have hxq0y : x ∉ q0 y := fun h => hxS (hmeet _ (hpp x hxX).1 _ (hq0 y hyY).1 x
      (List.mem_of_getLast? (hpp x hxX).2) h)
    suffices hg : ∃ P, IsLinkage D A B P ∧ (insert x S').card ≤ P.card by
      obtain ⟨P, hP, hPc⟩ := hg
      exact ⟨insert x S', P, hXsep, hP, hPc⟩
    refine glue D A B (insert x S') pp
      (fun s => if s = x then x :: q0 y else q0 s) ?_ ?_ ?_ ?_ ?_
    · intro s hs
      obtain ⟨hp, hps⟩ := hpp s hs
      obtain ⟨hpath, hph, -⟩ := hP1.1 _ hp
      exact ⟨⟨hpath.1, hpath.2.1, hpath.2.2.imp (fun _ _ huv => hsub huv)⟩, hph, hps⟩
    · intro s hs
      by_cases hsx : s = x
      · subst hsx
        simp only [ite_true]
        obtain ⟨hq, hqh⟩ := hq0 y hyY
        obtain ⟨⟨hqne, hqn, hqc⟩, -, ⟨b, hb, hqb⟩⟩ := hP2.1 _ hq
        refine ⟨⟨by simp, List.nodup_cons.2 ⟨hxq0y, hqn⟩, ?_⟩, rfl, ⟨b, hb, ?_⟩⟩
        · rw [List.isChain_cons]
          refine ⟨fun v hv => ?_, hqc.imp (fun _ _ huv => hsub huv)⟩
          rw [hqh] at hv
          cases hv
          exact he
        · rw [getLast?_cons_of_ne_nil hqne]; exact hqb
      · simp only [hsx, ite_false]
        obtain ⟨hq, hqh⟩ := hq0 s (hSY s (hXS s hs hsx))
        obtain ⟨hpath, -, hqb⟩ := hP2.1 _ hq
        exact ⟨⟨hpath.1, hpath.2.1, hpath.2.2.imp (fun _ _ huv => hsub huv)⟩, hqh, hqb⟩
    · intro s hs t ht hst z hzs hzt
      have hne : pp s ≠ pp t := fun h => hst (by
        have h1 := (hpp s hs).2
        rw [h, (hpp t ht).2] at h1
        cases h1; rfl)
      exact hP1.2 _ (hpp s hs).1 _ (hpp t ht).1 hne z hzs hzt
    · -- The `s`–`B` paths are pairwise disjoint.
      have key : ∀ t ∈ insert x S', t ≠ x → ∀ z ∈ x :: q0 y, z ∉ q0 t := by
        intro t ht htx z hz hzt
        have htS := hXS t ht htx
        obtain ⟨hqt, hqth⟩ := hq0 t (hSY t htS)
        rcases List.mem_cons.1 hz with rfl | hz
        · exact hxS (hmeet _ (hpp z hxX).1 _ hqt z (List.mem_of_getLast? (hpp z hxX).2) hzt)
        · have hne : q0 y ≠ q0 t := fun h => by
            have h1 := (hq0 y hyY).2
            rw [h, hqth] at h1
            cases h1
            exact hyS htS
          exact hP2.2 _ (hq0 y hyY).1 _ hqt hne z hz hzt
      intro s hs t ht hst z hzs hzt
      by_cases hsx : s = x
      · subst hsx
        have htx : t ≠ s := Ne.symm hst
        simp only [htx, ite_false, ite_true] at hzs hzt
        exact key t ht htx z hzs hzt
      · by_cases htx : t = x
        · subst htx
          simp only [hsx, ite_false, ite_true] at hzs hzt
          exact key s hs hsx z hzt hzs
        · simp only [hsx, htx, ite_false] at hzs hzt
          have hsS := hXS s hs hsx
          have htS := hXS t ht htx
          have hne : q0 s ≠ q0 t := fun h => by
            have h1 := (hq0 s (hSY s hsS)).2
            rw [h, (hq0 t (hSY t htS)).2] at h1
            cases h1
            exact hst rfl
          exact hP2.2 _ (hq0 s (hSY s hsS)).1 _ (hq0 t (hSY t htS)).1 hne z hzs hzt
    · -- An `A`–`s` path avoids the tail of every `t`–`B` path.
      intro s hs t ht z hzs hzt
      have hp := (hpp s hs).1
      by_cases htx : t = x
      · subst htx
        simp only [ite_true, List.tail_cons] at hzt
        obtain ⟨hq, hqh⟩ := hq0 y hyY
        have hzS := hmeet _ hp _ hq z hzs hzt
        have := hqY _ hq z hzt (hSY z hzS)
        rw [hqh] at this
        cases this
        exact hyS hzS
      · simp only [htx, ite_false] at hzt
        have htS := hXS t ht htx
        obtain ⟨hq, hqh⟩ := hq0 t (hSY t htS)
        have hzq := List.mem_of_mem_tail hzt
        have hzS := hmeet _ hp _ hq z hzs hzq
        have := hqY _ hq z hzq (hSY z hzS)
        rw [hqh] at this
        cases this
        have hn := (hP2.1 _ hq).1.2.1
        rw [eq_cons_of_head? hqh] at hn hzt
        exact (List.nodup_cons.1 hn).1 hzt

-- FROZEN
/-- **Menger's theorem (vertex form, set-to-set).** Every finite digraph has an `A`–`B` separator
that is no larger than some `A`–`B` linkage. Prove it from scratch (e.g. Göring's induction on
the number of edges: pick a minimum separator, delete an edge `(x, y)`, and glue an `A`–`X`
linkage to a `Y`–`B` linkage for `X = S' ∪ {x}`, `Y = S' ∪ {y}`). -/
theorem menger (D : Finset (W × W)) (A B : Finset W) :
    ∃ S P, Separates D A B S ∧ IsLinkage D A B P ∧ S.card ≤ P.card := by
  exact menger_card D.card D A B rfl

-- FROZEN
/-- A path for `adj` inside the node set `M`, from some node of `A`, ending at `v`. These are the
"`Av`-paths in `G[M]`" of the paper. -/
def IsFanPath (adj : W → W → Prop) (M A : Finset W) (v : W) (p : List W) : Prop :=
  IsPathR adj p ∧ (∀ x ∈ p, x ∈ M) ∧ (∃ a ∈ A, p.head? = some a) ∧ p.getLast? = some v

-- FROZEN
/-- A family of `Av`-paths inside `M` that pairwise share no node other than `v`. -/
def IsFan (adj : W → W → Prop) (M A : Finset W) (v : W) (P : Finset (List W)) : Prop :=
  (∀ p ∈ P, IsFanPath adj M A v p) ∧ ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∀ x ∈ p, x ∈ q → x = v

-- FROZEN
/-- Easy direction of Menger: a fan is no larger than any set of nodes, avoiding `v`, that meets
every `Av`-path. -/
theorem fan_card_le_of_separator (adj : W → W → Prop) (M A S : Finset W) (v : W)
    (P : Finset (List W)) (hP : IsFan adj M A v P) (hv : v ∉ S)
    (hS : ∀ p, IsFanPath adj M A v p → ∃ x ∈ p, x ∈ S) : P.card ≤ S.card := by
  have hsel : ∀ p, ∃ x, p ∈ P → x ∈ p ∧ x ∈ S := fun p => by
    by_cases hp : p ∈ P
    · obtain ⟨x, hx, hxS⟩ := hS p (hP.1 p hp); exact ⟨x, fun _ => ⟨hx, hxS⟩⟩
    · exact ⟨v, fun h => absurd h hp⟩
  choose f hf using hsel
  refine Finset.card_le_card_of_injOn f (fun p hp => (hf p hp).2) ?_
  intro p hp q hq hpq
  by_contra hne
  have hxq : f p ∈ q := by rw [hpq]; exact (hf q hq).1
  have hfv := hP.2 p hp q hq hne (f p) (hf p hp).1 hxq
  exact hv (hfv ▸ (hf p hp).2)

omit [DecidableEq W] in
/-- A chain for `D` that starts in `M`, where every edge of `D` ends in `M`, lies in `M`. -/
theorem forall_mem_of_isChain (D : Finset (W × W)) (M : Finset W)
    (hD : ∀ u w, (u, w) ∈ D → w ∈ M) (l : List W) (hc : l.IsChain (fun u w => (u, w) ∈ D))
    (a : W) (ha : l.head? = some a) (haM : a ∈ M) : ∀ x ∈ l, x ∈ M := by
  induction l generalizing a with
  | nil => simp
  | cons c l ih =>
    simp at ha
    subst ha
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact haM
    · cases l with
      | nil => simp at hx
      | cons d l =>
        rw [List.isChain_cons_cons] at hc
        exact ih hc.2 d rfl (hD _ _ hc.1) x hx

omit [DecidableEq W] in
/-- A chain for `r` lying in `M` is a chain for any `s` implied by `r` on `M`. -/
theorem isChain_of_forall_mem (r s : W → W → Prop) (M : Finset W) (l : List W)
    (hrs : ∀ x ∈ M, ∀ y ∈ M, r x y → s x y) (hM : ∀ x ∈ l, x ∈ M) (h : l.IsChain r) :
    l.IsChain s := by
  induction l with
  | nil => exact List.isChain_nil
  | cons a l ih =>
    rw [List.isChain_cons] at h ⊢
    exact ⟨fun y hy => hrs a (hM a (by simp)) y
      (hM y (List.mem_cons_of_mem a (List.mem_of_mem_head? hy))) (h.1 y hy),
      ih (fun x hx => hM x (List.mem_cons_of_mem a hx)) h.2⟩

-- FROZEN
/-- Hard direction of Menger, fan form: if every fan has at most `k` paths, then some set of at
most `k` nodes, not containing `v`, meets every `Av`-path inside `M`. Derive it from `menger`
applied to the edges of `adj` inside `M.erase v`, with `A ∩ M.erase v` and the in-neighbours of
`v` in `M.erase v` as the two sides. -/
theorem fan_menger (adj : W → W → Prop) [DecidableRel adj] (M A : Finset W) (v : W)
    (hv : v ∉ A) (k : ℕ) (h : ∀ P, IsFan adj M A v P → P.card ≤ k) :
    ∃ S : Finset W, v ∉ S ∧ S.card ≤ k ∧ ∀ p, IsFanPath adj M A v p → ∃ x ∈ p, x ∈ S := by
  by_cases hvM : v ∈ M
  swap
  · refine ⟨∅, by simp, by simp, fun p hp => ?_⟩
    exact absurd (hp.2.1 v (List.mem_of_getLast? hp.2.2.2)) hvM
  obtain ⟨D, hD⟩ : ∃ D : Finset (W × W),
      ∀ u w, (u, w) ∈ D ↔ u ∈ M.erase v ∧ w ∈ M.erase v ∧ adj u w :=
    ⟨(M.erase v ×ˢ M.erase v).filter (fun e => adj e.1 e.2), fun u w => by
      simp only [Finset.mem_filter, Finset.mem_product, and_assoc]⟩
  obtain ⟨B', hB'⟩ : ∃ B' : Finset W, ∀ u, u ∈ B' ↔ u ∈ M.erase v ∧ adj u v :=
    ⟨(M.erase v).filter (fun u => adj u v), fun u => Finset.mem_filter⟩
  obtain ⟨S, P, hS, hP, hc⟩ := menger D (A ∩ M.erase v) B'
  have hnodes : ∀ p ∈ P, ∀ x ∈ p, x ∈ M.erase v := fun p hp => by
    obtain ⟨⟨-, -, hpc⟩, ⟨a, ha, hpa⟩, -⟩ := hP.1 p hp
    exact forall_mem_of_isChain D (M.erase v) (fun u w h => ((hD u w).1 h).2.1) p hpc a hpa
      (Finset.mem_inter.1 ha).2
  have hfan : IsFan adj M A v (P.image (fun p => p ++ [v])) := by
    refine ⟨?_, ?_⟩
    · intro g hg
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hg
      obtain ⟨⟨hpne, hpn, hpc⟩, ⟨a, ha, hpa⟩, ⟨b, hb, hpb⟩⟩ := hP.1 p hp
      have hvp : v ∉ p := fun h => by simpa using hnodes p hp v h
      refine ⟨⟨by simp, List.nodup_append.2 ⟨hpn, List.nodup_singleton v, ?_⟩, ?_⟩, ?_,
        ⟨a, (Finset.mem_inter.1 ha).1, ?_⟩, List.getLast?_concat⟩
      · intro u hu w hw huw
        simp at hw
        subst hw; subst huw
        exact hvp hu
      · refine List.IsChain.append (hpc.imp (fun u w h => ((hD u w).1 h).2.2))
          (List.isChain_singleton v) ?_
        intro u hu w hw
        rw [hpb] at hu
        cases hu
        cases hw
        exact ((hB' b).1 hb).2
      · intro u hu
        rcases List.mem_append.1 hu with hu | hu
        · exact Finset.mem_of_mem_erase (hnodes p hp u hu)
        · simp at hu; subst hu; exact hvM
      · rw [head?_append_of_ne_nil hpne]; exact hpa
    · intro g hg g' hg' hne u hu hu'
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hg
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hg'
      have hpq : p ≠ q := fun h => hne (h ▸ rfl)
      rcases List.mem_append.1 hu with hu | hu
      · rcases List.mem_append.1 hu' with hu' | hu'
        · exact absurd hu' (hP.2 p hp q hq hpq u hu)
        · simpa using hu'
      · simpa using hu
  have hcard : (P.image (fun p => p ++ [v])).card = P.card :=
    Finset.card_image_of_injOn (fun p _ q _ h => List.append_cancel_right h)
  refine ⟨S.erase v, by simp, ?_, ?_⟩
  · have hk := h _ hfan
    rw [hcard] at hk
    exact le_trans Finset.card_erase_le (le_trans hc hk)
  · intro p hp
    obtain ⟨⟨hpne, hpn, hpc⟩, hpM, ⟨a, ha, hpa⟩, hpv⟩ := hp
    obtain ⟨q, rfl⟩ := List.getLast?_eq_some_iff.1 hpv
    have hvq : v ∉ q := fun h => (List.nodup_append.1 hpn).2.2 v h v (by simp) rfl
    have hqM : ∀ x ∈ q, x ∈ M.erase v := fun x hx =>
      Finset.mem_erase.2 ⟨fun h => hvq (h ▸ hx), hpM x (List.mem_append_left _ hx)⟩
    have hqne : q ≠ [] := by
      rintro rfl
      simp at hpa
      subst hpa
      exact hv ha
    rw [head?_append_of_ne_nil hqne] at hpa
    obtain ⟨x, hx, hxS⟩ := hS q ⟨⟨hqne, hpn.of_append_left,
      isChain_of_forall_mem adj (fun u w => (u, w) ∈ D) (M.erase v) q
        (fun x hx y hy hxy => (hD x y).2 ⟨hx, hy, hxy⟩) hqM hpc.left_of_append⟩,
      ⟨a, Finset.mem_inter.2 ⟨ha, hqM a (mem_of_head?_eq hpa)⟩, hpa⟩,
      ⟨q.getLast hqne, (hB' _).2 ⟨hqM _ (List.getLast_mem hqne),
        hpc.rel_getLast_head_of_append hqne (by simp)⟩,
        List.getLast?_eq_some_getLast hqne⟩⟩
    exact ⟨x, List.mem_append_left _ hx, Finset.mem_erase.2 ⟨fun h => hvq (h ▸ hx), hxS⟩⟩

-- FROZEN
/-- Every walk contains a path with the same endpoints using only nodes of the walk. -/
theorem exists_path_of_walk (r : W → W → Prop) (l : List W) (hl : l ≠ []) (hc : l.IsChain r) :
    ∃ p, IsPathR r p ∧ p.head? = l.head? ∧ p.getLast? = l.getLast? ∧ ∀ x ∈ p, x ∈ l := by
  exact exists_path_of_walk_aux r l hl hc

-- FROZEN
/-- A walk from outside `Y` into `Y` has a step from a node outside `Y` to a node inside `Y`. -/
theorem exists_entry_step (r : W → W → Prop) (Y : Finset W) (l : List W) (hc : l.IsChain r)
    (a b : W) (ha : l.head? = some a) (hb : l.getLast? = some b) (haY : a ∉ Y) (hbY : b ∈ Y) :
    ∃ x y, x ∈ l ∧ y ∈ l ∧ x ∉ Y ∧ y ∈ Y ∧ r x y := by
  induction l generalizing a with
  | nil => simp at ha
  | cons c l ih =>
    simp at ha
    subst ha
    cases l with
    | nil =>
      simp at hb
      subst hb
      exact absurd hbY haY
    | cons d l =>
      rw [List.isChain_cons_cons] at hc
      by_cases hd : d ∈ Y
      · exact ⟨c, d, by simp, by simp, haY, hd, hc.1⟩
      · rw [List.getLast?_cons_cons] at hb
        obtain ⟨x, y, hx, hy, hxY, hyY, hr⟩ := ih hc.2 d rfl hb hd
        exact ⟨x, y, List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hy, hxY, hyY, hr⟩

end Digraph

section Generic

variable {W : Type} [DecidableEq W]

/-- `inNb adj A B` is the paper's `Γ(A, B)`: the nodes of `A` that have an out-neighbour in `B`. -/
def inNb (adj : W → W → Prop) [DecidableRel adj] (A B : Finset W) : Finset W :=
  A.filter (fun u => ∃ w ∈ B, adj u w)

omit [DecidableEq W] in
/-- Membership in `inNb`. -/
theorem mem_inNb {adj : W → W → Prop} [DecidableRel adj] {A B : Finset W} {u : W} :
    u ∈ inNb adj A B ↔ u ∈ A ∧ ∃ w ∈ B, adj u w :=
  Finset.mem_filter

/-- The paper's relation `A →_G B` ("`A` is adjacent to `B`"): either `B` is empty, or the nodes of
`B` have at least `f + 1` in-neighbours in `A`. -/
def AdjTo (adj : W → W → Prop) [DecidableRel adj] (f : ℕ) (A B : Finset W) : Prop :=
  B = ∅ ∨ f + 1 ≤ (inNb adj A B).card

/-- `(L, C, R)` is a partition of `N` into three (possibly empty) parts. -/
def IsPart3 (N L C R : Finset W) : Prop :=
  L ∪ C ∪ R = N ∧ Disjoint L C ∧ Disjoint L R ∧ Disjoint C R

/-- `(A, B)` is a partition of `N` into two (possibly empty) parts. -/
def IsPart2 (N A B : Finset W) : Prop :=
  A ∪ B = N ∧ Disjoint A B

/-- The left-centre-right condition for a digraph `adj` on the node set `N` with distinguished set
`Fp` (the copies of a candidate faulty set): for every partition `(L, C, R)` of `N`, either
`L ∪ C →_adj R \ Fp` or `R ∪ C →_adj L \ Fp`. -/
def DLCR (adj : W → W → Prop) [DecidableRel adj] (N Fp : Finset W) (f : ℕ) : Prop :=
  ∀ L C R : Finset W, IsPart3 N L C R →
    AdjTo adj f (L ∪ C) (R \ Fp) ∨ AdjTo adj f (R ∪ C) (L \ Fp)

/-- The paper's relation `A ⇝ Y` inside the node set `M`: every `y ∈ Y` has at least `f + 1`
paths from `A` to `y`, inside `M`, that pairwise share no node other than `y`. -/
def Propagates (adj : W → W → Prop) (f : ℕ) (M A Y : Finset W) : Prop :=
  ∀ y ∈ Y, ∃ P : Finset (List W), IsFan adj M A y P ∧ f + 1 ≤ P.card

/-- The propagation condition for a digraph `adj` on the node set `N` with distinguished set `Fp`:
for every partition `(A, B)` of `N`, either `A ⇝ B \ Fp` avoiding `B ∩ Fp`, or `B ⇝ A \ Fp`
avoiding `A ∩ Fp`. -/
def DAB (adj : W → W → Prop) (N Fp : Finset W) (f : ℕ) : Prop :=
  ∀ A B : Finset W, IsPart2 N A B →
    Propagates adj f (N \ (B ∩ Fp)) A (B \ Fp) ∨ Propagates adj f (N \ (A ∩ Fp)) B (A \ Fp)

/-- A walk inside `M` from `x` to `v`. -/
def WalkIn (adj : W → W → Prop) (M : Finset W) (x v : W) : Prop :=
  ∃ l : List W, l.IsChain adj ∧ l.head? = some x ∧ l.getLast? = some v ∧ ∀ z ∈ l, z ∈ M

/-- If every fan path inside `M` from `X` to `v` meets `S`, then the set `R0` of nodes that reach
`v` inside `M \ S` contains `v` (when `v ∈ M \ S`), avoids `X`, and is closed under in-neighbours
except for in-neighbours in `S` or outside `M`. -/
theorem exists_closed_side (adj : W → W → Prop) (N M X S : Finset W) (v : W)
    (_hMN : M ⊆ N) (hvM : v ∈ M) (hvS : v ∉ S)
    (hsep : ∀ p, IsFanPath adj M X v p → ∃ x ∈ p, x ∈ S) :
    ∃ R0 : Finset W, v ∈ R0 ∧ R0 ⊆ M ∧ (∀ x ∈ R0, x ∉ X) ∧
      ∀ y ∈ N, ∀ x ∈ R0, adj y x → y ∈ R0 ∨ y ∈ S ∨ y ∉ M := by
  classical
  refine ⟨M.filter (fun x => x ∉ S ∧ WalkIn adj (M \ S) x v), ?_, ?_, ?_, ?_⟩
  · refine Finset.mem_filter.2 ⟨hvM, hvS, [v], List.IsChain.singleton v, rfl, rfl, ?_⟩
    intro z hz
    simp only [List.mem_singleton] at hz
    subst hz
    exact Finset.mem_sdiff.2 ⟨hvM, hvS⟩
  · exact Finset.filter_subset _ _
  · intro x hx hxX
    obtain ⟨hxM, hxS, l, hc, hh, hl, hin⟩ := Finset.mem_filter.1 hx
    have hne : l ≠ [] := by
      intro h
      simp [h] at hh
    obtain ⟨p, hp, hph, hpl, hpsub⟩ := exists_path_of_walk adj l hne hc
    have hfan : IsFanPath adj M X v p := by
      refine ⟨hp, fun z hz => (Finset.mem_sdiff.1 (hin z (hpsub z hz))).1, ⟨x, hxX, ?_⟩, ?_⟩
      · rw [hph, hh]
      · rw [hpl, hl]
    obtain ⟨z, hz, hzS⟩ := hsep p hfan
    exact (Finset.mem_sdiff.1 (hin z (hpsub z hz))).2 hzS
  · intro y _ x hx hyx
    obtain ⟨_, _, l, hc, hh, hl, hin⟩ := Finset.mem_filter.1 hx
    by_cases hyM : y ∈ M
    · by_cases hyS : y ∈ S
      · exact Or.inr (Or.inl hyS)
      · left
        refine Finset.mem_filter.2 ⟨hyM, hyS, y :: l, ?_, rfl, ?_, ?_⟩
        · cases l with
          | nil => simp at hh
          | cons a t =>
            simp only [List.head?_cons, Option.some.injEq] at hh
            subst hh
            exact List.IsChain.cons_cons hyx hc
        · cases l with
          | nil => simp at hh
          | cons a t =>
            rw [List.getLast?_cons_cons]
            exact hl
        · intro z hz
          simp only [List.mem_cons] at hz
          rcases hz with hz | hz
          · subst hz
            exact Finset.mem_sdiff.2 ⟨hyM, hyS⟩
          · exact hin z hz
    · exact Or.inr (Or.inr hyM)

/-- **Theorem 7.3, easy half (per digraph).** The propagation condition implies the
left-centre-right condition. -/
theorem dlcr_of_dab (adj : W → W → Prop) [DecidableRel adj] (N Fp : Finset W) (f : ℕ)
    (h : DAB adj N Fp f) : DLCR adj N Fp f := by
  classical
  intro L C R hpart
  obtain ⟨hU, hLC, hLR, hCR⟩ := hpart
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  unfold AdjTo at h1 h2
  rw [not_or] at h1 h2
  obtain ⟨hR0, hc1⟩ := h1
  obtain ⟨hL0, hc2⟩ := h2
  have hc1' : (inNb adj (L ∪ C) (R \ Fp)).card ≤ f := by omega
  have hc2' : (inNb adj (R ∪ C) (L \ Fp)).card ≤ f := by omega
  have hpart2 : IsPart2 N L (C ∪ R) := by
    refine ⟨?_, ?_⟩
    · rw [← hU, Finset.union_assoc]
    · exact Finset.disjoint_union_right.2 ⟨hLC, hLR⟩
  rcases h L (C ∪ R) hpart2 with hprop | hprop
  · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.2 hR0
    have hvB : v ∈ (C ∪ R) \ Fp := by
      obtain ⟨hvR, hvF⟩ := Finset.mem_sdiff.1 hv
      exact Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ hvR, hvF⟩
    obtain ⟨P, hP, hcard⟩ := hprop v hvB
    have hle := fan_card_le_of_separator adj _ L (inNb adj (L ∪ C) (R \ Fp)) v P hP
      (by
        intro hvS
        obtain ⟨hvLC, _⟩ := mem_inNb.1 hvS
        have hvR := (Finset.mem_sdiff.1 hv).1
        rcases Finset.mem_union.1 hvLC with h' | h'
        · exact Finset.disjoint_left.1 hLR h' hvR
        · exact Finset.disjoint_left.1 hCR h' hvR)
      (by
        intro p hp
        obtain ⟨⟨hne, _, hch⟩, hpM, ⟨a, haL, hpa⟩, hpv⟩ := hp
        have haY : a ∉ R \ Fp := fun ha =>
          Finset.disjoint_left.1 hLR haL (Finset.mem_sdiff.1 ha).1
        obtain ⟨x, y, hx, _, hxY, hyY, hxy⟩ :=
          exists_entry_step adj (R \ Fp) p hch a v hpa hpv haY hv
        refine ⟨x, hx, mem_inNb.2 ⟨?_, y, hyY, hxy⟩⟩
        have hxM := Finset.mem_sdiff.1 (hpM x hx)
        have hxN : x ∈ L ∪ C ∪ R := by rw [hU]; exact hxM.1
        rcases Finset.mem_union.1 hxN with h' | h'
        · exact h'
        · exfalso
          apply hxY
          refine Finset.mem_sdiff.2 ⟨h', fun hxF => hxM.2 ?_⟩
          exact Finset.mem_inter.2 ⟨Finset.mem_union_right _ h', hxF⟩)
    omega
  · obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.2 hL0
    obtain ⟨P, hP, hcard⟩ := hprop w hw
    have hle := fan_card_le_of_separator adj _ (C ∪ R) (inNb adj (R ∪ C) (L \ Fp)) w P hP
      (by
        intro hwS
        obtain ⟨hwRC, _⟩ := mem_inNb.1 hwS
        have hwL := (Finset.mem_sdiff.1 hw).1
        rcases Finset.mem_union.1 hwRC with h' | h'
        · exact Finset.disjoint_left.1 hLR hwL h'
        · exact Finset.disjoint_left.1 hLC hwL h')
      (by
        intro p hp
        obtain ⟨⟨hne, _, hch⟩, hpM, ⟨a, haB, hpa⟩, hpv⟩ := hp
        have haY : a ∉ L \ Fp := by
          intro ha
          have haL := (Finset.mem_sdiff.1 ha).1
          rcases Finset.mem_union.1 haB with h' | h'
          · exact Finset.disjoint_left.1 hLC haL h'
          · exact Finset.disjoint_left.1 hLR haL h'
        obtain ⟨x, y, hx, _, hxY, hyY, hxy⟩ :=
          exists_entry_step adj (L \ Fp) p hch a w hpa hpv haY hw
        refine ⟨x, hx, mem_inNb.2 ⟨?_, y, hyY, hxy⟩⟩
        have hxM := Finset.mem_sdiff.1 (hpM x hx)
        have hxN : x ∈ L ∪ C ∪ R := by rw [hU]; exact hxM.1
        rcases Finset.mem_union.1 hxN with h' | h'
        · rcases Finset.mem_union.1 h' with h'' | h''
          · exfalso
            apply hxY
            refine Finset.mem_sdiff.2 ⟨h'', fun hxF => hxM.2 ?_⟩
            exact Finset.mem_inter.2 ⟨h'', hxF⟩
          · exact Finset.mem_union_right _ h''
        · exact Finset.mem_union_left _ h')
    omega

/-- **Theorem 7.3, Menger half (per digraph).** The left-centre-right condition implies the
propagation condition. A failure of propagation on both sides gives, by `fan_menger`, two
separators of size at most `f`; the nodes that still reach the two witnesses form the `R` and `L`
sides of a partition that violates the left-centre-right condition. -/
theorem dab_of_dlcr (adj : W → W → Prop) [DecidableRel adj] (N Fp : Finset W) (f : ℕ)
    (h : DLCR adj N Fp f) : DAB adj N Fp f := by
  classical
  intro A B hpart
  obtain ⟨hU, hAB⟩ := hpart
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  simp only [Propagates, not_forall, not_exists, not_and, not_le] at h1 h2
  obtain ⟨v, hv, hv'⟩ := h1
  obtain ⟨w, hw, hw'⟩ := h2
  obtain ⟨hvB, hvF⟩ := Finset.mem_sdiff.1 hv
  obtain ⟨hwA, hwF⟩ := Finset.mem_sdiff.1 hw
  have hvA : v ∉ A := fun h' => Finset.disjoint_left.1 hAB h' hvB
  have hwB : w ∉ B := fun h' => Finset.disjoint_left.1 hAB hwA h'
  obtain ⟨S1, hvS1, hS1, hsep1⟩ := fan_menger adj (N \ (B ∩ Fp)) A v hvA f
    (fun P hP => Nat.lt_succ_iff.1 (hv' P hP))
  obtain ⟨S2, hwS2, hS2, hsep2⟩ := fan_menger adj (N \ (A ∩ Fp)) B w hwB f
    (fun P hP => Nat.lt_succ_iff.1 (hw' P hP))
  have hvN : v ∈ N := by rw [← hU]; exact Finset.mem_union_right _ hvB
  have hwN : w ∈ N := by rw [← hU]; exact Finset.mem_union_left _ hwA
  obtain ⟨R0, hvR0, hR0M, hR0A, hR0cl⟩ := exists_closed_side adj N (N \ (B ∩ Fp)) A S1 v
    Finset.sdiff_subset
    (Finset.mem_sdiff.2 ⟨hvN, fun h' => hvF (Finset.mem_inter.1 h').2⟩) hvS1 hsep1
  obtain ⟨L0, hwL0, hL0M, hL0B, hL0cl⟩ := exists_closed_side adj N (N \ (A ∩ Fp)) B S2 w
    Finset.sdiff_subset
    (Finset.mem_sdiff.2 ⟨hwN, fun h' => hwF (Finset.mem_inter.1 h').2⟩) hwS2 hsep2
  -- `R0 ⊆ B \ Fp` and `L0 ⊆ A \ Fp`.
  have hR0B : ∀ x ∈ R0, x ∈ B ∧ x ∉ Fp := by
    intro x hx
    obtain ⟨hxN, hxBF⟩ := Finset.mem_sdiff.1 (hR0M hx)
    have hxB : x ∈ B := by
      rw [← hU] at hxN
      rcases Finset.mem_union.1 hxN with h' | h'
      · exact absurd h' (hR0A x hx)
      · exact h'
    exact ⟨hxB, fun hxF => hxBF (Finset.mem_inter.2 ⟨hxB, hxF⟩)⟩
  have hL0A : ∀ x ∈ L0, x ∈ A ∧ x ∉ Fp := by
    intro x hx
    obtain ⟨hxN, hxAF⟩ := Finset.mem_sdiff.1 (hL0M hx)
    have hxA : x ∈ A := by
      rw [← hU] at hxN
      rcases Finset.mem_union.1 hxN with h' | h'
      · exact h'
      · exact absurd h' (hL0B x hx)
    exact ⟨hxA, fun hxF => hxAF (Finset.mem_inter.2 ⟨hxA, hxF⟩)⟩
  set L := L0 ∪ (A ∩ Fp) with hLdef
  set R := R0 ∪ (B ∩ Fp) with hRdef
  set C := N \ (L ∪ R) with hCdef
  have hLA : L ⊆ A := by
    intro x hx
    rcases Finset.mem_union.1 hx with h' | h'
    · exact (hL0A x h').1
    · exact (Finset.mem_inter.1 h').1
  have hRB : R ⊆ B := by
    intro x hx
    rcases Finset.mem_union.1 hx with h' | h'
    · exact (hR0B x h').1
    · exact (Finset.mem_inter.1 h').1
  have hLN : L ⊆ N := fun x hx => by rw [← hU]; exact Finset.mem_union_left _ (hLA hx)
  have hRN : R ⊆ N := fun x hx => by rw [← hU]; exact Finset.mem_union_right _ (hRB hx)
  have hpart3 : IsPart3 N L C R := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext x
      constructor
      · intro hx
        rcases Finset.mem_union.1 hx with h' | h'
        · rcases Finset.mem_union.1 h' with h'' | h''
          · exact hLN h''
          · exact (Finset.mem_sdiff.1 h'').1
        · exact hRN h'
      · intro hx
        by_cases hxL : x ∈ L
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxL)
        · by_cases hxR : x ∈ R
          · exact Finset.mem_union_right _ hxR
          · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
            refine Finset.mem_sdiff.2 ⟨hx, ?_⟩
            rw [Finset.mem_union]
            tauto
    · exact Finset.disjoint_left.2 fun x hxL hxC =>
        (Finset.mem_sdiff.1 hxC).2 (Finset.mem_union_left _ hxL)
    · exact Finset.disjoint_left.2 fun x hxL hxR => Finset.disjoint_left.1 hAB (hLA hxL) (hRB hxR)
    · exact Finset.disjoint_left.2 fun x hxC hxR =>
        (Finset.mem_sdiff.1 hxC).2 (Finset.mem_union_right _ hxR)
  have hRF : R \ Fp = R0 := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxR, hxF⟩ := Finset.mem_sdiff.1 hx
      rcases Finset.mem_union.1 hxR with h' | h'
      · exact h'
      · exact absurd (Finset.mem_inter.1 h').2 hxF
    · intro hx
      exact Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ hx, (hR0B x hx).2⟩
  have hLF : L \ Fp = L0 := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxL, hxF⟩ := Finset.mem_sdiff.1 hx
      rcases Finset.mem_union.1 hxL with h' | h'
      · exact h'
      · exact absurd (Finset.mem_inter.1 h').2 hxF
    · intro hx
      exact Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ hx, (hL0A x hx).2⟩
  have hLCR : ∀ y, y ∈ L ∪ C → y ∉ R := by
    intro y hy hyR
    rcases Finset.mem_union.1 hy with h' | h'
    · exact Finset.disjoint_left.1 hAB (hLA h') (hRB hyR)
    · exact (Finset.mem_sdiff.1 h').2 (Finset.mem_union_right _ hyR)
  have hRCL : ∀ y, y ∈ R ∪ C → y ∉ L := by
    intro y hy hyL
    rcases Finset.mem_union.1 hy with h' | h'
    · exact Finset.disjoint_left.1 hAB (hLA hyL) (hRB h')
    · exact (Finset.mem_sdiff.1 h').2 (Finset.mem_union_left _ hyL)
  have hsub1 : inNb adj (L ∪ C) (R \ Fp) ⊆ S1 := by
    intro y hy
    obtain ⟨hyLC, x, hxR, hyx⟩ := mem_inNb.1 hy
    rw [hRF] at hxR
    have hyN : y ∈ N := by
      rcases Finset.mem_union.1 hyLC with h' | h'
      · exact hLN h'
      · exact (Finset.mem_sdiff.1 h').1
    rcases hR0cl y hyN x hxR hyx with h' | h' | h'
    · exact absurd (Finset.mem_union_left _ h') (hLCR y hyLC)
    · exact h'
    · exfalso
      apply hLCR y hyLC
      have : y ∈ B ∩ Fp := by
        by_contra hn
        exact h' (Finset.mem_sdiff.2 ⟨hyN, hn⟩)
      exact Finset.mem_union_right _ this
  have hsub2 : inNb adj (R ∪ C) (L \ Fp) ⊆ S2 := by
    intro y hy
    obtain ⟨hyRC, x, hxL, hyx⟩ := mem_inNb.1 hy
    rw [hLF] at hxL
    have hyN : y ∈ N := by
      rcases Finset.mem_union.1 hyRC with h' | h'
      · exact hRN h'
      · exact (Finset.mem_sdiff.1 h').1
    rcases hL0cl y hyN x hxL hyx with h' | h' | h'
    · exact absurd (Finset.mem_union_left _ h') (hRCL y hyRC)
    · exact h'
    · exfalso
      apply hRCL y hyRC
      have : y ∈ A ∩ Fp := by
        by_contra hn
        exact h' (Finset.mem_sdiff.2 ⟨hyN, hn⟩)
      exact Finset.mem_union_right _ this
  rcases h L C R hpart3 with h' | h'
  · rcases h' with h' | h'
    · rw [hRF] at h'
      rw [h'] at hvR0
      simp at hvR0
    · have := Finset.card_le_card hsub1
      omega
  · rcases h' with h' | h'
    · rw [hLF] at h'
      rw [h'] at hwL0
      simp at hwL0
    · have := Finset.card_le_card hsub2
      omega

/-- **Theorem 7.3 (per digraph).** The left-centre-right condition and the propagation condition
are equivalent. -/
theorem dlcr_iff_dab (adj : W → W → Prop) [DecidableRel adj] (N Fp : Finset W) (f : ℕ) :
    DLCR adj N Fp f ↔ DAB adj N Fp f :=
  ⟨dab_of_dlcr adj N Fp f, dlcr_of_dab adj N Fp f⟩

/-- **Lemma 7.5 (generic form).** The left-centre-right condition passes to a subset `U` of the
nodes when no node outside `U` has an out-neighbour in `U \ Fp`. -/
theorem dlcr_restrict (adj : W → W → Prop) [DecidableRel adj] {N U Fp : Finset W} {f : ℕ}
    (h : DLCR adj N Fp f) (hU : U ⊆ N)
    (hno : ∀ y ∈ N, y ∉ U → ∀ x ∈ U, x ∉ Fp → ¬ adj y x) : DLCR adj U (U ∩ Fp) f := by
  classical
  intro L C R hpart
  obtain ⟨hLCR, hLC, hLR, hCR⟩ := hpart
  have hLU : L ⊆ U := fun x hx => by
    rw [← hLCR]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  have hCU : C ⊆ U := fun x hx => by
    rw [← hLCR]; exact Finset.mem_union_left _ (Finset.mem_union_right _ hx)
  have hRU : R ⊆ U := fun x hx => by
    rw [← hLCR]; exact Finset.mem_union_right _ hx
  have hpart' : IsPart3 N L (C ∪ (N \ U)) R := by
    refine ⟨?_, ?_, hLR, ?_⟩
    · ext x
      simp only [Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ((h' | h' | ⟨h', -⟩) | h')
        · exact hU (hLU h')
        · exact hU (hCU h')
        · exact h'
        · exact hU (hRU h')
      · intro hx
        by_cases hxU : x ∈ U
        · rw [← hLCR] at hxU
          simp only [Finset.mem_union] at hxU
          tauto
        · tauto
    · refine Finset.disjoint_union_right.2 ⟨hLC, ?_⟩
      exact Finset.disjoint_left.2 fun x hx hx' => (Finset.mem_sdiff.1 hx').2 (hLU hx)
    · refine Finset.disjoint_union_left.2 ⟨hCR, ?_⟩
      exact Finset.disjoint_left.2 fun x hx hx' => (Finset.mem_sdiff.1 hx).2 (hRU hx')
  have hRF : R \ (U ∩ Fp) = R \ Fp := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h3 => h2 ⟨hRU h1, h3⟩⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h3 => h2 h3.2⟩
  have hLF : L \ (U ∩ Fp) = L \ Fp := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h3 => h2 ⟨hLU h1, h3⟩⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h3 => h2 h3.2⟩
  have key : ∀ (X Y : Finset W), Y ⊆ U → (∀ y ∈ Y, y ∉ Fp) →
      inNb adj (X ∪ (C ∪ (N \ U))) Y = inNb adj (X ∪ C) Y := by
    intro X Y hYU hYF
    ext y
    simp only [mem_inNb, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro ⟨h1 | h1 | ⟨h1, h1'⟩, x, hx, hyx⟩
      · exact ⟨Or.inl h1, x, hx, hyx⟩
      · exact ⟨Or.inr h1, x, hx, hyx⟩
      · exact absurd hyx (hno y h1 h1' x (hYU hx) (hYF x hx))
    · rintro ⟨h1 | h1, x, hx, hyx⟩
      · exact ⟨Or.inl h1, x, hx, hyx⟩
      · exact ⟨Or.inr (Or.inl h1), x, hx, hyx⟩
  have hRsub : R \ Fp ⊆ U := fun x hx => hRU (Finset.mem_sdiff.1 hx).1
  have hLsub : L \ Fp ⊆ U := fun x hx => hLU (Finset.mem_sdiff.1 hx).1
  have hRnF : ∀ y ∈ R \ Fp, y ∉ Fp := fun y hy => (Finset.mem_sdiff.1 hy).2
  have hLnF : ∀ y ∈ L \ Fp, y ∉ Fp := fun y hy => (Finset.mem_sdiff.1 hy).2
  rw [hRF, hLF]
  rcases h L (C ∪ (N \ U)) R hpart' with h' | h'
  · left
    unfold AdjTo at h' ⊢
    rw [key L (R \ Fp) hRsub hRnF] at h'
    exact h'
  · right
    unfold AdjTo at h' ⊢
    rw [key R (L \ Fp) hLsub hLnF] at h'
    exact h'

end Generic

section Hypergraph

/-- A directed hypergraph: the paper's local multicast network. Hyperedge `e` is a multicast
channel with sender `head e` and receivers `tail e`. Hyperedges are indexed by a type `E`, so a
node may own several channels. -/
structure DHyp (V E : Type) where
  -- The sender (head) of each channel.
  head : E → V
  -- The receivers (tails) of each channel.
  tail : E → Finset V

namespace DHyp

variable {V E : Type} [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E]

/-- The adjacency relation of the underlying digraph: `u` is an in-neighbour of `v`. -/
def Adj (G : DHyp V E) (u v : V) : Prop :=
  ∃ e, G.head e = u ∧ v ∈ G.tail e

instance instDecidableRelAdj (G : DHyp V E) : DecidableRel G.Adj :=
  fun u v => inferInstanceAs (Decidable (∃ e, G.head e = u ∧ v ∈ G.tail e))

/-- The node set `V'` of a split hypergraph, encoded inside `V × Bool`. The pair `(v, false)` is
`v` itself (or `v⁰` when `v` is split), and `(v, true)` is `v¹`, which exists only for `v ∈ X`. -/
def splitNodes (X : Finset V) : Finset (V × Bool) :=
  Finset.univ.filter (fun p => p.2 = false ∨ p.1 ∈ X)

/-- The node split operation (Section 2). Every node of `X` is split into two copies. Channel `e`
is assigned to copy `a e` of its sender when the sender is split, and every receiver `v ∈ X` of a
channel is replaced by both of its copies. The hypergraphs `G.split X a` with `X ⊆ F` are exactly
the members of the paper's family `Λ_F(G)`. -/
def split (G : DHyp V E) (X : Finset V) (a : E → Bool) : DHyp (V × Bool) E where
  head e := (G.head e, if G.head e ∈ X then a e else false)
  tail e := (splitNodes X).filter (fun p => p.1 ∈ G.tail e)

/-- The set `F'` of nodes of the split hypergraph that correspond to nodes of `F`. -/
def splitF (X F : Finset V) : Finset (V × Bool) :=
  (splitNodes X).filter (fun p => p.1 ∈ F)

/-- Condition LCR-hyper with parameter `F` (Definition 3.2): every `G' ∈ Λ_F(G)` satisfies the
left-centre-right condition on its node set, with the copies `F'` of `F` distinguished. -/
def LCRWith (G : DHyp V E) (f : ℕ) (F : Finset V) : Prop :=
  ∀ X ⊆ F, ∀ a : E → Bool, DLCR (G.split X a).Adj (splitNodes X) (splitF X F) f

/-- Condition LCR-hyper: condition LCR-hyper with parameter `F` for every `F` with `|F| ≤ f`. -/
def LCRHyper (G : DHyp V E) (f : ℕ) : Prop :=
  ∀ F : Finset V, F.card ≤ f → G.LCRWith f F

/-- Condition AB-hyper with parameter `F` (Definition 7.2). -/
def ABWith (G : DHyp V E) (f : ℕ) (F : Finset V) : Prop :=
  ∀ X ⊆ F, ∀ a : E → Bool, DAB (G.split X a).Adj (splitNodes X) (splitF X F) f

/-- Condition AB-hyper: condition AB-hyper with parameter `F` for every `F` with `|F| ≤ f`. -/
def ABHyper (G : DHyp V E) (f : ℕ) : Prop :=
  ∀ F : Finset V, F.card ≤ f → G.ABWith f F

omit [DecidableEq E] in
/-- **Theorem 7.3 with parameter `F`.** -/
theorem lcrWith_iff_abWith (G : DHyp V E) (f : ℕ) (F : Finset V) :
    G.LCRWith f F ↔ G.ABWith f F := by
  constructor
  · intro h X hX a
    exact (dlcr_iff_dab _ _ _ f).1 (h X hX a)
  · intro h X hX a
    exact (dlcr_iff_dab _ _ _ f).2 (h X hX a)

omit [DecidableEq E] in
/-- **Theorem 7.3.** Condition LCR-hyper is equivalent to condition AB-hyper. The paper cites
this to Khan, Tseng, and Vaidya (OPODIS 2019) for simple graphs; here it is proved through the
inline vertex form of Menger's theorem (`menger`, `fan_menger`). -/
theorem lcrHyper_iff_abHyper (G : DHyp V E) (f : ℕ) : G.LCRHyper f ↔ G.ABHyper f :=
  ⟨fun h F hF => (G.lcrWith_iff_abWith f F).1 (h F hF),
    fun h F hF => (G.lcrWith_iff_abWith f F).2 (h F hF)⟩

omit [DecidableEq E] [Fintype E] in
/-- In the trivial split (`X = ∅`), adjacency between unsplit nodes is adjacency in `G`. -/
theorem split_empty_adj (G : DHyp V E) (a : E → Bool) (u w : V) :
    (G.split ∅ a).Adj (u, false) (w, false) ↔ G.Adj u w := by
  simp [Adj, split, splitNodes]

/-- The node set of the trivial split is the image of `V` under `v ↦ (v, false)`. -/
theorem splitNodes_empty :
    splitNodes (∅ : Finset V) = (Finset.univ : Finset V).image (fun v => (v, false)) := by
  ext ⟨v, b⟩
  cases b <;> simp [splitNodes]

omit [DecidableEq E] in
/-- Condition LCR-hyper with parameter `F` implies the left-centre-right condition for the
underlying digraph of `G` itself (the member `G ∈ Λ_F(G)`). -/
theorem dlcr_of_lcrWith (G : DHyp V E) (f : ℕ) (F : Finset V) (h : G.LCRWith f F) :
    DLCR G.Adj Finset.univ F f := by
  classical
  intro L C R hpart
  obtain ⟨hU, hLC, hLR, hCR⟩ := hpart
  set ι : V → V × Bool := fun v => (v, false) with hι
  have hinj : Function.Injective ι := fun x y hxy => by
    simp only [hι, Prod.mk.injEq, and_true] at hxy
    exact hxy
  have hpart' : IsPart3 (splitNodes ∅) (L.image ι) (C.image ι) (R.image ι) := by
    refine ⟨?_, (Finset.disjoint_image hinj).2 hLC, (Finset.disjoint_image hinj).2 hLR,
      (Finset.disjoint_image hinj).2 hCR⟩
    rw [splitNodes_empty, ← Finset.image_union, ← Finset.image_union, hU]
  have hF : ∀ Y : Finset V, Y.image ι \ splitF ∅ F = (Y \ F).image ι := by
    intro Y
    ext ⟨v, b⟩
    simp [hι, splitF, splitNodes]
    tauto
  have hN : ∀ Y Z : Finset V,
      inNb (G.split ∅ (fun _ => false)).Adj (Y.image ι ∪ Z.image ι) ((R \ F).image ι) =
        (inNb G.Adj (Y ∪ Z) (R \ F)).image ι := by
    intro Y Z
    ext ⟨v, b⟩
    simp only [mem_inNb, Finset.mem_image, Finset.mem_union, hι]
    constructor
    · rintro ⟨hv, ⟨w, b'⟩, ⟨x, hx, hxw⟩, hadj⟩
      simp only [Prod.mk.injEq] at hxw
      obtain ⟨rfl, rfl⟩ := hxw
      have hvb : b = false := by
        rcases hv with ⟨y, -, hy⟩ | ⟨y, -, hy⟩ <;> exact (Prod.mk.injEq _ _ _ _ ▸ hy).2.symm
      subst hvb
      refine ⟨v, ⟨?_, x, hx, (G.split_empty_adj _ v x).1 hadj⟩, rfl⟩
      rcases hv with ⟨y, hy, hyv⟩ | ⟨y, hy, hyv⟩
      · simp only [Prod.mk.injEq, and_true] at hyv
        exact Or.inl (hyv ▸ hy)
      · simp only [Prod.mk.injEq, and_true] at hyv
        exact Or.inr (hyv ▸ hy)
    · rintro ⟨y, ⟨hy, x, hx, hadj⟩, hyv⟩
      simp only [Prod.mk.injEq] at hyv
      obtain ⟨rfl, rfl⟩ := hyv
      refine ⟨?_, (x, false), ⟨x, hx, rfl⟩, (G.split_empty_adj _ y x).2 hadj⟩
      rcases hy with hy | hy
      · exact Or.inl ⟨y, hy, rfl⟩
      · exact Or.inr ⟨y, hy, rfl⟩
  have hN' : ∀ Y Z : Finset V,
      inNb (G.split ∅ (fun _ => false)).Adj (Y.image ι ∪ Z.image ι) ((L \ F).image ι) =
        (inNb G.Adj (Y ∪ Z) (L \ F)).image ι := by
    intro Y Z
    ext ⟨v, b⟩
    simp only [mem_inNb, Finset.mem_image, Finset.mem_union, hι]
    constructor
    · rintro ⟨hv, ⟨w, b'⟩, ⟨x, hx, hxw⟩, hadj⟩
      simp only [Prod.mk.injEq] at hxw
      obtain ⟨rfl, rfl⟩ := hxw
      have hvb : b = false := by
        rcases hv with ⟨y, -, hy⟩ | ⟨y, -, hy⟩ <;> exact (Prod.mk.injEq _ _ _ _ ▸ hy).2.symm
      subst hvb
      refine ⟨v, ⟨?_, x, hx, (G.split_empty_adj _ v x).1 hadj⟩, rfl⟩
      rcases hv with ⟨y, hy, hyv⟩ | ⟨y, hy, hyv⟩
      · simp only [Prod.mk.injEq, and_true] at hyv
        exact Or.inl (hyv ▸ hy)
      · simp only [Prod.mk.injEq, and_true] at hyv
        exact Or.inr (hyv ▸ hy)
    · rintro ⟨y, ⟨hy, x, hx, hadj⟩, hyv⟩
      simp only [Prod.mk.injEq] at hyv
      obtain ⟨rfl, rfl⟩ := hyv
      refine ⟨?_, (x, false), ⟨x, hx, rfl⟩, (G.split_empty_adj _ y x).2 hadj⟩
      rcases hy with hy | hy
      · exact Or.inl ⟨y, hy, rfl⟩
      · exact Or.inr ⟨y, hy, rfl⟩
  rcases h ∅ (Finset.empty_subset _) (fun _ => false) _ _ _ hpart' with h' | h'
  · left
    unfold AdjTo at h' ⊢
    rw [hF, hN, Finset.card_image_of_injective _ hinj] at h'
    rcases h' with h' | h'
    · exact Or.inl (Finset.image_eq_empty.1 h')
    · exact Or.inr h'
  · right
    unfold AdjTo at h' ⊢
    rw [hF, hN', Finset.card_image_of_injective _ hinj] at h'
    rcases h' with h' | h'
    · exact Or.inl (Finset.image_eq_empty.1 h')
    · exact Or.inr h'

/-! ### The source component of `G - F` (Lemmas 7.4 and 7.6) -/

/-- Adjacency in `G - F`. -/
def offAdj (G : DHyp V E) (F : Finset V) (u v : V) : Prop :=
  u ∉ F ∧ v ∉ F ∧ G.Adj u v

/-- Reachability in `G - F` (reflexive). -/
def Reach (G : DHyp V E) (F : Finset V) : V → V → Prop :=
  Relation.ReflTransGen (G.offAdj F)

open Classical in
/-- The union of the source components of the directed decomposition of `G - F`: the nodes
`u ∉ F` such that every node of `G - F` that reaches `u` is reached from `u`. Under condition
LCR-hyper this is the unique source component `S` of Algorithm 1, Step (a) (Lemma 7.4). -/
noncomputable def source (G : DHyp V E) (F : Finset V) : Finset V :=
  (Finset.univ \ F).filter (fun u => ∀ w, G.Reach F w u → G.Reach F u w)

omit [DecidableEq E] [Fintype E] in
/-- Membership in the source set. -/
theorem mem_source {G : DHyp V E} {F : Finset V} {u : V} :
    u ∈ G.source F ↔ u ∉ F ∧ ∀ w, G.Reach F w u → G.Reach F u w := by
  classical
  simp [source]

omit [DecidableEq V] [Fintype V] [DecidableEq E] [Fintype E] in
/-- A node that reaches some node of `G - F` in at least zero steps either is that node or lies
outside `F`. -/
theorem reach_start_not_mem {G : DHyp V E} {F : Finset V} {u w : V} (h : G.Reach F u w)
    (hw : w ∉ F) : u ∉ F := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hw
  | head hac _ _ => exact hac.1

omit [DecidableEq E] [Fintype E] in
/-- Every node of `G - F` that reaches a source node is itself a source node. -/
theorem mem_source_of_reach {G : DHyp V E} {F : Finset V} {x w : V} (hw : w ∈ G.source F)
    (hxw : G.Reach F x w) : x ∈ G.source F := by
  obtain ⟨hwF, hwS⟩ := mem_source.1 hw
  refine mem_source.2 ⟨reach_start_not_mem hxw hwF, fun z hzx => ?_⟩
  exact Relation.ReflTransGen.trans hxw (hwS z (Relation.ReflTransGen.trans hzx hxw))

omit [DecidableEq E] [Fintype E] in
/-- The source set is closed under in-neighbours outside `F`. -/
theorem mem_source_of_adj {G : DHyp V E} {F : Finset V} {x y : V} (hx : x ∈ G.source F)
    (hyF : y ∉ F) (hyx : G.Adj y x) : y ∈ G.source F :=
  mem_source_of_reach hx
    (Relation.ReflTransGen.single ⟨hyF, (mem_source.1 hx).1, hyx⟩)

omit [DecidableEq E] [Fintype E] in
/-- If some node lies outside `F`, the source set is nonempty. -/
theorem source_nonempty (G : DHyp V E) (F : Finset V) (h : ∃ u, u ∉ F) :
    (G.source F).Nonempty := by
  classical
  let cnt : V → ℕ := fun u => (Finset.univ.filter (fun z => G.Reach F z u)).card
  have hex : ∃ m, ∃ u, u ∉ F ∧ cnt u = m := by
    obtain ⟨u, hu⟩ := h
    exact ⟨cnt u, u, hu, rfl⟩
  obtain ⟨u, huF, hu⟩ := Nat.find_spec hex
  refine ⟨u, mem_source.2 ⟨huF, fun w hwu => ?_⟩⟩
  have hwF : w ∉ F := reach_start_not_mem hwu huF
  have hsub : Finset.univ.filter (fun z => G.Reach F z w) ⊆
      Finset.univ.filter (fun z => G.Reach F z u) := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact Relation.ReflTransGen.trans hz hwu
  have hle : cnt u ≤ cnt w := by
    rw [hu]
    exact Nat.find_min' hex ⟨w, hwF, rfl⟩
  have heq := Finset.eq_of_subset_of_card_le hsub hle
  have hmem : u ∈ Finset.univ.filter (fun z => G.Reach F z u) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Relation.ReflTransGen.refl
  rw [← heq] at hmem
  simpa using hmem

omit [DecidableEq E] in
/-- **Lemma 7.4.** Under condition LCR-hyper with parameter `F` (with `|F| ≤ f`), the source set of
`G - F` is a single strongly connected component: any two source nodes reach each other. -/
theorem source_reach (G : DHyp V E) (f : ℕ) (F : Finset V) (hF : F.card ≤ f)
    (h : DLCR G.Adj Finset.univ F f) {u w : V} (hu : u ∈ G.source F) (hw : w ∈ G.source F) :
    G.Reach F u w := by
  classical
  by_contra hcon
  have huF := (mem_source.1 hu).1
  have hwF := (mem_source.1 hw).1
  set S1 := (G.source F).filter (fun x => G.Reach F u x) with hS1
  set S2 := (G.source F).filter (fun x => G.Reach F w x) with hS2
  have hS12 : Disjoint S1 S2 := by
    refine Finset.disjoint_left.2 fun x hx1 hx2 => hcon ?_
    simp only [hS1, hS2, Finset.mem_filter] at hx1 hx2
    exact Relation.ReflTransGen.trans hx1.2 ((mem_source.1 hx2.1).2 w hx2.2)
  have hS1F : Disjoint S1 F := Finset.disjoint_left.2 fun x hx hxF =>
    (mem_source.1 (Finset.mem_filter.1 hx).1).1 hxF
  have hS2F : Disjoint S2 F := Finset.disjoint_left.2 fun x hx hxF =>
    (mem_source.1 (Finset.mem_filter.1 hx).1).1 hxF
  set C := Finset.univ \ (S1 ∪ (S2 ∪ F)) with hC
  have hpart : IsPart3 Finset.univ S1 C (S2 ∪ F) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext x
      simp only [Finset.mem_union, Finset.mem_univ, iff_true, hC, Finset.mem_sdiff]
      tauto
    · exact Finset.disjoint_left.2 fun x hx hxC =>
        (Finset.mem_sdiff.1 hxC).2 (Finset.mem_union_left _ hx)
    · exact Finset.disjoint_union_right.2 ⟨hS12, hS1F⟩
    · exact Finset.disjoint_left.2 fun x hxC hx =>
        (Finset.mem_sdiff.1 hxC).2 (Finset.mem_union_right _ hx)
  have hR : (S2 ∪ F) \ F = S2 := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact h1
      · exact absurd h1 h2
    · intro hx
      exact ⟨Or.inl hx, Finset.disjoint_left.1 hS2F hx⟩
  have hL : S1 \ F = S1 := Finset.sdiff_eq_self_of_disjoint hS1F
  have hwS2 : w ∈ S2 := Finset.mem_filter.2 ⟨hw, Relation.ReflTransGen.refl⟩
  have huS1 : u ∈ S1 := Finset.mem_filter.2 ⟨hu, Relation.ReflTransGen.refl⟩
  have h1 : inNb G.Adj (S1 ∪ C) S2 = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun y hy => ?_
    obtain ⟨hyLC, x, hx, hyx⟩ := mem_inNb.1 hy
    have hyF : y ∉ F := by
      intro hyF
      rcases Finset.mem_union.1 hyLC with h' | h'
      · exact Finset.disjoint_left.1 hS1F h' hyF
      · exact (Finset.mem_sdiff.1 h').2 (Finset.mem_union_right _ (Finset.mem_union_right _ hyF))
    have hxS := (Finset.mem_filter.1 hx).1
    have hyS := mem_source_of_adj hxS hyF hyx
    have hxy : G.Reach F x y :=
      (mem_source.1 hxS).2 y (Relation.ReflTransGen.single ⟨hyF, (mem_source.1 hxS).1, hyx⟩)
    have hyS2 : y ∈ S2 :=
      Finset.mem_filter.2 ⟨hyS, Relation.ReflTransGen.trans (Finset.mem_filter.1 hx).2 hxy⟩
    rcases Finset.mem_union.1 hyLC with h' | h'
    · exact Finset.disjoint_left.1 hS12 h' hyS2
    · exact (Finset.mem_sdiff.1 h').2 (Finset.mem_union_right _ (Finset.mem_union_left _ hyS2))
  have h2 : inNb G.Adj ((S2 ∪ F) ∪ C) S1 ⊆ F := by
    intro y hy
    obtain ⟨hyRC, x, hx, hyx⟩ := mem_inNb.1 hy
    by_contra hyF
    have hxS := (Finset.mem_filter.1 hx).1
    have hyS := mem_source_of_adj hxS hyF hyx
    have hxy : G.Reach F x y :=
      (mem_source.1 hxS).2 y (Relation.ReflTransGen.single ⟨hyF, (mem_source.1 hxS).1, hyx⟩)
    have hyS1 : y ∈ S1 :=
      Finset.mem_filter.2 ⟨hyS, Relation.ReflTransGen.trans (Finset.mem_filter.1 hx).2 hxy⟩
    rcases Finset.mem_union.1 hyRC with h' | h'
    · rcases Finset.mem_union.1 h' with h'' | h''
      · exact Finset.disjoint_left.1 hS12 hyS1 h''
      · exact hyF h''
    · exact (Finset.mem_sdiff.1 h').2 (Finset.mem_union_left _ hyS1)
  rcases h S1 C (S2 ∪ F) hpart with h' | h'
  · rw [hR] at h'
    rcases h' with h' | h'
    · rw [h'] at hwS2; simp at hwS2
    · rw [h1] at h'; simp at h'
  · rw [hL] at h'
    rcases h' with h' | h'
    · rw [h'] at huS1; simp at huS1
    · have := Finset.card_le_card h2
      omega

omit [DecidableEq E] in
/-- **Lemma 7.6.** Under condition LCR-hyper with parameter `F` (with `|F| ≤ f`), the source
component `S` of `G - F` propagates to the rest of `G - F`: `S ⇝_{G - F} V - S - F`. -/
theorem source_propagates (G : DHyp V E) (f : ℕ) (F : Finset V) (hF : F.card ≤ f)
    (h : DLCR G.Adj Finset.univ F f) :
    Propagates G.Adj f (Finset.univ \ F) (G.source F) ((Finset.univ \ G.source F) \ F) := by
  classical
  have hab := dab_of_dlcr G.Adj Finset.univ F f h
  have hSF : Disjoint (G.source F) F :=
    Finset.disjoint_left.2 fun x hx hxF => (mem_source.1 hx).1 hxF
  have hpart : IsPart2 Finset.univ (G.source F) (Finset.univ \ G.source F) := by
    refine ⟨?_, Finset.disjoint_sdiff⟩
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and, iff_true]
    tauto
  by_cases hne : (G.source F).Nonempty
  · rcases hab _ _ hpart with h' | h'
    · have e1 : Finset.univ \ ((Finset.univ \ G.source F) ∩ F) = Finset.univ \ F := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_inter]
        constructor
        · intro hx hxF
          exact hx ⟨fun hxS => (mem_source.1 hxS).1 hxF, hxF⟩
        · rintro hx ⟨-, hxF⟩
          exact hx hxF
      rw [e1] at h'
      exact h'
    · exfalso
      obtain ⟨v, hv⟩ := hne
      have hvF := (mem_source.1 hv).1
      obtain ⟨P, hP, hcard⟩ := h' v (Finset.mem_sdiff.2 ⟨hv, hvF⟩)
      have hle := fan_card_le_of_separator G.Adj _ _ F v P hP hvF (by
        intro p hp
        obtain ⟨⟨_, _, hch⟩, _, ⟨a, haB, hpa⟩, hpv⟩ := hp
        obtain ⟨x, y, hx, _, hxY, hyY, hxy⟩ := exists_entry_step G.Adj (G.source F) p hch a v hpa
          hpv (Finset.mem_sdiff.1 haB).2 hv
        refine ⟨x, hx, ?_⟩
        by_contra hxF
        exact hxY (mem_source_of_adj hyY hxF hxy))
      omega
  · intro y hy
    exact absurd (G.source_nonempty F ⟨y, (Finset.mem_sdiff.1 hy).2⟩) hne

end DHyp

end Hypergraph

end PNP.KhanV21HypergraphModelCore
