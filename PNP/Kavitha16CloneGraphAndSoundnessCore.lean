/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Init.Data.Rat.Lemmas
import PNP.Kamiyama10QuasiAdditiveLPDualityCore
import PNP.Kavitha16PopularMatchingBaseCore
import PNP.Kavitha16PopularMatchingAndDualCore
import PNP.Kavitha16BellmanFordWitnessCore

/-!
# Popular Half-Integral Matchings: Clone Graph `G*` & Rural Hospitals Theorem

This module constructs the bipartite clone graph `G*` (`Kavitha 2016`, ICALP 2016,
Section 3) in pure Lean 4 without Mathlib, and proves every stable matching in `G*` is
perfect (foundational to soundness `Theorem 2` in `Kavitha16StarSoundnessCore`):

1. **Constructive `0`-Black-Box Gale–Shapley (`Section 1`):** `IsStableMatching`,
   `IsPerfectMatching`, `galeShapley`, and `galeShapley_stable`.
2. **Clone Graph `G*` & Rural Hospitals (`Section 2`):** `LStar`, `RStar`, `starGraph G`,
   direct lifting `liftStableToStar` from `galeShapley G` to a perfect stable matching in
   `G*`, the alternating-path Rural Hospitals Theorem (`rural_hospitals`), and
   `star_stable_is_perfect`.
-/

set_option autoImplicit false

namespace PNP.Kavitha16

open PNP.Kamiyama10QuasiAdditiveLPDualityCore
  (ratListSum ratListSum_nil ratListSum_cons ratListSum_append ratListSum_congr
   ratListSum_add ratListSum_zero ratListSum_eq_zero_of_forall ratListSum_mul_left
   ratListSum_mul_right ratListSum_nonneg ratListSum_le_ratListSum ratListSum_swap
   ratListSum_eq_single ratListSum_split_mem)

/-! ## Section 1: Stability, Perfection, & Constructive `0`-Black-Box Gale–Shapley -/

/-- A matching `M` is stable in `G` iff no edge `(a, b) ∈ E(G)` strictly improves both `a` and
`b` over their partners in `M` (`vote = 1` for both, treating unmatched as worse than all). -/
def IsStableMatching {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) (M : Matching G) : Prop :=
  ∀ a b, G.hasEdge a b = true →
    ¬ (G.voteA a (some b) (M.partnerA a) = 1 ∧ G.voteB b (some a) (M.partnerB b) = 1)

/-- A matching `M` is perfect iff every left and right vertex is matched. -/
def IsPerfectMatching {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) (M : Matching G) : Prop :=
  (∀ a, (M.partnerA a).isSome = true) ∧ (∀ b, (M.partnerB b).isSome = true)

private def gsFindFree {α β : Type} [DecidableEq α] [DecidableEq β]
    (rem : α → List β) (matchB : β → Option α) (allB : List β) : List α → Option α
  | [] => none
  | a :: rest =>
      if !(rem a).isEmpty && !(allB.any (fun b => matchB b == some a)) then some a
      else gsFindFree rem matchB allB rest

private def gsFuel {α β : Type} (rem : α → List β) : List α → Nat
  | [] => 0
  | a :: rest => (rem a).length + gsFuel rem rest

private theorem gsFuel_congr {α β : Type} (L : List α) {rem₁ rem₂ : α → List β}
    (h : ∀ x ∈ L, rem₁ x = rem₂ x) : gsFuel rem₁ L = gsFuel rem₂ L := by
  induction L with
  | nil => rfl
  | cons x rest ih =>
      simp only [gsFuel, h x (List.Mem.head _), ih fun y hy => h y (List.Mem.tail _ hy)]

private theorem gsFuel_update_lt {α β : Type} [DecidableEq α]
    (allA : List α) (hnd : allA.Nodup) (rem : α → List β) {a₀ : α} (ha₀ : a₀ ∈ allA)
    {b : β} {bs : List β} (hrem : rem a₀ = b :: bs) :
    gsFuel (fun a => if a = a₀ then bs else rem a) allA < gsFuel rem allA := by
  induction allA with
  | nil => cases ha₀
  | cons a rest ih =>
      simp only [List.nodup_cons] at hnd
      simp only [gsFuel]
      rcases List.mem_cons.mp ha₀ with rfl | hrest
      · have htail : gsFuel (fun x => if x = a₀ then bs else rem x) rest = gsFuel rem rest :=
          gsFuel_congr rest fun x hx => by
            have hne : x ≠ a₀ := fun h => hnd.1 (h ▸ hx)
            simp [hne]
        rw [htail, hrem]
        simp only [↓reduceIte, List.length_cons]
        omega
      · have hih := ih hnd.2 hrest
        by_cases ha : a = a₀
        · exact absurd (ha ▸ hrest) hnd.1
        · simp only [ha, ↓reduceIte]; omega

private def gsStepRes {α β : Type} [DecidableEq α] [DecidableEq β] (G : MarriageInstance α β)
    (fuel : Nat) (rem : α → List β) (matchB : β → Option α) :
    (α → List β) × (β → Option α) :=
  match fuel with
  | 0 => (rem, matchB)
  | fuel' + 1 =>
      match gsFindFree rem matchB G.allB G.allA with
      | none => (rem, matchB)
      | some a =>
          match rem a with
          | [] => (rem, matchB)
          | b :: bs =>
              let rem' : α → List β := fun x => if x = a then bs else rem x
              let matchB' : β → Option α := fun y =>
                if y = b then
                  match matchB b with
                  | none => some a
                  | some a' =>
                      if listRank a (G.prefB b) < listRank a' (G.prefB b) then some a else some a'
                else matchB y
              gsStepRes G fuel' rem' matchB'

private structure GSInv {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) (rem : α → List β) (matchB : β → Option α) : Prop where
  suffix : ∀ a, ∃ pre, pre ++ rem a = G.prefA a
  inj : ∀ b₁ b₂ a, matchB b₁ = some a → matchB b₂ = some a → b₁ = b₂
  edge : ∀ b a, matchB b = some a → G.hasEdge a b = true
  notin_rem : ∀ b a, matchB b = some a → b ∉ rem a
  rejected : ∀ a b, b ∈ G.prefA a → b ∉ rem a → matchB b ≠ some a →
    ∃ a', matchB b = some a' ∧ listRank a' (G.prefB b) < listRank a (G.prefB b)

private theorem gs_listRank_lt_split {γ : Type} [DecidableEq γ]
    (L R : List γ) (hnd : (L ++ R).Nodup) {x y : γ} (hx : x ∈ L) (hy : y ∈ R) :
    listRank x (L ++ R) < listRank y (L ++ R) := by
  induction L with
  | nil => cases hx
  | cons z zs ih =>
      simp only [List.cons_append, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hx with rfl | hzs
      · have hne : y ≠ x := fun h => hnd.1 (h ▸ List.mem_append.mpr (Or.inr hy))
        simp only [List.cons_append, listRank, ↓reduceIte, hne]
        exact Nat.zero_lt_succ _
      · have hzx : x ≠ z := fun h => hnd.1 (h ▸ List.mem_append.mpr (Or.inl hzs))
        have hzy : y ≠ z := fun h => hnd.1 (h ▸ List.mem_append.mpr (Or.inr hy))
        simp only [List.cons_append, listRank, hzx, hzy, ↓reduceIte]
        exact Nat.succ_lt_succ (ih hnd.2 hzs)

private theorem gsFindFree_some {α β : Type} [DecidableEq α] [DecidableEq β]
    (rem : α → List β) (matchB : β → Option α) (allB : List β) (L : List α) {a : α}
    (h : gsFindFree rem matchB allB L = some a) :
    a ∈ L ∧ rem a ≠ [] ∧ (∀ b ∈ allB, matchB b ≠ some a) := by
  induction L with
  | nil => simp [gsFindFree] at h
  | cons x rest ih =>
      simp only [gsFindFree] at h
      cases he : (rem x).isEmpty <;> cases hany : allB.any (fun b => matchB b == some x)
      · simp only [he, hany, Bool.not_false, Bool.and_self, ↓reduceIte, Option.some.injEq] at h
        subst h
        refine ⟨List.Mem.head _, (fun hnil => by rw [hnil] at he; cases he), fun b hb hm => ?_⟩
        have htrue : allB.any (fun y => matchB y == some x) = true :=
          List.any_eq_true.mpr ⟨b, hb, beq_iff_eq.mpr hm⟩
        rw [hany] at htrue; cases htrue
      · simp only [he, hany, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨hm, hne, hf⟩ := ih h
        exact ⟨List.Mem.tail _ hm, hne, hf⟩
      · simp only [he, hany, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨hm, hne, hf⟩ := ih h
        exact ⟨List.Mem.tail _ hm, hne, hf⟩
      · simp only [he, hany, Bool.not_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨hm, hne, hf⟩ := ih h
        exact ⟨List.Mem.tail _ hm, hne, hf⟩

private theorem gsFindFree_none {α β : Type} [DecidableEq α] [DecidableEq β]
    (rem : α → List β) (matchB : β → Option α) (allB : List β) (L : List α)
    (h : gsFindFree rem matchB allB L = none) :
    ∀ a ∈ L, rem a = [] ∨ ∃ b ∈ allB, matchB b = some a := by
  induction L with
  | nil => intro a ha; cases ha
  | cons x rest ih =>
      simp only [gsFindFree] at h
      cases he : (rem x).isEmpty <;> cases hany : allB.any (fun b => matchB b == some x)
      · simp only [he, hany, Bool.not_false, Bool.and_self, ↓reduceIte] at h; cases h
      · simp only [he, hany, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
        intro a ha
        rcases List.mem_cons.mp ha with rfl | hrest
        · rw [List.any_eq_true] at hany
          obtain ⟨b₀, hb₀, heq⟩ := hany
          exact Or.inr ⟨b₀, hb₀, beq_iff_eq.mp heq⟩
        · exact ih h a hrest
      · simp only [he, hany, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h
        intro a ha
        rcases List.mem_cons.mp ha with rfl | hrest
        · cases hrem : rem a with
          | nil => exact Or.inl rfl
          | cons _ _ => rw [hrem] at he; cases he
        · exact ih h a hrest
      · simp only [he, hany, Bool.not_true, Bool.and_self, Bool.false_eq_true, ↓reduceIte] at h
        intro a ha
        rcases List.mem_cons.mp ha with rfl | hrest
        · cases hrem : rem a with
          | nil => exact Or.inl rfl
          | cons _ _ => rw [hrem] at he; cases he
        · exact ih h a hrest

private theorem gs_inv_step {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) (rem : α → List β) (matchB : β → Option α)
    (hinv : GSInv G rem matchB) {a : α} {b : β} {bs : List β}
    (hfree : ∀ y ∈ G.allB, matchB y ≠ some a)
    (hrem : rem a = b :: bs) :
    let rem' : α → List β := fun x => if x = a then bs else rem x
    let matchB' : β → Option α := fun y =>
      if y = b then
        match matchB b with
        | none => some a
        | some a' =>
            if listRank a (G.prefB b) < listRank a' (G.prefB b) then some a else some a'
      else matchB y
    GSInv G rem' matchB' := by
  intro rem' matchB'
  have ha_free : ∀ y, matchB y ≠ some a := fun y => hfree y (G.memB y)
  obtain ⟨pre, hpre⟩ := hinv.suffix a
  have hb_in_prefA : b ∈ G.prefA a := by
    rw [← hpre, hrem]; exact List.mem_append.mpr (Or.inr (List.Mem.head _))
  have hadj_ab : G.hasEdge a b = true := (G.hasEdge_iff a b).mpr hb_in_prefA
  have hb_notin_bs : b ∉ bs := by
    have hnd := G.prefA_nodup a
    rw [← hpre, hrem] at hnd
    exact (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
  refine ⟨fun x => ?_, fun y₁ y₂ x hy1 hy2 => ?_, fun y x hy => ?_, fun y x hy => ?_,
    fun x y hy_pref hy_nrem hneq => ?_⟩
  · dsimp only [rem']
    by_cases hx : x = a
    · subst hx
      refine ⟨pre ++ [b], ?_⟩
      rw [← hpre, hrem]
      simp only [↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
    · simp only [hx, ↓reduceIte]; exact hinv.suffix x
  · dsimp only [matchB'] at hy1 hy2
    by_cases h1 : y₁ = b <;> by_cases h2 : y₂ = b
    · exact h1.trans h2.symm
    · exfalso
      subst h1
      simp only [↓reduceIte, h2] at hy1 hy2
      cases hmb : matchB y₁ with
      | none =>
          rw [hmb] at hy1; injection hy1 with hxa; subst hxa
          exact ha_free y₂ hy2
      | some a' =>
          rw [hmb] at hy1
          by_cases hlt : listRank a (G.prefB y₁) < listRank a' (G.prefB y₁)
          · simp only [hlt, ↓reduceIte] at hy1; injection hy1 with hxa; subst hxa
            exact ha_free y₂ hy2
          · simp only [hlt, ↓reduceIte] at hy1; injection hy1 with hxa; subst hxa
            exact h2 (hinv.inj y₁ y₂ a' hmb hy2).symm
    · exfalso
      subst h2
      simp only [h1, ↓reduceIte] at hy1 hy2
      cases hmb : matchB y₂ with
      | none =>
          rw [hmb] at hy2; injection hy2 with hxa; subst hxa
          exact ha_free y₁ hy1
      | some a' =>
          rw [hmb] at hy2
          by_cases hlt : listRank a (G.prefB y₂) < listRank a' (G.prefB y₂)
          · simp only [hlt, ↓reduceIte] at hy2; injection hy2 with hxa; subst hxa
            exact ha_free y₁ hy1
          · simp only [hlt, ↓reduceIte] at hy2; injection hy2 with hxa; subst hxa
            exact h1 (hinv.inj y₁ y₂ a' hy1 hmb)
    · simp only [h1, h2, ↓reduceIte] at hy1 hy2
      exact hinv.inj y₁ y₂ x hy1 hy2
  · dsimp only [matchB'] at hy
    by_cases hyb : y = b
    · subst hyb; simp only [↓reduceIte] at hy
      cases hmb : matchB y with
      | none => rw [hmb] at hy; injection hy with hxa; subst hxa; exact hadj_ab
      | some a' =>
          rw [hmb] at hy
          by_cases hlt : listRank a (G.prefB y) < listRank a' (G.prefB y)
          · simp only [hlt, ↓reduceIte] at hy; injection hy with hxa; subst hxa; exact hadj_ab
          · simp only [hlt, ↓reduceIte] at hy; injection hy with hxa; subst hxa; exact hinv.edge y a' hmb
    · simp only [hyb, ↓reduceIte] at hy; exact hinv.edge y x hy
  · dsimp only [matchB', rem'] at hy ⊢
    by_cases hyb : y = b
    · subst hyb; simp only [↓reduceIte] at hy
      cases hmb : matchB y with
      | none =>
          rw [hmb] at hy; injection hy with hxa; subst hxa
          simp only [↓reduceIte]; exact hb_notin_bs
      | some a' =>
          rw [hmb] at hy
          by_cases hlt : listRank a (G.prefB y) < listRank a' (G.prefB y)
          · simp only [hlt, ↓reduceIte] at hy; injection hy with hxa; subst hxa
            simp only [↓reduceIte]; exact hb_notin_bs
          · simp only [hlt, ↓reduceIte] at hy; injection hy with hxa; subst hxa
            have hne : a' ≠ a := fun h => ha_free y (h ▸ hmb)
            simp only [hne, ↓reduceIte]; exact hinv.notin_rem y a' hmb
    · simp only [hyb, ↓reduceIte] at hy
      by_cases hxa : x = a
      · subst hxa; exact absurd hy (ha_free y)
      · simp only [hxa, ↓reduceIte]; exact hinv.notin_rem y x hy
  · dsimp only [matchB', rem'] at hy_nrem hneq ⊢
    by_cases hyb : y = b
    · subst hyb
      simp only [↓reduceIte] at hneq ⊢
      cases hmb : matchB y with
      | none =>
          rw [hmb] at hneq
          by_cases hxa : x = a
          · subst hxa; exact absurd rfl hneq
          · have hnot_orig : y ∉ rem x := fun h => hy_nrem (by simp [hxa, h])
            obtain ⟨a', hm', _⟩ := hinv.rejected x y hy_pref hnot_orig (by rw [hmb]; simp)
            rw [hmb] at hm'; cases hm'
      | some a' =>
          rw [hmb] at hneq
          by_cases hlt : listRank a (G.prefB y) < listRank a' (G.prefB y)
          · simp only [hlt, ↓reduceIte] at hneq ⊢
            refine ⟨a, rfl, ?_⟩
            by_cases hxa : x = a
            · subst hxa; exact absurd rfl hneq
            · have hnot_orig : y ∉ rem x := fun h => hy_nrem (by simp [hxa, h])
              by_cases hm_old : matchB y = some x
              · rw [hmb] at hm_old; injection hm_old with hax; subst hax; exact hlt
              · obtain ⟨a'', hm'', hrk⟩ := hinv.rejected x y hy_pref hnot_orig hm_old
                rw [hmb] at hm''; injection hm'' with haa; subst haa
                exact Nat.lt_trans hlt hrk
          · simp only [hlt, ↓reduceIte] at hneq ⊢
            refine ⟨a', rfl, ?_⟩
            by_cases hxa : x = a
            · subst hxa
              have hne : x ≠ a' := fun h => ha_free y (h ▸ hmb)
              have hnot_lt : ¬ listRank x (G.prefB y) < listRank a' (G.prefB y) := hlt
              have ha_in_prefB : x ∈ G.prefB y := (G.hasEdge_iff_B x y).mp hadj_ab
              have ha'_in_prefB : a' ∈ G.prefB y := (G.hasEdge_iff_B a' y).mp (hinv.edge y a' hmb)
              have hne_rk : listRank a' (G.prefB y) ≠ listRank x (G.prefB y) :=
                fun h => hne (eq_of_listRank_eq ha_in_prefB ha'_in_prefB h.symm)
              exact Nat.lt_of_le_of_ne (Nat.not_lt.mp hnot_lt) hne_rk
            · have hnot_orig : y ∉ rem x := fun h => hy_nrem (by simp [hxa, h])
              have hne_old : matchB y ≠ some x := fun hm => by
                rw [hmb] at hm; injection hm with heq; exact hneq (congrArg some heq)
              obtain ⟨a'', hm'', hrk⟩ := hinv.rejected x y hy_pref hnot_orig hne_old
              rw [hmb] at hm''; injection hm'' with haa; subst haa; exact hrk
    · simp only [hyb, ↓reduceIte] at hneq ⊢
      have hnot_orig : y ∉ rem x := by
        by_cases hxa : x = a
        · subst hxa; simp only [↓reduceIte] at hy_nrem
          exact fun hmem => by
            rw [hrem] at hmem
            rcases List.mem_cons.mp hmem with rfl | hbs
            · exact hyb rfl
            · exact hy_nrem hbs
        · simp only [hxa, ↓reduceIte] at hy_nrem; exact hy_nrem
      exact hinv.rejected x y hy_pref hnot_orig hneq

private theorem gsFuel_pos_of_ne_nil {α β : Type} (rem : α → List β) (L : List α)
    {a : α} (ha : a ∈ L) (hne : rem a ≠ []) : 0 < gsFuel rem L := by
  induction L with
  | nil => cases ha
  | cons x xs ih =>
      simp only [gsFuel]
      rcases List.mem_cons.mp ha with rfl | hxs
      · cases hrem : rem a with
        | nil => exact absurd hrem hne
        | cons _ _ => simp; omega
      · have := ih hxs; omega

private theorem gsStepRes_correct {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) :
    ∀ (fuel : Nat) (rem : α → List β) (matchB : β → Option α),
      gsFuel rem G.allA ≤ fuel → GSInv G rem matchB →
      let res := gsStepRes G fuel rem matchB
      GSInv G res.1 res.2 ∧ gsFindFree res.1 res.2 G.allB G.allA = none := by
  intro fuel
  induction fuel with
  | zero =>
      intro rem matchB hle hinv
      dsimp only [gsStepRes]
      refine ⟨hinv, ?_⟩
      cases hff : gsFindFree rem matchB G.allB G.allA with
      | none => rfl
      | some a =>
          exfalso
          obtain ⟨ha_mem, ha_ne, _⟩ := gsFindFree_some rem matchB G.allB G.allA hff
          have hpos := gsFuel_pos_of_ne_nil rem G.allA ha_mem ha_ne
          omega
  | succ fuel' ih =>
      intro rem matchB hle hinv
      dsimp only [gsStepRes]
      cases hff : gsFindFree rem matchB G.allB G.allA with
      | none => exact ⟨hinv, hff⟩
      | some a =>
          obtain ⟨ha_mem, ha_ne, ha_free⟩ := gsFindFree_some rem matchB G.allB G.allA hff
          cases hrem : rem a with
          | nil => exact absurd hrem ha_ne
          | cons b bs =>
              have hinv' := gs_inv_step G rem matchB hinv ha_free hrem
              have hlt := gsFuel_update_lt G.allA G.nodupA rem ha_mem hrem
              have hih := ih _ _ (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hle)) hinv'
              simpa only [gsStepRes, hff, hrem] using hih

/-- Constructive `0`-black-box Gale–Shapley deferred-acceptance algorithm on `G`. -/
def galeShapley {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) : Matching G :=
  let res := gsStepRes G (gsFuel G.prefA G.allA) G.prefA (fun _ => none)
  let h0 : GSInv G G.prefA (fun _ => none) :=
    ⟨fun a => ⟨[], rfl⟩, (fun _ _ _ h => by cases h), (fun _ _ h => by cases h),
      (fun _ _ h => by cases h), fun _ _ hb hnrem _ => absurd hb hnrem⟩
  have hres := gsStepRes_correct G (gsFuel G.prefA G.allA) G.prefA (fun _ => none) (Nat.le_refl _) h0
  let inv := hres.1
  { partnerA := fun a => G.allB.find? (fun b => res.2 b == some a)
    partnerB := res.2
    adj := fun a b h => by
      have hm := List.find?_some (p := fun y => res.2 y == some a) h
      have heq := beq_iff_eq.mp hm
      exact inv.edge b a heq
    symm := fun a b => by
      constructor
      · intro h
        exact beq_iff_eq.mp (List.find?_some (p := fun y => res.2 y == some a) h)
      · intro h
        have hfind : ∃ b' ∈ G.allB, (res.2 b' == some a) = true :=
          ⟨b, G.memB b, beq_iff_eq.mpr h⟩
        cases hf : G.allB.find? (fun y => res.2 y == some a) with
        | none =>
            exfalso
            obtain ⟨b', hb', hbeq⟩ := hfind
            have hn := List.find?_eq_none.mp hf b' hb'
            exact absurd hbeq hn
        | some b' =>
            have hbeq := List.find?_some (p := fun y => res.2 y == some a) hf
            have hb' := inv.inj b' b a (beq_iff_eq.mp hbeq) h
            rw [hb'] }

/-- `galeShapley G` always produces a stable matching of `G`. -/
theorem galeShapley_stable {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) : IsStableMatching G (galeShapley G) := by
  let h0 : GSInv G G.prefA (fun _ => none) :=
    ⟨fun a => ⟨[], rfl⟩, (fun _ _ _ h => by cases h), (fun _ _ h => by cases h),
      (fun _ _ h => by cases h), fun _ _ hb hnrem _ => absurd hb hnrem⟩
  have hres := gsStepRes_correct G (gsFuel G.prefA G.allA) G.prefA (fun _ => none) (Nat.le_refl _) h0
  let res := gsStepRes G (gsFuel G.prefA G.allA) G.prefA (fun _ => none)
  have inv : GSInv G res.1 res.2 := hres.1
  have hdone := gsFindFree_none res.1 res.2 G.allB G.allA hres.2
  intro a b hadj ⟨hvA, hvB⟩
  have hb_prefA : b ∈ G.prefA a := (G.hasEdge_iff a b).mp hadj
  have hb_nrem : b ∉ res.1 a := by
    cases ha : (galeShapley G).partnerA a with
    | none =>
        rcases hdone a (G.memA a) with hemt | ⟨b₀, _, hm0⟩
        · rw [hemt]; simp
        · have hs := ((galeShapley G).symm a b₀).mpr hm0
          rw [ha] at hs; cases hs
    | some b₀ =>
        rw [ha] at hvA
        have hrk := (G.voteA_some_eq_one_iff a b b₀).mp hvA
        have hm0 : res.2 b₀ = some a := ((galeShapley G).symm a b₀).mp ha
        have hb0_nrem := inv.notin_rem b₀ a hm0
        obtain ⟨pre, hpre⟩ := inv.suffix a
        have hb0_pre : b₀ ∈ pre := by
          have hmem : b₀ ∈ pre ++ res.1 a := hpre ▸ ((G.hasEdge_iff a b₀).mp ((galeShapley G).adj a b₀ ha))
          rcases List.mem_append.mp hmem with hp | hr
          · exact hp
          · exact absurd hr hb0_nrem
        intro hb_rem
        have hnd := G.prefA_nodup a
        rw [← hpre] at hnd
        have hlt := gs_listRank_lt_split pre (res.1 a) hnd hb0_pre hb_rem
        rw [hpre] at hlt
        omega
  have hneq : res.2 b ≠ some a := fun hm => by
    have hs := ((galeShapley G).symm a b).mpr hm
    rw [hs, G.voteA_self] at hvA
    cases hvA
  obtain ⟨a', hm', hrk'⟩ := inv.rejected a b hb_prefA hb_nrem hneq
  have hm'' : (galeShapley G).partnerB b = some a' := hm'
  rw [hm''] at hvB
  have hlt_opp := (G.voteB_some_eq_one_iff b a a').mp hvB
  omega

/-! ## Section 2: Bipartite Clone Graph `G*` & Rural Hospitals Theorem -/

/-- Left vertex partition `L*` of `G*` (`A'₀ ⊔ A'₁ ⊔ B''₀ ⊔ B''₁`, cardinality `2|A| + 2|B|`). -/
inductive LStar (α β : Type) where
  | man0 : α → LStar α β
  | man1 : α → LStar α β
  | woman0 : β → LStar α β
  | woman1 : β → LStar α β
  deriving DecidableEq

/-- Right vertex partition `R*` of `G*` (`B' ⊔ D'(A) ⊔ A'' ⊔ D''(B)`, cardinality `2|A| + 2|B|`). -/
inductive RStar (α β : Type) where
  | womanB : β → RStar α β
  | dA : α → RStar α β
  | manA : α → RStar α β
  | dB : β → RStar α β
  deriving DecidableEq

private theorem st_nodup_map {γ δ : Type} {f : γ → δ} (hinj : ∀ x y, f x = f y → x = y)
    {l : List γ} (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.nodup_cons] at hl ⊢
      refine ⟨fun hm => ?_, ih hl.2⟩
      obtain ⟨y, hy, heq⟩ := List.mem_map.mp hm
      exact hl.1 (hinj y x heq ▸ hy)

private theorem st_listRank_map {γ δ : Type} [DecidableEq γ] [DecidableEq δ]
    {f : γ → δ} (hinj : ∀ x y, f x = f y → x = y) (x : γ) (l : List γ) :
    listRank (f x) (l.map f) = listRank x l := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
      simp only [List.map_cons, listRank]
      by_cases hxy : x = y
      · subst hxy; simp
      · have hfne : f x ≠ f y := fun h => hxy (hinj x y h)
        simp only [hxy, hfne, ↓reduceIte, ih]

private theorem st_listRank_append_right {γ : Type} [DecidableEq γ]
    {L R : List γ} {x : γ} (hnot : x ∉ L) :
    listRank x (L ++ R) = L.length + listRank x R := by
  induction L with
  | nil => simp
  | cons y ys ih =>
      simp only [List.mem_cons, not_or] at hnot
      simp only [List.cons_append, listRank, hnot.1, ↓reduceIte, List.length_cons]
      rw [ih hnot.2]; omega

private theorem st_listRank_append_left {γ : Type} [DecidableEq γ]
    {L R : List γ} {x : γ} (hx : x ∈ L) :
    listRank x (L ++ R) = listRank x L := by
  induction L with
  | nil => cases hx
  | cons y ys ih =>
      simp only [List.cons_append, listRank]
      rcases List.mem_cons.mp hx with rfl | hys
      · simp
      · by_cases hxy : x = y
        · simp [hxy]
        · simp [hxy, ih hys]

/-- Complete duplicate-free list of left vertices `L*` of `G*`. -/
def allLStar {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) : List (LStar α β) :=
  (G.allA.map LStar.man0 ++ G.allA.map LStar.man1) ++
    (G.allB.map LStar.woman0 ++ G.allB.map LStar.woman1)

/-- Complete duplicate-free list of right vertices `R*` of `G*`. -/
def allRStar {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) : List (RStar α β) :=
  (G.allB.map RStar.womanB ++ G.allA.map RStar.dA) ++
    (G.allA.map RStar.manA ++ G.allB.map RStar.dB)

/-- Strict preference list of a left vertex `l ∈ L*` in `G*`. -/
def prefLStar {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) : LStar α β → List (RStar α β)
  | LStar.man0 a => (G.prefA a).map RStar.womanB ++ [RStar.dA a]
  | LStar.man1 a => [RStar.dA a] ++ (G.prefA a).map RStar.womanB ++ [RStar.manA a]
  | LStar.woman0 b => [RStar.dB b] ++ (G.prefB b).map RStar.manA ++ [RStar.womanB b]
  | LStar.woman1 b => (G.prefB b).map RStar.manA ++ [RStar.dB b]

/-- Strict preference list of a right vertex `r ∈ R*` in `G*`. -/
def prefRStar {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) : RStar α β → List (LStar α β)
  | RStar.womanB b => (G.prefB b).map LStar.man1 ++ [LStar.woman0 b] ++ (G.prefB b).map LStar.man0
  | RStar.dA a => [LStar.man0 a, LStar.man1 a]
  | RStar.manA a => (G.prefA a).map LStar.woman0 ++ [LStar.man1 a] ++ (G.prefA a).map LStar.woman1
  | RStar.dB b => [LStar.woman1 b, LStar.woman0 b]

private theorem st_nodup_disj_append {γ : Type} {l₁ l₂ : List γ}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup) (hd : ∀ x ∈ l₁, ∀ y ∈ l₂, x ≠ y) :
    (l₁ ++ l₂).Nodup :=
  List.nodup_append.mpr ⟨h1, h2, hd⟩

private theorem allLStar_nodup {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) : (allLStar G).Nodup := by
  unfold allLStar
  have h0 := st_nodup_map (fun x y h => by injection h) G.nodupA (f := @LStar.man0 α β)
  have h1 := st_nodup_map (fun x y h => by injection h) G.nodupA (f := @LStar.man1 α β)
  have h2 := st_nodup_map (fun x y h => by injection h) G.nodupB (f := @LStar.woman0 α β)
  have h3 := st_nodup_map (fun x y h => by injection h) G.nodupB (f := @LStar.woman1 α β)
  have hA := st_nodup_disj_append h0 h1 fun x hx y hy heq => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    cases heq
  have hB := st_nodup_disj_append h2 h3 fun x hx y hy heq => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    cases heq
  refine st_nodup_disj_append hA hB fun x hx y hy heq => ?_
  rcases List.mem_append.mp hx with hx0 | hx1 <;>
    rcases List.mem_append.mp hy with hy0 | hy1
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx0
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy0
    cases heq
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx0
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy1
    cases heq
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx1
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy0
    cases heq
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx1
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy1
    cases heq

private theorem allRStar_nodup {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) : (allRStar G).Nodup := by
  unfold allRStar
  have h0 := st_nodup_map (fun x y h => by injection h) G.nodupB (f := @RStar.womanB α β)
  have h1 := st_nodup_map (fun x y h => by injection h) G.nodupA (f := @RStar.dA α β)
  have h2 := st_nodup_map (fun x y h => by injection h) G.nodupA (f := @RStar.manA α β)
  have h3 := st_nodup_map (fun x y h => by injection h) G.nodupB (f := @RStar.dB α β)
  have h01 := st_nodup_disj_append h0 h1 fun x hx y hy heq => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    cases heq
  have h23 := st_nodup_disj_append h2 h3 fun x hx y hy heq => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    cases heq
  refine st_nodup_disj_append h01 h23 fun x hx y hy heq => ?_
  rcases List.mem_append.mp hx with hx0 | hx1 <;>
    rcases List.mem_append.mp hy with hy0 | hy1
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx0
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy0
    cases heq
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx0
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy1
    cases heq
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx1
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy0
    cases heq
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx1
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy1
    cases heq

/-- The bipartite clone graph `G*` (`Kavitha 2016`, Section 3, equation `(1)`). -/
def starGraph {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) : MarriageInstance (LStar α β) (RStar α β) where
  allA := allLStar G
  nodupA := allLStar_nodup G
  memA := fun l => by
    unfold allLStar
    cases l with
    | man0 a =>
        exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨a, G.memA a, rfl⟩))))
    | man1 a =>
        exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨a, G.memA a, rfl⟩))))
    | woman0 b =>
        exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨b, G.memB b, rfl⟩))))
    | woman1 b =>
        exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨b, G.memB b, rfl⟩))))
  allB := allRStar G
  nodupB := allRStar_nodup G
  memB := fun r => by
    unfold allRStar
    cases r with
    | womanB b =>
        exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨b, G.memB b, rfl⟩))))
    | dA a =>
        exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨a, G.memA a, rfl⟩))))
    | manA a =>
        exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨a, G.memA a, rfl⟩))))
    | dB b =>
        exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨b, G.memB b, rfl⟩))))
  prefA := prefLStar G
  prefA_nodup := fun l => by
    cases l with
    | man0 a =>
        exact st_nodup_disj_append
          (st_nodup_map (fun x y h => by injection h) (G.prefA_nodup a) (f := @RStar.womanB α β))
          (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩) fun x hx y hy heq => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rw [List.mem_singleton.mp hy] at heq; cases heq
    | man1 a =>
        have hmid := st_nodup_map (fun x y h => by injection h) (G.prefA_nodup a) (f := @RStar.womanB α β)
        have hdA : ([RStar.dA a] : List (RStar α β)).Nodup := by simp
        have h1 := st_nodup_disj_append hdA hmid
          fun x hx y hy heq => by
            rw [List.mem_singleton.mp hx] at heq
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy; cases heq
        have hmA : ([RStar.manA a] : List (RStar α β)).Nodup := by simp
        exact st_nodup_disj_append h1 hmA
          fun x hx y hy heq => by
            rw [List.mem_singleton.mp hy] at heq
            rcases List.mem_append.mp hx with hx0 | hx1
            · rw [List.mem_singleton.mp hx0] at heq; cases heq
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx1; cases heq
    | woman0 b =>
        have hmid := st_nodup_map (fun x y h => by injection h) (G.prefB_nodup b) (f := @RStar.manA α β)
        have hdB : ([RStar.dB b] : List (RStar α β)).Nodup := by simp
        have h1 := st_nodup_disj_append hdB hmid
          fun x hx y hy heq => by
            rw [List.mem_singleton.mp hx] at heq
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy; cases heq
        have hwB : ([RStar.womanB b] : List (RStar α β)).Nodup := by simp
        exact st_nodup_disj_append h1 hwB
          fun x hx y hy heq => by
            rw [List.mem_singleton.mp hy] at heq
            rcases List.mem_append.mp hx with hx0 | hx1
            · rw [List.mem_singleton.mp hx0] at heq; cases heq
            · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx1; cases heq
    | woman1 b =>
        exact st_nodup_disj_append
          (st_nodup_map (fun x y h => by injection h) (G.prefB_nodup b) (f := @RStar.manA α β))
          (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩) fun x hx y hy heq => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rw [List.mem_singleton.mp hy] at heq; cases heq
  prefB := prefRStar G
  prefB_nodup := fun r => by
    cases r with
    | womanB b =>
        have h1 := st_nodup_map (fun x y h => by injection h) (G.prefB_nodup b) (f := @LStar.man1 α β)
        have h0 := st_nodup_map (fun x y h => by injection h) (G.prefB_nodup b) (f := @LStar.man0 α β)
        have hw0 : ([LStar.woman0 b] : List (LStar α β)).Nodup := by simp
        have h1w := st_nodup_disj_append h1 hw0
          fun x hx y hy heq => by
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rw [List.mem_singleton.mp hy] at heq; cases heq
        exact st_nodup_disj_append h1w h0 fun x hx y hy heq => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
          rcases List.mem_append.mp hx with hx1 | hxw
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx1; cases heq
          · rw [List.mem_singleton.mp hxw] at heq; cases heq
    | dA a => simp [prefRStar, List.nodup_cons]
    | manA a =>
        have h0 := st_nodup_map (fun x y h => by injection h) (G.prefA_nodup a) (f := @LStar.woman0 α β)
        have h1 := st_nodup_map (fun x y h => by injection h) (G.prefA_nodup a) (f := @LStar.woman1 α β)
        have hm1 : ([LStar.man1 a] : List (LStar α β)).Nodup := by simp
        have h0m := st_nodup_disj_append h0 hm1
          fun x hx y hy heq => by
            obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; rw [List.mem_singleton.mp hy] at heq; cases heq
        exact st_nodup_disj_append h0m h1 fun x hx y hy heq => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
          rcases List.mem_append.mp hx with hx0 | hxm
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx0; cases heq
          · rw [List.mem_singleton.mp hxm] at heq; cases heq
    | dB b => simp [prefRStar, List.nodup_cons]
  edge_symm := fun l r => by
    cases l with
    | man0 a =>
        cases r with
        | womanB b => simp [prefLStar, prefRStar, G.edge_symm a b]
        | dA a' => simp [prefLStar, prefRStar, eq_comm]
        | manA _ => simp [prefLStar, prefRStar]
        | dB _ => simp [prefLStar, prefRStar]
    | man1 a =>
        cases r with
        | womanB b => simp [prefLStar, prefRStar, G.edge_symm a b]
        | dA a' => simp [prefLStar, prefRStar, eq_comm]
        | manA a' => simp [prefLStar, prefRStar, eq_comm]
        | dB _ => simp [prefLStar, prefRStar]
    | woman0 b =>
        cases r with
        | womanB b' => simp [prefLStar, prefRStar, eq_comm]
        | dA _ => simp [prefLStar, prefRStar]
        | manA a => simp [prefLStar, prefRStar, G.edge_symm a b]
        | dB b' => simp [prefLStar, prefRStar, eq_comm]
    | woman1 b =>
        cases r with
        | womanB _ => simp [prefLStar, prefRStar]
        | dA _ => simp [prefLStar, prefRStar]
        | manA a => simp [prefLStar, prefRStar, G.edge_symm a b]
        | dB b' => simp [prefLStar, prefRStar, eq_comm]

/-- Direct non-circular lift of any stable matching `M` in `G` to a perfect stable matching
in `starGraph G`. -/
def liftStableToStar {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (M : Matching G) : Matching (starGraph G) where
  partnerA := fun l => match l with
    | LStar.man0 a => some (RStar.dA a)
    | LStar.man1 a => match M.partnerA a with
      | none => some (RStar.manA a)
      | some b => some (RStar.womanB b)
    | LStar.woman0 b => match M.partnerB b with
      | none => some (RStar.womanB b)
      | some a => some (RStar.manA a)
    | LStar.woman1 b => some (RStar.dB b)
  partnerB := fun r => match r with
    | RStar.womanB b => match M.partnerB b with
      | none => some (LStar.woman0 b)
      | some a => some (LStar.man1 a)
    | RStar.dA a => some (LStar.man0 a)
    | RStar.manA a => match M.partnerA a with
      | none => some (LStar.man1 a)
      | some b => some (LStar.woman0 b)
    | RStar.dB b => some (LStar.woman1 b)
  adj := fun l r h => by
    cases l with
    | man0 a =>
        simp only [Option.some.injEq] at h; subst h
        simp [starGraph, MarriageInstance.hasEdge, prefLStar]
    | man1 a =>
        dsimp only at h
        cases ha : M.partnerA a with
        | none =>
            rw [ha] at h; simp only [Option.some.injEq] at h; subst h
            simp [starGraph, MarriageInstance.hasEdge, prefLStar]
        | some b =>
            rw [ha] at h; simp only [Option.some.injEq] at h; subst h
            have hadj := (G.hasEdge_iff a b).mp (M.adj a b ha)
            simp [starGraph, MarriageInstance.hasEdge, prefLStar, hadj]
    | woman0 b =>
        dsimp only at h
        cases hb : M.partnerB b with
        | none =>
            rw [hb] at h; simp only [Option.some.injEq] at h; subst h
            simp [starGraph, MarriageInstance.hasEdge, prefLStar]
        | some a =>
            rw [hb] at h; simp only [Option.some.injEq] at h; subst h
            have hadj := (G.hasEdge_iff_B a b).mp (M.adjB hb)
            simp [starGraph, MarriageInstance.hasEdge, prefLStar, hadj]
    | woman1 b =>
        simp only [Option.some.injEq] at h; subst h
        simp [starGraph, MarriageInstance.hasEdge, prefLStar]
  symm := fun l r => by
    cases l with
    | man0 a =>
        cases r with
        | womanB b => cases hb : M.partnerB b <;> simp [hb]
        | dA a' => simp [eq_comm]
        | manA a' => cases ha' : M.partnerA a' <;> simp [ha']
        | dB _ => simp
    | man1 a =>
        cases r with
        | womanB b =>
            cases ha : M.partnerA a <;> cases hb : M.partnerB b <;> simp [ha, hb, eq_comm]
            · intro h; subst h; have ha' := (M.symm a b).mpr hb; rw [ha'] at ha; cases ha
            · intro h; subst h; have hb' := (M.symm a b).mp ha; rw [hb'] at hb; cases hb
            · constructor <;> intro h <;> subst h
              · have hb' := (M.symm a b).mp ha; rw [hb'] at hb; injection hb
              · have ha' := (M.symm a b).mpr hb; rw [ha'] at ha; injection ha
        | dA a' => cases ha : M.partnerA a <;> simp [ha]
        | manA a' =>
            cases ha : M.partnerA a <;> cases ha' : M.partnerA a' <;> simp [ha, ha', eq_comm]
            · intro h; subst h; rw [ha] at ha'; cases ha'
            · intro h; subst h; rw [ha] at ha'; cases ha'
        | dB _ => cases ha : M.partnerA a <;> simp [ha]
    | woman0 b =>
        cases r with
        | womanB b' =>
            cases hb : M.partnerB b <;> cases hb' : M.partnerB b' <;> simp [hb, hb', eq_comm]
            · intro h; subst h; rw [hb] at hb'; cases hb'
            · intro h; subst h; rw [hb] at hb'; cases hb'
        | dA _ => cases hb : M.partnerB b <;> simp [hb]
        | manA a =>
            cases hb : M.partnerB b <;> cases ha : M.partnerA a <;> simp [hb, ha, eq_comm]
            · intro h; subst h; have hb' := (M.symm a b).mp ha; rw [hb'] at hb; cases hb
            · intro h; subst h; have ha' := (M.symm a b).mpr hb; rw [ha'] at ha; cases ha
            · constructor <;> intro h <;> subst h
              · have ha' := (M.symm a b).mpr hb; rw [ha'] at ha; injection ha
              · have hb' := (M.symm a b).mp ha; rw [hb'] at hb; injection hb
        | dB _ => cases hb : M.partnerB b <;> simp [hb]
    | woman1 b =>
        cases r with
        | womanB b' => cases hb' : M.partnerB b' <;> simp [hb']
        | dA _ => simp
        | manA a => cases ha : M.partnerA a <;> simp [ha]
        | dB b' => simp [eq_comm]

/-- `liftStableToStar M` is always a perfect matching of `starGraph G`. -/
theorem liftStableToStar_perfect {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (M : Matching G) :
    IsPerfectMatching (starGraph G) (liftStableToStar M) := by
  constructor
  · intro l
    cases l with
    | man0 _ => rfl
    | man1 a => cases h : M.partnerA a <;> simp [liftStableToStar, h]
    | woman0 b => cases h : M.partnerB b <;> simp [liftStableToStar, h]
    | woman1 _ => rfl
  · intro r
    cases r with
    | womanB b => cases h : M.partnerB b <;> simp [liftStableToStar, h]
    | dA _ => rfl
    | manA a => cases h : M.partnerA a <;> simp [liftStableToStar, h]
    | dB _ => rfl

private theorem listRank_womanB_man1 {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) {a : α} {b : β} (hb : b ∈ G.prefA a) :
    listRank (RStar.womanB b) (prefLStar G (LStar.man1 a)) = 1 + listRank b (G.prefA a) := by
  have h1 : RStar.womanB b ∉ ([RStar.dA a] : List (RStar α β)) := by simp
  have h2 : RStar.womanB b ∈ [RStar.dA a] ++ (G.prefA a).map RStar.womanB :=
    List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨b, hb, rfl⟩))
  change listRank (RStar.womanB b) (([RStar.dA a] ++ (G.prefA a).map RStar.womanB) ++ [RStar.manA a]) = _
  rw [st_listRank_append_left h2, st_listRank_append_right h1,
    st_listRank_map (fun _ _ h => by injection h)]
  rfl

private theorem listRank_manA_man1 {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) (a : α) :
    listRank (RStar.manA a) (prefLStar G (LStar.man1 a)) = 1 + (G.prefA a).length := by
  have h1 : RStar.manA a ∉ [RStar.dA a] ++ (G.prefA a).map RStar.womanB := by
    intro hm
    rcases List.mem_append.mp hm with hm0 | hm1
    · simp at hm0
    · obtain ⟨_, _, heq⟩ := List.mem_map.mp hm1; cases heq
  change listRank (RStar.manA a) (([RStar.dA a] ++ (G.prefA a).map RStar.womanB) ++ [RStar.manA a]) = _
  rw [st_listRank_append_right h1]
  simp [listRank]
  omega

private theorem listRank_manA_woman0 {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) {b : β} {a : α} (ha : a ∈ G.prefB b) :
    listRank (RStar.manA a) (prefLStar G (LStar.woman0 b)) = 1 + listRank a (G.prefB b) := by
  have h1 : RStar.manA a ∉ ([RStar.dB b] : List (RStar α β)) := by simp
  have h2 : RStar.manA a ∈ [RStar.dB b] ++ (G.prefB b).map RStar.manA :=
    List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨a, ha, rfl⟩))
  change listRank (RStar.manA a) (([RStar.dB b] ++ (G.prefB b).map RStar.manA) ++ [RStar.womanB b]) = _
  rw [st_listRank_append_left h2, st_listRank_append_right h1,
    st_listRank_map (fun _ _ h => by injection h)]
  rfl

private theorem listRank_womanB_woman0 {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) (b : β) :
    listRank (RStar.womanB b) (prefLStar G (LStar.woman0 b)) = 1 + (G.prefB b).length := by
  have h1 : RStar.womanB b ∉ [RStar.dB b] ++ (G.prefB b).map RStar.manA := by
    intro hm
    rcases List.mem_append.mp hm with hm0 | hm1
    · simp at hm0
    · obtain ⟨_, _, heq⟩ := List.mem_map.mp hm1; cases heq
  change listRank (RStar.womanB b) (([RStar.dB b] ++ (G.prefB b).map RStar.manA) ++ [RStar.womanB b]) = _
  rw [st_listRank_append_right h1]
  simp [listRank]
  omega

private theorem listRank_man1_womanB {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) {b : β} {a : α} (ha : a ∈ G.prefB b) :
    listRank (LStar.man1 a) (prefRStar G (RStar.womanB b)) = listRank a (G.prefB b) := by
  have h2 : LStar.man1 a ∈ (G.prefB b).map LStar.man1 ++ [LStar.woman0 b] :=
    List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨a, ha, rfl⟩))
  have h1 : (LStar.man1 a : LStar α β) ∈ (G.prefB b).map (@LStar.man1 α β) := by simp [ha]
  change listRank (LStar.man1 a) (((G.prefB b).map LStar.man1 ++ [LStar.woman0 b]) ++
    (G.prefB b).map LStar.man0) = _
  rw [st_listRank_append_left h2, st_listRank_append_left h1,
    st_listRank_map (fun _ _ h => by injection h)]

private theorem listRank_woman0_womanB {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) (b : β) :
    listRank (LStar.woman0 b) (prefRStar G (RStar.womanB b)) = (G.prefB b).length := by
  have h2 : LStar.woman0 b ∈ (G.prefB b).map LStar.man1 ++ [LStar.woman0 b] := by simp
  have h1 : LStar.woman0 b ∉ (G.prefB b).map LStar.man1 := by
    intro hm; obtain ⟨_, _, heq⟩ := List.mem_map.mp hm; cases heq
  change listRank (LStar.woman0 b) (((G.prefB b).map LStar.man1 ++ [LStar.woman0 b]) ++
    (G.prefB b).map LStar.man0) = _
  rw [st_listRank_append_left h2, st_listRank_append_right h1]
  simp [listRank]

private theorem listRank_man0_womanB {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) (b : β) (a : α) :
    listRank (LStar.man0 a) (prefRStar G (RStar.womanB b)) =
      (G.prefB b).length + 1 + listRank a (G.prefB b) := by
  have h1 : LStar.man0 a ∉ (G.prefB b).map LStar.man1 ++ [LStar.woman0 b] := by
    intro hm
    rcases List.mem_append.mp hm with hm0 | hm1
    · obtain ⟨_, _, heq⟩ := List.mem_map.mp hm0; cases heq
    · simp at hm1
  change listRank (LStar.man0 a) (((G.prefB b).map LStar.man1 ++ [LStar.woman0 b]) ++
    (G.prefB b).map LStar.man0) = _
  rw [st_listRank_append_right h1, st_listRank_map (fun _ _ h => by injection h)]
  simp [Nat.add_assoc]

private theorem listRank_woman0_manA {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) {a : α} {b : β} (hb : b ∈ G.prefA a) :
    listRank (LStar.woman0 b) (prefRStar G (RStar.manA a)) = listRank b (G.prefA a) := by
  have h2 : LStar.woman0 b ∈ (G.prefA a).map LStar.woman0 ++ [LStar.man1 a] :=
    List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨b, hb, rfl⟩))
  have h1 : (LStar.woman0 b : LStar α β) ∈ (G.prefA a).map (@LStar.woman0 α β) := by simp [hb]
  change listRank (LStar.woman0 b) (((G.prefA a).map LStar.woman0 ++ [LStar.man1 a]) ++
    (G.prefA a).map LStar.woman1) = _
  rw [st_listRank_append_left h2, st_listRank_append_left h1,
    st_listRank_map (fun _ _ h => by injection h)]

private theorem listRank_man1_manA {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) (a : α) :
    listRank (LStar.man1 a) (prefRStar G (RStar.manA a)) = (G.prefA a).length := by
  have h2 : LStar.man1 a ∈ (G.prefA a).map LStar.woman0 ++ [LStar.man1 a] := by simp
  have h1 : LStar.man1 a ∉ (G.prefA a).map LStar.woman0 := by
    intro hm; obtain ⟨_, _, heq⟩ := List.mem_map.mp hm; cases heq
  change listRank (LStar.man1 a) (((G.prefA a).map LStar.woman0 ++ [LStar.man1 a]) ++
    (G.prefA a).map LStar.woman1) = _
  rw [st_listRank_append_left h2, st_listRank_append_right h1]
  simp [listRank]

private theorem listRank_woman1_manA {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) (a : α) (b : β) :
    listRank (LStar.woman1 b) (prefRStar G (RStar.manA a)) =
      (G.prefA a).length + 1 + listRank b (G.prefA a) := by
  have h1 : LStar.woman1 b ∉ (G.prefA a).map LStar.woman0 ++ [LStar.man1 a] := by
    intro hm
    rcases List.mem_append.mp hm with hm0 | hm1
    · obtain ⟨_, _, heq⟩ := List.mem_map.mp hm0; cases heq
    · simp at hm1
  change listRank (LStar.woman1 b) (((G.prefA a).map LStar.woman0 ++ [LStar.man1 a]) ++
    (G.prefA a).map LStar.woman1) = _
  rw [st_listRank_append_right h1, st_listRank_map (fun _ _ h => by injection h)]
  simp [Nat.add_assoc]

/-- Lifting any stable matching `M` of `G` via `liftStableToStar M` yields a stable matching
of `starGraph G`. -/
theorem liftStableToStar_stable {α β : Type} [DecidableEq α] [DecidableEq β]
    {G : MarriageInstance α β} (M : Matching G) (hM : IsStableMatching G M) :
    IsStableMatching (starGraph G) (liftStableToStar M) := by
  intro l r hadj ⟨hvL, hvR⟩
  cases l with
  | man0 a =>
      cases r with
      | womanB b =>
          have hb_prefB : a ∈ G.prefB b := by
            have h1 := ((starGraph G).edge_symm (LStar.man0 a) (RStar.womanB b)).mp
              ((starGraph G).hasEdge_iff _ _ |>.mp hadj)
            simp [starGraph, prefRStar] at h1
            exact h1
          cases hmb : M.partnerB b with
          | none =>
              have hpa : (liftStableToStar M).partnerB (RStar.womanB b) = some (LStar.woman0 b) := by
                simp [liftStableToStar, hmb]
              rw [hpa] at hvR
              have hlt := ((starGraph G).voteB_some_eq_one_iff _ _ _).mp hvR
              simp only [starGraph, listRank_man0_womanB, listRank_woman0_womanB] at hlt
              omega
          | some a' =>
              have hpa : (liftStableToStar M).partnerB (RStar.womanB b) = some (LStar.man1 a') := by
                simp [liftStableToStar, hmb]
              have ha' : a' ∈ G.prefB b := (G.hasEdge_iff_B a' b).mp (M.adjB hmb)
              rw [hpa] at hvR
              have hlt := ((starGraph G).voteB_some_eq_one_iff _ _ _).mp hvR
              simp only [starGraph, listRank_man0_womanB, listRank_man1_womanB G ha'] at hlt
              have hlen := listRank_lt_length ha'
              omega
      | dA a' =>
          have haeq : a = a' := by
            have h1 := ((starGraph G).hasEdge_iff (LStar.man0 a) (RStar.dA a')).mp hadj
            simp [starGraph, prefLStar] at h1; exact h1.symm
          subst haeq
          have hpa : (liftStableToStar M).partnerA (LStar.man0 a) = some (RStar.dA a) := rfl
          rw [hpa, (starGraph G).voteA_self] at hvL; cases hvL
      | manA _ => simp [starGraph, MarriageInstance.hasEdge, prefLStar] at hadj
      | dB _ => simp [starGraph, MarriageInstance.hasEdge, prefLStar] at hadj
  | man1 a =>
      cases r with
      | womanB b =>
          have hb_prefA : b ∈ G.prefA a := by
            have h1 := ((starGraph G).hasEdge_iff (LStar.man1 a) (RStar.womanB b)).mp hadj
            simp [starGraph, prefLStar] at h1; exact h1
          have hadjG : G.hasEdge a b = true := (G.hasEdge_iff a b).mpr hb_prefA
          have ha_prefB : a ∈ G.prefB b := (G.hasEdge_iff_B a b).mp hadjG
          have hvG_A : G.voteA a (some b) (M.partnerA a) = 1 := by
            cases hma : M.partnerA a with
            | none => simp [MarriageInstance.voteA]
            | some b' =>
                have hpa : (liftStableToStar M).partnerA (LStar.man1 a) = some (RStar.womanB b') := by
                  simp [liftStableToStar, hma]
                have hb' : b' ∈ G.prefA a := (G.hasEdge_iff a b').mp (M.adj a b' hma)
                rw [hpa] at hvL
                have hlt := ((starGraph G).voteA_some_eq_one_iff _ _ _).mp hvL
                simp only [starGraph, listRank_womanB_man1 G hb_prefA,
                  listRank_womanB_man1 G hb'] at hlt
                exact (G.voteA_some_eq_one_iff a b b').mpr (by omega)
          have hvG_B : G.voteB b (some a) (M.partnerB b) = 1 := by
            cases hmb : M.partnerB b with
            | none => simp [MarriageInstance.voteB]
            | some a' =>
                have hpb : (liftStableToStar M).partnerB (RStar.womanB b) = some (LStar.man1 a') := by
                  simp [liftStableToStar, hmb]
                have ha' : a' ∈ G.prefB b := (G.hasEdge_iff_B a' b).mp (M.adjB hmb)
                rw [hpb] at hvR
                have hlt := ((starGraph G).voteB_some_eq_one_iff _ _ _).mp hvR
                simp only [starGraph, listRank_man1_womanB G ha_prefB,
                  listRank_man1_womanB G ha'] at hlt
                exact (G.voteB_some_eq_one_iff b a a').mpr hlt
          exact hM a b hadjG ⟨hvG_A, hvG_B⟩
      | dA a' =>
          have haeq : a = a' := by
            have h1 := ((starGraph G).hasEdge_iff (LStar.man1 a) (RStar.dA a')).mp hadj
            simp [starGraph, prefLStar] at h1; exact h1.symm
          subst haeq
          have hpb : (liftStableToStar M).partnerB (RStar.dA a) = some (LStar.man0 a) := rfl
          rw [hpb] at hvR
          have hlt := ((starGraph G).voteB_some_eq_one_iff _ _ _).mp hvR
          simp [starGraph, prefRStar, listRank] at hlt
      | manA a' =>
          have haeq : a = a' := by
            have h1 := ((starGraph G).hasEdge_iff (LStar.man1 a) (RStar.manA a')).mp hadj
            simp [starGraph, prefLStar] at h1; exact h1.symm
          subst haeq
          cases hma : M.partnerA a with
          | none =>
              have hpa : (liftStableToStar M).partnerA (LStar.man1 a) = some (RStar.manA a) := by
                simp [liftStableToStar, hma]
              rw [hpa, (starGraph G).voteA_self] at hvL; cases hvL
          | some b =>
              have hpa : (liftStableToStar M).partnerA (LStar.man1 a) = some (RStar.womanB b) := by
                simp [liftStableToStar, hma]
              have hb : b ∈ G.prefA a := (G.hasEdge_iff a b).mp (M.adj a b hma)
              rw [hpa] at hvL
              have hlt := ((starGraph G).voteA_some_eq_one_iff _ _ _).mp hvL
              simp only [starGraph, listRank_manA_man1, listRank_womanB_man1 G hb] at hlt
              have hlen := listRank_lt_length hb
              omega
      | dB _ => simp [starGraph, MarriageInstance.hasEdge, prefLStar] at hadj
  | woman0 b =>
      cases r with
      | womanB b' =>
          have hbeq : b = b' := by
            have h1 := ((starGraph G).hasEdge_iff (LStar.woman0 b) (RStar.womanB b')).mp hadj
            simp [starGraph, prefLStar] at h1; exact h1.symm
          subst hbeq
          cases hmb : M.partnerB b with
          | none =>
              have hpa : (liftStableToStar M).partnerA (LStar.woman0 b) = some (RStar.womanB b) := by
                simp [liftStableToStar, hmb]
              rw [hpa, (starGraph G).voteA_self] at hvL; cases hvL
          | some a =>
              have hpa : (liftStableToStar M).partnerA (LStar.woman0 b) = some (RStar.manA a) := by
                simp [liftStableToStar, hmb]
              have ha : a ∈ G.prefB b := (G.hasEdge_iff_B a b).mp (M.adjB hmb)
              rw [hpa] at hvL
              have hlt := ((starGraph G).voteA_some_eq_one_iff _ _ _).mp hvL
              simp only [starGraph, listRank_womanB_woman0, listRank_manA_woman0 G ha] at hlt
              have hlen := listRank_lt_length ha
              omega
      | dA _ => simp [starGraph, MarriageInstance.hasEdge, prefLStar] at hadj
      | manA a =>
          have ha_prefB : a ∈ G.prefB b := by
            have h1 := ((starGraph G).hasEdge_iff (LStar.woman0 b) (RStar.manA a)).mp hadj
            simp [starGraph, prefLStar] at h1; exact h1
          have hadjG : G.hasEdge a b = true := (G.hasEdge_iff_B a b).mpr ha_prefB
          have hb_prefA : b ∈ G.prefA a := (G.hasEdge_iff a b).mp hadjG
          have hvG_B : G.voteB b (some a) (M.partnerB b) = 1 := by
            cases hmb : M.partnerB b with
            | none => simp [MarriageInstance.voteB]
            | some a' =>
                have hpa : (liftStableToStar M).partnerA (LStar.woman0 b) = some (RStar.manA a') := by
                  simp [liftStableToStar, hmb]
                have ha' : a' ∈ G.prefB b := (G.hasEdge_iff_B a' b).mp (M.adjB hmb)
                rw [hpa] at hvL
                have hlt := ((starGraph G).voteA_some_eq_one_iff _ _ _).mp hvL
                simp only [starGraph, listRank_manA_woman0 G ha_prefB,
                  listRank_manA_woman0 G ha'] at hlt
                exact (G.voteB_some_eq_one_iff b a a').mpr (by omega)
          have hvG_A : G.voteA a (some b) (M.partnerA a) = 1 := by
            cases hma : M.partnerA a with
            | none => simp [MarriageInstance.voteA]
            | some b' =>
                have hpb : (liftStableToStar M).partnerB (RStar.manA a) = some (LStar.woman0 b') := by
                  simp [liftStableToStar, hma]
                have hb' : b' ∈ G.prefA a := (G.hasEdge_iff a b').mp (M.adj a b' hma)
                rw [hpb] at hvR
                have hlt := ((starGraph G).voteB_some_eq_one_iff _ _ _).mp hvR
                simp only [starGraph, listRank_woman0_manA G hb_prefA,
                  listRank_woman0_manA G hb'] at hlt
                exact (G.voteA_some_eq_one_iff a b b').mpr hlt
          exact hM a b hadjG ⟨hvG_A, hvG_B⟩
      | dB b' =>
          have hbeq : b = b' := by
            have h1 := ((starGraph G).hasEdge_iff (LStar.woman0 b) (RStar.dB b')).mp hadj
            simp [starGraph, prefLStar] at h1; exact h1.symm
          subst hbeq
          have hpb : (liftStableToStar M).partnerB (RStar.dB b) = some (LStar.woman1 b) := rfl
          rw [hpb] at hvR
          have hlt := ((starGraph G).voteB_some_eq_one_iff _ _ _).mp hvR
          simp [starGraph, prefRStar, listRank] at hlt
  | woman1 b =>
      cases r with
      | womanB _ => simp [starGraph, MarriageInstance.hasEdge, prefLStar] at hadj
      | dA _ => simp [starGraph, MarriageInstance.hasEdge, prefLStar] at hadj
      | manA a =>
          have hb_prefA : b ∈ G.prefA a := by
            have h1 := ((starGraph G).edge_symm (LStar.woman1 b) (RStar.manA a)).mp
              ((starGraph G).hasEdge_iff _ _ |>.mp hadj)
            simp [starGraph, prefRStar] at h1
            exact h1
          cases hma : M.partnerA a with
          | none =>
              have hpb : (liftStableToStar M).partnerB (RStar.manA a) = some (LStar.man1 a) := by
                simp [liftStableToStar, hma]
              rw [hpb] at hvR
              have hlt := ((starGraph G).voteB_some_eq_one_iff _ _ _).mp hvR
              simp only [starGraph, listRank_woman1_manA, listRank_man1_manA] at hlt
              omega
          | some b' =>
              have hpb : (liftStableToStar M).partnerB (RStar.manA a) = some (LStar.woman0 b') := by
                simp [liftStableToStar, hma]
              have hb' : b' ∈ G.prefA a := (G.hasEdge_iff a b').mp (M.adj a b' hma)
              rw [hpb] at hvR
              have hlt := ((starGraph G).voteB_some_eq_one_iff _ _ _).mp hvR
              simp only [starGraph, listRank_woman1_manA, listRank_woman0_manA G hb'] at hlt
              have hlen := listRank_lt_length hb'
              omega
      | dB b' =>
          have hbeq : b = b' := by
            have h1 := ((starGraph G).hasEdge_iff (LStar.woman1 b) (RStar.dB b')).mp hadj
            simp [starGraph, prefLStar] at h1; exact h1.symm
          subst hbeq
          have hpa : (liftStableToStar M).partnerA (LStar.woman1 b) = some (RStar.dB b) := rfl
          rw [hpa, (starGraph G).voteA_self] at hvL; cases hvL

private theorem nodup_length_le_of_subset {γ : Type} [DecidableEq γ] :
    ∀ (l₁ l₂ : List γ), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, l₂, hnd, hsub => by
      simp only [List.nodup_cons] at hnd
      have hx : x ∈ l₂ := hsub x (List.Mem.head _)
      have hsub' : ∀ y ∈ xs, y ∈ l₂.erase x := fun y hy =>
        List.mem_erase_of_ne (fun heq => hnd.1 (by subst heq; exact hy)) |>.mpr
          (hsub y (List.Mem.tail _ hy))
      have hih := nodup_length_le_of_subset xs (l₂.erase x) hnd.2 hsub'
      have hlen : (l₂.erase x).length = l₂.length - 1 := List.length_erase_of_mem hx
      have hpos : 0 < l₂.length := List.length_pos_of_mem hx
      simp only [List.length_cons]
      omega

private def rhStep {α β : Type} [DecidableEq α] [DecidableEq β]
    {H : MarriageInstance α β} (S₁ S₂ : Matching H) (x : α) : α :=
  match S₁.partnerA x with
  | none => x
  | some y =>
      match S₂.partnerB y with
      | none => x
      | some x' => x'

private def rhSeq {α β : Type} [DecidableEq α] [DecidableEq β]
    {H : MarriageInstance α β} (S₁ S₂ : Matching H) (x₀ : α) : Nat → α
  | 0 => x₀
  | n + 1 => rhStep S₁ S₂ (rhSeq S₁ S₂ x₀ n)

private theorem rh_chain_step {α β : Type} [DecidableEq α] [DecidableEq β]
    {H : MarriageInstance α β} {S₁ S₂ : Matching H}
    (hS₁ : IsStableMatching H S₁) (hS₂ : IsStableMatching H S₂)
    {x : α} {y : β} (hx : S₁.partnerA x = some y)
    (hpref : ∀ y₀, S₂.partnerA x = some y₀ → H.voteA x (some y) (some y₀) = 1) :
    ∃ x' y', rhStep S₁ S₂ x = x' ∧ S₂.partnerB y = some x' ∧ S₂.partnerA x' = some y ∧
      S₁.partnerA x' = some y' ∧
      (∀ y₀, S₂.partnerA x' = some y₀ → H.voteA x' (some y') (some y₀) = 1) := by
  have hadj : H.hasEdge x y = true := S₁.adj x y hx
  have hvA : H.voteA x (some y) (S₂.partnerA x) = 1 := by
    cases hma : S₂.partnerA x with
    | none => simp [MarriageInstance.voteA]
    | some y₀ => exact hpref y₀ hma
  have hx'Ex : ∃ x', S₂.partnerB y = some x' := by
    cases hmb : S₂.partnerB y with
    | none =>
        exfalso
        have hvB : H.voteB y (some x) (S₂.partnerB y) = 1 := by
          rw [hmb]; simp [MarriageInstance.voteB]
        exact hS₂ x y hadj ⟨hvA, hvB⟩
    | some x' => exact ⟨x', rfl⟩
  obtain ⟨x', hx'⟩ := hx'Ex
  have hs2A : S₂.partnerA x' = some y := (S₂.symm x' y).mpr hx'
  have hne_x : x' ≠ x := by
    intro heq
    subst heq
    have h1 := hpref y hs2A
    rw [H.voteA_self] at h1
    cases h1
  have hadj' : H.hasEdge x' y = true := S₂.adj x' y hs2A
  have hvB_not : H.voteB y (some x) (S₂.partnerB y) ≠ 1 :=
    fun hv => hS₂ x y hadj ⟨hvA, hv⟩
  rw [hx'] at hvB_not
  have hvB_nz := H.voteB_ne_zero_of_ne y ((H.hasEdge_iff_B x y).mp hadj)
    ((H.hasEdge_iff_B x' y).mp hadj') hne_x.symm
  have hvB_neg : H.voteB y (some x) (some x') = -1 := by
    rcases hvB_nz with h1 | h1
    · exact absurd h1 hvB_not
    · exact h1
  have hvB_rev : H.voteB y (some x') (some x) = 1 := by
    rw [H.voteB_antisymm y (some x') (some x), hvB_neg]
    rfl
  have hs1B : S₁.partnerB y = some x := (S₁.symm x y).mp hx
  have hy'Ex : ∃ y', S₁.partnerA x' = some y' := by
    cases hma' : S₁.partnerA x' with
    | none =>
        exfalso
        have hvA' : H.voteA x' (some y) (S₁.partnerA x') = 1 := by
          rw [hma']; simp [MarriageInstance.voteA]
        have hvB' : H.voteB y (some x') (S₁.partnerB y) = 1 := by
          rw [hs1B]; exact hvB_rev
        exact hS₁ x' y hadj' ⟨hvA', hvB'⟩
    | some y' => exact ⟨y', rfl⟩
  obtain ⟨y', hy'⟩ := hy'Ex
  have hne_y : y' ≠ y := by
    intro heq
    subst heq
    have hs1B' := (S₁.symm x' y').mp hy'
    rw [hs1B'] at hs1B
    injection hs1B with hx_eq
    exact hne_x hx_eq
  have hvA_not : H.voteA x' (some y) (S₁.partnerA x') ≠ 1 := by
    intro hv
    have hvB' : H.voteB y (some x') (S₁.partnerB y) = 1 := by
      rw [hs1B]; exact hvB_rev
    exact hS₁ x' y hadj' ⟨hv, hvB'⟩
  rw [hy'] at hvA_not
  have hvA_nz := H.voteA_ne_zero_of_ne x' ((H.hasEdge_iff x' y).mp hadj')
    ((H.hasEdge_iff x' y').mp (S₁.adj x' y' hy')) hne_y.symm
  have hvA_neg : H.voteA x' (some y) (some y') = -1 := by
    rcases hvA_nz with h1 | h1
    · exact absurd h1 hvA_not
    · exact h1
  have hvA_rev : H.voteA x' (some y') (some y) = 1 := by
    rw [H.voteA_antisymm x' (some y') (some y), hvA_neg]
    rfl
  refine ⟨x', y', by simp [rhStep, hx, hx'], hx', hs2A, hy', fun y₀ hy₀ => ?_⟩
  rw [hs2A] at hy₀
  injection hy₀ with hy_eq
  subst hy_eq
  exact hvA_rev

private theorem rh_seq_props {α β : Type} [DecidableEq α] [DecidableEq β]
    {H : MarriageInstance α β} {S₁ S₂ : Matching H}
    (hS₁ : IsStableMatching H S₁) (hS₂ : IsStableMatching H S₂)
    {x₀ : α} {y₀ : β} (hx₀ : S₁.partnerA x₀ = some y₀) (hnone : S₂.partnerA x₀ = none) :
    ∀ n : Nat, ∃ y, S₁.partnerA (rhSeq S₁ S₂ x₀ n) = some y ∧
      (∀ y₀, S₂.partnerA (rhSeq S₁ S₂ x₀ n) = some y₀ →
        H.voteA (rhSeq S₁ S₂ x₀ n) (some y) (some y₀) = 1) ∧
      (∀ m, n = m + 1 → ∃ yp, S₁.partnerA (rhSeq S₁ S₂ x₀ m) = some yp ∧
        S₂.partnerA (rhSeq S₁ S₂ x₀ n) = some yp)
  | 0 => ⟨y₀, hx₀, (fun _ h => by simp only [rhSeq] at h; rw [hnone] at h; cases h),
      fun _ h => by cases h⟩
  | n + 1 => by
      obtain ⟨y, hy, hpref, _⟩ := rh_seq_props hS₁ hS₂ hx₀ hnone n
      obtain ⟨x', y', hstep, _, hs2A, hy', hpref'⟩ := rh_chain_step hS₁ hS₂ hy hpref
      have hseq : rhSeq S₁ S₂ x₀ (n + 1) = x' := by simpa [rhSeq] using hstep
      rw [hseq]
      refine ⟨y', hy', hpref', fun m hm => ?_⟩
      injection hm with hmn
      subst hmn
      exact ⟨y, hy, hs2A⟩

private theorem rh_seq_inj {α β : Type} [DecidableEq α] [DecidableEq β]
    {H : MarriageInstance α β} {S₁ S₂ : Matching H}
    (hS₁ : IsStableMatching H S₁) (hS₂ : IsStableMatching H S₂)
    {x₀ : α} {y₀ : β} (hx₀ : S₁.partnerA x₀ = some y₀) (hnone : S₂.partnerA x₀ = none) :
    ∀ k n : Nat, k < n → rhSeq S₁ S₂ x₀ k ≠ rhSeq S₁ S₂ x₀ n
  | 0, 0, hlt => by omega
  | 0, m + 1, _ => by
      intro heq
      obtain ⟨_, _, _, hprev⟩ := rh_seq_props hS₁ hS₂ hx₀ hnone (m + 1)
      obtain ⟨yp, _, hs2A⟩ := hprev m rfl
      rw [← heq] at hs2A
      change S₂.partnerA x₀ = some yp at hs2A
      rw [hnone] at hs2A
      cases hs2A
  | k + 1, 0, hlt => by omega
  | k + 1, m + 1, hlt => by
      intro heq
      obtain ⟨_, _, _, hk⟩ := rh_seq_props hS₁ hS₂ hx₀ hnone (k + 1)
      obtain ⟨_, _, _, hm⟩ := rh_seq_props hS₁ hS₂ hx₀ hnone (m + 1)
      obtain ⟨yk, hs1k, hs2k⟩ := hk k rfl
      obtain ⟨ym, hs1m, hs2m⟩ := hm m rfl
      rw [heq, hs2m] at hs2k
      injection hs2k with hy_eq
      have hbs1k := (S₁.symm (rhSeq S₁ S₂ x₀ k) yk).mp hs1k
      have hbs1m := (S₁.symm (rhSeq S₁ S₂ x₀ m) ym).mp hs1m
      rw [← hy_eq, hbs1m] at hbs1k
      injection hbs1k with hprev_eq
      exact rh_seq_inj hS₁ hS₂ hx₀ hnone k m (by omega) hprev_eq.symm

private theorem rh_nodup_map_inj_on {γ δ : Type} {f : γ → δ} {l : List γ}
    (hl : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.nodup_cons] at hl ⊢
      refine ⟨fun hm => ?_, ih hl.2 fun a ha b hb =>
        hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb)⟩
      obtain ⟨y, hy, heq⟩ := List.mem_map.mp hm
      have hyx : y = x := hinj y (List.mem_cons_of_mem x hy) x List.mem_cons_self heq
      exact hl.1 (hyx ▸ hy)

private theorem rural_hospitals_left {α β : Type} [DecidableEq α] [DecidableEq β]
    (H : MarriageInstance α β) {S₁ S₂ : Matching H}
    (hS₁ : IsStableMatching H S₁) (hS₂ : IsStableMatching H S₂) :
    ∀ a, (S₁.partnerA a).isSome = true → (S₂.partnerA a).isSome = true := by
  intro x₀ hx₀
  cases hnone : S₂.partnerA x₀ with
  | some _ => rfl
  | none =>
      exfalso
      cases hmate : S₁.partnerA x₀ with
      | none => rw [hmate] at hx₀; cases hx₀
      | some y₀ =>
          let L := (List.range (H.allA.length + 1)).map (rhSeq S₁ S₂ x₀)
          have hinj := rh_seq_inj hS₁ hS₂ hmate hnone
          have hnd : L.Nodup := by
            refine rh_nodup_map_inj_on List.nodup_range ?_
            intro i hi j hj heq
            simp only [List.mem_range] at hi hj
            by_cases hij : i = j
            · exact hij
            · cases Nat.lt_or_gt_of_ne hij with
              | inl hlt => exact absurd heq (hinj i j hlt)
              | inr hgt => exact absurd heq.symm (hinj j i hgt)
          have hsub : ∀ x ∈ L, x ∈ H.allA := fun x hx => H.memA x
          have hlen := nodup_length_le_of_subset L H.allA hnd hsub
          simp only [L, List.length_map, List.length_range] at hlen
          omega

private theorem isStable_op_iff {α β : Type} [DecidableEq α] [DecidableEq β]
    (H : MarriageInstance α β) (S : Matching H) :
    IsStableMatching H S ↔ IsStableMatching H.op S.op := by
  constructor
  · intro hS b a hadj ⟨hvB, hvA⟩
    have hadj' : H.hasEdge a b = true :=
      (H.hasEdge_iff_B a b).mpr ((H.op.hasEdge_iff b a).mp hadj)
    rw [voteA_op_eq_voteB] at hvB
    have hva : H.voteA a (some b) (S.partnerA a) = 1 := hvA
    exact hS a b hadj' ⟨hva, hvB⟩
  · intro hSop a b hadj ⟨hvA, hvB⟩
    have hadj' : H.op.hasEdge b a = true :=
      (H.op.hasEdge_iff b a).mpr ((H.hasEdge_iff_B a b).mp hadj)
    have hvb : H.op.voteA b (some a) (S.op.partnerA b) = 1 := by
      rw [voteA_op_eq_voteB]; exact hvB
    exact hSop b a hadj' ⟨hvb, hvA⟩

/-- Rural Hospitals Theorem (`Gale–Sotomayor 1985` / `Kavitha 2016`, Section 3):
any two stable matchings `S₁, S₂` of any bipartite instance `H` match the exact same
set of left vertices and the exact same set of right vertices. -/
theorem rural_hospitals {α β : Type} [DecidableEq α] [DecidableEq β]
    (H : MarriageInstance α β) {S₁ S₂ : Matching H}
    (hS₁ : IsStableMatching H S₁) (hS₂ : IsStableMatching H S₂) :
    (∀ a, (S₁.partnerA a).isSome = (S₂.partnerA a).isSome) ∧
    (∀ b, (S₁.partnerB b).isSome = (S₂.partnerB b).isSome) := by
  refine ⟨fun a => ?_, fun b => ?_⟩
  · cases h1 : (S₁.partnerA a).isSome <;> cases h2 : (S₂.partnerA a).isSome
    · rfl
    · exact h1.symm.trans (rural_hospitals_left H hS₂ hS₁ a h2)
    · exact (rural_hospitals_left H hS₁ hS₂ a h1).symm.trans h2
    · rfl
  · have h12 := rural_hospitals_left H.op ((isStable_op_iff H S₁).mp hS₁)
      ((isStable_op_iff H S₂).mp hS₂) b
    have h21 := rural_hospitals_left H.op ((isStable_op_iff H S₂).mp hS₂)
      ((isStable_op_iff H S₁).mp hS₁) b
    cases h1 : (S₁.partnerB b).isSome <;> cases h2 : (S₂.partnerB b).isSome
    · rfl
    · exact h1.symm.trans (h21 h2)
    · exact (h12 h1).symm.trans h2
    · rfl

/-- Every stable matching `S` of `starGraph G` is a perfect matching. -/
theorem star_stable_is_perfect {α β : Type} [DecidableEq α] [DecidableEq β]
    (G : MarriageInstance α β) {S : Matching (starGraph G)}
    (hS : IsStableMatching (starGraph G) S) :
    IsPerfectMatching (starGraph G) S := by
  let M₀ := galeShapley G
  let S₀ := liftStableToStar M₀
  have hS₀ : IsStableMatching (starGraph G) S₀ :=
    liftStableToStar_stable M₀ (galeShapley_stable G)
  have hperf₀ : IsPerfectMatching (starGraph G) S₀ := liftStableToStar_perfect M₀
  have hrh := rural_hospitals (starGraph G) hS₀ hS
  exact ⟨fun l => (hrh.1 l).symm.trans (hperf₀.1 l),
    fun r => (hrh.2 r).symm.trans (hperf₀.2 r)⟩

end PNP.Kavitha16

