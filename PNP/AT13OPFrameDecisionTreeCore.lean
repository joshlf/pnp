/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BKT14HerbrandizedOrderingAndStudentTeacherCore
import Mathlib.Tactic.Ring

/-!
# Frames, Block Restrictions, & Frame Decision Trees (`AT13_OP` §2–3)

Formalizes Sections 2 and 3 of Albert Atserias and Neil Thapen,
*The Ordering Principle in a Fragment of Approximate Counting*,
ECCC Report TR13-149 (2013) and *ACM Transactions on Computational Logic* 15(3), Art. 19 (2014),
`doi:10.1145/2629555`:

1. **Standard Total Orders & Oracles (`TotalOrderList`, `stdTwoOracle`):**
   - Represents a total linear order `≺` on `[n] = {0, …, n - 1}` as a complete duplicate-free
     list `elems : List Nat`, induces the standard `(≺, h_≺)` two-oracle (`h(z) = z` at the
     `≺`-minimum and outside `[n]`), proves `IsTotalOrderOn n`, and establishes `IsHOPWitness`
     exclusion for any witness avoiding the `≺`-minimum.
2. **Random Block Restrictions (`OrderRestr n p q`, `R(n, p, q)`):**
   - Canonical representation partitioning `[n]` into the big block `B₀` (`|B₀| = n - p`) and
     `q` small blocks `B₁, …, B_q` (`|B_i| = m = p / q`, sorted strictly by standard `Nat`-minimum
     `listMinNat`), with finite enumeration `allOrderRestr n p q` (`Nodup` and complete) and
     compatible total orders `OrderRestr.CompatibleOrder`.
3. **Frames (`Frame n`) & Frame Decision Trees (`FrameDT n`):**
   - Represents frames `(S, ≺_S, C₀, …, C_{r-1}, fixedMin)` as duplicate-free partitions of
     `S ⊆ [n]` into nonempty `≺_S`-convex `h`-chains, compatibility `Frame.CompatibleOrder` and
     `RestrCompatFrame ρ π`, ordering/predecessor tree transitions, restriction `restrictLeaves`,
     and unique-child / `(q + 1)`-child compatibility lemmas for Lemma 3.
4. **Clocked `RelPV1Func` Simulation (`relPV1ToFrameDT`):**
   - Compiles any clocked `RelPV1Func k` evaluated at `xs` under standard `(≺, h_≺)` oracles into a
     valid `FrameDT n` of depth `≤ 2 * (relQueryPoly f).eval (maxBitLen xs)` agreeing with
     `evalRelPV1 (encodeTwoOracle (stdTwoOracle n ord)) f xs` at every standard oracle `ord`.
-/

set_option autoImplicit false

namespace PNP.AT13OPFrameDecisionTreeCore

open PNP.PV1BoundedArithmetic hiding consEnv_succ
open PNP.BussS12Witnessing
open PNP.RelativizedBoundedArithmetic
open PNP.BKT14HerbrandizedOrderingAndStudentTeacherCore

/-! ## Section 0: List, Indexing, & Sublist Utilities -/

/-- Element access `?` at `pre.length + i` in `all = pre ++ mid ++ suf`. -/
theorem getElem?_append_middle {α : Type} {all pre mid suf : List α}
    (hall : all = pre ++ mid ++ suf) {i : Nat} (hi : i < mid.length) :
    all[pre.length + i]? = some (mid[i]'hi) := by
  subst hall
  rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left, List.getElem?_append_left hi]
  exact List.getElem?_eq_getElem hi

/-- Element access at `pre.length + i` in `all = pre ++ mid ++ suf`. -/
theorem getElem_append_middle {α : Type} {all pre mid suf : List α}
    (hall : all = pre ++ mid ++ suf) {i : Nat} (hi : i < mid.length)
    (h : pre.length + i < all.length) :
    all[pre.length + i]'h = mid[i]'hi :=
  Option.some.inj ((List.getElem?_eq_getElem h).symm.trans (getElem?_append_middle hall hi))

/-- `listPos?` of `mid[i]` inside a duplicate-free list `all = pre ++ mid ++ suf` equals `some (pre.length + i)`. -/
theorem listPos?_append_middle {α : Type} [DecidableEq α] {all : List α} (pre mid suf : List α)
    (hall : all = pre ++ mid ++ suf) (hnd : all.Nodup) {i : Nat} (hi : i < mid.length) :
    listPos? (mid[i]'hi) all = some (pre.length + i) := by
  have hlt : pre.length + i < all.length := by
    rw [hall]; simp only [List.length_append]; omega
  have hg := getElem_append_middle hall hi hlt
  rw [← hg]
  exact listPos?_getElem hnd hlt

/-- `listPos?` is invariant under right append. -/
theorem listPos?_append_left {α : Type} [DecidableEq α] {x : α} {r : Nat} :
    ∀ (A B : List α), listPos? x A = some r → listPos? x (A ++ B) = some r
  | [], _, h => by simp [listPos?] at h
  | a :: as, B, h => by
      simp only [listPos?, List.cons_append] at h ⊢
      split_ifs at h ⊢ with hax
      · exact h
      · cases hr : listPos? x as with
        | none => rw [hr] at h; cases h
        | some r' => rw [hr] at h; rw [listPos?_append_left as B hr]; exact h

/-- `listPos?` shifts by `A.length` under left append with disjoint `A`. -/
theorem listPos?_append_right {α : Type} [DecidableEq α] {x : α} {r : Nat} :
    ∀ (A B : List α), x ∉ A → listPos? x B = some r → listPos? x (A ++ B) = some (A.length + r)
  | [], B, _, h => by simpa using h
  | a :: as, B, hnin, h => by
      have hne : a ≠ x := fun heq => hnin (heq ▸ List.mem_cons_self)
      have hnin' : x ∉ as := fun hm => hnin (List.mem_cons_of_mem a hm)
      have ih := listPos?_append_right as B hnin' h
      simp only [listPos?, List.cons_append, hne, ↓reduceIte, ih, Option.map_some, List.length_cons]
      congr 1; omega

/-- In a duplicate-free list of lists `L`, any element belongs to at most one member list. -/
theorem chains_nodup_unique_mem {α : Type} {L : List (List α)} (hnd : L.flatten.Nodup)
    {A B : List α} (hA : A ∈ L) (hB : B ∈ L) {u : α} (huA : u ∈ A) (huB : u ∈ B) : A = B := by
  induction L with
  | nil => cases hA
  | cons C Cs ih =>
      simp only [List.flatten_cons, List.nodup_append] at hnd
      rcases List.mem_cons.mp hA with rfl | ha1
      · rcases List.mem_cons.mp hB with rfl | hb2
        · rfl
        · exact False.elim (hnd.2.2 u huA u (List.mem_flatten.mpr ⟨B, hb2, huB⟩) rfl)
      · rcases List.mem_cons.mp hB with rfl | hb2
        · exact False.elim (hnd.2.2 u huB u (List.mem_flatten.mpr ⟨A, ha1, huA⟩) rfl)
        · exact ih hnd.2.1 ha1 hb2

/-- If `L.find? (fun C' => decide (u ∈ C')) = some C`, then `C ∈ L` and `u ∈ C`. -/
theorem find?_mem_both {α : Type} [DecidableEq α] :
    ∀ {L : List (List α)} {u : α} {C : List α},
      L.find? (fun C' => decide (u ∈ C')) = some C → C ∈ L ∧ u ∈ C
  | [], _, _, h => by simp at h
  | A :: As, u, C, h => by
      simp only [List.find?] at h
      by_cases hu : u ∈ A
      · simp only [decide_eq_true hu] at h; injection h with hAC; subst hAC; exact ⟨List.mem_cons_self, hu⟩
      · simp only [decide_eq_false hu] at h
        obtain ⟨hm, huC⟩ := find?_mem_both h
        exact ⟨List.mem_cons_of_mem A hm, huC⟩

/-- In a duplicate-free list of lists `L`, `find?` returns the unique chain containing `u`. -/
theorem find?_eq_some_of_mem {α : Type} [DecidableEq α] {L : List (List α)} (hnd : L.flatten.Nodup)
    {C : List α} (hC : C ∈ L) {u : α} (huC : u ∈ C) :
    L.find? (fun C' => decide (u ∈ C')) = some C := by
  cases hf : L.find? (fun C' => decide (u ∈ C')) with
  | none => have hn := List.find?_eq_none.mp hf C hC; simp [huC] at hn
  | some C' =>
      obtain ⟨hC'm, huC'⟩ := find?_mem_both hf
      exact congrArg some (chains_nodup_unique_mem hnd hC'm hC huC' huC)

/-- `[u, v].Sublist M` holds iff `M` splits as `a ++ u :: b ++ v :: c`. -/
theorem sublist_pair_iff_append {α : Type} (u v : α) :
    ∀ M : List α, [u, v].Sublist M ↔ ∃ a b c, M = a ++ u :: b ++ v :: c
  | [] => by
      constructor
      · intro h; cases h
      · rintro ⟨a, b, c, heq⟩; cases a <;> simp at heq
  | x :: xs => by
      constructor
      · intro h
        cases h with
        | cons _ hrest =>
            obtain ⟨a, b, c, rfl⟩ := (sublist_pair_iff_append u v xs).mp hrest
            exact ⟨x :: a, b, c, rfl⟩
        | cons_cons _ hrest =>
            obtain ⟨b, c, rfl⟩ := List.append_of_mem (hrest.subset List.mem_cons_self)
            exact ⟨[], b, c, rfl⟩
      · rintro ⟨a, b, c, heq⟩
        cases a with
        | nil =>
            simp only [List.nil_append] at heq
            injection heq with h1 h2
            rw [h1, h2]
            exact List.Sublist.cons_cons u
              (List.Sublist.append (List.nil_sublist b) (List.Sublist.cons_cons v (List.nil_sublist c)))
        | cons a₀ as =>
            simp only [List.cons_append] at heq
            injection heq with _ h2
            rw [h2]
            exact List.Sublist.cons x ((sublist_pair_iff_append u v _).mpr ⟨as, b, c, rfl⟩)

/-- If `u ∈ l1` and `v ∈ l2`, then `[u, v].Sublist (l1 ++ l2)`. -/
theorem sublist_pair_of_mem_append {α : Type} {l1 l2 : List α} {u v : α}
    (hu : u ∈ l1) (hv : v ∈ l2) : [u, v].Sublist (l1 ++ l2) := by
  obtain ⟨a1, a2, h1⟩ := List.append_of_mem hu
  obtain ⟨b1, b2, h2⟩ := List.append_of_mem hv
  exact (sublist_pair_iff_append u v (l1 ++ l2)).mpr
    ⟨a1, a2 ++ b1, b2, by rw [h1, h2]; simp [List.append_assoc]⟩

/-- If `M.Nodup` and `[u, v].Sublist M`, then `u`'s position precedes `v`'s position in `M`. -/
theorem sublist_two_pos_lt {u v pu pv : Nat}
    {M : List Nat} (hnd : M.Nodup) (hsub : [u, v].Sublist M)
    (hpu : listPos? u M = some pu) (hpv : listPos? v M = some pv) : pu < pv := by
  obtain ⟨a, b, c, hM⟩ := (sublist_pair_iff_append u v M).mp hsub
  have hu := listPos?_append_middle a [u] (b ++ v :: c) (by simpa [List.append_assoc] using hM) hnd (i := 0) (by simp)
  have hv := listPos?_append_middle (a ++ u :: b) [v] c (by simpa [List.append_assoc] using hM) hnd (i := 0) (by simp)
  simp only [List.getElem_cons_zero, hpu, Nat.add_zero, Option.some.injEq] at hu
  simp only [List.getElem_cons_zero, hpv, List.length_append, List.length_cons, Nat.add_zero, Option.some.injEq] at hv
  omega

/-- If `L.Sublist M`, `M.Nodup`, and `a` precedes `b` in `L`, then `a` precedes `b` in `M`. -/
theorem sublist_pos_lt {L M : List Nat} (hLM : L.Sublist M) (hMnd : M.Nodup)
    {a b pa pb pa' pb' : Nat} (hpa : listPos? a L = some pa) (hpb : listPos? b L = some pb)
    (hlt : pa < pb) (hpa' : listPos? a M = some pa') (hpb' : listPos? b M = some pb') :
    pa' < pb' := by
  obtain ⟨hia, haeq⟩ := listPos?_eq_some hpa
  obtain ⟨hib, hbeq⟩ := listPos?_eq_some hpb
  have hsplit := List.take_append_drop (pa + 1) L
  have hga : a ∈ L.take (pa + 1) :=
    List.mem_take_iff_getElem.mpr ⟨pa, by simp; omega, haeq⟩
  have hgb : b ∈ L.drop (pa + 1) := by
    let D := L.drop (pa + 1)
    have hlt2 : pb - (pa + 1) < D.length := by simp [D]; omega
    have h2 : D[pb - (pa + 1)]'hlt2 = b := by
      simp only [D, List.getElem_drop, show pa + 1 + (pb - (pa + 1)) = pb by omega, hbeq]
    exact h2 ▸ List.getElem_mem hlt2
  have hab : [a, b].Sublist L := by rw [← hsplit]; exact sublist_pair_of_mem_append hga hgb
  exact sublist_two_pos_lt hMnd (List.Sublist.trans hab hLM) hpa' hpb'

/-- If `L.Sublist M` and `M.Nodup`, then `rank_M(u) ≤ rank_M(v) ↔ rank_L(u) ≤ rank_L(v)`. -/
theorem sublist_pos_le_iff {L M : List Nat} (hLM : L.Sublist M) (hMnd : M.Nodup)
    {u v ru rv ru' rv' : Nat} (hu : listPos? u L = some ru) (hv : listPos? v L = some rv)
    (hu' : listPos? u M = some ru') (hv' : listPos? v M = some rv') :
    (ru' ≤ rv' ↔ ru ≤ rv) := by
  have hsame : ∀ a b pa pb pa' pb', listPos? a L = some pa → listPos? b L = some pb →
      listPos? a M = some pa' → listPos? b M = some pb' → pa = pb → pa' = pb' := by
    intro a b _ _ _ _ ha hb ha' hb' heq
    subst heq
    obtain ⟨_, h1⟩ := listPos?_eq_some ha; obtain ⟨_, h2⟩ := listPos?_eq_some hb
    have hab : a = b := h1.symm.trans h2
    subst hab; rw [ha'] at hb'; exact Option.some.inj hb'
  constructor
  · intro hle
    by_cases heq : ru = rv
    · exact Nat.le_of_eq heq
    · by_contra hgt
      have hlt := sublist_pos_lt hLM hMnd hv hu (by omega) hv' hu'
      omega
  · intro hle
    by_cases heq : ru = rv
    · exact Nat.le_of_eq (hsame u v ru rv ru' rv' hu hv hu' hv' heq)
    · exact Nat.le_of_lt (sublist_pos_lt hLM hMnd hu hv (by omega) hu' hv')

/-- If `L.Sublist M`, `M.Nodup`, and every `x ∈ L` has `listPos? x M < k`, then `L.Sublist (M.take k)`. -/
theorem sublist_take_of_pos_lt :
    ∀ (L M : List Nat) (k : Nat), L.Sublist M → M.Nodup →
      (∀ x ∈ L, ∃ px, listPos? x M = some px ∧ px < k) → L.Sublist (M.take k)
  | [], _, _, _, _, _ => List.nil_sublist _
  | a :: _, [], _, hLM, _, _ => by cases hLM
  | a :: _, _ :: _, 0, _, _, hLlt => by
      obtain ⟨_, _, hlt⟩ := hLlt a List.mem_cons_self; omega
  | a :: as, m :: ms, k' + 1, hLM, hMnd, hLlt => by
      obtain ⟨hm_nin, hms_nd⟩ := List.nodup_cons.mp hMnd
      cases hLM with
      | cons _ hrest =>
          refine List.Sublist.cons m (sublist_take_of_pos_lt (a :: as) ms k' hrest hms_nd ?_)
          intro x hx
          obtain ⟨px, hpx, hlt⟩ := hLlt x hx
          have hne : m ≠ x := fun h => hm_nin (h ▸ hrest.subset hx)
          simp only [listPos?, hne, ↓reduceIte] at hpx
          cases hf : listPos? x ms with
          | none => rw [hf] at hpx; cases hpx
          | some p' =>
              rw [hf] at hpx; simp only [Option.map_some, Option.some.injEq] at hpx
              exact ⟨p', rfl, by omega⟩
      | cons_cons _ hrest =>
          refine List.Sublist.cons_cons a (sublist_take_of_pos_lt as ms k' hrest hms_nd ?_)
          intro x hx
          obtain ⟨px, hpx, hlt⟩ := hLlt x (List.mem_cons_of_mem a hx)
          have hne : a ≠ x := fun h => hm_nin (h ▸ hrest.subset hx)
          simp only [listPos?, hne, ↓reduceIte] at hpx
          cases hf : listPos? x ms with
          | none => rw [hf] at hpx; cases hpx
          | some p' =>
              rw [hf] at hpx; simp only [Option.map_some, Option.some.injEq] at hpx
              exact ⟨p', rfl, by omega⟩

/-- If `L.Sublist M`, `M.Nodup`, and every `x ∈ L` has `k ≤ listPos? x M`, then `L.Sublist (M.drop k)`. -/
theorem sublist_drop_of_pos_ge :
    ∀ (L M : List Nat) (k : Nat), L.Sublist M → M.Nodup →
      (∀ x ∈ L, ∃ px, listPos? x M = some px ∧ k ≤ px) → L.Sublist (M.drop k)
  | L, M, 0, hLM, _, _ => by simpa using hLM
  | L, [], _ + 1, hLM, _, _ => by cases hLM; exact List.nil_sublist _
  | L, m :: ms, k' + 1, hLM, hMnd, hLgt => by
      obtain ⟨hm_nin, hms_nd⟩ := List.nodup_cons.mp hMnd
      simp only [List.drop_succ_cons]
      cases hLM with
      | cons _ hrest =>
          apply sublist_drop_of_pos_ge L ms k' hrest hms_nd
          intro x hx
          obtain ⟨px, hpx, hge⟩ := hLgt x hx
          have hne : m ≠ x := fun h => hm_nin (h ▸ hrest.subset hx)
          simp only [listPos?, hne, ↓reduceIte] at hpx
          cases hf : listPos? x ms with
          | none => rw [hf] at hpx; cases hpx
          | some p' =>
              rw [hf] at hpx; simp only [Option.map_some, Option.some.injEq] at hpx
              exact ⟨p', rfl, by omega⟩
      | cons_cons _ _ =>
          exfalso
          obtain ⟨px, hpx, hge⟩ := hLgt m List.mem_cons_self
          simp only [listPos?, ↓reduceIte, Option.some.injEq] at hpx; omega

/-- Helper: `foldl max` over `L` is bounded by `bound` whenever `init ≤ bound` and every item is `≤ bound`. -/
theorem foldl_max_le {α : Type} (L : List α) (g : α → Nat) (init bound : Nat)
    (hi : init ≤ bound) (hal : ∀ x ∈ L, g x ≤ bound) :
    L.foldl (fun m x => max m (g x)) init ≤ bound := by
  induction L generalizing init with
  | nil => exact hi
  | cons a as ih =>
      simp only [List.foldl_cons]
      exact ih _ (Nat.max_le.mpr ⟨hi, hal a List.mem_cons_self⟩) fun b hb =>
        hal b (List.mem_cons_of_mem a hb)

/-! ## Section 1: Total Linear Orders & Standard `(≺, h_≺)` Oracles -/

/-- A total linear order on `[n] = {0, …, n - 1}` represented as a complete duplicate-free list
from `≺`-least (`elems[0]`) to `≺`-greatest (`elems[n - 1]`). -/
structure TotalOrderList (n : Nat) where
  -- Elements of `[n]` listed in strictly increasing `≺`-order.
  elems : List Nat
  -- No duplicate elements.
  nodup : elems.Nodup
  -- All elements lie in `[n]`.
  inRange : ∀ x ∈ elems, x < n
  -- Every element of `[n]` occurs in `elems`.
  complete : ∀ x < n, x ∈ elems

/-- Extensionality for `TotalOrderList n`. -/
theorem TotalOrderList.ext {n : Nat} {a b : TotalOrderList n} (h : a.elems = b.elems) : a = b := by
  cases a; cases b; simp only at h; subst h; rfl

/-- Decidable equality on `TotalOrderList n`. -/
instance instDecidableEqTotalOrderList (n : Nat) : DecidableEq (TotalOrderList n) := fun a b =>
  if h : a.elems = b.elems then isTrue (TotalOrderList.ext h)
  else isFalse (fun heq => h (congrArg TotalOrderList.elems heq))

/-- Any `TotalOrderList n` has length exactly `n`. -/
theorem TotalOrderList.length_eq {n : Nat} (ord : TotalOrderList n) : ord.elems.length = n := by
  have h1 : ord.elems.Subperm (List.range n) :=
    List.Nodup.subperm ord.nodup fun x hx => List.mem_range.mpr (ord.inRange x hx)
  have h2 : (List.range n).Subperm ord.elems :=
    List.Nodup.subperm List.nodup_range fun x hx => ord.complete x (List.mem_range.mp hx)
  have hl1 := h1.length_le; have hl2 := h2.length_le; rw [List.length_range] at hl1 hl2
  exact Nat.le_antisymm hl1 hl2

/-- Position of `x` in `ord.elems` (`none` if `n ≤ x`). -/
def TotalOrderList.rank? {n : Nat} (ord : TotalOrderList n) (x : Nat) : Option Nat :=
  listPos? x ord.elems

/-- Immediate predecessor of `x` in `ord.elems` (`none` for the `≺`-minimum or `n ≤ x`). -/
def TotalOrderList.pred? {n : Nat} (ord : TotalOrderList n) (x : Nat) : Option Nat :=
  match ord.rank? x with
  | some (r + 1) => ord.elems[r]?
  | _ => none

/-- Convert `ord : TotalOrderList n` into a `HOPPartialStruct n`. -/
def TotalOrderList.toHOPPartialStruct {n : Nat} (ord : TotalOrderList n) : HOPPartialStruct n where
  chain := ord.elems
  nodup := ord.nodup
  inRange := ord.inRange

/-- Standard `(≺, h_≺)` two-oracle induced by `ord : TotalOrderList n`: `x ≼ y` on `[n]` iff
`rank?(x) ≤ rank?(y)`, and `h_≺(z)` is the immediate predecessor of `z` except `h_≺(z) = z` for
the `≺`-minimum `z ∈ [n]` and for `z ∉ [n]` (`AT13_OP` §2). -/
def stdTwoOracle (n : Nat) (ord : TotalOrderList n) : TwoOracle where
  leq x y :=
    match ord.rank? x, ord.rank? y with
    | some rx, some ry => decide (rx ≤ ry)
    | _, _ => false
  pred x := (ord.pred? x).getD x

/-- `stdTwoOracle n ord` defines a total linear order on `[n]`. -/
theorem stdTwoOracle_isTotalOrderOn {n : Nat} (ord : TotalOrderList n) :
    IsTotalOrderOn n (stdTwoOracle n ord).leq := by
  have hnw := hopPartialStruct_no_witness ord.toHOPPartialStruct
  have hleq_iff : ∀ x y, (stdTwoOracle n ord).leq x y = true ↔
      ord.toHOPPartialStruct.leq? x y = some true := fun x y => by
    simp only [stdTwoOracle, TotalOrderList.rank?, TotalOrderList.toHOPPartialStruct,
      HOPPartialStruct.leq?, HOPPartialStruct.rank?]
    cases listPos? x ord.elems <;> cases listPos? y ord.elems <;> simp
  refine ⟨⟨fun x hx => ?_, fun x hx y hy hxy hyx => ?_, fun x hx y hy z hz hxy hyz => ?_⟩,
    fun x hx y hy => ?_⟩
  · exact (hleq_iff x x).mpr (hnw.1 x (ord.complete x hx))
  · exact hnw.2.1 x (ord.complete x hx) y (ord.complete y hy)
      ((hleq_iff x y).mp hxy) ((hleq_iff y x).mp hyx)
  · exact (hleq_iff x z).mpr (hnw.2.2.1 x (ord.complete x hx) y (ord.complete y hy)
      z (ord.complete z hz) ((hleq_iff x y).mp hxy) ((hleq_iff y z).mp hyz))
  · rcases hnw.2.2.2.1 x (ord.complete x hx) y (ord.complete y hy) with h1 | h2
    · exact Or.inl ((hleq_iff x y).mpr h1)
    · exact Or.inr ((hleq_iff y x).mpr h2)

/-- Predecessor behavior of `stdTwoOracle n ord` outside `[n]`. -/
theorem stdTwoOracle_pred_of_ge {n : Nat} (ord : TotalOrderList n) {x : Nat} (hx : n ≤ x) :
    (stdTwoOracle n ord).pred x = x := by
  have hnone : ord.rank? x = none := by
    cases hr : ord.rank? x with
    | none => rfl
    | some r => obtain ⟨hlt, rfl⟩ := listPos?_eq_some hr; have := ord.inRange _ (List.getElem_mem hlt); omega
  simp [stdTwoOracle, TotalOrderList.pred?, hnone]

/-- Predecessor behavior of `stdTwoOracle n ord` on `x < n` with `ord.elems.head? ≠ some x`:
`h(x) < n`, `h(x) ≺ x`, and no `y < n` lies strictly between `h(x)` and `x`. -/
theorem stdTwoOracle_pred_of_ne_head {n : Nat} (ord : TotalOrderList n) {x : Nat} (hx : x < n)
    (hne_head : ord.elems.head? ≠ some x) :
    let h := (stdTwoOracle n ord).pred x
    h < n ∧ strictRel (stdTwoOracle n ord).leq h x ∧
    (∀ y < n, ¬(strictRel (stdTwoOracle n ord).leq h y ∧
      strictRel (stdTwoOracle n ord).leq y x)) := by
  obtain ⟨r, hr⟩ := (listPos?_isSome_iff ord.elems x).mpr (ord.complete x hx)
  obtain ⟨hr_lt, hr_eq⟩ := listPos?_eq_some hr
  cases r with
  | zero =>
      exfalso; apply hne_head
      cases ho : ord.elems with
      | nil => rw [ho] at hr_lt; cases hr_lt
      | cons a _ => simp only [ho, List.getElem_cons_zero] at hr_eq; simp [hr_eq]
  | succ r' =>
      have hp_eq : ord.pred? x = some ord.elems[r'] := by
        simp [TotalOrderList.pred?, TotalOrderList.rank?, hr,
          List.getElem?_eq_getElem (by omega : r' < ord.elems.length)]
      have hnw := hopPartialStruct_no_witness ord.toHOPPartialStruct
      have hHpred : ord.toHOPPartialStruct.pred? x = some ord.elems[r'] := by
        have h1 : ord.toHOPPartialStruct.pred? x = ord.pred? x := by
          simp only [HOPPartialStruct.pred?, HOPPartialStruct.rank?, TotalOrderList.pred?,
            TotalOrderList.rank?, TotalOrderList.toHOPPartialStruct]
          cases listPos? x ord.elems <;> rfl
        rw [h1, hp_eq]
      obtain ⟨hlt, hle, hne⟩ := hnw.2.2.2.2.1 x ord.elems[r'] hHpred
      have hleq_iff : ∀ u v, (stdTwoOracle n ord).leq u v = true ↔
          ord.toHOPPartialStruct.leq? u v = some true := fun u v => by
        simp only [stdTwoOracle, TotalOrderList.rank?, TotalOrderList.toHOPPartialStruct,
          HOPPartialStruct.leq?, HOPPartialStruct.rank?]
        cases listPos? u ord.elems <;> cases listPos? v ord.elems <;> simp
      refine ⟨by simpa [stdTwoOracle, hp_eq] using hlt,
        ⟨by simpa [stdTwoOracle, hp_eq] using (hleq_iff _ _).mpr hle,
          by simpa [stdTwoOracle, hp_eq] using hne⟩,
        fun y hy ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ?_⟩
      simp only [stdTwoOracle, hp_eq, Option.getD_some] at h1 h2
      exact hnw.2.2.2.2.2 x ord.elems[r'] y hHpred (ord.complete y hy)
        ⟨(hleq_iff _ _).mp h1, h2, (hleq_iff _ _).mp h3, h4⟩

/-- Under `stdTwoOracle n ord`, `z` cannot witness `HOP` whenever `fstNat z < n → ord.elems.head? ≠ some (fstNat z)`. -/
theorem stdTwoOracle_no_hopWitness_of_ne_min {n : Nat} (ord : TotalOrderList n) (z : Nat)
    (hmin : fstNat z < n → ord.elems.head? ≠ some (fstNat z)) :
    ¬ IsHOPWitness n (stdTwoOracle n ord).leq (stdTwoOracle n ord).pred z := by
  have htot := stdTwoOracle_isTotalOrderOn ord
  rintro (h1 | h2 | h3 | h4 | h5 | h6)
  · rw [htot.1.1 _ h1.1] at h1; cases h1.2
  · exact h2.2.2.2.2 (htot.1.2.1 _ h2.1 _ h2.2.1 h2.2.2.1 h2.2.2.2.1)
  · rw [htot.1.2.2 _ h3.1 _ h3.2.1 _ h3.2.2.1 h3.2.2.2.1 h3.2.2.2.2.1] at h3; cases h3.2.2.2.2.2
  · rcases htot.2 _ h4.1 _ h4.2.1 with h | h
    · rw [h] at h4; cases h4.2.2.1
    · rw [h] at h4; cases h4.2.2.2
  · obtain ⟨hlt, ⟨hle, hne⟩, _⟩ := stdTwoOracle_pred_of_ne_head ord h5.1 (hmin h5.1)
    rcases h5.2 with hge | hfl | heq
    · omega
    · rw [hle] at hfl; cases hfl
    · exact hne heq
  · obtain ⟨_, _, himm⟩ := stdTwoOracle_pred_of_ne_head ord h6.1 (hmin h6.1)
    exact himm (fstNat (sndNat z)) h6.2.1 ⟨⟨h6.2.2.1, h6.2.2.2.1⟩, ⟨h6.2.2.2.2.1, h6.2.2.2.2.2⟩⟩

/-! ## Section 2: Random Block Restrictions `R(n, p, q)` (`OrderRestr`) -/

/-- Minimum element of a list under the standard ordering on `Nat` (`0` for `[]`). -/
def listMinNat : List Nat → Nat
  | [] => 0
  | a :: as => as.foldl Nat.min a

/-- `listMinNat` belongs to any nonempty list. -/
theorem listMinNat_mem : ∀ {l : List Nat}, l ≠ [] → listMinNat l ∈ l := by
  have hfold : ∀ (as : List Nat) (a : Nat),
      as.foldl Nat.min a = a ∨ as.foldl Nat.min a ∈ as := by
    intro as
    induction as with
    | nil => intro a; exact Or.inl rfl
    | cons b bs ih =>
        intro a; simp only [List.foldl_cons]
        rcases ih (Nat.min a b) with heq | hmem
        · rw [heq]; by_cases hab : a ≤ b
          · simp only [Nat.min_def, hab, ↓reduceIte]; exact Or.inl (by simp)
          · simp only [Nat.min_def, hab, ↓reduceIte]; exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem b hmem)
  intro l hne
  cases l with
  | nil => exact absurd rfl hne
  | cons a as =>
      rcases hfold as a with heq | hmem
      · rw [listMinNat, heq]; exact List.mem_cons_self
      · rw [listMinNat]; exact List.mem_cons_of_mem a hmem

/-- Every element of `l` is at least `listMinNat l`. -/
theorem listMinNat_le : ∀ {l : List Nat} {x : Nat}, x ∈ l → listMinNat l ≤ x := by
  have hfold : ∀ (as : List Nat) (a : Nat),
      as.foldl Nat.min a ≤ a ∧ ∀ x ∈ as, as.foldl Nat.min a ≤ x := by
    intro as
    induction as with
    | nil => intro a; exact ⟨Nat.le_refl a, fun _ h => nomatch h⟩
    | cons b bs ih =>
        intro a; obtain ⟨h1, h2⟩ := ih (Nat.min a b)
        refine ⟨Nat.le_trans h1 (Nat.min_le_left a b), fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact Nat.le_trans h1 (Nat.min_le_right a x)
        · exact h2 x hmem
  intro l x hx
  cases l with
  | nil => cases hx
  | cons a as =>
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact (hfold as x).1
      · exact (hfold as a).2 x hmem

/-- Insert a block `B` into a list of blocks sorted strictly by `listMinNat`. -/
def insertBlockByMinNat (B : List Nat) : List (List Nat) → List (List Nat)
  | [] => [B]
  | C :: Cs => if listMinNat B < listMinNat C then B :: C :: Cs else C :: insertBlockByMinNat B Cs

/-- Sort a list of blocks by `listMinNat`. -/
def sortBlocksByMinNat : List (List Nat) → List (List Nat)
  | [] => []
  | B :: Bs => insertBlockByMinNat B (sortBlocksByMinNat Bs)

/-- `insertBlockByMinNat` produces a permutation of `B :: L`. -/
theorem insertBlockByMinNat_perm (B : List Nat) (L : List (List Nat)) :
    (insertBlockByMinNat B L).Perm (B :: L) := by
  induction L with
  | nil => exact List.Perm.refl [B]
  | cons C Cs ih =>
      simp only [insertBlockByMinNat]; split_ifs
      · exact List.Perm.refl _
      · exact List.Perm.trans (List.Perm.cons C ih) (List.Perm.swap B C Cs)

/-- `sortBlocksByMinNat L` is a permutation of `L`. -/
theorem sortBlocksByMinNat_perm (L : List (List Nat)) : (sortBlocksByMinNat L).Perm L := by
  induction L with
  | nil => exact List.Perm.refl []
  | cons B Bs ih => exact List.Perm.trans (insertBlockByMinNat_perm B _) (List.Perm.cons B ih)

/-- `insertBlockByMinNat` preserves strict `listMinNat` sorting when `listMinNat B` is distinct from `L`. -/
theorem insertBlockByMinNat_sorted (B : List Nat) :
    ∀ {L : List (List Nat)},
      L.Pairwise (fun x y => listMinNat x < listMinNat y) →
      (∀ C ∈ L, listMinNat B ≠ listMinNat C) →
      (insertBlockByMinNat B L).Pairwise (fun x y => listMinNat x < listMinNat y)
  | [], _, _ => List.pairwise_singleton _ _
  | C :: Cs, hL, hne => by
      obtain ⟨hC_rel, hCs_sorted⟩ := List.pairwise_cons.mp hL
      simp only [insertBlockByMinNat]
      split_ifs with hlt
      · refine List.pairwise_cons.mpr ⟨fun Y hY => ?_, hL⟩
        rcases List.mem_cons.mp hY with rfl | hYs
        · exact hlt
        · exact Nat.lt_trans hlt (hC_rel Y hYs)
      · have hneC := hne C List.mem_cons_self
        have hgt : listMinNat C < listMinNat B := by omega
        refine List.pairwise_cons.mpr ⟨fun Y hY => ?_,
          insertBlockByMinNat_sorted B hCs_sorted (fun Y hY => hne Y (List.mem_cons_of_mem C hY))⟩
        rcases List.mem_cons.mp ((insertBlockByMinNat_perm B Cs).mem_iff.mp hY) with rfl | hYs
        · exact hgt
        · exact hC_rel Y hYs

/-- `sortBlocksByMinNat` strictly sorts any list whose `listMinNat` values are pairwise distinct. -/
theorem sortBlocksByMinNat_sorted :
    ∀ {L : List (List Nat)}, (L.map listMinNat).Nodup →
      (sortBlocksByMinNat L).Pairwise (fun x y => listMinNat x < listMinNat y)
  | [], _ => List.Pairwise.nil
  | B :: Bs, hnd => by
      obtain ⟨hB_nin, hBs_nd⟩ := List.nodup_cons.mp hnd
      apply insertBlockByMinNat_sorted B (sortBlocksByMinNat_sorted hBs_nd)
      intro C hC heq
      exact hB_nin (heq ▸ List.mem_map.mpr ⟨C, (sortBlocksByMinNat_perm Bs).mem_iff.mp hC, rfl⟩)

/-- Canonical uniqueness of strictly `listMinNat`-sorted permutations. -/
theorem sorted_blocks_unique_of_perm :
    ∀ {L₁ L₂ : List (List Nat)}, L₁.Perm L₂ →
      L₁.Pairwise (fun x y => listMinNat x < listMinNat y) →
      L₂.Pairwise (fun x y => listMinNat x < listMinNat y) → L₁ = L₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, hp, _, _ => absurd hp.length_eq (by simp)
  | _ :: _, [], hp, _, _ => absurd hp.length_eq (by simp)
  | a :: as, b :: bs, hp, h1, h2 => by
      obtain ⟨ha_lt, has⟩ := List.pairwise_cons.mp h1
      obtain ⟨hb_lt, hbs⟩ := List.pairwise_cons.mp h2
      have hab : a = b := by
        rcases List.mem_cons.mp (hp.mem_iff.mp List.mem_cons_self) with rfl | ha_bs
        · rfl
        · rcases List.mem_cons.mp (hp.symm.mem_iff.mp List.mem_cons_self) with heq | hb_as
          · exact heq.symm
          · have h1' := ha_lt b hb_as; have h2' := hb_lt a ha_bs; omega
      subst hab; congr 1
      exact sorted_blocks_unique_of_perm (hp.cons_inv) has hbs

/-- A block restriction `ρ ∈ R(n, p, q)` (`AT13_OP` §2) partitioning `[n]` into a big block `B₀` of
cardinality `n - p` and `q` small blocks `B₁, …, B_q` of cardinality `m = p / q`, each equipped with
an internal linear order and sorted canonically by `listMinNat`. -/
structure OrderRestr (n p q : Nat) where
  -- Big block `B₀` in `≺₀`-order.
  bigBlock : List Nat
  -- Small blocks `B₁, …, B_q` in `≺ᵢ`-order, canonically sorted by `listMinNat`.
  smallBlocks : List (List Nat)
  -- Positive block count `q > 0`.
  q_pos : 0 < q
  -- Positive small-block size `m = p / q`.
  m_pos : 0 < p / q
  -- Exact divisibility `q * (p / q) = p`.
  q_dvd_p : q * (p / q) = p
  -- Strict dominance `m < n - p`.
  m_lt_big : p / q < n - p
  -- Cardinality of `B₀` is `n - p`.
  big_len : bigBlock.length = n - p
  -- Number of small blocks is `q`.
  small_len : smallBlocks.length = q
  -- Each small block has cardinality `p / q`.
  small_lens : ∀ B ∈ smallBlocks, B.length = p / q
  -- Canonical strict `listMinNat` ordering across `smallBlocks`.
  small_sorted : smallBlocks.Pairwise (fun x y => listMinNat x < listMinNat y)
  -- All blocks are pairwise disjoint and internally duplicate-free.
  nodup : (bigBlock :: smallBlocks).flatten.Nodup
  -- Every element of every block lies in `[n]`.
  inRange : ∀ x ∈ (bigBlock :: smallBlocks).flatten, x < n
  -- Every element of `[n]` lies in some block.
  complete : ∀ x < n, x ∈ (bigBlock :: smallBlocks).flatten

/-- Extensionality for `OrderRestr n p q`. -/
theorem OrderRestr.ext {n p q : Nat} {a b : OrderRestr n p q}
    (hb : a.bigBlock = b.bigBlock) (hs : a.smallBlocks = b.smallBlocks) : a = b := by
  cases a; cases b; simp only at hb hs; subst hb; subst hs; rfl

/-- Decidable equality on `OrderRestr n p q`. -/
instance instDecidableEqOrderRestr (n p q : Nat) : DecidableEq (OrderRestr n p q) := fun a b =>
  if hb : a.bigBlock = b.bigBlock then
    if hs : a.smallBlocks = b.smallBlocks then isTrue (OrderRestr.ext hb hs)
    else isFalse (fun h => hs (congrArg OrderRestr.smallBlocks h))
  else isFalse (fun h => hb (congrArg OrderRestr.bigBlock h))

/-- Every block of `ρ : OrderRestr n p q` is nonempty. -/
theorem OrderRestr.block_ne_nil {n p q : Nat} (ρ : OrderRestr n p q) {B : List Nat}
    (hB : B ∈ ρ.bigBlock :: ρ.smallBlocks) : B ≠ [] := by
  set m := p / q
  have hm_pos : 0 < m := ρ.m_pos
  have hm_lt : m < n - p := ρ.m_lt_big
  rcases List.mem_cons.mp hB with rfl | hs
  · intro hemp; have hb := ρ.big_len; rw [hemp] at hb; simp at hb; omega
  · intro hemp; have hs' := ρ.small_lens B hs; rw [hemp] at hs'; simp at hs'; change 0 = m at hs'; omega

/-- Distinct blocks of `ρ : OrderRestr n p q` have distinct `listMinNat` values. -/
theorem OrderRestr.allBlocks_min_nodup {n p q : Nat} (ρ : OrderRestr n p q) :
    ((ρ.bigBlock :: ρ.smallBlocks).map listMinNat).Nodup := by
  have hdisj : ∀ L : List (List Nat), L.flatten.Nodup → (∀ B ∈ L, B ≠ []) → (L.map listMinNat).Nodup := by
    intro L hnd hne; induction L with
    | nil => simp
    | cons B Bs ih =>
        simp only [List.flatten_cons, List.nodup_append] at hnd
        refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih hnd.2.1 (fun C hC => hne C (List.mem_cons_of_mem B hC))⟩
        rcases List.mem_map.mp hmem with ⟨C, hC, heq⟩
        exact hnd.2.2 _ (listMinNat_mem (hne B List.mem_cons_self)) _
          (List.mem_flatten.mpr ⟨C, hC, listMinNat_mem (hne C (List.mem_cons_of_mem B hC))⟩) heq.symm
  exact hdisj (ρ.bigBlock :: ρ.smallBlocks) ρ.nodup (fun B hB => ρ.block_ne_nil hB)

/-- All `q + 1` blocks of `ρ` sorted strictly by their `listMinNat` in `[n]`. -/
def OrderRestr.allBlocksSorted {n p q : Nat} (ρ : OrderRestr n p q) : List (List Nat) :=
  insertBlockByMinNat ρ.bigBlock ρ.smallBlocks

/-- `allBlocksSorted` has length `q + 1` and is strictly sorted by `listMinNat`. -/
theorem OrderRestr.allBlocksSorted_spec {n p q : Nat} (ρ : OrderRestr n p q) :
    ρ.allBlocksSorted.length = q + 1 ∧
    ρ.allBlocksSorted.Pairwise (fun x y => listMinNat x < listMinNat y) ∧
    ρ.allBlocksSorted.Perm (ρ.bigBlock :: ρ.smallBlocks) := by
  have hp := insertBlockByMinNat_perm ρ.bigBlock ρ.smallBlocks
  have hnd := ρ.allBlocks_min_nodup
  obtain ⟨hbig_nin, _⟩ := List.nodup_cons.mp hnd
  exact ⟨by rw [OrderRestr.allBlocksSorted, hp.length_eq, List.length_cons, ρ.small_len],
    insertBlockByMinNat_sorted ρ.bigBlock ρ.small_sorted fun C hC heq =>
      hbig_nin (heq ▸ List.mem_map.mpr ⟨C, hC, rfl⟩), hp⟩

/-- Canonical total order obtained by concatenating `ρ.smallBlocks` followed by `ρ.bigBlock`. -/
def OrderRestr.defaultOrder {n p q : Nat} (ρ : OrderRestr n p q) : TotalOrderList n where
  elems := ρ.smallBlocks.flatten ++ ρ.bigBlock
  nodup := by
    have hnd := ρ.nodup
    simp only [List.flatten_cons, List.nodup_append] at hnd
    exact List.nodup_append.mpr ⟨hnd.2.1, hnd.1, fun a ha b hb heq => hnd.2.2 b hb a ha heq.symm⟩
  inRange x hx := by
    rcases List.mem_append.mp hx with h1 | h2
    · exact ρ.inRange x (by simp [List.flatten_cons, List.mem_append, h1])
    · exact ρ.inRange x (by simp [List.flatten_cons, List.mem_append, h2])
  complete x hx := by
    have hm := ρ.complete x hx
    simp only [List.flatten_cons, List.mem_append] at hm ⊢
    exact hm.symm

/-- `ord : TotalOrderList n` is compatible with `ρ : OrderRestr n p q` iff `ord.elems` arranges
the small blocks of `ρ` in some permutation followed by `ρ.bigBlock`. -/
def OrderRestr.CompatibleOrder {n p q : Nat} (ρ : OrderRestr n p q) (ord : TotalOrderList n) : Prop :=
  ∃ σ : List (List Nat), σ.Perm ρ.smallBlocks ∧ ord.elems = σ.flatten ++ ρ.bigBlock

/-- The canonical default order is always compatible with `ρ`. -/
theorem OrderRestr.defaultOrder_compatible {n p q : Nat} (ρ : OrderRestr n p q) :
    ρ.CompatibleOrder ρ.defaultOrder :=
  ⟨ρ.smallBlocks, List.Perm.refl _, rfl⟩

/-- Unique block of `ρ` containing `x` (defaults to `ρ.bigBlock` if `n ≤ x`). -/
def OrderRestr.blockOf {n p q : Nat} (ρ : OrderRestr n p q) (x : Nat) : List Nat :=
  (ρ.smallBlocks.find? (fun B => decide (x ∈ B))).getD ρ.bigBlock

/-- Specification of `ρ.blockOf x` for `x < n`. -/
theorem OrderRestr.blockOf_spec {n p q : Nat} (ρ : OrderRestr n p q) {x : Nat} (hx : x < n) :
    x ∈ ρ.blockOf x ∧ ρ.blockOf x ∈ ρ.bigBlock :: ρ.smallBlocks ∧
    (∀ B ∈ ρ.bigBlock :: ρ.smallBlocks, x ∈ B → ρ.blockOf x = B) := by
  cases hfind : ρ.smallBlocks.find? (fun B => decide (x ∈ B)) with
  | some B₀ =>
      obtain ⟨hB₀_mem, hxB₀⟩ := find?_mem_both hfind
      have hbo : ρ.blockOf x = B₀ := by simp [OrderRestr.blockOf, hfind]
      refine ⟨hbo ▸ hxB₀, hbo ▸ List.mem_cons_of_mem _ hB₀_mem, fun B hB hxB => ?_⟩
      rw [hbo]; exact chains_nodup_unique_mem ρ.nodup (List.mem_cons_of_mem _ hB₀_mem) hB hxB₀ hxB
  | none =>
      have hx_nin_small : ∀ B ∈ ρ.smallBlocks, x ∉ B := fun B hB hxB => by
        have hnone := List.find?_eq_none.mp hfind B hB; simp [hxB] at hnone
      have hx_big : x ∈ ρ.bigBlock := by
        have hm := ρ.complete x hx
        simp only [List.flatten_cons, List.mem_append, List.mem_flatten] at hm
        rcases hm with h | ⟨B, hB, hxB⟩
        · exact h
        · exact absurd hxB (hx_nin_small B hB)
      have hbo : ρ.blockOf x = ρ.bigBlock := by simp [OrderRestr.blockOf, hfind]
      refine ⟨hbo ▸ hx_big, hbo ▸ List.mem_cons_self, fun B hB hxB => ?_⟩
      rw [hbo]; exact chains_nodup_unique_mem ρ.nodup List.mem_cons_self hB hx_big hxB

/-- `≺ᵢ`-minimum (head element) of the unique block of `ρ` containing `x`. -/
def OrderRestr.blockOrderMin {n p q : Nat} (ρ : OrderRestr n p q) (x : Nat) : Nat :=
  (ρ.blockOf x).headD x

/-- `≺ᵢ`-predecessor of `x` inside `ρ.blockOf x` (`none` iff `x = ρ.blockOrderMin x`). -/
def OrderRestr.blockPred? {n p q : Nat} (ρ : OrderRestr n p q) (x : Nat) : Option Nat :=
  let B := ρ.blockOf x
  match listPos? x B with
  | some (r + 1) => B[r]?
  | _ => none

/-- In every `ord` compatible with `ρ`, if `x < n` and `x ≠ ρ.blockOrderMin x`, then `ord.pred? x`
equals `ρ.blockPred? x`. -/
theorem OrderRestr.compatible_pred_of_ne_min {n p q : Nat} {ρ : OrderRestr n p q}
    {ord : TotalOrderList n} (hcomp : ρ.CompatibleOrder ord) {x : Nat} (hx : x < n)
    (hne : x ≠ ρ.blockOrderMin x) :
    ∃ p₀, ρ.blockPred? x = some p₀ ∧ ord.pred? x = some p₀ := by
  obtain ⟨hxB, hB_mem, _⟩ := ρ.blockOf_spec hx
  let B := ρ.blockOf x
  have hB_eq : ρ.blockOf x = B := rfl
  rw [hB_eq] at hxB hB_mem
  obtain ⟨r, hr⟩ := (listPos?_isSome_iff B x).mpr hxB
  obtain ⟨hr_lt, hr_eq⟩ := listPos?_eq_some hr
  cases r with
  | zero =>
      exfalso; apply hne
      cases hbl : B with
      | nil => rw [hbl] at hr_lt; cases hr_lt
      | cons a _ =>
          simp only [hbl, List.getElem_cons_zero] at hr_eq
          simp [OrderRestr.blockOrderMin, hB_eq, hbl, hr_eq]
  | succ r' =>
      set p₀ := B[r']'(by omega)
      have hp0_eq : ρ.blockPred? x = some p₀ := by
        simp [OrderRestr.blockPred?, hB_eq, hr, List.getElem?_eq_getElem (by omega : r' < B.length), p₀]
      obtain ⟨σ, hσ, hord_eq⟩ := hcomp
      have hB_sub : ∃ pre suf, ord.elems = pre ++ B ++ suf := by
        rw [hord_eq]
        rcases List.mem_cons.mp hB_mem with hbig | hsmall
        · exact ⟨σ.flatten, [], by simp [hbig]⟩
        · obtain ⟨l1, l2, hsplit⟩ := List.append_of_mem (hσ.mem_iff.mpr hsmall)
          refine ⟨l1.flatten, l2.flatten ++ ρ.bigBlock, ?_⟩
          rw [hsplit, List.flatten_append, List.flatten_cons]; simp [List.append_assoc]
      obtain ⟨pre, suf, hord_split⟩ := hB_sub
      have hord_pos : ord.rank? x = some (pre.length + (r' + 1)) := by
        have h := listPos?_append_middle pre B suf hord_split ord.nodup hr_lt
        rwa [hr_eq] at h
      have hlt_p : pre.length + r' < ord.elems.length := by
        rw [hord_split]; simp only [List.length_append]; omega
      have hget_p : ord.elems[pre.length + r']'hlt_p = p₀ :=
        getElem_append_middle hord_split (by omega : r' < B.length) hlt_p
      have hpred_ord : ord.pred? x = some p₀ := by
        dsimp only [TotalOrderList.pred?]
        rw [hord_pos]
        dsimp only
        change ord.elems[pre.length + r']? = some p₀
        rw [List.getElem?_eq_getElem hlt_p, hget_p]
      exact ⟨p₀, hp0_eq, hpred_ord⟩

/-- In every `ord` compatible with `ρ`, if `x = ρ.blockOrderMin x` and `x < n`, then `ord.pred? x`
is either `none` or `some (B_j.getLast _)` for some small block `B_j ≠ ρ.blockOf x`. -/
theorem OrderRestr.compatible_pred_of_eq_min {n p q : Nat} {ρ : OrderRestr n p q}
    {ord : TotalOrderList n} (hcomp : ρ.CompatibleOrder ord) {x : Nat} (hx : x < n)
    (heq_min : x = ρ.blockOrderMin x) :
    ord.pred? x = none ∨ ∃ B_j ∈ ρ.smallBlocks, B_j ≠ ρ.blockOf x ∧ B_j.getLast? = ord.pred? x := by
  obtain ⟨_, hB_mem, _⟩ := ρ.blockOf_spec hx
  let B := ρ.blockOf x
  have hB_eq : ρ.blockOf x = B := rfl
  rw [hB_eq] at hB_mem
  have hB_ne : B ≠ [] := ρ.block_ne_nil hB_mem
  have hx_head_idx : B[0]'(List.length_pos_of_ne_nil hB_ne) = x := by
    obtain ⟨a, rest, hbl⟩ := List.exists_cons_of_ne_nil hB_ne
    simp only [OrderRestr.blockOrderMin, hB_eq, hbl, List.headD_cons] at heq_min
    simp [hbl, heq_min]
  obtain ⟨σ, hσ, hord_eq⟩ := hcomp
  rcases List.mem_cons.mp hB_mem with hbig | hsmall
  · cases hσ_rev : σ.reverse with
    | nil =>
        have hσ_nil := List.reverse_eq_nil_iff.mp hσ_rev
        have := hσ.length_eq; rw [hσ_nil, List.length_nil, ρ.small_len] at this; have := ρ.q_pos; omega
    | cons B_last prev_rev =>
        have hσ_eq : σ = prev_rev.reverse ++ [B_last] := by
          have := congrArg List.reverse hσ_rev; simpa [List.reverse_reverse] using this
        have hB_last_mem : B_last ∈ ρ.smallBlocks := hσ.mem_iff.mp (by rw [hσ_eq]; simp)
        have hB_last_ne : B_last ≠ B := fun h => by
          rw [hbig] at h
          exact (List.nodup_cons.mp ρ.allBlocks_min_nodup).1
            (h ▸ List.mem_map.mpr ⟨B_last, hB_last_mem, rfl⟩)
        have hB_last_ne_nil : B_last ≠ [] := ρ.block_ne_nil (List.mem_cons_of_mem _ hB_last_mem)
        have hord' : ord.elems = prev_rev.reverse.flatten ++ B_last ++ ρ.bigBlock := by
          rw [hord_eq, hσ_eq, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
        have hpos_x : ord.rank? x = some (prev_rev.reverse.flatten.length + B_last.length) := by
          have h := listPos?_append_middle (prev_rev.reverse.flatten ++ B_last) ρ.bigBlock []
            (by simpa [List.append_assoc] using hord') ord.nodup (by rw [← hbig]; exact List.length_pos_of_ne_nil hB_ne)
          have hl : (prev_rev.reverse.flatten ++ B_last).length =
              prev_rev.reverse.flatten.length + B_last.length := List.length_append
          have hbg : ρ.bigBlock[0]'(by rw [← hbig]; exact List.length_pos_of_ne_nil hB_ne) = x := by
            simp only [← hbig]; exact hx_head_idx
          change listPos? x ord.elems = _
          simpa [hbg, hl] using h
        have h1 : 0 < B_last.length := List.length_pos_of_ne_nil hB_last_ne_nil
        have hlen_p : prev_rev.reverse.flatten.length + (B_last.length - 1) < ord.elems.length := by
          rw [hord']; simp only [List.length_append]; omega
        have hget_p : ord.elems[prev_rev.reverse.flatten.length + (B_last.length - 1)]'hlen_p =
            B_last[B_last.length - 1]'(by omega) :=
          getElem_append_middle hord' (by omega : B_last.length - 1 < B_last.length) hlen_p
        right; refine ⟨B_last, hB_last_mem, hB_last_ne, ?_⟩
        rw [List.getLast?_eq_some_getLast hB_last_ne_nil, List.getLast_eq_getElem]
        dsimp only [TotalOrderList.pred?]; rw [hpos_x]
        rw [show prev_rev.reverse.flatten.length + B_last.length =
            (prev_rev.reverse.flatten.length + (B_last.length - 1)) + 1 by omega]
        dsimp only
        rw [List.getElem?_eq_getElem hlen_p, hget_p]
  · have hBσ := hσ.mem_iff.mpr hsmall
    obtain ⟨l1, l2, hsplit⟩ := List.append_of_mem hBσ
    cases hl1_rev : l1.reverse with
    | nil =>
        have hl1_nil := List.reverse_eq_nil_iff.mp hl1_rev
        have hord' : ord.elems = [] ++ B ++ (l2.flatten ++ ρ.bigBlock) := by
          rw [hord_eq, hsplit, hl1_nil, List.nil_append, List.flatten_cons, List.nil_append, List.append_assoc]
        have hpos0 : ord.rank? x = some 0 := by
          have h := listPos?_append_middle [] B (l2.flatten ++ ρ.bigBlock)
            hord' ord.nodup (List.length_pos_of_ne_nil hB_ne)
          change listPos? x ord.elems = _
          simpa [hx_head_idx] using h
        left; simp [TotalOrderList.pred?, hpos0]
    | cons B_prev l1_rev =>
        have hl1_eq : l1 = l1_rev.reverse ++ [B_prev] := by
          have := congrArg List.reverse hl1_rev; simpa [List.reverse_reverse] using this
        have hB_prev_mem : B_prev ∈ ρ.smallBlocks := hσ.mem_iff.mp (by rw [hsplit, hl1_eq]; simp)
        have hB_prev_ne : B_prev ≠ B := fun h => by
          have hnd_σ := (hσ.map listMinNat).nodup_iff.mpr ((List.nodup_cons.mp ρ.allBlocks_min_nodup).2)
          rw [hsplit, hl1_eq] at hnd_σ
          simp only [List.map_append, List.map_cons, List.map_nil] at hnd_σ
          exact (List.nodup_append.mp hnd_σ).2.2 (listMinNat B_prev) (by simp)
            (listMinNat B) List.mem_cons_self (congrArg listMinNat h)
        have hB_prev_ne_nil := ρ.block_ne_nil (List.mem_cons_of_mem _ hB_prev_mem)
        have hord' : ord.elems = l1_rev.reverse.flatten ++ B_prev ++ (B ++ l2.flatten ++ ρ.bigBlock) := by
          rw [hord_eq, hsplit, hl1_eq]; simp [List.flatten_append, List.flatten_cons, List.append_assoc]
        have h1 : 0 < B_prev.length := List.length_pos_of_ne_nil hB_prev_ne_nil
        have hpos_x : ord.rank? x = some (l1_rev.reverse.flatten.length + B_prev.length) := by
          have h := listPos?_append_middle (l1_rev.reverse.flatten ++ B_prev) B (l2.flatten ++ ρ.bigBlock)
            (by simpa [List.append_assoc] using hord') ord.nodup (List.length_pos_of_ne_nil hB_ne)
          have hl : (l1_rev.reverse.flatten ++ B_prev).length =
              l1_rev.reverse.flatten.length + B_prev.length := List.length_append
          change listPos? x ord.elems = _
          simpa [hx_head_idx, hl] using h
        have hlen_p : l1_rev.reverse.flatten.length + (B_prev.length - 1) < ord.elems.length := by
          rw [hord']; simp only [List.length_append]; have := List.length_pos_of_ne_nil hB_ne; omega
        have hget_p : ord.elems[l1_rev.reverse.flatten.length + (B_prev.length - 1)]'hlen_p =
            B_prev[B_prev.length - 1]'(by omega) :=
          getElem_append_middle hord' (by omega : B_prev.length - 1 < B_prev.length) hlen_p
        right; refine ⟨B_prev, hB_prev_mem, hB_prev_ne, ?_⟩
        rw [List.getLast?_eq_some_getLast hB_prev_ne_nil, List.getLast_eq_getElem]
        dsimp only [TotalOrderList.pred?]; rw [hpos_x]
        rw [show l1_rev.reverse.flatten.length + B_prev.length =
            (l1_rev.reverse.flatten.length + (B_prev.length - 1)) + 1 by omega]
        dsimp only
        rw [List.getElem?_eq_getElem hlen_p, hget_p]

/-- Enumerate all lists of length `k` with elements in `List.range n` (`Nodup` and complete). -/
def allRangeLists (n : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 => (List.range n).flatMap fun a => (allRangeLists n k).map fun l => a :: l

/-- Membership characterization for `allRangeLists`. -/
theorem mem_allRangeLists (n : Nat) :
    ∀ (k : Nat) (l : List Nat), l ∈ allRangeLists n k ↔ l.length = k ∧ ∀ x ∈ l, x < n
  | 0, [] => by simp [allRangeLists]
  | 0, _ :: _ => by simp [allRangeLists]
  | k + 1, [] => by simp [allRangeLists]
  | k + 1, a :: as => by
      simp only [allRangeLists, List.mem_flatMap, List.mem_map, List.mem_range, List.length_cons, List.mem_cons]
      constructor
      · rintro ⟨a', ha', l', hl', heq⟩
        injection heq with h1 h2; subst h1; subst h2
        obtain ⟨hl, hr⟩ := (mem_allRangeLists n k l').mp hl'
        exact ⟨by omega, fun x hx => hx.elim (fun h => h ▸ ha') (hr x)⟩
      · rintro ⟨hlen, hr⟩
        exact ⟨a, hr a (Or.inl rfl), as,
          (mem_allRangeLists n k as).mpr ⟨by omega, fun x hx => hr x (Or.inr hx)⟩, rfl⟩

/-- Enumerate all lists of `q` items taken from an ambient duplicate-free list `pool`. -/
def allTupleLists {α : Type} (pool : List α) : Nat → List (List α)
  | 0 => [[]]
  | q + 1 => pool.flatMap fun a => (allTupleLists pool q).map fun l => a :: l

/-- Membership characterization for `allTupleLists`. -/
theorem mem_allTupleLists {α : Type} (pool : List α) :
    ∀ (q : Nat) (L : List α), L ∈ allTupleLists pool q ↔ L.length = q ∧ ∀ a ∈ L, a ∈ pool
  | 0, [] => by simp [allTupleLists]
  | 0, _ :: _ => by simp [allTupleLists]
  | q + 1, [] => by simp [allTupleLists]
  | q + 1, a :: as => by
      simp only [allTupleLists, List.mem_flatMap, List.mem_map, List.length_cons, List.mem_cons]
      constructor
      · rintro ⟨a', ha', l', hl', heq⟩
        injection heq with h1 h2; subst h1; subst h2
        obtain ⟨hl, hr⟩ := (mem_allTupleLists pool q l').mp hl'
        exact ⟨by omega, fun x hx => hx.elim (fun h => h ▸ ha') (hr x)⟩
      · rintro ⟨hlen, hr⟩
        exact ⟨a, hr a (Or.inl rfl), as,
          (mem_allTupleLists pool q as).mpr ⟨by omega, fun x hx => hr x (Or.inr hx)⟩, rfl⟩

/-- Duplicate-freedom of `allTupleLists` when `pool.Nodup` (also covers `allRangeLists`!). -/
theorem nodup_allTupleLists {α : Type} {pool : List α} (hp : pool.Nodup) :
    ∀ q : Nat, (allTupleLists pool q).Nodup
  | 0 => List.nodup_singleton []
  | q + 1 => by
      have ih := nodup_allTupleLists hp q
      rw [allTupleLists]
      have hgen : ∀ A : List α, A.Nodup →
          (A.flatMap fun a => (allTupleLists pool q).map fun l => a :: l).Nodup := by
        intro A hA; induction A with
        | nil => simp
        | cons a as iha =>
            obtain ⟨ha_nin, has_nd⟩ := List.nodup_cons.mp hA
            simp only [List.flatMap_cons]
            refine List.nodup_append.mpr ⟨ih.map (fun _ _ h => (List.cons.inj h).2), iha has_nd, ?_⟩
            intro x hx y hy heq; subst heq
            rcases List.mem_map.mp hx with ⟨l₁, _, rfl⟩
            rcases List.mem_flatMap.mp hy with ⟨b, hb, hbm⟩
            rcases List.mem_map.mp hbm with ⟨l₂, _, h2⟩
            injection h2 with hba _; exact ha_nin (hba ▸ hb)
      exact hgen pool hp

/-- `allRangeLists n k` equals `allTupleLists (List.range n) k`, hence is duplicate-free. -/
theorem nodup_allRangeLists (n : Nat) : ∀ k : Nat, (allRangeLists n k).Nodup := by
  have heq : ∀ k, allRangeLists n k = allTupleLists (List.range n) k := by
    intro k; induction k with
    | zero => rfl
    | succ k' ih => simp [allRangeLists, allTupleLists, ih]
  intro k; rw [heq k]; exact nodup_allTupleLists List.nodup_range k

/-- Decidable strict pairwise check for `listMinNat` sorting on `List (List Nat)`. -/
def isBlocksSorted : List (List Nat) → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (listMinNat a < listMinNat b) && isBlocksSorted (b :: rest)

/-- `isBlocksSorted L = true` iff `L.Pairwise (fun x y => listMinNat x < listMinNat y)`. -/
theorem isBlocksSorted_eq_true_iff :
    ∀ L : List (List Nat), isBlocksSorted L = true ↔ L.Pairwise (fun x y => listMinNat x < listMinNat y)
  | [] => by simp [isBlocksSorted]
  | [_] => by simp [isBlocksSorted]
  | a :: b :: rest => by
      simp only [isBlocksSorted, Bool.and_eq_true, decide_eq_true_eq, isBlocksSorted_eq_true_iff]
      constructor
      · rintro ⟨hab, hpw⟩
        obtain ⟨hb, _⟩ := List.pairwise_cons.mp hpw
        refine List.pairwise_cons.mpr ⟨fun y hy => ?_, hpw⟩
        rcases List.mem_cons.mp hy with rfl | hrest
        · exact hab
        · exact Nat.lt_trans hab (hb y hrest)
      · intro hpw
        obtain ⟨ha, hbc⟩ := List.pairwise_cons.mp hpw
        exact ⟨ha b List.mem_cons_self, hbc⟩

/-- Decidable validity predicate on raw `(bigBlock, smallBlocks)` pairs for `OrderRestr n p q`. -/
def isValidRawRestr (n p q : Nat) (big : List Nat) (small : List (List Nat)) : Bool :=
  decide (0 < q) && decide (0 < p / q) && decide (q * (p / q) = p) && decide (p / q < n - p) &&
  decide (big.length = n - p) && decide (small.length = q) &&
  small.all (fun B => decide (B.length = p / q)) &&
  isBlocksSorted small &&
  decide (big :: small).flatten.Nodup &&
  (big :: small).flatten.all (fun x => decide (x < n)) &&
  (List.range n).all (fun x => decide (x ∈ (big :: small).flatten))

/-- Build an `OrderRestr n p q` from a validated raw pair `(big, small)`. -/
def mkOrderRestrOfValid (n p q : Nat) (pair : List Nat × List (List Nat))
    (hv : isValidRawRestr n p q pair.1 pair.2 = true) : OrderRestr n p q := by
  simp only [isValidRawRestr, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, isBlocksSorted_eq_true_iff] at hv
  exact
    { bigBlock := pair.1
      smallBlocks := pair.2
      q_pos := hv.1.1.1.1.1.1.1.1.1.1
      m_pos := hv.1.1.1.1.1.1.1.1.1.2
      q_dvd_p := hv.1.1.1.1.1.1.1.1.2
      m_lt_big := hv.1.1.1.1.1.1.1.2
      big_len := hv.1.1.1.1.1.1.2
      small_len := hv.1.1.1.1.1.2
      small_lens := hv.1.1.1.1.2
      small_sorted := hv.1.1.1.2
      nodup := hv.1.1.2
      inRange := hv.1.2
      complete := hv.2 }

/-- Finite ambient list enumerating all valid restrictions in `R(n, p, q)`. -/
def allOrderRestr (n p q : Nat) : List (OrderRestr n p q) :=
  let bigPool := allRangeLists n (n - p)
  let smallPool := allTupleLists (allRangeLists n (p / q)) q
  let rawPairs := bigPool.flatMap fun big => smallPool.map fun small => (big, small)
  (rawPairs.filter fun pr => isValidRawRestr n p q pr.1 pr.2).pmap
    (fun pr h => mkOrderRestrOfValid n p q pr h)
    (fun _ h => (List.mem_filter.mp h).2)

/-- `allOrderRestr n p q` is duplicate-free and contains every `ρ : OrderRestr n p q`. -/
theorem allOrderRestr_spec (n p q : Nat) :
    (allOrderRestr n p q).Nodup ∧ ∀ ρ : OrderRestr n p q, ρ ∈ allOrderRestr n p q := by
  let bigPool := allRangeLists n (n - p)
  let smallPool := allTupleLists (allRangeLists n (p / q)) q
  let rawPairs := bigPool.flatMap fun big => smallPool.map fun small => (big, small)
  have hraw_nd : rawPairs.Nodup := by
    have hbp := nodup_allRangeLists n (n - p)
    have hsp := nodup_allTupleLists (nodup_allRangeLists n (p / q)) q
    have hgen : ∀ A : List (List Nat), A.Nodup →
        (A.flatMap fun big => smallPool.map fun small => (big, small)).Nodup := by
      intro A hA; induction A with
      | nil => simp
      | cons a as iha =>
          obtain ⟨ha_nin, has_nd⟩ := List.nodup_cons.mp hA
          simp only [List.flatMap_cons]
          refine List.nodup_append.mpr ⟨hsp.map (fun _ _ h => (Prod.mk.inj h).2), iha has_nd, ?_⟩
          intro x hx y hy heq; subst heq
          rcases List.mem_map.mp hx with ⟨_, _, rfl⟩
          rcases List.mem_flatMap.mp hy with ⟨b, hb, hbm⟩
          rcases List.mem_map.mp hbm with ⟨_, _, h2⟩
          injection h2 with hba _; exact ha_nin (hba ▸ hb)
    exact hgen bigPool hbp
  have hval_nd := hraw_nd.filter (fun pr => isValidRawRestr n p q pr.1 pr.2)
  constructor
  · unfold allOrderRestr
    refine List.Nodup.pmap (f := fun pr h => mkOrderRestrOfValid n p q pr h)
      (fun a _ b _ heq => Prod.ext (congrArg OrderRestr.bigBlock heq) (congrArg OrderRestr.smallBlocks heq))
      hval_nd
  · intro ρ
    have hv : isValidRawRestr n p q ρ.bigBlock ρ.smallBlocks = true := by
      simp only [isValidRawRestr, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        List.mem_range, isBlocksSorted_eq_true_iff]
      exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ρ.q_pos, ρ.m_pos⟩, ρ.q_dvd_p⟩, ρ.m_lt_big⟩, ρ.big_len⟩, ρ.small_len⟩,
        ρ.small_lens⟩, ρ.small_sorted⟩, ρ.nodup⟩, ρ.inRange⟩, ρ.complete⟩
    have hmem_raw : (ρ.bigBlock, ρ.smallBlocks) ∈ rawPairs := by
      simp only [rawPairs, List.mem_flatMap, List.mem_map]
      exact ⟨ρ.bigBlock, (mem_allRangeLists n (n - p) ρ.bigBlock).mpr ⟨ρ.big_len, fun x hx =>
          ρ.inRange x (by simp [List.flatten_cons, List.mem_append, hx])⟩,
        ρ.smallBlocks, (mem_allTupleLists _ q ρ.smallBlocks).mpr ⟨ρ.small_len, fun B hB =>
          (mem_allRangeLists n (p / q) B).mpr ⟨ρ.small_lens B hB, fun x hx =>
            ρ.inRange x (by simp [List.flatten_cons, List.mem_append]; right; exact ⟨B, hB, hx⟩)⟩⟩,
        rfl⟩
    unfold allOrderRestr
    exact List.mem_pmap.mpr ⟨(ρ.bigBlock, ρ.smallBlocks), List.mem_filter.mpr ⟨hmem_raw, hv⟩,
      OrderRestr.ext rfl rfl⟩

/-- Constructive inhabitant of `R(n, p, q)` whenever parameters are valid. -/
def defaultOrderRestr (n p q : Nat) (hq : 0 < q) (hm : 0 < p / q) (hdvd : q * (p / q) = p)
    (hlt : p / q < n - p) : OrderRestr n p q :=
  let m := p / q
  let big := (List.range (n - p)).map (· + p)
  let small := (List.range q).map fun i => (List.range m).map (· + i * m)
  have hmin_at : ∀ i, listMinNat ((List.range m).map (· + i * m)) = i * m := fun i => by
    have hmem : i * m ∈ (List.range m).map (· + i * m) :=
      List.mem_map.mpr ⟨0, List.mem_range.mpr hm, by omega⟩
    have hne : (List.range m).map (· + i * m) ≠ [] := fun h => by rw [h] at hmem; cases hmem
    have hle1 : listMinNat ((List.range m).map (· + i * m)) ≤ i * m := listMinNat_le hmem
    rcases List.mem_map.mp (listMinNat_mem hne) with ⟨j, _, hj⟩; omega
  have hsorted : small.Pairwise (fun x y => listMinNat x < listMinNat y) := by
    have hgen : ∀ L : List Nat, L.Pairwise (· < ·) →
        (L.map fun i => (List.range m).map (· + i * m)).Pairwise
          (fun x y => listMinNat x < listMinNat y) := by
      intro L hL; induction L with
      | nil => simp
      | cons i _ ih =>
          obtain ⟨hi, his⟩ := List.pairwise_cons.mp hL
          refine List.pairwise_cons.mpr ⟨fun B hB => ?_, ih his⟩
          rcases List.mem_map.mp hB with ⟨j, hj, rfl⟩
          rw [hmin_at i, hmin_at j]; exact Nat.mul_lt_mul_of_pos_right (hi j hj) hm
    exact hgen (List.range q) List.pairwise_lt_range
  have hflat_small : small.flatten = List.range p := by
    have hgen : ∀ k : Nat,
        ((List.range k).map fun i => (List.range m).map (· + i * m)).flatten = List.range (k * m) := by
      intro k; induction k with
      | zero => simp
      | succ k' ih =>
          rw [List.range_succ, List.map_append, List.map_singleton, List.flatten_append,
            List.flatten_cons, List.flatten_nil, List.append_nil, ih,
            show (k' + 1) * m = k' * m + m by ring, List.range_add]
          congr 2; funext x; exact Nat.add_comm x (k' * m)
    rw [← hdvd]; exact hgen q
  { bigBlock := big
    smallBlocks := small
    q_pos := hq
    m_pos := hm
    q_dvd_p := hdvd
    m_lt_big := hlt
    big_len := by simp [big]
    small_len := by simp [small]
    small_lens := fun B hB => by
      rcases List.mem_map.mp hB with ⟨i, _, rfl⟩
      change ((List.range m).map (· + i * m)).length = m
      simp
    small_sorted := hsorted
    nodup := by
      rw [List.flatten_cons, hflat_small]
      refine List.nodup_append.mpr ⟨List.nodup_range.map (fun _ _ h => by omega), List.nodup_range, ?_⟩
      intro a ha b hb heq; rcases List.mem_map.mp ha with ⟨j, _, rfl⟩
      have hb_lt := List.mem_range.mp hb; omega
    inRange := fun x hx => by
      rw [List.flatten_cons, hflat_small, List.mem_append] at hx
      rcases hx with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨j, hj, rfl⟩; have := List.mem_range.mp hj; omega
      · have := List.mem_range.mp h2; omega
    complete := fun x hx => by
      rw [List.flatten_cons, hflat_small, List.mem_append]
      by_cases hxp : x < p
      · exact Or.inr (List.mem_range.mpr hxp)
      · exact Or.inl (List.mem_map.mpr ⟨x - p, List.mem_range.mpr (by omega), by omega⟩) }

/-- `allOrderRestr n p q` is nonempty whenever the parameters are valid. -/
theorem allOrderRestr_nonempty {n p q : Nat} (hq : 0 < q) (hm : 0 < p / q) (hdvd : q * (p / q) = p)
    (hlt : p / q < n - p) : allOrderRestr n p q ≠ [] := fun hemp => by
  have hmem := (allOrderRestr_spec n p q).2 (defaultOrderRestr n p q hq hm hdvd hlt)
  rw [hemp] at hmem; cases hmem

/-! ## Section 3: Frames, Frame Decision Trees, & Compatibility (`AT13_OP` §3) -/

/-- A frame `π = (S, ≺_S, C₀, …, C_{r-1}, fixedMin)` on `[n]` (`AT13_OP` §3). -/
structure Frame (n : Nat) where
  -- Nonempty `h`-chains `C₀, …, C_{r-1}` in strictly increasing `≺_S`-order.
  chains : List (List Nat)
  -- Global minima asserted by `h(x) = x` replies.
  fixedMin : List Nat
  -- Every `h`-chain is nonempty.
  nonempty_chains : ∀ C ∈ chains, C ≠ []
  -- Duplicate-freedom of `S := chains.flatten`.
  nodup : chains.flatten.Nodup
  -- Every element of `S` lies in `[n]`.
  inRange : ∀ x ∈ chains.flatten, x < n
  -- Every `m₀ ∈ fixedMin` belongs to `S`.
  fixedMin_mem : ∀ m₀ ∈ fixedMin, m₀ ∈ chains.flatten

/-- Underlying vertex set `S ⊆ [n]` ordered by `≺_S` in `π`. -/
def Frame.elems {n : Nat} (π : Frame n) : List Nat := π.chains.flatten

/-- Size `|S|` of a frame `π`. -/
def Frame.size {n : Nat} (π : Frame n) : Nat := π.elems.length

/-- Number of `h`-chains `r` in `π`. -/
def Frame.numChains {n : Nat} (π : Frame n) : Nat := π.chains.length

/-- The empty frame on `[n]`. -/
def emptyFrame (n : Nat) : Frame n where
  chains := []
  fixedMin := []
  nonempty_chains _ h := nomatch h
  nodup := List.nodup_nil
  inRange _ h := nomatch h
  fixedMin_mem _ h := nomatch h

/-- Index of the `h`-chain containing `x` in `π.chains` (`π.numChains` if `x ∉ S`). -/
def Frame.chainIdx {n : Nat} (π : Frame n) (x : Nat) : Nat :=
  π.chains.findIdx (fun C => decide (x ∈ C))

/-- Whether `x ∈ π.elems` is the `≺_S`-minimum element of its `h`-chain `C_x`. -/
def Frame.isChainMin {n : Nat} (π : Frame n) (x : Nat) : Bool :=
  π.chains.any (fun C => decide (C.head? = some x))

/-- Position of `x` in `π.elems` (`none` if `x ∉ π.elems`). -/
def Frame.rank? {n : Nat} (π : Frame n) (x : Nat) : Option Nat :=
  listPos? x π.elems

/-- `h`-chain predecessor of `x` known inside `π`. -/
def Frame.predKnown? {n : Nat} (π : Frame n) (x : Nat) : Option Nat :=
  if x ∈ π.fixedMin then some x
  else
    match π.chains.find? (fun C => decide (x ∈ C)) with
    | none => none
    | some C =>
        match listPos? x C with
        | some (r + 1) => C[r]?
        | _ => none

/-- A chain `C` is `ord`-convex (contiguous) inside `ord`. -/
def IsContiguousIn (C ord : List Nat) : Prop :=
  ∃ pre suf : List Nat, ord = pre ++ C ++ suf

/-- Compatibility of `ord : TotalOrderList n` with `π : Frame n` (`AT13_OP` p. 8). -/
def Frame.CompatibleOrder {n : Nat} (π : Frame n) (ord : TotalOrderList n) : Prop :=
  π.elems.Sublist ord.elems ∧
  (∀ C ∈ π.chains, IsContiguousIn C ord.elems) ∧
  (∀ m₀ ∈ π.fixedMin, ord.elems.head? = some m₀)

/-- Compatibility `ρ || π` between `ρ : OrderRestr n p q` and `π : Frame n`. -/
def RestrCompatFrame {n p q : Nat} (ρ : OrderRestr n p q) (π : Frame n) : Prop :=
  ∃ ord : TotalOrderList n, ρ.CompatibleOrder ord ∧ π.CompatibleOrder ord

/-- Every `ρ : OrderRestr n p q` is compatible with the empty frame. -/
theorem restrCompat_emptyFrame {n p q : Nat} (ρ : OrderRestr n p q) :
    RestrCompatFrame ρ (emptyFrame n) :=
  ⟨ρ.defaultOrder, ρ.defaultOrder_compatible,
    ⟨List.nil_sublist _, fun _ h => by simp [emptyFrame] at h, fun _ h => by simp [emptyFrame] at h⟩⟩

/-- Helper: splitting `chains` around index `idx` when `chains[idx]? = some C₀`. -/
theorem list_split_at_getElem? {α : Type} (L : List α) {idx : Nat} {C₀ : α}
    (hget : L[idx]? = some C₀) : L = L.take idx ++ [C₀] ++ L.drop (idx + 1) := by
  have hlt : idx < L.length := (List.getElem?_eq_some_iff.mp hget).1
  have hval : L[idx]'hlt = C₀ := (List.getElem?_eq_some_iff.mp hget).2
  have ha := List.take_append_drop idx L
  have hb : L.drop idx = C₀ :: L.drop (idx + 1) := by rw [List.drop_eq_getElem_cons hlt, hval]
  rw [hb] at ha; simpa [List.append_assoc] using ha.symm

/-- Helper: splitting `chains` around adjacent indices `idx', idx' + 1`. -/
theorem list_split_two_at_getElem? {α : Type} (L : List α) {idx' : Nat} {C₁ C₂ : α}
    (h1 : L[idx']? = some C₁) (h2 : L[idx' + 1]? = some C₂) :
    L = L.take idx' ++ [C₁, C₂] ++ L.drop (idx' + 2) := by
  have hlt2 : idx' + 1 < L.length := (List.getElem?_eq_some_iff.mp h2).1
  have hlt1 : idx' < L.length := by omega
  have hv1 : L[idx']'hlt1 = C₁ := (List.getElem?_eq_some_iff.mp h1).2
  have hv2 : L[idx' + 1]'hlt2 = C₂ := (List.getElem?_eq_some_iff.mp h2).2
  have ha := List.take_append_drop idx' L
  have hb : L.drop idx' = C₁ :: C₂ :: L.drop (idx' + 2) := by
    rw [List.drop_eq_getElem_cons hlt1, hv1, List.drop_eq_getElem_cons hlt2, hv2]
  rw [hb] at ha; simpa [List.append_assoc] using ha.symm

/-- Insert singleton `[x]` (`x < n`, `x ∉ π.elems`) at chain index `i ≤ π.numChains`. -/
def Frame.insertSingleton {n : Nat} (π : Frame n) (x : Nat) (hx : x < n) (hn : x ∉ π.elems)
    (i : Nat) : Frame n where
  chains := π.chains.take i ++ [[x]] ++ π.chains.drop i
  fixedMin := π.fixedMin
  nonempty_chains C hC := by
    simp only [List.mem_append, List.mem_singleton] at hC
    rcases hC with (h1 | rfl) | h2
    · exact π.nonempty_chains C (List.mem_of_mem_take h1)
    · simp
    · exact π.nonempty_chains C (List.mem_of_mem_drop h2)
  nodup := by
    have hsplit : π.chains.take i ++ π.chains.drop i = π.chains := List.take_append_drop i π.chains
    have hnd := π.nodup; rw [← hsplit, List.flatten_append, List.nodup_append] at hnd
    have hnin1 : x ∉ (π.chains.take i).flatten := fun hm =>
      hn (by show x ∈ π.chains.flatten; rw [← hsplit, List.flatten_append]; exact List.mem_append_left _ hm)
    have hnin2 : x ∉ (π.chains.drop i).flatten := fun hm =>
      hn (by show x ∈ π.chains.flatten; rw [← hsplit, List.flatten_append]; exact List.mem_append_right _ hm)
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hnd.1, List.nodup_singleton x,
      fun a ha b hb heq => hnin1 ((List.mem_singleton.mp hb ▸ heq) ▸ ha)⟩, hnd.2.1, ?_⟩
    intro a ha b hb heq
    rcases List.mem_append.mp ha with ha1 | ha2
    · exact hnd.2.2 a ha1 b hb heq
    · exact hnin2 ((List.mem_singleton.mp ha2 ▸ heq) ▸ hb)
  inRange y hy := by
    have hsplit : π.chains.take i ++ π.chains.drop i = π.chains := List.take_append_drop i π.chains
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.mem_append, List.mem_singleton] at hy
    rcases hy with (h1 | rfl) | h2
    · exact π.inRange y (by
        show y ∈ π.chains.flatten; rw [← hsplit, List.flatten_append]; exact List.mem_append_left _ h1)
    · exact hx
    · exact π.inRange y (by
        show y ∈ π.chains.flatten; rw [← hsplit, List.flatten_append]; exact List.mem_append_right _ h2)
  fixedMin_mem m₀ hm := by
    have hsplit : π.chains.take i ++ π.chains.drop i = π.chains := List.take_append_drop i π.chains
    have hm_orig := π.fixedMin_mem m₀ hm
    rw [← hsplit, List.flatten_append, List.mem_append] at hm_orig
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append]
    exact hm_orig.elim (fun h1 => Or.inl (Or.inl h1)) Or.inr

/-- Prepend a fresh element `z` (`z < n`, `z ∉ π.elems`) directly onto the front of chain `idx`. -/
def Frame.prependToChain {n : Nat} (π : Frame n) (idx z : Nat) (hz : z < n) (hn : z ∉ π.elems) :
    Frame n where
  chains :=
    match π.chains[idx]? with
    | none => π.chains
    | some C => π.chains.take idx ++ [z :: C] ++ π.chains.drop (idx + 1)
  fixedMin := π.fixedMin
  nonempty_chains C hC := by
    cases hget : π.chains[idx]? with
    | none => rw [hget] at hC; exact π.nonempty_chains C hC
    | some C₀ =>
        rw [hget] at hC; simp only [List.mem_append, List.mem_singleton] at hC
        rcases hC with (h1 | rfl) | h2
        · exact π.nonempty_chains C (List.mem_of_mem_take h1)
        · simp
        · exact π.nonempty_chains C (List.mem_of_mem_drop h2)
  nodup := by
    cases hget : π.chains[idx]? with
    | none => exact π.nodup
    | some C₀ =>
        have hsplit := list_split_at_getElem? π.chains hget
        have hnd_orig : ((π.chains.take idx).flatten ++ C₀ ++ (π.chains.drop (idx + 1)).flatten).Nodup := by
          have := π.nodup; rwa [hsplit, List.flatten_append, List.flatten_append, List.flatten_cons,
            List.flatten_nil, List.append_nil] at this
        have hnd1 := List.nodup_append.mp hnd_orig
        have hnd2 := List.nodup_append.mp hnd1.1
        have hnin_orig : ∀ a ∈ (π.chains.take idx).flatten ++ C₀ ++ (π.chains.drop (idx + 1)).flatten, z ≠ a := by
          intro a ha heq; apply hn; show z ∈ π.chains.flatten
          rw [hsplit]; simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
          exact heq ▸ ha
        simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
        refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hnd2.1,
          List.nodup_cons.mpr ⟨fun h => hnin_orig z (List.mem_append_left _ (List.mem_append_right _ h)) rfl,
            hnd2.2.1⟩, fun a ha b hb heq => ?_⟩, hnd1.2.1, fun a ha b hb heq => ?_⟩
        · rcases List.mem_cons.mp hb with rfl | hb'
          · exact hnin_orig a (List.mem_append_left _ (List.mem_append_left _ ha)) heq.symm
          · exact hnd2.2.2 a ha b hb' heq
        · rcases List.mem_append.mp ha with ha1 | ha2
          · exact hnd1.2.2 a (List.mem_append_left _ ha1) b hb heq
          · rcases List.mem_cons.mp ha2 with rfl | ha'
            · exact hnin_orig b (List.mem_append_right _ hb) heq
            · exact hnd1.2.2 a (List.mem_append_right _ ha') b hb heq
  inRange y hy := by
    cases hget : π.chains[idx]? with
    | none => rw [hget] at hy; exact π.inRange y hy
    | some C₀ =>
        rw [hget] at hy
        have hsplit := list_split_at_getElem? π.chains hget
        simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
          List.mem_append, List.mem_cons] at hy
        rcases hy with (h1 | (rfl | h2)) | h3
        · exact π.inRange y (by rw [hsplit]; simp [List.flatten_append, h1])
        · exact hz
        · exact π.inRange y (by rw [hsplit]; simp [List.flatten_append, h2])
        · exact π.inRange y (by rw [hsplit]; simp [List.flatten_append, h3])
  fixedMin_mem m₀ hm := by
    have hm_orig := π.fixedMin_mem m₀ hm
    cases hget : π.chains[idx]? with
    | none => exact hm_orig
    | some C₀ =>
        have hsplit := list_split_at_getElem? π.chains hget
        rw [hsplit] at hm_orig
        simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
          List.mem_append] at hm_orig ⊢
        rcases hm_orig with (h1 | h2) | h3
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr (List.mem_cons_of_mem z h2))
        · exact Or.inr h3

/-- Lock `x` as a global `≺`-minimum (`h(x) = x` reply when `C_x = C₀`). -/
def Frame.lockMin {n : Nat} (π : Frame n) (x : Nat) (hx : x ∈ π.elems) : Frame n where
  chains := π.chains
  fixedMin := x :: π.fixedMin
  nonempty_chains := π.nonempty_chains
  nodup := π.nodup
  inRange := π.inRange
  fixedMin_mem m₀ hm := by
    rcases List.mem_cons.mp hm with rfl | h'
    · exact hx
    · exact π.fixedMin_mem m₀ h'

/-- Raw chain list after merging adjacent chains `idx - 1` and `idx` in `chains`. -/
def mergeChainsAt (chains : List (List Nat)) : Nat → List (List Nat)
  | 0 => chains
  | idx' + 1 =>
      match chains[idx']?, chains[idx' + 1]? with
      | some C₁, some C₂ => chains.take idx' ++ [C₁ ++ C₂] ++ chains.drop (idx' + 2)
      | _, _ => chains

/-- `mergeChainsAt` preserves `flatten` identically. -/
theorem mergeChainsAt_flatten (chains : List (List Nat)) (idx : Nat) :
    (mergeChainsAt chains idx).flatten = chains.flatten := by
  cases idx with
  | zero => rfl
  | succ idx' =>
      simp only [mergeChainsAt]
      cases h1 : chains[idx']? with
      | none => rfl
      | some C₁ =>
          cases h2 : chains[idx' + 1]? with
          | none => rfl
          | some C₂ =>
              have hsplit := list_split_two_at_getElem? chains h1 h2
              conv_rhs => rw [hsplit]
              simp [List.flatten_append, List.flatten_cons, List.append_assoc]

/-- Merge `C_{idx - 1}` and `C_{idx}` (used for `z = max(C_{idx - 1})` reply when `idx > 0`). -/
def Frame.mergeWithPrev {n : Nat} (π : Frame n) (idx : Nat) : Frame n where
  chains := mergeChainsAt π.chains idx
  fixedMin := π.fixedMin
  nonempty_chains C hC := by
    cases idx with
    | zero => exact π.nonempty_chains C hC
    | succ idx' =>
        simp only [mergeChainsAt] at hC
        cases h1 : π.chains[idx']? with
        | none => rw [h1] at hC; exact π.nonempty_chains C hC
        | some C₁ =>
            cases h2 : π.chains[idx' + 1]? with
            | none => rw [h1, h2] at hC; exact π.nonempty_chains C hC
            | some C₂ =>
                rw [h1, h2] at hC; simp only [List.mem_append, List.mem_singleton] at hC
                rcases hC with (hm | rfl) | hm
                · exact π.nonempty_chains C (List.mem_of_mem_take hm)
                · intro hemp; have hc1 := π.nonempty_chains C₁ (List.mem_of_getElem? h1)
                  cases C₁ <;> simp at hemp hc1
                · exact π.nonempty_chains C (List.mem_of_mem_drop hm)
  nodup := by rw [mergeChainsAt_flatten]; exact π.nodup
  inRange y hy := by rw [mergeChainsAt_flatten] at hy; exact π.inRange y hy
  fixedMin_mem m₀ hm := by rw [mergeChainsAt_flatten]; exact π.fixedMin_mem m₀ hm

/-- `insertSingleton` increases `size` by `1`. -/
theorem Frame.size_insertSingleton {n : Nat} (π : Frame n) (x : Nat) (hx : x < n)
    (hn : x ∉ π.elems) (i : Nat) : (π.insertSingleton x hx hn i).size = π.size + 1 := by
  have hsplit : π.chains.take i ++ π.chains.drop i = π.chains := List.take_append_drop i π.chains
  simp only [Frame.size, Frame.elems, Frame.insertSingleton, List.flatten_append,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append, List.length_singleton]
  have hlen : (π.chains.take i).flatten.length + (π.chains.drop i).flatten.length =
      π.chains.flatten.length := by rw [← List.length_append, ← List.flatten_append, hsplit]
  omega

/-- `prependToChain` increases `size` by at most `1`. -/
theorem Frame.size_prependToChain_le {n : Nat} (π : Frame n) (idx z : Nat) (hz : z < n)
    (hn : z ∉ π.elems) : (π.prependToChain idx z hz hn).size ≤ π.size + 1 := by
  simp only [Frame.size, Frame.elems, Frame.prependToChain]
  cases hget : π.chains[idx]? with
  | none => exact Nat.le_succ _
  | some C₀ =>
      have hsplit := list_split_at_getElem? π.chains hget
      have hlen : π.chains.flatten.length =
          (π.chains.take idx).flatten.length + C₀.length + (π.chains.drop (idx + 1)).flatten.length := by
        conv_lhs => rw [hsplit]
        simp [List.flatten_append, List.flatten_cons, List.length_append, Nat.add_assoc]
      simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.length_append, List.length_cons]
      omega

/-- `mergeWithPrev` preserves `elems` identically. -/
theorem Frame.mergeWithPrev_elems {n : Nat} (π : Frame n) (idx : Nat) :
    (π.mergeWithPrev idx).elems = π.elems :=
  mergeChainsAt_flatten π.chains idx

/-- `mergeWithPrev` preserves `size`. -/
theorem Frame.size_mergeWithPrev {n : Nat} (π : Frame n) (idx : Nat) :
    (π.mergeWithPrev idx).size = π.size := by
  simp only [Frame.size, π.mergeWithPrev_elems]

/-- `insertSingleton` extends `π.elems` as a sublist. -/
theorem Frame.insertSingleton_sublist {n : Nat} (π : Frame n) (x : Nat) (hx : x < n)
    (hn : x ∉ π.elems) (i : Nat) : π.elems.Sublist (π.insertSingleton x hx hn i).elems := by
  have hs := List.take_append_drop i π.chains
  change π.chains.flatten.Sublist _
  simp only [Frame.elems, Frame.insertSingleton, List.flatten_append, List.flatten_cons,
    List.flatten_nil, List.append_nil]
  conv_lhs => rw [← hs, List.flatten_append]
  rw [List.append_assoc]
  exact List.Sublist.append (List.Sublist.refl _) (List.Sublist.cons x (List.Sublist.refl _))

/-- `prependToChain` extends `π.elems` as a sublist. -/
theorem Frame.prependToChain_sublist {n : Nat} (π : Frame n) (idx z : Nat) (hz : z < n)
    (hn : z ∉ π.elems) : π.elems.Sublist (π.prependToChain idx z hz hn).elems := by
  simp only [Frame.elems, Frame.prependToChain]
  cases hget : π.chains[idx]? with
  | none => exact List.Sublist.refl _
  | some C₀ =>
      have hsplit := list_split_at_getElem? π.chains hget
      conv_lhs => rw [hsplit]
      simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil]
      rw [List.append_assoc, List.append_assoc]
      exact List.Sublist.append (List.Sublist.refl _) (List.Sublist.cons z (List.Sublist.refl _))

/-- Every frame `π` has `π.numChains ≤ π.size`. -/
theorem Frame.numChains_le_size {n : Nat} (π : Frame n) : π.numChains ≤ π.size := by
  have hgen : ∀ L : List (List Nat), (∀ C ∈ L, C ≠ []) → L.length ≤ L.flatten.length := by
    intro L hne; induction L with
    | nil => simp
    | cons C Cs ih =>
        have hC := List.length_pos_of_ne_nil (hne C List.mem_cons_self)
        have hCs := ih (fun B hB => hne B (List.mem_cons_of_mem C hB))
        simp only [List.length_cons, List.flatten_cons, List.length_append]; omega
  exact hgen π.chains π.nonempty_chains

/-- Frame decision tree (`FDT`, `AT13_OP` §3): ordering queries (`r + 1` children) and predecessor
queries (`n` fresh children `Fin n` plus one `lockMin`/`mergeWithPrev` child). -/
inductive FrameDT (n : Nat) where
  -- Leaf labeled with frame `π` and output `out : Nat`.
  | leaf (π : Frame n) (out : Nat)
  -- Ordering query `q?` (`q ∈ [n] \ S`) with `π.numChains + 1` children.
  | orderQuery (π : Frame n) (q : Nat) (children : Fin (π.numChains + 1) → FrameDT n)
  -- Predecessor query `h(q)?` (`q ∈ S, q = min(C_q)`) with fresh children `onNew z` and `onExtra`.
  | predQuery (π : Frame n) (q : Nat) (onNew : Fin n → FrameDT n) (onExtra : FrameDT n)

/-- Root frame labeling a `FrameDT n`. -/
def FrameDT.rootFrame {n : Nat} : FrameDT n → Frame n
  | .leaf π _ => π
  | .orderQuery π _ _ => π
  | .predQuery π _ _ _ => π

/-- Height (depth) of a `FrameDT n`. -/
def FrameDT.depth {n : Nat} : FrameDT n → Nat
  | .leaf _ _ => 0
  | .orderQuery π _ ch => 1 + (List.finRange (π.numChains + 1)).foldl (fun m i => max m (ch i).depth) 0
  | .predQuery _ _ onNew onExtra =>
      1 + max ((List.finRange n).foldl (fun m z => max m (onNew z).depth) 0) onExtra.depth

/-- Structural validity of a `FrameDT n`: every node follows the `AT13_OP` §3 frame transitions. -/
def FrameDT.Valid {n : Nat} : FrameDT n → Prop
  | .leaf _ _ => True
  | .orderQuery π q ch =>
      ∃ (hq : q < n) (hn : q ∉ π.elems),
        ∀ i : Fin (π.numChains + 1),
          (ch i).rootFrame = π.insertSingleton q hq hn i.val ∧ (ch i).Valid
  | .predQuery π q onNew onExtra =>
      ∃ (hq : q ∈ π.elems),
        π.isChainMin q = true ∧ q ∉ π.fixedMin ∧
        (∀ z : Fin n, ∀ hz : z.val ∉ π.elems,
          (onNew z).rootFrame = π.prependToChain (π.chainIdx q) z.val z.isLt hz ∧
            (onNew z).Valid) ∧
        (onExtra).rootFrame =
          (if π.chainIdx q = 0 then π.lockMin q hq else π.mergeWithPrev (π.chainIdx q)) ∧
        (onExtra).Valid

/-- Number of leaves of `T|_ρ` (`FrameDT.restrict ρ`, `AT13_OP` p. 10) surviving under `ρ`. -/
noncomputable def FrameDT.restrictLeaves {n p q : Nat} (ρ : OrderRestr n p q) : FrameDT n → Nat
  | .leaf π _ => if @decide (RestrCompatFrame ρ π) (Classical.propDecidable _) then 1 else 0
  | .orderQuery π _ ch =>
      if @decide (RestrCompatFrame ρ π) (Classical.propDecidable _) then
        (List.finRange (π.numChains + 1)).foldl (fun acc i => acc + (ch i).restrictLeaves ρ) 0
      else 0
  | .predQuery π _ onNew onExtra =>
      if @decide (RestrCompatFrame ρ π) (Classical.propDecidable _) then
        (List.finRange n).foldl
          (fun acc z => acc + if z.val ∈ π.elems then 0 else (onNew z).restrictLeaves ρ) 0 +
          onExtra.restrictLeaves ρ
      else 0

/-- Flat list of leaf outputs surviving in `T|_ρ`, aligned with `T.restrictLeaves ρ`. -/
noncomputable def FrameDT.survivingOutputs {n p q : Nat} (ρ : OrderRestr n p q) : FrameDT n → List Nat
  | .leaf π out => if @decide (RestrCompatFrame ρ π) (Classical.propDecidable _) then [out] else []
  | .orderQuery π _ ch =>
      if @decide (RestrCompatFrame ρ π) (Classical.propDecidable _) then
        (List.finRange (π.numChains + 1)).foldl (fun acc i => acc ++ (ch i).survivingOutputs ρ) []
      else []
  | .predQuery π _ onNew onExtra =>
      if @decide (RestrCompatFrame ρ π) (Classical.propDecidable _) then
        (List.finRange n).foldl
          (fun acc z => acc ++ if z.val ∈ π.elems then [] else (onNew z).survivingOutputs ρ) [] ++
          onExtra.survivingOutputs ρ
      else []

/-- Whether `v : Nat` occurs as a leaf output in the surviving restricted tree `T|_ρ`. -/
def FrameDT.hasSurvivingLeaf {n p q : Nat} (ρ : OrderRestr n p q) (v : Nat) : FrameDT n → Prop
  | .leaf π out => RestrCompatFrame ρ π ∧ out = v
  | .orderQuery π _ ch =>
      RestrCompatFrame ρ π ∧ ∃ i : Fin (π.numChains + 1), (ch i).hasSurvivingLeaf ρ v
  | .predQuery π _ onNew onExtra =>
      RestrCompatFrame ρ π ∧
        ((∃ z : Fin n, z.val ∉ π.elems ∧ (onNew z).hasSurvivingLeaf ρ v) ∨
          onExtra.hasSurvivingLeaf ρ v)

/-- Helper: `foldl (· + f ·)` preserves `(acc + sum)` shifts. -/
theorem foldl_add_length_eq {α : Type} (L : List α) (fL : α → List Nat) (fN : α → Nat)
    (hfg : ∀ x ∈ L, (fL x).length = fN x) :
    ∀ (accL : List Nat) (accN : Nat), accL.length = accN →
      (L.foldl (fun acc x => acc ++ fL x) accL).length = L.foldl (fun acc x => acc + fN x) accN := by
  induction L with
  | nil => intro _ _ h; exact h
  | cons a as ih =>
      intro accL accN h
      simp only [List.foldl_cons]
      exact ih (fun b hb => hfg b (List.mem_cons_of_mem a hb)) _ _
        (by rw [List.length_append, h, hfg a List.mem_cons_self])

/-- `(T.survivingOutputs ρ).length` equals `T.restrictLeaves ρ`. -/
theorem FrameDT.survivingOutputs_length_eq {n p q : Nat} (ρ : OrderRestr n p q) :
    ∀ T : FrameDT n, (T.survivingOutputs ρ).length = T.restrictLeaves ρ
  | .leaf π out => by
      simp only [FrameDT.survivingOutputs, FrameDT.restrictLeaves]; split_ifs <;> simp
  | .orderQuery π _ ch => by
      simp only [FrameDT.survivingOutputs, FrameDT.restrictLeaves]
      split_ifs with hc
      · exact foldl_add_length_eq _ _ _ (fun i _ => FrameDT.survivingOutputs_length_eq ρ (ch i)) [] 0 rfl
      · rfl
  | .predQuery π _ onNew onExtra => by
      simp only [FrameDT.survivingOutputs, FrameDT.restrictLeaves]
      split_ifs with hc
      · rw [List.length_append, FrameDT.survivingOutputs_length_eq ρ onExtra]
        congr 1
        refine foldl_add_length_eq _ _ _ (fun z _ => ?_) [] 0 rfl
        split_ifs
        · rfl
        · exact FrameDT.survivingOutputs_length_eq ρ (onNew z)
      · rfl

/-- Helper: `v ∈ L.foldl (fun acc x => acc ++ fL x) accL ↔ v ∈ accL ∨ ∃ x ∈ L, v ∈ fL x`. -/
theorem mem_foldl_append {α β : Type} (v : β) (L : List α) (fL : α → List β) :
    ∀ accL : List β, v ∈ L.foldl (fun acc x => acc ++ fL x) accL ↔ v ∈ accL ∨ ∃ x ∈ L, v ∈ fL x := by
  induction L with
  | nil => intro accL; simp
  | cons a as ih =>
      intro accL
      simp only [List.foldl_cons, ih, List.mem_append, List.mem_cons]
      constructor
      · rintro ((hacc | ha) | ⟨x, hx, hfx⟩)
        · exact Or.inl hacc
        · exact Or.inr ⟨a, Or.inl rfl, ha⟩
        · exact Or.inr ⟨x, Or.inr hx, hfx⟩
      · rintro (hacc | ⟨x, rfl | hx, hfx⟩)
        · exact Or.inl (Or.inl hacc)
        · exact Or.inl (Or.inr hfx)
        · exact Or.inr ⟨x, hx, hfx⟩

/-- `T.hasSurvivingLeaf ρ v` holds iff `v ∈ T.survivingOutputs ρ`. -/
theorem FrameDT.hasSurvivingLeaf_iff_mem_survivingOutputs {n p q : Nat} (ρ : OrderRestr n p q)
    (v : Nat) : ∀ T : FrameDT n, T.hasSurvivingLeaf ρ v ↔ v ∈ T.survivingOutputs ρ
  | .leaf π out => by
      simp only [FrameDT.hasSurvivingLeaf, FrameDT.survivingOutputs]
      split_ifs with hcd
      · simp [(@of_decide_eq_true (RestrCompatFrame ρ π) (Classical.propDecidable _) hcd), eq_comm]
      · have hnc : ¬ RestrCompatFrame ρ π := fun hc => hcd (@decide_eq_true _ (Classical.propDecidable _) hc)
        simp [hnc]
  | .orderQuery π _ ch => by
      simp only [FrameDT.hasSurvivingLeaf, FrameDT.survivingOutputs]
      split_ifs with hcd
      · have hc := @of_decide_eq_true (RestrCompatFrame ρ π) (Classical.propDecidable _) hcd
        simp only [hc, mem_foldl_append, List.not_mem_nil, false_or, true_and]
        constructor
        · rintro ⟨i, hi⟩
          exact ⟨i, List.mem_finRange i, (FrameDT.hasSurvivingLeaf_iff_mem_survivingOutputs ρ v (ch i)).mp hi⟩
        · rintro ⟨i, _, hi⟩
          exact ⟨i, (FrameDT.hasSurvivingLeaf_iff_mem_survivingOutputs ρ v (ch i)).mpr hi⟩
      · have hnc : ¬ RestrCompatFrame ρ π := fun hc => hcd (@decide_eq_true _ (Classical.propDecidable _) hc)
        simp [hnc]
  | .predQuery π _ onNew onExtra => by
      simp only [FrameDT.hasSurvivingLeaf, FrameDT.survivingOutputs]
      split_ifs with hcd
      · have hc := @of_decide_eq_true (RestrCompatFrame ρ π) (Classical.propDecidable _) hcd
        simp only [hc, List.mem_append, mem_foldl_append, List.not_mem_nil, false_or, true_and]
        constructor
        · rintro (⟨z, hnz, hz⟩ | hex)
          · exact Or.inl ⟨z, List.mem_finRange z, by
              simp [hnz, (FrameDT.hasSurvivingLeaf_iff_mem_survivingOutputs ρ v (onNew z)).mp hz]⟩
          · exact Or.inr ((FrameDT.hasSurvivingLeaf_iff_mem_survivingOutputs ρ v onExtra).mp hex)
        · rintro (⟨z, _, hz⟩ | hex)
          · by_cases hmem : z.val ∈ π.elems
            · simp [hmem] at hz
            · simp only [hmem, ↓reduceIte] at hz
              exact Or.inl ⟨z, hmem, (FrameDT.hasSurvivingLeaf_iff_mem_survivingOutputs ρ v (onNew z)).mpr hz⟩
          · exact Or.inr ((FrameDT.hasSurvivingLeaf_iff_mem_survivingOutputs ρ v onExtra).mpr hex)
      · have hnc : ¬ RestrCompatFrame ρ π := fun hc => hcd (@decide_eq_true _ (Classical.propDecidable _) hc)
        simp [hnc]

/-- If `T.restrictLeaves ρ = 0`, then `¬ T.hasSurvivingLeaf ρ v` for all `v`. -/
theorem FrameDT.no_surviving_leaf_of_zero {n p q : Nat} (ρ : OrderRestr n p q) (v : Nat)
    (T : FrameDT n) (h0 : T.restrictLeaves ρ = 0) : ¬ T.hasSurvivingLeaf ρ v := by
  intro hleaf
  have hm := (T.hasSurvivingLeaf_iff_mem_survivingOutputs ρ v).mp hleaf
  have hlen : 0 < (T.survivingOutputs ρ).length := List.length_pos_of_mem hm
  rw [T.survivingOutputs_length_eq ρ, h0] at hlen; cases hlen

/-- Number of surviving children `C(v, ρ)` of a node `T` under `ρ` (`AT13_OP` p. 11). -/
noncomputable def FrameDT.survivingChildCount {n p q : Nat} (ρ : OrderRestr n p q) : FrameDT n → Nat
  | .leaf _ _ => 0
  | .orderQuery π _ ch =>
      ((List.finRange (π.numChains + 1)).filter fun i =>
        @decide (RestrCompatFrame ρ (ch i).rootFrame) (Classical.propDecidable _)).length
  | .predQuery π _ onNew onExtra =>
      ((List.finRange n).filter fun z =>
        !decide (z.val ∈ π.elems) &&
          @decide (RestrCompatFrame ρ (onNew z).rootFrame) (Classical.propDecidable _)).length +
      (if @decide (RestrCompatFrame ρ onExtra.rootFrame) (Classical.propDecidable _) then 1 else 0)

/-- Inserting `q ∉ π.elems` into an order `ord` compatible with `π` picks out a unique child index `i`. -/
theorem sublist_insert_unique_slot {n : Nat} (π : Frame n) (q : Nat) (hq : q < n) (hn : q ∉ π.elems)
    (ord : TotalOrderList n) (hπ : π.CompatibleOrder ord) :
    ∃! i : Fin (π.numChains + 1), (π.insertSingleton q hq hn i.val).CompatibleOrder ord := by
  obtain ⟨pos_q, hpos_q⟩ := (listPos?_isSome_iff ord.elems q).mpr (ord.complete q hq)
  have hchain_pos : ∀ C ∈ π.chains, ∀ x ∈ C, ∃ px, listPos? x ord.elems = some px ∧ px ≠ pos_q := by
    intro C hC x hx
    have hx_el : x ∈ π.elems := List.mem_flatten.mpr ⟨C, hC, hx⟩
    obtain ⟨px, hpx⟩ := (listPos?_isSome_iff ord.elems x).mpr (hπ.1.subset hx_el)
    refine ⟨px, hpx, fun heq => ?_⟩
    subst heq; obtain ⟨_, h1⟩ := listPos?_eq_some hpx; obtain ⟨_, h2⟩ := listPos?_eq_some hpos_q
    exact hn (h1.symm.trans h2 ▸ hx_el)
  have hsplit_ord : ∀ C ∈ π.chains,
      (∀ x ∈ C, ∀ px, listPos? x ord.elems = some px → px < pos_q) ∨
      (∀ x ∈ C, ∀ px, listPos? x ord.elems = some px → pos_q < px) := by
    intro C hC
    obtain ⟨pre, suf, hord_eq⟩ := hπ.2.1 C hC
    have hq_notin_C : q ∉ C := fun h => hn (List.mem_flatten.mpr ⟨C, hC, h⟩)
    have hm := ord.complete q hq
    rw [hord_eq, List.mem_append, List.mem_append] at hm
    rcases hm with (hpre | hC_q) | hsuf
    · right
      obtain ⟨iq, hiq_lt, hiq_eq⟩ := List.getElem_of_mem hpre
      have hpos_q_val : pos_q = iq := by
        have hlt : iq < ord.elems.length := by rw [hord_eq]; simp only [List.length_append]; omega
        have hord_alt : ord.elems = [] ++ pre ++ (C ++ suf) := by simpa [List.append_assoc] using hord_eq
        have hg := getElem_append_middle hord_alt hiq_lt (by simpa using hlt)
        simp only [List.length_nil, Nat.zero_add, hiq_eq] at hg
        have h2 := listPos?_getElem ord.nodup hlt; rw [hg, hpos_q] at h2; exact Option.some.inj h2
      intro x hx px hpx; obtain ⟨ix, hix_lt, hix_eq⟩ := List.getElem_of_mem hx
      have h2 := listPos?_append_middle pre C suf hord_eq ord.nodup hix_lt
      rw [hix_eq, hpx] at h2
      have hpx_v := Option.some.inj h2.symm; omega
    · exact absurd hC_q hq_notin_C
    · left
      obtain ⟨iq, hiq_lt, hiq_eq⟩ := List.getElem_of_mem hsuf
      have hpos_q_val : pos_q = pre.length + C.length + iq := by
        have hord_alt : ord.elems = (pre ++ C) ++ suf ++ [] := by simpa [List.append_assoc] using hord_eq
        have hp := listPos?_append_middle (pre ++ C) suf [] hord_alt ord.nodup hiq_lt
        simp only [List.length_append, hiq_eq, hpos_q] at hp
        have := Option.some.inj hp.symm; omega
      intro x hx px hpx; obtain ⟨ix, hix_lt, hix_eq⟩ := List.getElem_of_mem hx
      have hp := listPos?_append_middle pre C suf hord_eq ord.nodup hix_lt
      rw [hix_eq, hpx] at hp
      have hpx_v := Option.some.inj hp.symm; omega
  have hsplit_idx : ∀ (L : List (List Nat)), L.flatten.Sublist ord.elems →
      (∀ C ∈ L, C ≠ []) →
      (∀ C ∈ L, (∀ x ∈ C, ∀ px, listPos? x ord.elems = some px → px < pos_q) ∨
        (∀ x ∈ C, ∀ px, listPos? x ord.elems = some px → pos_q < px)) →
      ∃ i0 ≤ L.length,
        (∀ C ∈ L.take i0, ∀ x ∈ C, ∀ px, listPos? x ord.elems = some px → px < pos_q) ∧
        (∀ C ∈ L.drop i0, ∀ x ∈ C, ∀ px, listPos? x ord.elems = some px → pos_q < px) := by
    intro L; induction L with
    | nil => intro _ _ _; exact ⟨0, Nat.le_refl 0, fun _ h => by simp at h, fun _ h => by simp at h⟩
    | cons C₀ Cs ih =>
        intro hsub hne hsp
        rcases hsp C₀ List.mem_cons_self with hbef | haft
        · obtain ⟨i', hi', htk, hdp⟩ := ih
            (List.Sublist.trans (by simp only [List.flatten_cons]; exact List.sublist_append_right _ _) hsub)
            (fun B hB => hne B (List.mem_cons_of_mem C₀ hB))
            (fun B hB => hsp B (List.mem_cons_of_mem C₀ hB))
          refine ⟨i' + 1, Nat.succ_le_succ hi', fun B hB => ?_, fun B hB => ?_⟩
          · rcases List.mem_cons.mp hB with rfl | hB'
            · exact hbef
            · exact htk B hB'
          · exact hdp B hB
        · refine ⟨0, Nat.zero_le _, fun _ h => by simp at h, fun B hB x hx px hpx => ?_⟩
          rcases List.mem_cons.mp hB with rfl | hB'
          · exact haft x hx px hpx
          · rcases hsp B (List.mem_cons_of_mem C₀ hB') with hbef | haft'
            · exfalso
              cases hC₀_eq : C₀ with
              | nil => exact absurd hC₀_eq (hne C₀ List.mem_cons_self)
              | cons a₀ _ =>
                  have ha₀ : a₀ ∈ C₀ := by rw [hC₀_eq]; exact List.mem_cons_self
                  obtain ⟨pa₀, hpa₀⟩ := (listPos?_isSome_iff ord.elems a₀).mpr
                    (hsub.subset (by rw [List.flatten_cons]; exact List.mem_append_left _ ha₀))
                  have hsub_ax : [a₀, x].Sublist (C₀ :: Cs).flatten :=
                    List.flatten_cons ▸ sublist_pair_of_mem_append ha₀ (List.mem_flatten.mpr ⟨B, hB', hx⟩)
                  have hlt := sublist_two_pos_lt ord.nodup (List.Sublist.trans hsub_ax hsub) hpa₀ hpx
                  have h1 := haft a₀ ha₀ pa₀ hpa₀; have h2 := hbef x hx px hpx; omega
            · exact haft' x hx px hpx
  obtain ⟨i0, hi0_le, htake_bef, hdrop_aft⟩ :=
    hsplit_idx π.chains hπ.1 π.nonempty_chains hsplit_ord
  have hcomp_i0 : (π.insertSingleton q hq hn i0).CompatibleOrder ord := by
    refine ⟨?_, ?_, hπ.2.2⟩
    · obtain ⟨hpos_lt, hpos_eq⟩ := listPos?_eq_some hpos_q
      have hspl_ord : ord.elems = ord.elems.take pos_q ++ [q] ++ ord.elems.drop (pos_q + 1) :=
        list_split_at_getElem? ord.elems (List.getElem?_eq_getElem hpos_lt |>.trans (congrArg some hpos_eq))
      have hs := List.take_append_drop i0 π.chains
      have hsub_tk : (π.chains.take i0).flatten.Sublist (ord.elems.take pos_q) := by
        apply sublist_take_of_pos_lt _ ord.elems pos_q _ ord.nodup
        · intro x hx; rcases List.mem_flatten.mp hx with ⟨C, hC, hxC⟩
          obtain ⟨px, hpx, _⟩ := hchain_pos C (List.mem_of_mem_take hC) x hxC
          exact ⟨px, hpx, htake_bef C hC x hxC px hpx⟩
        · have h1 : (π.chains.take i0).flatten.Sublist π.elems := by
            change (π.chains.take i0).flatten.Sublist π.chains.flatten
            conv_rhs => rw [← hs, List.flatten_append]
            exact List.sublist_append_left _ _
          exact List.Sublist.trans h1 hπ.1
      have hsub_dp : (π.chains.drop i0).flatten.Sublist (ord.elems.drop (pos_q + 1)) := by
        apply sublist_drop_of_pos_ge _ ord.elems (pos_q + 1) _ ord.nodup
        · intro x hx; rcases List.mem_flatten.mp hx with ⟨C, hC, hxC⟩
          obtain ⟨px, hpx, _⟩ := hchain_pos C (List.mem_of_mem_drop hC) x hxC
          exact ⟨px, hpx, hdrop_aft C hC x hxC px hpx⟩
        · have h1 : (π.chains.drop i0).flatten.Sublist π.elems := by
            change (π.chains.drop i0).flatten.Sublist π.chains.flatten
            conv_rhs => rw [← hs, List.flatten_append]
            exact List.sublist_append_right _ _
          exact List.Sublist.trans h1 hπ.1
      simp only [Frame.elems, Frame.insertSingleton, List.flatten_append, List.flatten_cons,
        List.flatten_nil, List.append_nil]
      rw [hspl_ord]; exact List.Sublist.append (List.Sublist.append hsub_tk (List.Sublist.refl [q])) hsub_dp
    · intro C hC
      simp only [Frame.insertSingleton, List.mem_append, List.mem_singleton] at hC
      rcases hC with (h1 | rfl) | h2
      · exact hπ.2.1 C (List.mem_of_mem_take h1)
      · obtain ⟨hpos_lt, hpos_eq⟩ := listPos?_eq_some hpos_q
        exact ⟨ord.elems.take pos_q, ord.elems.drop (pos_q + 1),
          list_split_at_getElem? ord.elems (List.getElem?_eq_getElem hpos_lt |>.trans (congrArg some hpos_eq))⟩
      · exact hπ.2.1 C (List.mem_of_mem_drop h2)
  refine ⟨⟨i0, Nat.lt_succ_of_le hi0_le⟩, hcomp_i0, fun j hj => ?_⟩
  apply Fin.ext; dsimp only; by_contra hne
  have hj_lt_n : j.val < π.chains.length + 1 := j.isLt
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hj_lt : j.val < π.chains.length := by omega
    set Cj := π.chains[j.val]'hj_lt
    have hCj_mem : Cj ∈ π.chains.take i0 :=
      List.mem_take_iff_getElem.mpr ⟨j.val, by simp; omega, rfl⟩
    cases hC : Cj with
    | nil => exact absurd hC (π.nonempty_chains Cj (List.mem_of_mem_take hCj_mem))
    | cons a _ =>
        have haCj : a ∈ Cj := by rw [hC]; exact List.mem_cons_self
        obtain ⟨pa, hpa, _⟩ := hchain_pos Cj (List.mem_of_mem_take hCj_mem) a haCj
        have hsub_qa : [q, a].Sublist (π.insertSingleton q hq hn j.val).elems := by
          simp only [Frame.elems, Frame.insertSingleton, List.flatten_append, List.flatten_cons,
            List.flatten_nil, List.append_nil, List.append_assoc]
          have ha_dp : a ∈ (π.chains.drop j.val).flatten := by
            rw [List.drop_eq_getElem_cons hj_lt, List.flatten_cons]; exact List.mem_append_left _ haCj
          exact List.Sublist.append (List.nil_sublist _) (sublist_pair_of_mem_append List.mem_cons_self ha_dp)
        have := sublist_two_pos_lt ord.nodup (List.Sublist.trans hsub_qa hj.1) hpos_q hpa
        have := htake_bef Cj hCj_mem a haCj pa hpa; omega
  · have hi0_lt : i0 < π.chains.length := by omega
    set Ci0 := π.chains[i0]'hi0_lt
    have hCi0_mem : Ci0 ∈ π.chains.drop i0 := by
      rw [List.drop_eq_getElem_cons hi0_lt]; exact List.mem_cons_self
    cases hC : Ci0 with
    | nil => exact absurd hC (π.nonempty_chains Ci0 (List.mem_of_mem_drop hCi0_mem))
    | cons a _ =>
        have haCi0 : a ∈ Ci0 := by rw [hC]; exact List.mem_cons_self
        obtain ⟨pa, hpa, _⟩ := hchain_pos Ci0 (List.mem_of_mem_drop hCi0_mem) a haCi0
        have hsub_aq : [a, q].Sublist (π.insertSingleton q hq hn j.val).elems := by
          simp only [Frame.elems, Frame.insertSingleton, List.flatten_append, List.flatten_cons,
            List.flatten_nil, List.append_nil, List.append_assoc]
          have ha_tk : a ∈ (π.chains.take j.val).flatten := by
            have ht : i0 < (π.chains.take j.val).length := by simp [List.length_take]; omega
            exact List.mem_flatten.mpr
              ⟨Ci0, List.mem_take_iff_getElem.mpr ⟨i0, by rw [List.length_take] at ht; exact ht, rfl⟩, haCi0⟩
          rw [← List.append_assoc]
          exact List.Sublist.append (sublist_pair_of_mem_append ha_tk List.mem_cons_self) (List.nil_sublist _)
        have := sublist_two_pos_lt ord.nodup (List.Sublist.trans hsub_aq hj.1) hpa hpos_q
        have := hdrop_aft Ci0 hCi0_mem a haCi0 pa hpa; omega

/-- **Ordering Query Case (a) (`ordering_query_bigBlock_unique_child`, `AT13_OP` p. 11):**
If `q ∈ ρ.bigBlock` and `q ∉ π.elems`, then `C(v, ρ) ≤ 1`. -/
theorem ordering_query_bigBlock_unique_child {n p q0 : Nat} (ρ : OrderRestr n p q0)
    (π : Frame n) (q : Nat) (hq : q < n) (hn : q ∉ π.elems) (hq_big : q ∈ ρ.bigBlock)
    (ch : Fin (π.numChains + 1) → FrameDT n)
    (hch : ∀ i, (ch i).rootFrame = π.insertSingleton q hq hn i.val) :
    (FrameDT.orderQuery π q ch).survivingChildCount ρ ≤ 1 := by
  have huniq_i : ∀ i₁ i₂ : Fin (π.numChains + 1),
      RestrCompatFrame ρ (π.insertSingleton q hq hn i₁.val) →
      RestrCompatFrame ρ (π.insertSingleton q hq hn i₂.val) → i₁ = i₂ := by
    intro i₁ i₂ ⟨ord₁, hρ₁, hπ₁⟩ ⟨ord₂, hρ₂, hπ₂⟩
    have hCompat_orig : ∀ (i : Fin (π.numChains + 1)) (ord : TotalOrderList n),
        (π.insertSingleton q hq hn i.val).CompatibleOrder ord → π.CompatibleOrder ord := fun i ord hi =>
      ⟨List.Sublist.trans (π.insertSingleton_sublist q hq hn i.val) hi.1,
        fun C hC => hi.2.1 C (by
          have hs := List.take_append_drop i.val π.chains; rw [← hs, List.mem_append] at hC
          simp only [Frame.insertSingleton, List.mem_append, List.mem_singleton]
          exact hC.elim (fun h => Or.inl (Or.inl h)) Or.inr),
        hi.2.2⟩
    have hπ₁_p := hCompat_orig i₁ ord₁ hπ₁
    have hπ₂_p := hCompat_orig i₂ ord₂ hπ₂
    have hrel_same : ∀ (oA oB : TotalOrderList n), ρ.CompatibleOrder oA → ρ.CompatibleOrder oB →
        ∀ y ∈ π.elems, ∀ py₁ pq₁ py₂ pq₂,
        listPos? y oA.elems = some py₁ → listPos? q oA.elems = some pq₁ →
        listPos? y oB.elems = some py₂ → listPos? q oB.elems = some pq₂ →
        (py₁ < pq₁ ↔ py₂ < pq₂) := by
      intro oA oB hoA hoB y hy py₁ pq₁ py₂ pq₂ hy1 hq1 hy2 hq2
      obtain ⟨σ₁, _, hord₁_eq⟩ := hoA; obtain ⟨σ₂, _, hord₂_eq⟩ := hoB
      obtain ⟨iq, hiq_lt, hiq_eq⟩ := List.getElem_of_mem hq_big
      have hpos_big : ∀ (ord : TotalOrderList n) (σ : List (List Nat)),
          ord.elems = σ.flatten ++ ρ.bigBlock → ∀ {u iu pu} (hiu : iu < ρ.bigBlock.length),
            ρ.bigBlock[iu]'hiu = u → listPos? u ord.elems = some pu → pu = σ.flatten.length + iu := by
        intro ord σ heq u iu pu hiu hu hpu
        have hp := listPos?_append_middle σ.flatten ρ.bigBlock [] (by simpa using heq) ord.nodup hiu
        simp only [hu, hpu] at hp; exact Option.some.inj hp
      by_cases hy_big : y ∈ ρ.bigBlock
      · obtain ⟨iy, hiy_lt, hiy_eq⟩ := List.getElem_of_mem hy_big
        have e1 := hpos_big oA σ₁ hord₁_eq hiy_lt hiy_eq hy1
        have e2 := hpos_big oA σ₁ hord₁_eq hiq_lt hiq_eq hq1
        have e3 := hpos_big oB σ₂ hord₂_eq hiy_lt hiy_eq hy2
        have e4 := hpos_big oB σ₂ hord₂_eq hiq_lt hiq_eq hq2
        omega
      · have hy_small : ∀ (ord : TotalOrderList n) (σ : List (List Nat)),
            ord.elems = σ.flatten ++ ρ.bigBlock → ∀ py pq,
              listPos? y ord.elems = some py → listPos? q ord.elems = some pq → py < pq := by
          intro ord σ heq py pq hpy hpq
          have hy_ord := (listPos?_isSome_iff _ _).mp ⟨py, hpy⟩
          have hy_flat : y ∈ σ.flatten := by rw [heq, List.mem_append] at hy_ord; exact hy_ord.resolve_right hy_big
          obtain ⟨iy, hiy_lt, hiy_eq⟩ := List.getElem_of_mem hy_flat
          have hp1 := listPos?_append_middle [] σ.flatten ρ.bigBlock (by simpa using heq) ord.nodup hiy_lt
          simp only [List.length_nil, Nat.zero_add, hiy_eq, hpy] at hp1
          have e1 := (Option.some.inj hp1).symm
          have e2 := hpos_big ord σ heq hiq_lt hiq_eq hpq
          omega
        have ha := hy_small oA σ₁ hord₁_eq py₁ pq₁ hy1 hq1
        have hb := hy_small oB σ₂ hord₂_eq py₂ pq₂ hy2 hq2
        omega
    by_contra hne
    have hside : ∀ (ord : TotalOrderList n) (i : Fin (π.numChains + 1)),
        (π.insertSingleton q hq hn i.val).CompatibleOrder ord →
        (∀ C ∈ π.chains.take i.val, ∀ y ∈ C, ∀ py pq,
          listPos? y ord.elems = some py → listPos? q ord.elems = some pq → py < pq) ∧
        (∀ C ∈ π.chains.drop i.val, ∀ y ∈ C, ∀ py pq,
          listPos? y ord.elems = some py → listPos? q ord.elems = some pq → pq < py) := by
      intro ord i hi; constructor
      · intro C hC y hy py pq hpy hpq
        have hsub : [y, q].Sublist (π.insertSingleton q hq hn i.val).elems := by
          simp only [Frame.elems, Frame.insertSingleton, List.flatten_append, List.flatten_cons,
            List.flatten_nil, List.append_nil, List.append_assoc]
          exact sublist_pair_of_mem_append (List.mem_flatten.mpr ⟨C, hC, hy⟩) List.mem_cons_self
        exact sublist_two_pos_lt ord.nodup (List.Sublist.trans hsub hi.1) hpy hpq
      · intro C hC y hy py pq hpy hpq
        have hsub : [q, y].Sublist (π.insertSingleton q hq hn i.val).elems := by
          simp only [Frame.elems, Frame.insertSingleton, List.flatten_append, List.flatten_cons,
            List.flatten_nil, List.append_nil, List.append_assoc]
          exact List.Sublist.append (List.nil_sublist _)
            (sublist_pair_of_mem_append List.mem_cons_self (List.mem_flatten.mpr ⟨C, hC, hy⟩))
        exact sublist_two_pos_lt ord.nodup (List.Sublist.trans hsub hi.1) hpq hpy
    obtain ⟨pq1, hpq1⟩ := (listPos?_isSome_iff ord₁.elems q).mpr (ord₁.complete q hq)
    obtain ⟨pq2, hpq2⟩ := (listPos?_isSome_iff ord₂.elems q).mpr (ord₂.complete q hq)
    have hcontra_lt : ∀ (iA iB : Fin (π.numChains + 1)) (oA oB : TotalOrderList n),
        iA.val < iB.val → ρ.CompatibleOrder oA → ρ.CompatibleOrder oB →
        (π.insertSingleton q hq hn iA.val).CompatibleOrder oA →
        (π.insertSingleton q hq hn iB.val).CompatibleOrder oB →
        π.CompatibleOrder oA → π.CompatibleOrder oB →
        ∀ pqA pqB, listPos? q oA.elems = some pqA → listPos? q oB.elems = some pqB → False := by
      intro iA iB oA oB hlt hoA hoB hA hB hAp hBp pqA pqB hpA hpB
      have hiA_lt : iA.val < π.chains.length := by
        have hbi : iB.val < π.chains.length + 1 := iB.isLt; omega
      set C := π.chains[iA.val]'hiA_lt
      cases hC_eq : C with
      | nil => exact absurd hC_eq (π.nonempty_chains C (List.getElem_mem hiA_lt))
      | cons y _ =>
          have hyC : y ∈ C := by rw [hC_eq]; exact List.mem_cons_self
          have hy_el : y ∈ π.elems := List.mem_flatten.mpr ⟨C, List.getElem_mem hiA_lt, hyC⟩
          obtain ⟨pyA, hpyA⟩ := (listPos?_isSome_iff oA.elems y).mpr (hAp.1.subset hy_el)
          obtain ⟨pyB, hpyB⟩ := (listPos?_isSome_iff oB.elems y).mpr (hBp.1.subset hy_el)
          have h1 := (hside oA iA hA).2 C (by rw [List.drop_eq_getElem_cons hiA_lt]; exact List.mem_cons_self)
            y hyC pyA pqA hpyA hpA
          have ht : iA.val < (π.chains.take iB.val).length := by simp [List.length_take]; omega
          have h2 := (hside oB iB hB).1 C
            (List.mem_take_iff_getElem.mpr ⟨iA.val, by rw [List.length_take] at ht; exact ht, rfl⟩)
            y hyC pyB pqB hpyB hpB
          rcases (hrel_same oA oB hoA hoB y hy_el pyA pqA pyB pqB hpyA hpA hpyB hpB) with ⟨_, hrl⟩
          have := hrl h2; omega
    rcases Nat.lt_or_gt_of_ne (fun heq => hne (Fin.ext heq)) with hlt | hgt
    · exact hcontra_lt i₁ i₂ ord₁ ord₂ hlt hρ₁ hρ₂ hπ₁ hπ₂ hπ₁_p hπ₂_p pq1 pq2 hpq1 hpq2
    · exact hcontra_lt i₂ i₁ ord₂ ord₁ hgt hρ₂ hρ₁ hπ₂ hπ₁ hπ₂_p hπ₁_p pq2 pq1 hpq2 hpq1
  simp only [FrameDT.survivingChildCount]
  set L := (List.finRange (π.numChains + 1)).filter fun i =>
    @decide (RestrCompatFrame ρ (ch i).rootFrame) (Classical.propDecidable _)
  have hLnd : L.Nodup := (List.nodup_finRange _).filter _
  cases hL : L with
  | nil => simp
  | cons a as =>
      cases as with
      | nil => simp
      | cons b _ =>
          exfalso
          have ha_in : a ∈ L := by rw [hL]; exact List.mem_cons_self
          have hb_in : b ∈ L := by rw [hL]; exact List.mem_cons_of_mem _ List.mem_cons_self
          have ha_c := @of_decide_eq_true (RestrCompatFrame ρ (ch a).rootFrame)
            (Classical.propDecidable _) (List.mem_filter.mp ha_in).2
          have hb_c := @of_decide_eq_true (RestrCompatFrame ρ (ch b).rootFrame)
            (Classical.propDecidable _) (List.mem_filter.mp hb_in).2
          rw [hch a] at ha_c; rw [hch b] at hb_c
          have hab := huniq_i a b ha_c hb_c; subst hab
          rw [hL] at hLnd; exact (List.nodup_cons.mp hLnd).1 List.mem_cons_self

/-- **Ordering Query Case (b) (`ordering_query_children_le`, `AT13_OP` p. 11):**
For any ordering query `q?` at frame `π`, `C(v, ρ) ≤ π.numChains + 1 ≤ π.size + 1`. -/
theorem ordering_query_children_le {n p q0 : Nat} (ρ : OrderRestr n p q0)
    (π : Frame n) (q : Nat) (ch : Fin (π.numChains + 1) → FrameDT n) :
    (FrameDT.orderQuery π q ch).survivingChildCount ρ ≤ π.size + 1 := by
  simp only [FrameDT.survivingChildCount]
  have h1 : ((List.finRange (π.numChains + 1)).filter fun i =>
      @decide (RestrCompatFrame ρ (ch i).rootFrame) (Classical.propDecidable _)).length ≤
      (List.finRange (π.numChains + 1)).length :=
    List.length_filter_le _ _
  rw [List.length_finRange] at h1
  have h2 := π.numChains_le_size; omega

/-- Any `x ∈ π.elems` with `π.isChainMin x = true` lies at the head of `π.chains[π.chainIdx x]`. -/
theorem Frame.chainIdx_of_isChainMin {n : Nat} (π : Frame n) {x : Nat} (hx : x ∈ π.elems)
    (hmin : π.isChainMin x = true) :
    π.chainIdx x < π.chains.length ∧
    ∃ (Cx : List Nat), π.chains[π.chainIdx x]? = some Cx ∧ x ∈ Cx ∧ Cx.head? = some x := by
  have hex := List.mem_flatten.mp hx
  have hlt : π.chainIdx x < π.chains.length := by
    rw [Frame.chainIdx, List.findIdx_lt_length]; obtain ⟨C, hC, hxC⟩ := hex; exact ⟨C, hC, decide_eq_true hxC⟩
  have hx_in : decide (x ∈ π.chains[π.chainIdx x]'hlt) = true := List.findIdx_getElem (w := hlt)
  have hxC : x ∈ π.chains[π.chainIdx x]'hlt := of_decide_eq_true hx_in
  refine ⟨hlt, π.chains[π.chainIdx x]'hlt, List.getElem?_eq_getElem hlt, hxC, ?_⟩
  simp only [Frame.isChainMin, List.any_eq_true, decide_eq_true_eq] at hmin
  obtain ⟨C', hC', hC'_hd⟩ := hmin
  have hxC' : x ∈ C' := by
    cases hC'_eq : C' with
    | nil => simp [hC'_eq] at hC'_hd
    | cons a _ =>
        simp only [hC'_eq, List.head?_cons, Option.some.injEq] at hC'_hd
        rw [hC'_hd]; exact List.mem_cons_self
  have heq := chains_nodup_unique_mem π.nodup (List.getElem_mem hlt) hC' hxC hxC'
  rwa [heq]

/-- If `x ∈ π.elems` and `(π.predKnown? x).isSome = false`, then `π.isChainMin x = true` and `x ∉ π.fixedMin`. -/
theorem Frame.predKnown_none_isChainMin {n : Nat} (π : Frame n) {x : Nat} (hx : x ∈ π.elems)
    (hnone : (π.predKnown? x).isSome = false) :
    π.isChainMin x = true ∧ x ∉ π.fixedMin := by
  simp only [Frame.predKnown?] at hnone
  split_ifs at hnone with hfix
  · simp at hnone
  · refine ⟨?_, hfix⟩
    cases hf : π.chains.find? (fun C => decide (x ∈ C)) with
    | none =>
        exfalso; rcases List.mem_flatten.mp hx with ⟨C, hC, hxC⟩
        have hn := List.find?_eq_none.mp hf C hC; simp [hxC] at hn
    | some C =>
        simp only [hf] at hnone
        obtain ⟨hC_mem, hxC⟩ := find?_mem_both hf
        obtain ⟨r, hr⟩ := (listPos?_isSome_iff C x).mpr hxC
        simp only [hr] at hnone
        cases r with
        | zero =>
            obtain ⟨hlt, hx0⟩ := listPos?_eq_some hr
            have hhd : C.head? = some x := by
              cases hC_eq : C with
              | nil => rw [hC_eq] at hlt; cases hlt
              | cons a _ => simp only [hC_eq, List.head?_cons, List.getElem_cons_zero] at hx0 ⊢; exact congrArg some hx0
            exact List.any_eq_true.mpr ⟨C, hC_mem, decide_eq_true hhd⟩
        | succ r' =>
            obtain ⟨hlt, _⟩ := listPos?_eq_some hr
            simp [List.getElem?_eq_getElem (by omega : r' < C.length)] at hnone

/-- In any `ord` compatible with `π.prependToChain idx z ...`, `z` immediately precedes `π.chains[idx][0]`. -/
theorem pred_of_prependToChain_compatible {n : Nat} (π : Frame n) {idx z : Nat} (hz : z < n)
    (hn : z ∉ π.elems) {C₀ : List Nat} (hget : π.chains[idx]? = some C₀)
    {ord : TotalOrderList n} (hcomp : (π.prependToChain idx z hz hn).CompatibleOrder ord) :
    ∀ x, C₀.head? = some x → ord.pred? x = some z := by
  intro x hx
  have hC_mem : (z :: C₀) ∈ (π.prependToChain idx z hz hn).chains := by simp [Frame.prependToChain, hget]
  obtain ⟨pre, suf, hord_eq⟩ := hcomp.2.1 (z :: C₀) hC_mem
  cases C₀ with
  | nil => simp at hx
  | cons a as =>
      simp only [List.head?_cons, Option.some.injEq] at hx; subst hx
      have hpos := listPos?_append_middle pre (z :: a :: as) suf hord_eq ord.nodup (i := 1) (by simp)
      simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hpos
      have hlen0 : pre.length < ord.elems.length := by rw [hord_eq]; simp
      have hget0 := getElem_append_middle hord_eq (i := 0) (by simp) hlen0
      simp only [Nat.add_zero, List.getElem_cons_zero] at hget0
      simp only [TotalOrderList.pred?, TotalOrderList.rank?, hpos, List.getElem?_eq_getElem hlen0, hget0]

/-- In any `ord` compatible with `π.mergeWithPrev (idx' + 1)`, `ord.pred? (C_{idx'+1}[0]) = some (C_{idx'}.getLast)`. -/
theorem pred_of_mergeWithPrev_compatible {n : Nat} (π : Frame n) {idx' : Nat}
    {C₁ C₂ : List Nat} (h1 : π.chains[idx']? = some C₁) (h2 : π.chains[idx' + 1]? = some C₂)
    {ord : TotalOrderList n} (hcomp : (π.mergeWithPrev (idx' + 1)).CompatibleOrder ord)
    (hC1_ne : C₁ ≠ []) {x : Nat} (hx : C₂.head? = some x) :
    ord.pred? x = some (C₁.getLast hC1_ne) := by
  have hmem : (C₁ ++ C₂) ∈ (π.mergeWithPrev (idx' + 1)).chains := by
    simp [Frame.mergeWithPrev, mergeChainsAt, h1, h2]
  obtain ⟨pre, suf, hord_eq⟩ := hcomp.2.1 (C₁ ++ C₂) hmem
  cases C₂ with
  | nil => simp at hx
  | cons a as =>
      simp only [List.head?_cons, Option.some.injEq] at hx; subst hx
      have hC1_pos : 0 < C₁.length := List.length_pos_of_ne_nil hC1_ne
      have hpos := listPos?_append_middle pre (C₁ ++ a :: as) suf hord_eq ord.nodup
        (i := C₁.length) (by simp)
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_cons_zero] at hpos
      have hlen0 : pre.length + (C₁.length - 1) < ord.elems.length := by
        rw [hord_eq]; simp only [List.length_append, List.length_cons]; omega
      have hget0 := getElem_append_middle hord_eq (i := C₁.length - 1)
        (by simp; omega) hlen0
      simp only [List.getElem_append_left (by omega : C₁.length - 1 < C₁.length)] at hget0
      simp only [TotalOrderList.pred?, TotalOrderList.rank?, hpos,
        show pre.length + C₁.length = (pre.length + (C₁.length - 1)) + 1 by omega,
        List.getElem?_eq_getElem hlen0, hget0, List.getLast_eq_getElem]

/-- **Predecessor Query Compatibility Bounds (`predecessor_query_children_bounds`, `AT13_OP` p. 13):**
At any valid predecessor query `h(q)?` (`q = min(C_q) ∈ S`):
- Case (a): if `q ≠ ρ.blockOrderMin q`, then `C(v, ρ) ≤ 1`;
- Case (b): in all cases, `C(v, ρ) ≤ q0 + 1`. -/
theorem predecessor_query_children_bounds {n p q0 : Nat} (ρ : OrderRestr n p q0)
    (π : Frame n) (q : Nat) (onNew : Fin n → FrameDT n) (onExtra : FrameDT n)
    (hq : q ∈ π.elems) (hmin : π.isChainMin q = true)
    (hnew : ∀ z : Fin n, ∀ hz : z.val ∉ π.elems,
      (onNew z).rootFrame = π.prependToChain (π.chainIdx q) z.val z.isLt hz)
    (hextra : onExtra.rootFrame =
      (if π.chainIdx q = 0 then π.lockMin q hq else π.mergeWithPrev (π.chainIdx q))) :
    ((q ≠ ρ.blockOrderMin q) → (FrameDT.predQuery π q onNew onExtra).survivingChildCount ρ ≤ 1) ∧
    ((FrameDT.predQuery π q onNew onExtra).survivingChildCount ρ ≤ q0 + 1) := by
  classical
  have hqn : q < n := π.inRange q hq
  set idx := π.chainIdx q
  obtain ⟨hidx_lt, Cq, hCq_get, _, hCq_head⟩ := π.chainIdx_of_isChainMin hq hmin
  have hnew_pred : ∀ z : Fin n, ∀ hz : z.val ∉ π.elems,
      RestrCompatFrame ρ (onNew z).rootFrame →
      ∃ ord, ρ.CompatibleOrder ord ∧ ord.pred? q = some z.val := fun z hz hc => by
    rw [hnew z hz] at hc; obtain ⟨ord, hρ, hπ'⟩ := hc
    exact ⟨ord, hρ, pred_of_prependToChain_compatible π z.isLt hz hCq_get hπ' q hCq_head⟩
  have hextra_pred : RestrCompatFrame ρ onExtra.rootFrame →
      ∃ ord, ρ.CompatibleOrder ord ∧
        (idx = 0 → ord.pred? q = none) ∧
        (∀ idx', idx = idx' + 1 → ∃ C₁ h1, π.chains[idx']? = some C₁ ∧
          ord.pred? q = some (C₁.getLast h1)) := fun hc => by
    rw [hextra] at hc
    split_ifs at hc with h0
    · obtain ⟨ord, hρ, hπ'⟩ := hc
      have hhd := hπ'.2.2 q List.mem_cons_self
      have hpos0 : ord.rank? q = some 0 := by
        cases ho : ord.elems with
        | nil => rw [ho] at hhd; cases hhd
        | cons a _ =>
            simp only [ho, List.head?_cons, Option.some.injEq] at hhd
            simp [TotalOrderList.rank?, ho, hhd, listPos?]
      exact ⟨ord, hρ, fun _ => by simp [TotalOrderList.pred?, hpos0], fun idx' h => by omega⟩
    · obtain ⟨ord, hρ, hπ'⟩ := hc
      cases hidx_eq : idx with
      | zero => exact absurd hidx_eq h0
      | succ idx' =>
          have hlt1 : idx' < π.chains.length := by omega
          set C₁ := π.chains[idx']'hlt1
          have h1 : C₁ ≠ [] := π.nonempty_chains C₁ (List.getElem_mem hlt1)
          have h1_get : π.chains[idx']? = some C₁ := List.getElem?_eq_getElem hlt1
          have h2_get : π.chains[idx' + 1]? = some Cq := hidx_eq ▸ hCq_get
          have hπ'' : (π.mergeWithPrev (idx' + 1)).CompatibleOrder ord := hidx_eq ▸ hπ'
          exact ⟨ord, hρ, fun h => by omega, fun idx'' heq => by
            injection heq with hidx''; subst hidx''
            exact ⟨C₁, h1, h1_get, pred_of_mergeWithPrev_compatible π h1_get h2_get hπ'' h1 hCq_head⟩⟩
  let newSurv := (List.finRange n).filter fun z =>
    !decide (z.val ∈ π.elems) && @decide (RestrCompatFrame ρ (onNew z).rootFrame) (Classical.propDecidable _)
  have hnewSurv_nodup : newSurv.Nodup := (List.nodup_finRange n).filter _
  have hcount_eq : (FrameDT.predQuery π q onNew onExtra).survivingChildCount ρ =
      newSurv.length + (if @decide (RestrCompatFrame ρ onExtra.rootFrame) (Classical.propDecidable _)
        then 1 else 0) := rfl
  have hcaseA : q ≠ ρ.blockOrderMin q → (FrameDT.predQuery π q onNew onExtra).survivingChildCount ρ ≤ 1 := by
    intro hne_min
    obtain ⟨p₀, hp₀, _⟩ := ρ.compatible_pred_of_ne_min ρ.defaultOrder_compatible hqn hne_min
    have hnew_eq : ∀ z ∈ newSurv, z.val = p₀ := fun z hz => by
      have ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hz).2
      have hnz : z.val ∉ π.elems := by simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h1; exact h1
      obtain ⟨ord, hρ, hpred⟩ := hnew_pred z hnz (@of_decide_eq_true _ (Classical.propDecidable _) h2)
      obtain ⟨p₁, hp₁, hord_p⟩ := ρ.compatible_pred_of_ne_min hρ hqn hne_min
      rw [hp₀] at hp₁; injection hp₁ with hpeq; subst hpeq
      rw [hpred] at hord_p; exact Option.some.inj hord_p
    have hnew_le : newSurv.length ≤ 1 := by
      cases hnL : newSurv with
      | nil => simp
      | cons a as =>
          cases as with
          | nil => simp
          | cons b _ =>
              exfalso
              have hab := Fin.ext ((hnew_eq a (by rw [hnL]; simp)).trans (hnew_eq b (by rw [hnL]; simp)).symm)
              subst hab; rw [hnL] at hnewSurv_nodup; exact (List.nodup_cons.mp hnewSurv_nodup).1 List.mem_cons_self
    rw [hcount_eq]
    by_cases hex : RestrCompatFrame ρ onExtra.rootFrame
    · obtain ⟨ord, hρ, h0, hsucc⟩ := hextra_pred hex
      obtain ⟨p₁, hp₁, hord_p⟩ := ρ.compatible_pred_of_ne_min hρ hqn hne_min
      rw [hp₀] at hp₁; injection hp₁ with hpeq; subst hpeq
      cases hidx_eq : idx with
      | zero => rw [h0 hidx_eq] at hord_p; cases hord_p
      | succ idx' =>
          obtain ⟨C₁, h1, hget1, hlast⟩ := hsucc idx' hidx_eq
          rw [hlast] at hord_p
          have hp0_in : p₀ ∈ π.elems := by
            rw [← Option.some.inj hord_p]
            exact List.mem_flatten.mpr ⟨C₁, List.mem_of_getElem? hget1, List.getLast_mem h1⟩
          have hnew0 : newSurv = [] := by
            cases hnL : newSurv with
            | nil => rfl
            | cons z _ =>
                exfalso; have hz_mem : z ∈ newSurv := by rw [hnL]; exact List.mem_cons_self
                have h1' := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hz_mem).2).1
                have hnz : z.val ∉ π.elems := by
                  simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h1'; exact h1'
                exact hnz ((hnew_eq z hz_mem) ▸ hp0_in)
          simp [hnew0, hex]
    · simp [hex]; exact hnew_le
  refine ⟨hcaseA, ?_⟩
  by_cases hne_min : q ≠ ρ.blockOrderMin q
  · exact Nat.le_trans (hcaseA hne_min) (by omega)
  · have heq_min : q = ρ.blockOrderMin q := by by_contra h; exact hne_min h
    let targetSet : List (Option Nat) := none :: ρ.smallBlocks.map (fun B => B.getLast?)
    have hmap_sub : ∀ L : List (Option Nat), L.Nodup → (∀ x ∈ L, x ∈ targetSet) → L.length ≤ q0 + 1 := by
      intro L hnd hsub
      have h1 := (List.Nodup.subperm hnd hsub).length_le
      simpa [targetSet, List.length_cons, List.length_map, ρ.small_len] using h1
    let newVals : List (Option Nat) := newSurv.map fun z => some z.val
    have hnewVals_nd : newVals.Nodup := hnewSurv_nodup.map (fun _ _ h => Fin.ext (Option.some.inj h))
    have hnewVals_sub : ∀ v ∈ newVals, v ∈ targetSet := fun v hv => by
      rcases List.mem_map.mp hv with ⟨z, hz, rfl⟩
      have ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hz).2
      have hnz : z.val ∉ π.elems := by simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h1; exact h1
      obtain ⟨ord, hρ, hpred⟩ := hnew_pred z hnz (@of_decide_eq_true _ (Classical.propDecidable _) h2)
      rcases ρ.compatible_pred_of_eq_min hρ hqn heq_min with hnone | ⟨Bj, hBj, _, hBj_last⟩
      · rw [hpred] at hnone; cases hnone
      · rw [← hpred, ← hBj_last]; exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨Bj, hBj, rfl⟩)
    rw [hcount_eq]
    by_cases hex : RestrCompatFrame ρ onExtra.rootFrame
    · obtain ⟨ord, hρ, h0, hsucc⟩ := hextra_pred hex
      have hex_val_in : ord.pred? q ∈ targetSet := by
        rcases ρ.compatible_pred_of_eq_min hρ hqn heq_min with hnone | ⟨Bj, hBj, _, hBj_last⟩
        · rw [hnone]; exact List.mem_cons_self
        · rw [← hBj_last]; exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨Bj, hBj, rfl⟩)
      have hex_nin : ord.pred? q ∉ newVals := by
        intro hmem; rcases List.mem_map.mp hmem with ⟨z, hz, heqv⟩
        have h1' := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hz).2).1
        have hnz : z.val ∉ π.elems := by simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h1'; exact h1'
        cases hidx_eq : idx with
        | zero => rw [h0 hidx_eq] at heqv; cases heqv
        | succ idx' =>
            obtain ⟨C₁, h1, hget1, hlast⟩ := hsucc idx' hidx_eq
            rw [hlast] at heqv; injection heqv with heqv'
            exact hnz (heqv' ▸ List.mem_flatten.mpr ⟨C₁, List.mem_of_getElem? hget1, List.getLast_mem h1⟩)
      have hlen := hmap_sub (ord.pred? q :: newVals) (List.nodup_cons.mpr ⟨hex_nin, hnewVals_nd⟩)
        (fun v hv => (List.mem_cons.mp hv).elim (fun h => h ▸ hex_val_in) (hnewVals_sub v))
      simpa [List.length_cons, newVals, List.length_map, hex] using hlen
    · simp only [decide_eq_false hex, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      simpa [newVals, List.length_map] using hmap_sub newVals hnewVals_nd hnewVals_sub

/-! ## Section 4: Compiling Clocked `RelPV1Func` to `FrameDT` (`AT13_OP` §3) -/

/-- Oracle adapter evaluating queries already determined by `π : Frame n`. -/
def frameOracle {n : Nat} (π : Frame n) : Oracle := fun q =>
  match q % 4 with
  | 0 =>
      let x := fstNat (q / 4)
      let y := sndNat (q / 4)
      if x < n ∧ y < n then
        match π.rank? x, π.rank? y with
        | some rx, some ry => if rx ≤ ry then 1 else 0
        | _, _ => 0
      else 0
  | 1 =>
      let x := q / 4
      if x < n then (π.predKnown? x).getD 0
      else x
  | _ => 0

/-- Whether a two-oracle query `q` is already completely determined by `π : Frame n`. -/
def frameQueryDecided {n : Nat} (π : Frame n) (q : Nat) : Bool :=
  match q % 4 with
  | 0 =>
      let x := fstNat (q / 4)
      let y := sndNat (q / 4)
      if x < n ∧ y < n then decide (x ∈ π.elems ∧ y ∈ π.elems)
      else true
  | 1 =>
      let x := q / 4
      if x < n then decide (x ∈ π.elems) && (π.predKnown? x).isSome
      else true
  | _ => true

/-- If `frameQueryDecided π q = true`, then for every `ord` compatible with `π`,
`encodeTwoOracle (stdTwoOracle n ord) q = frameOracle π q`. -/
theorem frameOracle_agrees_of_decided {n : Nat} {π : Frame n} {ord : TotalOrderList n}
    (hπ : π.CompatibleOrder ord) {q : Nat} (hdec : frameQueryDecided π q = true) :
    encodeTwoOracle (stdTwoOracle n ord) q = frameOracle π q := by
  have hlt4 : q % 4 < 4 := Nat.mod_lt q (by omega)
  simp only [encodeTwoOracle, frameOracle, stdTwoOracle]
  simp only [frameQueryDecided] at hdec
  match hm : q % 4 with
  | 0 =>
      simp only [hm] at hdec ⊢
      set x := fstNat (q / 4); set y := sndNat (q / 4)
      by_cases hxy : x < n ∧ y < n
      · simp only [hxy] at hdec ⊢
        obtain ⟨hx_el, hy_el⟩ := of_decide_eq_true hdec
        obtain ⟨rx, hrx⟩ := (listPos?_isSome_iff π.elems x).mpr hx_el
        obtain ⟨ry, hry⟩ := (listPos?_isSome_iff π.elems y).mpr hy_el
        obtain ⟨rx', hrx'⟩ := (listPos?_isSome_iff ord.elems x).mpr (hπ.1.subset hx_el)
        obtain ⟨ry', hry'⟩ := (listPos?_isSome_iff ord.elems y).mpr (hπ.1.subset hy_el)
        change (if (match ord.rank? x, ord.rank? y with
            | some rx, some ry => decide (rx ≤ ry) | _, _ => false) = true then 1 else 0) =
          (match π.rank? x, π.rank? y with | some rx, some ry => if rx ≤ ry then 1 else 0 | _, _ => 0)
        simp only [TotalOrderList.rank?, Frame.rank?, hrx, hry, hrx', hry', decide_eq_true_eq]
        have hiff := sublist_pos_le_iff hπ.1 ord.nodup hrx hry hrx' hry'
        by_cases hle : rx ≤ ry
        · simp [hle, hiff.mpr hle]
        · have hnl : ¬ (rx' ≤ ry') := fun h => hle (hiff.mp h); simp [hle, hnl]
      · simp only [hxy, ↓reduceIte]
        have hnone_of : ∀ z, ¬ z < n → ord.rank? z = none := fun z hz => by
          cases h : ord.rank? z with
          | none => rfl
          | some i =>
              obtain ⟨hlt, hx_eq⟩ := listPos?_eq_some h
              exact absurd (hx_eq ▸ ord.inRange _ (List.getElem_mem hlt)) hz
        have hbool_f : (match ord.rank? x, ord.rank? y with
            | some rx, some ry => decide (rx ≤ ry) | _, _ => false) = false := by
          by_cases hx : x < n
          · have hny : ¬ y < n := fun hy => hxy ⟨hx, hy⟩
            rw [hnone_of y hny]; cases ord.rank? x <;> rfl
          · rw [hnone_of x hx]
        have : (if (match ord.rank? x, ord.rank? y with
            | some rx, some ry => decide (rx ≤ ry) | _, _ => false) = true then 1 else 0) = 0 := by
          rw [hbool_f]; rfl
        exact this
  | 1 =>
      simp only [hm] at hdec ⊢
      set x := q / 4
      by_cases hx : x < n
      · simp only [hx, ↓reduceIte] at hdec ⊢
        obtain ⟨_, hpk_some⟩ := Bool.and_eq_true _ _ |>.mp hdec
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hpk_some
        simp only [hy, Option.getD_some]
        simp only [Frame.predKnown?] at hy
        split_ifs at hy with hfix
        · injection hy with hyx; subst hyx
          have hhd := hπ.2.2 x hfix
          have hpos0 : ord.rank? x = some 0 := by
            cases ho : ord.elems with
            | nil => rw [ho] at hhd; simp at hhd
            | cons a _ =>
                simp only [ho, List.head?_cons, Option.some.injEq] at hhd
                simp [TotalOrderList.rank?, ho, hhd, listPos?]
          simp [TotalOrderList.pred?, hpos0]
        · cases hf : π.chains.find? (fun C => decide (x ∈ C)) with
          | none => simp [hf] at hy
          | some C =>
              simp only [hf] at hy
              have hC_mem := List.mem_of_find?_eq_some hf
              cases hpos : listPos? x C with
              | none => simp [hpos] at hy
              | some r =>
                  simp only [hpos] at hy
                  cases r with
                  | zero => simp at hy
                  | succ r' =>
                      dsimp only at hy
                      obtain ⟨hlt, hxC⟩ := listPos?_eq_some hpos
                      have hyC : C[r']'(by omega) = y := by
                        rw [List.getElem?_eq_getElem (by omega : r' < C.length)] at hy
                        exact Option.some.inj hy
                      obtain ⟨pre, suf, hord_eq⟩ := hπ.2.1 C hC_mem
                      have hpos_x : ord.rank? x = some (pre.length + (r' + 1)) := by
                        have hp := listPos?_append_middle pre C suf hord_eq ord.nodup hlt
                        rwa [hxC] at hp
                      have hlt_p : pre.length + r' < ord.elems.length := by
                        rw [hord_eq]; simp only [List.length_append]; omega
                      have hg_y := getElem_append_middle hord_eq (by omega : r' < C.length) hlt_p
                      rw [hyC] at hg_y
                      simp [TotalOrderList.pred?, hpos_x,
                        show pre.length + (r' + 1) = (pre.length + r') + 1 by omega,
                        List.getElem?_eq_getElem hlt_p, hg_y]
      · simp only [hx, ↓reduceIte]
        have hnone : ord.rank? x = none := by
          cases h : ord.rank? x with
          | none => rfl
          | some i =>
              obtain ⟨hlt, hx_eq⟩ := listPos?_eq_some h
              exact absurd (hx_eq ▸ ord.inRange _ (List.getElem_mem hlt)) hx
        simp [TotalOrderList.pred?, hnone]
  | 2 | 3 => rfl
  | _ + 4 => omega

/-- Missing-fact cost (`0..2`) of query `q` relative to frame `π`. -/
def frameQueryGap {n : Nat} (π : Frame n) (q : Nat) : Nat :=
  match q % 4 with
  | 0 =>
      let x := fstNat (q / 4)
      let y := sndNat (q / 4)
      if x < n ∧ y < n then
        (if decide (x ∈ π.elems) then 0 else 1) + (if decide (y ∈ π.elems) then 0 else 1)
      else 0
  | 1 =>
      let x := q / 4
      if x < n then
        if decide (x ∈ π.elems) then (if (π.predKnown? x).isSome then 0 else 1)
        else 2
      else 0
  | _ => 0

/-- `frameQueryGap π q = 0 ↔ frameQueryDecided π q = true`, and `frameQueryGap π q ≤ 2`. -/
theorem frameQueryGap_spec {n : Nat} (π : Frame n) (q : Nat) :
    (frameQueryGap π q = 0 ↔ frameQueryDecided π q = true) ∧ frameQueryGap π q ≤ 2 := by
  have hlt4 : q % 4 < 4 := Nat.mod_lt q (by omega)
  simp only [frameQueryGap, frameQueryDecided]
  match hm : q % 4 with
  | 0 => split_ifs with hxy hx hy <;> simp_all
  | 1 => split_ifs with hx hmem hpk <;> simp_all
  | 2 | 3 => simp
  | _ + 4 => omega

/-- First index in `qs` where `frameQueryDecided π q = false` (or `qs.length` if all decided). -/
def firstUndecidedIdx {n : Nat} (π : Frame n) : List Nat → Nat
  | [] => 0
  | q :: qs => if frameQueryDecided π q then firstUndecidedIdx π qs + 1 else 0

/-- Every query before `firstUndecidedIdx π qs` is decided by `π`. -/
theorem firstUndecidedIdx_prefix {n : Nat} (π : Frame n) :
    ∀ qs : List Nat, ∀ q ∈ qs.take (firstUndecidedIdx π qs), frameQueryDecided π q = true
  | [], _, hm => by cases hm
  | q :: qs, q', hm => by
      simp only [firstUndecidedIdx] at hm
      split_ifs at hm with hdec
      · rw [List.take_succ_cons] at hm
        rcases List.mem_cons.mp hm with rfl | h'
        · exact hdec
        · exact firstUndecidedIdx_prefix π qs q' h'
      · simp at hm

/-- When `firstUndecidedIdx π qs < qs.length`, the element at that index is undecided. -/
theorem firstUndecidedIdx_getElem {n : Nat} (π : Frame n) :
    ∀ qs : List Nat, firstUndecidedIdx π qs < qs.length →
      ∃ q, qs[firstUndecidedIdx π qs]? = some q ∧ frameQueryDecided π q = false
  | [], h => by simp [firstUndecidedIdx] at h
  | q :: qs, h => by
      simp only [firstUndecidedIdx] at h ⊢
      split_ifs at h ⊢ with hdec
      · have hlt : firstUndecidedIdx π qs < qs.length := by simp at h; omega
        obtain ⟨q', hget, hfl⟩ := firstUndecidedIdx_getElem π qs hlt
        exact ⟨q', hget, hfl⟩
      · exact ⟨q, rfl, Bool.eq_false_iff.mpr hdec⟩

/-- Monotonicity helper for `Frame.predKnown?` across chain and `fixedMin` extensions. -/
theorem frame_predKnown_of_sub {n : Nat} {π π' : Frame n} {u p : Nat}
    (hfix : ∀ w, w ∈ π.fixedMin → w ∈ π'.fixedMin)
    (hchain : u ∉ π.fixedMin → u ∉ π'.fixedMin ∧
      ∀ C, π.chains.find? (fun c => decide (u ∈ c)) = some C →
        ∀ r', listPos? u C = some (r' + 1) → C[r']? = some p →
        match π'.chains.find? (fun c => decide (u ∈ c)) with
        | none => False
        | some C' => match listPos? u C' with | some (r + 1) => C'[r]? = some p | _ => False)
    (hp : π.predKnown? u = some p) : π'.predKnown? u = some p := by
  by_cases h1 : u ∈ π.fixedMin
  · simp only [Frame.predKnown?, h1, ↓reduceIte, Option.some.injEq] at hp
    subst hp
    have h2 : u ∈ π'.fixedMin := hfix u h1
    simp [Frame.predKnown?, h2]
  · obtain ⟨h2, hch⟩ := hchain h1
    simp only [Frame.predKnown?, h1, ↓reduceIte] at hp
    simp only [Frame.predKnown?, h2, ↓reduceIte]
    cases hf : π.chains.find? (fun c => decide (u ∈ c)) with
    | none => simp [hf] at hp
    | some C =>
        simp only [hf] at hp
        cases hpos : listPos? u C with
        | none => simp [hpos] at hp
        | some r =>
            cases r with
            | zero => simp [hpos] at hp
            | succ r' =>
                simp only [hpos] at hp
                have hmatch := hch C hf r' hpos hp
                cases hf' : π'.chains.find? (fun c => decide (u ∈ c)) with
                | none => simp [hf'] at hmatch
                | some C' =>
                    simp only [hf'] at hmatch ⊢
                    cases hpos' : listPos? u C' with
                    | none => simp [hpos'] at hmatch
                    | some r =>
                        cases r with
                        | zero => simp [hpos'] at hmatch
                        | succ k => simp only [hpos'] at hmatch ⊢; exact hmatch

/-- Any frame extension (`insertSingleton`, `prependToChain`, `lockMin` at a chain min,
and `mergeWithPrev`) preserves all already-decided queries and their oracle answers. -/
theorem frame_transitions_preserve_decided {n : Nat} (π : Frame n) :
    (∀ (x : Nat) (hx : x < n) (hn : x ∉ π.elems) (i : Nat) {q : Nat},
      frameQueryDecided π q = true →
      frameQueryDecided (π.insertSingleton x hx hn i) q = true ∧
      frameOracle (π.insertSingleton x hx hn i) q = frameOracle π q) ∧
    (∀ (idx z : Nat) (hz : z < n) (hn : z ∉ π.elems) {q : Nat},
      frameQueryDecided π q = true →
      frameQueryDecided (π.prependToChain idx z hz hn) q = true ∧
      frameOracle (π.prependToChain idx z hz hn) q = frameOracle π q) ∧
    (∀ (x : Nat) (hx : x ∈ π.elems) (_hmin : π.isChainMin x = true) {q : Nat},
      frameQueryDecided π q = true →
      frameQueryDecided (π.lockMin x hx) q = true ∧
      frameOracle (π.lockMin x hx) q = frameOracle π q) ∧
    (∀ (idx : Nat) {q : Nat},
      frameQueryDecided π q = true →
      frameQueryDecided (π.mergeWithPrev idx) q = true ∧
      frameOracle (π.mergeWithPrev idx) q = frameOracle π q) := by
  have hgen : ∀ (π' : Frame n),
      (∀ u ∈ π.elems, u ∈ π'.elems) →
      (∀ u ∈ π.elems, ∀ v ∈ π.elems, ∀ ru rv ru' rv',
        π.rank? u = some ru → π.rank? v = some rv →
        π'.rank? u = some ru' → π'.rank? v = some rv' → (ru' ≤ rv' ↔ ru ≤ rv)) →
      (∀ u p, π.predKnown? u = some p → π'.predKnown? u = some p) →
      ∀ (q : Nat), frameQueryDecided π q = true →
        frameQueryDecided π' q = true ∧ frameOracle π' q = frameOracle π q := by
    intro π' hmem hord hpk q hdec
    have hlt4 : q % 4 < 4 := Nat.mod_lt q (by omega)
    simp only [frameQueryDecided, frameOracle] at hdec ⊢
    match hm : q % 4 with
    | 0 =>
        simp only [hm] at hdec ⊢
        set x := fstNat (q / 4); set y := sndNat (q / 4)
        by_cases hxy : x < n ∧ y < n
        · simp only [hxy] at hdec ⊢
          obtain ⟨hx, hy⟩ := of_decide_eq_true hdec
          have hx' := hmem x hx; have hy' := hmem y hy
          refine ⟨decide_eq_true ⟨hx', hy'⟩, ?_⟩
          obtain ⟨rx, hrx⟩ := (listPos?_isSome_iff π.elems x).mpr hx
          obtain ⟨ry, hry⟩ := (listPos?_isSome_iff π.elems y).mpr hy
          obtain ⟨rx', hrx'⟩ := (listPos?_isSome_iff π'.elems x).mpr hx'
          obtain ⟨ry', hry'⟩ := (listPos?_isSome_iff π'.elems y).mpr hy'
          change (match π'.rank? x, π'.rank? y with | some rx, some ry => if rx ≤ ry then 1 else 0 | _, _ => 0) =
            (match π.rank? x, π.rank? y with | some rx, some ry => if rx ≤ ry then 1 else 0 | _, _ => 0)
          simp only [Frame.rank?, hrx, hry, hrx', hry']
          have hiff := hord x hx y hy rx ry rx' ry' hrx hry hrx' hry'
          by_cases hle : rx ≤ ry
          · simp [hle, hiff.mpr hle]
          · have hnl : ¬ (rx' ≤ ry') := fun h => hle (hiff.mp h); simp [hle, hnl]
        · simp only [hxy, ↓reduceIte]; exact ⟨by simp, by simp⟩
    | 1 =>
        simp only [hm] at hdec ⊢
        set x := q / 4
        by_cases hxn : x < n
        · simp only [hxn, ↓reduceIte] at hdec ⊢
          obtain ⟨hx_dec, hp_some⟩ := Bool.and_eq_true _ _ |>.mp hdec
          obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hp_some
          have hp' := hpk x p hp
          refine ⟨Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true (hmem x (of_decide_eq_true hx_dec)),
            by rw [hp']; rfl⟩, ?_⟩
          rw [hp, hp']
        · simp only [hxn, ↓reduceIte]; exact ⟨by simp, by simp⟩
    | 2 | 3 => exact ⟨rfl, rfl⟩
    | _ + 4 => omega
  constructor
  · intro x hx hn i q hdec
    have hsub := π.insertSingleton_sublist x hx hn i
    refine hgen _ hsub.subset (fun u _ v _ ru rv ru' rv' hu hv hu' hv' =>
      sublist_pos_le_iff hsub (π.insertSingleton x hx hn i).nodup hu hv hu' hv')
      (fun u p hp => ?_) q hdec
    exact frame_predKnown_of_sub (π := π) (π' := π.insertSingleton x hx hn i) (fun _ h => h)
      (fun hnf => ⟨hnf, fun C hf r' hpos hC_get => by
        obtain ⟨hC_orig, huC⟩ := find?_mem_both hf
        have hC_new : C ∈ (π.insertSingleton x hx hn i).chains := by
          have hs := List.take_append_drop i π.chains; rw [← hs, List.mem_append] at hC_orig
          simp only [Frame.insertSingleton, List.mem_append]
          exact hC_orig.elim (fun h1 => Or.inl (Or.inl h1)) Or.inr
        have hf' := find?_eq_some_of_mem (π.insertSingleton x hx hn i).nodup hC_new huC
        rw [hf']; dsimp only; rw [hpos]; exact hC_get⟩) hp
  constructor
  · intro idx z hz hn q hdec
    have hsub := π.prependToChain_sublist idx z hz hn
    refine hgen _ hsub.subset (fun u _ v _ ru rv ru' rv' hu hv hu' hv' =>
      sublist_pos_le_iff hsub (π.prependToChain idx z hz hn).nodup hu hv hu' hv')
      (fun u p hp => ?_) q hdec
    cases hget : π.chains[idx]? with
    | none =>
        refine frame_predKnown_of_sub (π := π) (π' := π.prependToChain idx z hz hn)
          (fun _ h => by simp [Frame.prependToChain, hget, h])
          (fun hnf => ⟨by simp [Frame.prependToChain, hget, hnf], fun C hf r' hpos hC_get => ?_⟩) hp
        simp only [Frame.prependToChain, hget, hf, hpos]; exact hC_get
    | some C₀ =>
        refine frame_predKnown_of_sub (π := π) (π' := π.prependToChain idx z hz hn)
          (fun _ h => by simp [Frame.prependToChain, hget, h])
          (fun hnf => ⟨by simp [Frame.prependToChain, hget, hnf], fun C hf r' hpos hC_get => ?_⟩) hp
        obtain ⟨hC_orig, huC⟩ := find?_mem_both hf
        have hsplit := list_split_at_getElem? π.chains hget
        have hnd_new := (π.prependToChain idx z hz hn).nodup
        by_cases hC_eq : C = C₀
        · subst hC_eq
          have hmem_new : (z :: C) ∈ (π.prependToChain idx z hz hn).chains := by
            simp [Frame.prependToChain, hget]
          rw [find?_eq_some_of_mem hnd_new hmem_new (List.mem_cons_of_mem z huC)]; dsimp only
          have huz : z ≠ u := fun h => hn (h ▸ List.mem_flatten.mpr ⟨C, hC_orig, huC⟩)
          simp only [listPos?, huz, ↓reduceIte, hpos, Option.map_some]
          exact hC_get
        · have hC_new : C ∈ (π.prependToChain idx z hz hn).chains := by
            simp only [Frame.prependToChain, hget, List.mem_append, List.mem_singleton]
            rw [hsplit, List.mem_append, List.mem_append, List.mem_singleton] at hC_orig
            rcases hC_orig with (h1 | h2) | h3
            · exact Or.inl (Or.inl h1)
            · exact absurd h2 hC_eq
            · exact Or.inr h3
          rw [find?_eq_some_of_mem hnd_new hC_new huC]; dsimp only; rw [hpos]; exact hC_get
  constructor
  · intro x hx hmin q hdec
    refine hgen (π.lockMin x hx) (fun _ h => h) (fun _ _ _ _ _ _ _ _ h1 h2 h3 h4 => by
      change listPos? _ π.elems = some _ at h1 h3; change listPos? _ π.elems = some _ at h2 h4
      rw [h1] at h3; rw [h2] at h4; injection h3 with a; injection h4 with b; subst a; subst b; rfl)
      (fun u p hp => ?_) q hdec
    by_cases hfix1 : u ∈ π.fixedMin
    · exact frame_predKnown_of_sub (π := π) (π' := π.lockMin x hx) (fun _ h => List.mem_cons_of_mem x h)
        (fun hnf => absurd hfix1 hnf) hp
    · have hu_ne_x : u ≠ x := by
        rintro rfl
        obtain ⟨_, Cx, hCx_get, hxCx, hCx_hd⟩ := π.chainIdx_of_isChainMin hx hmin
        simp only [Frame.predKnown?, hfix1, ↓reduceIte,
          find?_eq_some_of_mem π.nodup (List.mem_of_getElem? hCx_get) hxCx] at hp
        cases hC_eq : Cx with
        | nil => rw [hC_eq] at hCx_hd; cases hCx_hd
        | cons a _ =>
            simp only [hC_eq, List.head?_cons, Option.some.injEq] at hCx_hd
            rw [hC_eq, hCx_hd] at hp; simp [listPos?] at hp
      exact frame_predKnown_of_sub (π := π) (π' := π.lockMin x hx) (fun _ h => List.mem_cons_of_mem x h)
        (fun hnf => ⟨fun hmem => by
            rcases List.mem_cons.mp hmem with rfl | hu_orig
            · exact hu_ne_x rfl
            · exact hnf hu_orig,
          fun C hf r' hpos hC_get => by
            rw [show (π.lockMin x hx).chains = π.chains from rfl, hf]; dsimp only; rw [hpos]; exact hC_get⟩) hp
  · intro idx q hdec
    have hflat := π.mergeWithPrev_elems idx
    refine hgen (π.mergeWithPrev idx) (fun u hu => by rw [hflat]; exact hu) (fun _ _ _ _ _ _ _ _ h1 h2 h3 h4 => by
      change listPos? _ π.elems = some _ at h1 h2
      change listPos? _ (π.mergeWithPrev idx).elems = some _ at h3 h4
      rw [hflat] at h3 h4; rw [h1] at h3; rw [h2] at h4
      injection h3 with a; injection h4 with b; subst a; subst b; rfl)
      (fun u p hp => ?_) q hdec
    cases idx with
    | zero => exact hp
    | succ idx' =>
        cases h1 : π.chains[idx']? with
        | none =>
            refine frame_predKnown_of_sub (π := π) (π' := π.mergeWithPrev (idx' + 1))
              (fun _ h => by simp [Frame.mergeWithPrev, mergeChainsAt, h1, h])
              (fun hnf => ⟨by simp [Frame.mergeWithPrev, mergeChainsAt, h1, hnf], fun C hf r' hpos hC_get => ?_⟩) hp
            simp only [Frame.mergeWithPrev, mergeChainsAt, h1, hf, hpos]; exact hC_get
        | some C₁ =>
            cases h2 : π.chains[idx' + 1]? with
            | none =>
                refine frame_predKnown_of_sub (π := π) (π' := π.mergeWithPrev (idx' + 1))
                  (fun _ h => by simp [Frame.mergeWithPrev, mergeChainsAt, h1, h2, h])
                  (fun hnf => ⟨by simp [Frame.mergeWithPrev, mergeChainsAt, h1, h2, hnf],
                    fun C hf r' hpos hC_get => ?_⟩) hp
                simp only [Frame.mergeWithPrev, mergeChainsAt, h1, h2, hf, hpos]; exact hC_get
            | some C₂ =>
                refine frame_predKnown_of_sub (π := π) (π' := π.mergeWithPrev (idx' + 1))
                  (fun _ h => by simp [Frame.mergeWithPrev, mergeChainsAt, h1, h2, h])
                  (fun hnf => ⟨by simp [Frame.mergeWithPrev, mergeChainsAt, h1, h2, hnf],
                    fun C hf r' hpos hC_get => ?_⟩) hp
                obtain ⟨hC_orig, huC⟩ := find?_mem_both hf
                have hsplit := list_split_two_at_getElem? π.chains h1 h2
                have hnd_new := (π.mergeWithPrev (idx' + 1)).nodup
                have hmem_m : (C₁ ++ C₂) ∈ (π.mergeWithPrev (idx' + 1)).chains := by
                  simp [Frame.mergeWithPrev, mergeChainsAt, h1, h2]
                by_cases hC_c1 : C = C₁
                · subst hC_c1
                  rw [find?_eq_some_of_mem hnd_new hmem_m (List.mem_append_left _ huC)]; dsimp only
                  obtain ⟨hlt_u, _⟩ := listPos?_eq_some hpos
                  rw [listPos?_append_left C C₂ hpos]; dsimp only
                  rw [List.getElem?_append_left (by omega : r' < C.length)]
                  exact hC_get
                · by_cases hC_c2 : C = C₂
                  · subst hC_c2
                    rw [find?_eq_some_of_mem hnd_new hmem_m (List.mem_append_right _ huC)]; dsimp only
                    have hnd' := π.nodup
                    change π.chains.flatten.Nodup at hnd'; rw [hsplit] at hnd'
                    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil,
                      List.append_nil, List.append_assoc] at hnd'
                    have hnin_c1 : u ∉ C₁ := fun hm =>
                      (List.nodup_append.mp ((List.nodup_append.mp hnd').2.1)).2.2 u hm u
                        (List.mem_append_left _ huC) rfl
                    rw [listPos?_append_right C₁ C hnin_c1 hpos]
                    obtain ⟨hlt_u, _⟩ := listPos?_eq_some hpos
                    rw [show C₁.length + (r' + 1) = (C₁.length + r') + 1 by omega]
                    dsimp only
                    rw [List.getElem?_append_right (by omega : C₁.length ≤ C₁.length + r'),
                      Nat.add_sub_cancel_left]
                    exact hC_get
                  · have hC_new : C ∈ (π.mergeWithPrev (idx' + 1)).chains := by
                      simp only [Frame.mergeWithPrev, mergeChainsAt, h1, h2, List.mem_append, List.mem_singleton]
                      rw [hsplit, List.mem_append, List.mem_append, List.mem_cons, List.mem_singleton] at hC_orig
                      rcases hC_orig with (h_a | (h_b | h_c)) | h_d
                      · exact Or.inl (Or.inl h_a)
                      · exact absurd h_b hC_c1
                      · exact absurd h_c hC_c2
                      · exact Or.inr h_d
                    rw [find?_eq_some_of_mem hnd_new hC_new huC]; dsimp only; rw [hpos]; exact hC_get

/-- Every `ord` compatible with `π : Frame n` at a valid predecessor query `q` (`q ∈ π.elems`,
`π.isChainMin q = true`) is compatible with at least one active child. -/
theorem frame_pred_child_compatible {n : Nat} {π : Frame n} {ord : TotalOrderList n}
    (hπ : π.CompatibleOrder ord) {q : Nat} (hq : q ∈ π.elems) (hmin : π.isChainMin q = true) :
    (∃ (z : Nat) (hz : z < n) (hnz : z ∉ π.elems),
      ord.pred? q = some z ∧ (π.prependToChain (π.chainIdx q) z hz hnz).CompatibleOrder ord) ∨
    (if π.chainIdx q = 0 then π.lockMin q hq else π.mergeWithPrev (π.chainIdx q)).CompatibleOrder ord := by
  obtain ⟨hidx_lt, Cq, hCq_get, hq_Cq, hCq_head⟩ := π.chainIdx_of_isChainMin hq hmin
  have hCq_mem : Cq ∈ π.chains := List.mem_of_getElem? hCq_get
  obtain ⟨rq, hrq⟩ := (listPos?_isSome_iff ord.elems q).mpr (hπ.1.subset hq)
  cases rq with
  | zero =>
      obtain ⟨h0_len, h0_eq⟩ := listPos?_eq_some hrq
      have hhd_q : ord.elems.head? = some q := by
        cases ho : ord.elems with
        | nil => rw [ho] at h0_len; cases h0_len
        | cons a _ => simp only [ho, List.getElem_cons_zero] at h0_eq; simp [h0_eq]
      have hidx0 : π.chainIdx q = 0 := by
        by_contra hne
        have hlt_prev : π.chainIdx q - 1 < π.chains.length := by omega
        set Cprev := π.chains[π.chainIdx q - 1]'hlt_prev
        cases hCp : Cprev with
        | nil => exact absurd hCp (π.nonempty_chains Cprev (List.getElem_mem hlt_prev))
        | cons a _ =>
            have ha_mem : a ∈ Cprev := by rw [hCp]; exact List.mem_cons_self
            have ha_el : a ∈ π.elems := List.mem_flatten.mpr ⟨Cprev, List.getElem_mem hlt_prev, ha_mem⟩
            obtain ⟨ra, hra⟩ := (listPos?_isSome_iff ord.elems a).mpr (hπ.1.subset ha_el)
            have hsub_aq : [a, q].Sublist π.elems := by
              have hs := List.take_append_drop (π.chainIdx q) π.chains
              have hd : π.chains.drop (π.chainIdx q) = Cq :: π.chains.drop (π.chainIdx q + 1) := by
                rw [List.drop_eq_getElem_cons hidx_lt]
                exact congrArg (· :: _) (Option.some.inj ((List.getElem?_eq_getElem hidx_lt).symm.trans hCq_get))
              have ht : π.chainIdx q - 1 < (π.chains.take (π.chainIdx q)).length := by simp [List.length_take]; omega
              have hatk : a ∈ (π.chains.take (π.chainIdx q)).flatten :=
                List.mem_flatten.mpr ⟨Cprev, List.mem_take_iff_getElem.mpr
                  ⟨π.chainIdx q - 1, by rw [List.length_take] at ht; exact ht, rfl⟩, ha_mem⟩
              have hadp : q ∈ (π.chains.drop (π.chainIdx q)).flatten := by
                rw [hd, List.flatten_cons]; exact List.mem_append_left _ hq_Cq
              change [a, q].Sublist π.chains.flatten
              rw [← hs, List.flatten_append]; exact sublist_pair_of_mem_append hatk hadp
            have hlt := sublist_two_pos_lt ord.nodup (List.Sublist.trans hsub_aq hπ.1) hra hrq
            omega
      right; simp only [hidx0, ↓reduceIte]
      refine ⟨hπ.1, hπ.2.1, fun m₀ hm₀ => ?_⟩
      rcases List.mem_cons.mp hm₀ with rfl | hm'
      · exact hhd_q
      · exact hπ.2.2 m₀ hm'
  | succ r =>
      obtain ⟨hr1_lt, hr1_eq⟩ := listPos?_eq_some hrq
      have hr_lt : r < ord.elems.length := by omega
      set z := ord.elems[r]'hr_lt
      have hz : z < n := ord.inRange z (List.getElem_mem hr_lt)
      have hpred_z : ord.pred? q = some z := by
        simp [TotalOrderList.pred?, TotalOrderList.rank?, hrq, List.getElem?_eq_getElem hr_lt, z]
      have hpos_z : listPos? z ord.elems = some r := listPos?_getElem ord.nodup hr_lt
      by_cases hz_in : z ∈ π.elems
      · right
        have hidx_pos : 0 < π.chainIdx q := by
          by_contra hle0
          have hidx0 : π.chainIdx q = 0 := by omega
          have h0_eq : π.chains[0]'(by omega) = Cq :=
            Option.some.inj ((List.getElem?_eq_getElem (i := 0) (l := π.chains) (by omega)).symm.trans
              (hidx0 ▸ hCq_get))
          have hs : π.chains = Cq :: π.chains.drop 1 := by
            have hd := List.drop_eq_getElem_cons (i := 0) (l := π.chains) (by omega)
            simp only [List.drop_zero, h0_eq] at hd
            exact hd
          have hfl : π.elems = Cq ++ (π.chains.drop 1).flatten := by
            change π.chains.flatten = _; conv_lhs => rw [hs, List.flatten_cons]
          cases hCq_eq : Cq with
          | nil => rw [hCq_eq] at hq_Cq; cases hq_Cq
          | cons a as =>
              simp only [hCq_eq, List.head?_cons, Option.some.injEq] at hCq_head
              have hfl' : π.elems = (q :: as) ++ (π.chains.drop 1).flatten := by
                rw [hfl, hCq_eq, hCq_head]
              rw [hfl', List.cons_append] at hz_in
              rcases List.mem_cons.mp hz_in with hzq | hz_rest
              · rw [hzq] at hpos_z; rw [hpos_z] at hrq; injection hrq with h'; omega
              · have hsub_qz : [q, z].Sublist π.elems := by
                  rw [hfl', List.cons_append]
                  exact sublist_pair_of_mem_append (List.mem_cons_self : q ∈ [q]) hz_rest
                have hlt := sublist_two_pos_lt ord.nodup (List.Sublist.trans hsub_qz hπ.1) hrq hpos_z; omega
        cases hidx_eq : π.chainIdx q with
        | zero => omega
        | succ idx' =>
            simp only [Nat.succ_ne_zero, ↓reduceIte]
            have hlt1 : idx' < π.chains.length := by omega
            set C₁ := π.chains[idx']'hlt1
            have hC1_get : π.chains[idx']? = some C₁ := List.getElem?_eq_getElem hlt1
            have hC2_get : π.chains[idx' + 1]? = some Cq := hidx_eq ▸ hCq_get
            have hC1_ne : C₁ ≠ [] := π.nonempty_chains C₁ (List.getElem_mem hlt1)
            set w := C₁.getLast hC1_ne
            have hzw : z = w := by
              have hsplit_ch := list_split_two_at_getElem? π.chains hC1_get hC2_get
              have hc1_spl : C₁ = C₁.dropLast ++ [w] := (List.dropLast_append_getLast hC1_ne).symm
              have hcq_spl : ∃ qtail, Cq = q :: qtail := by
                cases h : Cq with
                | nil => rw [h] at hCq_head; cases hCq_head
                | cons a as => simp [h] at hCq_head; subst hCq_head; exact ⟨as, rfl⟩
              obtain ⟨qtail, hcq_spl⟩ := hcq_spl
              have hflat_wq : π.elems = ((π.chains.take idx').flatten ++ C₁.dropLast) ++
                  [w, q] ++ (qtail ++ (π.chains.drop (idx' + 2)).flatten) := by
                show π.chains.flatten = _; conv_lhs => rw [hsplit_ch, hc1_spl, hcq_spl]
                simp [List.flatten_append, List.flatten_cons, List.append_assoc]
              have hw_el : w ∈ π.elems := by rw [hflat_wq]; simp
              obtain ⟨rw', hrw'⟩ := (listPos?_isSome_iff ord.elems w).mpr (hπ.1.subset hw_el)
              have hw_lt_q : rw' < r + 1 := by
                have hsub : [w, q].Sublist π.elems := by
                  rw [hflat_wq]
                  exact List.Sublist.append (List.Sublist.append (List.nil_sublist _) (List.Sublist.refl [w, q]))
                    (List.nil_sublist _)
                exact sublist_two_pos_lt ord.nodup (List.Sublist.trans hsub hπ.1) hrw' hrq
              by_contra hne
              have hw_lt_z : rw' < r := by
                have hneq : rw' ≠ r := fun heq => by
                  subst heq; obtain ⟨_, h1⟩ := listPos?_eq_some hrw'; obtain ⟨_, h2⟩ := listPos?_eq_some hpos_z
                  exact hne (h2.symm.trans h1)
                omega
              have hz_spl := hz_in
              rw [hflat_wq, List.mem_append, List.mem_append, List.mem_cons, List.mem_singleton] at hz_spl
              rcases hz_spl with (hz_pre | (hzw_eq | hzq_eq)) | hz_post
              · have hsub_zw : [z, w].Sublist π.elems := by
                  rw [hflat_wq]
                  exact List.Sublist.append
                    (sublist_pair_of_mem_append hz_pre (List.mem_cons_self : w ∈ [w, q]))
                    (List.nil_sublist _)
                have hlt := sublist_two_pos_lt ord.nodup (List.Sublist.trans hsub_zw hπ.1) hpos_z hrw'; omega
              · exact hne hzw_eq
              · rw [hzq_eq, hrq] at hpos_z; injection hpos_z with h'; omega
              · have hsub_qz : [q, z].Sublist π.elems := by
                  rw [hflat_wq, List.append_assoc]
                  exact List.Sublist.append (List.nil_sublist _)
                    (sublist_pair_of_mem_append (List.mem_cons_of_mem w List.mem_cons_self) hz_post)
                have hlt := sublist_two_pos_lt ord.nodup (List.Sublist.trans hsub_qz hπ.1) hrq hpos_z; omega
            refine ⟨by rw [π.mergeWithPrev_elems]; exact hπ.1, fun C hC => ?_, hπ.2.2⟩
            simp only [Frame.mergeWithPrev, mergeChainsAt, hC1_get, hC2_get, List.mem_append, List.mem_singleton] at hC
            rcases hC with (h1 | rfl) | h2
            · exact hπ.2.1 C (List.mem_of_mem_take h1)
            · obtain ⟨p1, s1, hord1⟩ := hπ.2.1 C₁ (List.mem_of_getElem? hC1_get)
              obtain ⟨p2, s2, hord2⟩ := hπ.2.1 Cq hCq_mem
              have hp2_len : p2.length = r + 1 := by
                cases hCq_eq : Cq with
                | nil => rw [hCq_eq] at hCq_head; cases hCq_head
                | cons a tail =>
                    simp only [hCq_eq, List.head?_cons, Option.some.injEq] at hCq_head
                    have hord2' : ord.elems = p2 ++ (q :: tail) ++ s2 := by
                      rw [hord2, hCq_eq, hCq_head]
                    have hp := listPos?_append_middle p2 (q :: tail) s2 hord2' ord.nodup (i := 0) (by simp)
                    simp only [List.getElem_cons_zero, Nat.add_zero, hrq] at hp
                    exact (Option.some.inj hp).symm
              have hp1c1_len : p1.length + C₁.length = r + 1 := by
                have hc1_pos := List.length_pos_of_ne_nil hC1_ne
                have hp := listPos?_append_middle p1 C₁ s1 hord1 ord.nodup (i := C₁.length - 1) (by omega)
                have hlast_eq : C₁[C₁.length - 1]'(by omega) = w := (List.getLast_eq_getElem hC1_ne).symm
                rw [hlast_eq, ← hzw, hpos_z] at hp
                have := (Option.some.inj hp).symm; omega
              have hp2_eq : p2 = p1 ++ C₁ := by
                have htk1 : ord.elems.take (r + 1) = p1 ++ C₁ := by
                  have hord1' : ord.elems = (p1 ++ C₁) ++ s1 := by simpa [List.append_assoc] using hord1
                  rw [hord1', List.take_left' (by simp [hp1c1_len])]
                have htk2 : ord.elems.take (r + 1) = p2 := by
                  have hord2' : ord.elems = p2 ++ (Cq ++ s2) := by simpa [List.append_assoc] using hord2
                  rw [hord2', List.take_left' hp2_len]
                exact htk2.symm.trans htk1
              refine ⟨p1, s2, ?_⟩; rw [hord2, hp2_eq]; simp [List.append_assoc]
            · exact hπ.2.1 C (List.mem_of_mem_drop h2)
      · left; refine ⟨z, hz, hz_in, hpred_z, ?_⟩
        obtain ⟨pre, suf, hord_eq⟩ := hπ.2.1 Cq hCq_mem
        have hcq_spl : ∃ qtail, Cq = q :: qtail := by
          cases h : Cq with
          | nil => rw [h] at hCq_head; cases hCq_head
          | cons a as => simp [h] at hCq_head; subst hCq_head; exact ⟨as, rfl⟩
        obtain ⟨qtail, hcq_spl⟩ := hcq_spl
        have hpre_len : pre.length = r + 1 := by
          have hp := listPos?_append_middle pre Cq suf hord_eq ord.nodup (i := 0) (by rw [hcq_spl]; simp)
          simp only [hcq_spl, List.getElem_cons_zero, Nat.add_zero, hrq] at hp
          exact (Option.some.inj hp).symm
        have hpre_ne : pre ≠ [] := fun h => by rw [h] at hpre_len; cases hpre_len
        set pre' := pre.dropLast
        have hpre_eq : pre = pre' ++ [pre.getLast hpre_ne] := (List.dropLast_append_getLast hpre_ne).symm
        have hpre'_len : pre'.length = r := by simp [pre', hpre_len]
        have hlast_z : pre.getLast hpre_ne = z := by
          have hord_alt : ord.elems = pre' ++ [pre.getLast hpre_ne] ++ (Cq ++ suf) := by
            have h1 := hord_eq; rw [hpre_eq] at h1; simpa [List.append_assoc] using h1
          have hg := getElem_append_middle hord_alt (i := 0) (by simp) (by simpa [hpre'_len] using hr_lt)
          simp only [hpre'_len, Nat.add_zero, List.getElem_cons_zero] at hg
          exact hg.symm
        have hord_new : ord.elems = pre' ++ (z :: Cq) ++ suf := by
          rw [hord_eq, hpre_eq, hlast_z]; simp [List.append_assoc]
        have hsplit_ch := list_split_at_getElem? π.chains hCq_get
        refine ⟨?_, fun C hC => ?_, hπ.2.2⟩
        · have hsub_tk : (π.chains.take (π.chainIdx q)).flatten.Sublist pre' := by
            have hsub_all : (π.chains.take (π.chainIdx q)).flatten.Sublist ord.elems := by
              have h1 : (π.chains.take (π.chainIdx q)).flatten.Sublist π.elems := by
                change (π.chains.take (π.chainIdx q)).flatten.Sublist π.chains.flatten
                conv_rhs => rw [hsplit_ch, List.flatten_append, List.flatten_append, List.append_assoc]
                exact List.sublist_append_left _ _
              exact List.Sublist.trans h1 hπ.1
            have hlt_tk : ∀ u ∈ (π.chains.take (π.chainIdx q)).flatten,
                ∃ pu, listPos? u ord.elems = some pu ∧ pu < r := fun u hu => by
              have hu_el : u ∈ π.elems := by
                change u ∈ π.chains.flatten; rw [hsplit_ch, List.flatten_append, List.flatten_append]
                exact List.mem_append_left _ (List.mem_append_left _ hu)
              obtain ⟨pu, hpu⟩ := (listPos?_isSome_iff ord.elems u).mpr (hπ.1.subset hu_el)
              have hsub_uq : [u, q].Sublist π.elems := by
                change [u, q].Sublist π.chains.flatten
                rw [hsplit_ch, List.flatten_append, List.flatten_append, List.flatten_cons,
                  List.flatten_nil, List.append_nil, List.append_assoc]
                exact sublist_pair_of_mem_append hu (List.mem_append_left _ hq_Cq)
              have hpu_lt := sublist_two_pos_lt ord.nodup (List.Sublist.trans hsub_uq hπ.1) hpu hrq
              have hne_z : pu ≠ r := fun heq => by
                subst heq; obtain ⟨_, h1⟩ := listPos?_eq_some hpu; obtain ⟨_, h2⟩ := listPos?_eq_some hpos_z
                exact hz_in (h1.symm.trans h2 ▸ hu_el)
              exact ⟨pu, hpu, by omega⟩
            have hs1 := sublist_take_of_pos_lt _ ord.elems r hsub_all ord.nodup hlt_tk
            have hord' : ord.elems = pre' ++ ((z :: Cq) ++ suf) := by simpa [List.append_assoc] using hord_new
            rwa [hord', List.take_left' hpre'_len] at hs1
          have hsub_dp : (π.chains.drop (π.chainIdx q + 1)).flatten.Sublist suf := by
            have hsub_all : (π.chains.drop (π.chainIdx q + 1)).flatten.Sublist ord.elems := by
              have h1 : (π.chains.drop (π.chainIdx q + 1)).flatten.Sublist π.elems := by
                change (π.chains.drop (π.chainIdx q + 1)).flatten.Sublist π.chains.flatten
                conv_rhs => rw [hsplit_ch, List.flatten_append, List.flatten_append]
                exact List.sublist_append_right _ _
              exact List.Sublist.trans h1 hπ.1
            have hge_dp : ∀ u ∈ (π.chains.drop (π.chainIdx q + 1)).flatten,
                ∃ pu, listPos? u ord.elems = some pu ∧ r + 1 + Cq.length ≤ pu := fun u hu => by
              have hu_el : u ∈ π.elems := by
                change u ∈ π.chains.flatten; rw [hsplit_ch, List.flatten_append, List.flatten_append]
                exact List.mem_append_right _ hu
              obtain ⟨pu, hpu⟩ := (listPos?_isSome_iff ord.elems u).mpr (hπ.1.subset hu_el)
              have hCq_ne := π.nonempty_chains Cq hCq_mem
              set qlast := Cq.getLast hCq_ne
              have hpos_ql : listPos? qlast ord.elems = some (r + Cq.length) := by
                have hp := listPos?_append_middle pre' (z :: Cq) suf hord_new ord.nodup
                  (i := Cq.length) (by simp)
                have hCq_pos : 0 < Cq.length := List.length_pos_of_ne_nil hCq_ne
                let zCq := z :: Cq
                have hlast_zcq : zCq[Cq.length]'(by simp [zCq]) = qlast := Option.some.inj (by
                  rw [← List.getElem?_eq_getElem (by simp [zCq])]
                  rw [show Cq.length = (Cq.length - 1) + 1 by omega]
                  dsimp only [zCq]
                  rw [List.getElem?_cons_succ, List.getElem?_eq_getElem (by omega : Cq.length - 1 < Cq.length)]
                  exact congrArg some (List.getLast_eq_getElem hCq_ne).symm)
                have hp' : listPos? (zCq[Cq.length]'(by simp [zCq])) ord.elems =
                    some (pre'.length + Cq.length) := hp
                rw [hlast_zcq, hpre'_len] at hp'
                exact hp'
              have hsub_qu : [qlast, u].Sublist π.elems := by
                change [qlast, u].Sublist π.chains.flatten
                rw [hsplit_ch, List.flatten_append, List.flatten_append, List.flatten_cons,
                  List.flatten_nil, List.append_nil]
                exact sublist_pair_of_mem_append (List.mem_append_right _ (List.getLast_mem hCq_ne)) hu
              have hlt := sublist_two_pos_lt ord.nodup (List.Sublist.trans hsub_qu hπ.1) hpos_ql hpu
              exact ⟨pu, hpu, by omega⟩
            have hs2 := sublist_drop_of_pos_ge _ ord.elems (r + 1 + Cq.length) hsub_all ord.nodup hge_dp
            have hlen_p : (pre' ++ (z :: Cq)).length = r + 1 + Cq.length := by
              simp only [List.length_append, List.length_cons, hpre'_len]; omega
            rw [hord_new, List.drop_left' hlen_p] at hs2; exact hs2
          simp only [Frame.elems, Frame.prependToChain, hCq_get, List.flatten_append,
            List.flatten_cons, List.flatten_nil, List.append_nil]
          rw [hord_new]
          exact List.Sublist.append (List.Sublist.append hsub_tk (List.Sublist.refl (z :: Cq))) hsub_dp
        · simp only [Frame.prependToChain, hCq_get, List.mem_append, List.mem_singleton] at hC
          rcases hC with (h1 | rfl) | h2
          · exact hπ.2.1 C (List.mem_of_mem_take h1)
          · exact ⟨pre', suf, hord_new⟩
          · exact hπ.2.1 C (List.mem_of_mem_drop h2)

/-- Potential measuring remaining undecided oracle queries before terminating compilation. -/
def frameCompileCost (n : Nat) {k : Nat} (f : RelPV1Func k) (xs : Fin k → Nat) (π : Frame n) : Nat :=
  let Q := (relQueryPoly f).eval (maxBitLen xs)
  let qs := (evalRelPV1WithQueries f (frameOracle π) xs).2
  let idx := firstUndecidedIdx π qs
  match qs[idx]? with
  | none => 0
  | some q => 2 * (Q - 1 - idx) + frameQueryGap π q

/-- Recursive `RelPV1Func → FrameDT` compiler bounded by explicit `fuel`. -/
def relPV1ToFrameDTStep (n : Nat) {k : Nat} (f : RelPV1Func k) (xs : Fin k → Nat) :
    Nat → Frame n → FrameDT n
  | 0, π => .leaf π (evalRelPV1 (frameOracle π) f xs)
  | fuel + 1, π =>
      let res := evalRelPV1WithQueries f (frameOracle π) xs
      let idx := firstUndecidedIdx π res.2
      match res.2[idx]? with
      | none => .leaf π res.1
      | some q =>
          if q % 4 = 0 then
            let x := fstNat (q / 4)
            let y := sndNat (q / 4)
            if hxy : x < n ∧ y < n then
              if hnx : x ∈ π.elems then
                if hny : y ∈ π.elems then .leaf π res.1
                else .orderQuery π y fun i =>
                  relPV1ToFrameDTStep n f xs fuel (π.insertSingleton y hxy.2 hny i.val)
              else .orderQuery π x fun i =>
                relPV1ToFrameDTStep n f xs fuel (π.insertSingleton x hxy.1 hnx i.val)
            else .leaf π res.1
          else if q % 4 = 1 then
            let x := q / 4
            if hxn : x < n then
              if hxin : x ∈ π.elems then
                if (π.predKnown? x).isSome then .leaf π res.1
                else .predQuery π x
                  (fun z =>
                    if hz : z.val ∈ π.elems then .leaf π 0
                    else relPV1ToFrameDTStep n f xs fuel
                      (π.prependToChain (π.chainIdx x) z.val z.isLt hz))
                  (relPV1ToFrameDTStep n f xs fuel
                    (if π.chainIdx x = 0 then π.lockMin x hxin else π.mergeWithPrev (π.chainIdx x)))
              else .orderQuery π x fun i =>
                relPV1ToFrameDTStep n f xs fuel (π.insertSingleton x hxn hxin i.val)
            else .leaf π res.1
          else .leaf π res.1

/-- Compile `f : RelPV1Func k` evaluated at `xs` on standard `(≺, h_≺)` two-oracles of size `n`
into a valid `FrameDT n` of depth at most `2 * (relQueryPoly f).eval (maxBitLen xs)`. -/
def relPV1ToFrameDT (n : Nat) {k : Nat} (f : RelPV1Func k) (xs : Fin k → Nat) : FrameDT n :=
  relPV1ToFrameDTStep n f xs (2 * (relQueryPoly f).eval (maxBitLen xs)) (emptyFrame n)

/-- Every intermediate `relPV1ToFrameDTStep n f xs fuel π` has `rootFrame = π`. -/
theorem relPV1ToFrameDTStep_rootFrame (n : Nat) {k : Nat} (f : RelPV1Func k) (xs : Fin k → Nat) :
    ∀ (fuel : Nat) (π : Frame n), (relPV1ToFrameDTStep n f xs fuel π).rootFrame = π
  | 0, _ => rfl
  | fuel + 1, π => by
      simp only [relPV1ToFrameDTStep]
      cases (evalRelPV1WithQueries f (frameOracle π) xs).2[firstUndecidedIdx π _]? <;>
        first | rfl | (dsimp only; split_ifs <;> rfl)

/-- `frameCompileCost` strictly drops along any child transition strictly reducing `frameQueryGap`
at the first undecided query while preserving all prior decided queries. -/
theorem frameCompileCost_drop {n : Nat} {k : Nat} (f : RelPV1Func k) (xs : Fin k → Nat)
    (π π' : Frame n) {q : Nat}
    (hidx_q : (evalRelPV1WithQueries f (frameOracle π) xs).2[
      firstUndecidedIdx π (evalRelPV1WithQueries f (frameOracle π) xs).2]? = some q)
    (hpres : ∀ q', frameQueryDecided π q' = true →
      frameQueryDecided π' q' = true ∧ frameOracle π' q' = frameOracle π q')
    (hgap : frameQueryGap π' q < frameQueryGap π q) :
    frameCompileCost n f xs π' < frameCompileCost n f xs π := by
  let Q := (relQueryPoly f).eval (maxBitLen xs)
  let qs := (evalRelPV1WithQueries f (frameOracle π) xs).2
  let idx := firstUndecidedIdx π qs
  let qs' := (evalRelPV1WithQueries f (frameOracle π') xs).2
  let idx' := firstUndecidedIdx π' qs'
  have hqs_le := relPV1_query_count_bound (frameOracle π) f xs
  have hqs'_le := relPV1_query_count_bound (frameOracle π') f xs
  have hidx_lt : idx < qs.length := (List.getElem?_eq_some_iff.mp hidx_q).1
  have hq_val : qs[idx]'hidx_lt = q := (List.getElem?_eq_some_iff.mp hidx_q).2
  have htake : qs'.take (idx + 1) = qs.take (idx + 1) :=
    (relPV1_prefix_locality f (frameOracle π) (frameOracle π') xs idx
      (fun q' hq' => ((hpres q' (firstUndecidedIdx_prefix π qs q' hq')).2).symm)).1
  have hlen_tk : idx + 1 ≤ qs'.length := by
    have h1 := congrArg List.length htake; simp only [List.length_take] at h1; omega
  have hidx_le : idx ≤ idx' := by
    have hpref_dec : ∀ (L L' : List Nat) (m : Nat), L'.take m = L.take m → m ≤ L.length → m ≤ L'.length →
        (∀ q' ∈ L.take m, frameQueryDecided π' q' = true) → m ≤ firstUndecidedIdx π' L' := by
      intro L L' m; induction m generalizing L L' with
      | zero => intro _ _ _ _; exact Nat.zero_le _
      | succ m' ih =>
          intro htk hL hL' hdec
          cases L with
          | nil => simp at hL
          | cons a as =>
              cases L' with
              | nil => simp at hL'
              | cons b bs =>
                  simp only [List.take_succ_cons] at htk hdec
                  injection htk with hab htk'
                  have hba := hdec a List.mem_cons_self
                  subst hab
                  simp only [firstUndecidedIdx, hba, ↓reduceIte]
                  exact Nat.succ_le_succ (ih as bs htk' (by simp at hL; omega) (by simp at hL'; omega)
                    fun q' hq' => hdec q' (List.mem_cons_of_mem b hq'))
    exact hpref_dec qs qs' idx (by
      have := congrArg (List.take idx) htake
      simpa [List.take_take, Nat.min_eq_left (Nat.le_succ idx)] using this)
      (by omega) (by omega) (fun q' hq' => (hpres q' (firstUndecidedIdx_prefix π qs q' hq')).1)
  have hq'_at_idx : qs'[idx]'(by omega) = q := by
    have hlt_s : idx < idx + 1 := Nat.lt_succ_self idx
    have h1 : qs'[idx]? = qs[idx]? := by
      let tk' := qs'.take (idx + 1)
      let tk := qs.take (idx + 1)
      have htk' : tk'[idx]? = qs'[idx]? := by
        dsimp only [tk']; rw [List.getElem?_take]; simp [hlt_s]
      have htk : tk[idx]? = qs[idx]? := by
        dsimp only [tk]; rw [List.getElem?_take]; simp [hlt_s]
      rw [← htk', ← htk]
      have h1a : tk'[idx]? = tk[idx]? := by dsimp only [tk', tk]; rw [htake]
      exact h1a
    exact Option.some.inj ((List.getElem?_eq_getElem (by omega : idx < qs'.length)).symm.trans
      (h1.trans ((List.getElem?_eq_getElem hidx_lt).trans (congrArg some hq_val))))
  have hcost_old : frameCompileCost n f xs π = 2 * (Q - 1 - idx) + frameQueryGap π q := by
    simp [frameCompileCost, qs, idx, hidx_q, Q]
  have hgap_pos : 1 ≤ frameQueryGap π q := by
    obtain ⟨q0, hget0, hf0⟩ := firstUndecidedIdx_getElem π qs hidx_lt
    change qs[idx]? = some q0 at hget0; rw [hidx_q] at hget0; injection hget0 with hq0; subst hq0
    by_contra hlt1; have hg0 : frameQueryGap π q = 0 := by omega
    have htr := (frameQueryGap_spec π q).1.mp hg0; rw [hf0] at htr; cases htr
  simp only [frameCompileCost]
  change (match qs'[idx']? with | none => 0 | some q' => 2 * (Q - 1 - idx') + frameQueryGap π' q') <
    frameCompileCost n f xs π
  rw [hcost_old]
  have hqs'_le' : qs'.length ≤ Q := hqs'_le
  cases hget' : qs'[idx']? with
  | none => dsimp only; omega
  | some q' =>
      dsimp only
      have hidx'_lt := (List.getElem?_eq_some_iff.mp hget').1
      have hq'_eq := (List.getElem?_eq_some_iff.mp hget').2
      by_cases heq : idx' = idx
      · have hq'_eq2 : q' = q := by
          have helem : qs'[idx']'hidx'_lt = qs'[idx]'(by omega) := by simp only [heq]
          exact (hq'_eq.symm.trans helem).trans hq'_at_idx
        subst hq'_eq2
        set a := Q - 1 - idx'; set b := Q - 1 - idx
        set g1 := frameQueryGap π q'; set g2 := frameQueryGap π' q'
        have hab : a = b := by simp only [a, b, heq]
        have hgap' : g2 < g1 := hgap
        change 2 * a + g2 < 2 * b + g1
        omega
      · have hle2 : frameQueryGap π' q' ≤ 2 := (frameQueryGap_spec π' q').2
        have hlt_q : idx' < Q := by omega
        have hidx_lt' : idx + 1 ≤ idx' := by omega
        set a := Q - 1 - idx'; set b := Q - 1 - idx
        set g1 := frameQueryGap π q; set g2 := frameQueryGap π' q'
        have hsub_lt : a + 1 ≤ b := by dsimp only [a, b]; omega
        change 2 * a + g2 < 2 * b + g1
        omega

/-- Predecessor-query children (`prependToChain`, `lockMin`, `mergeWithPrev`) make `predKnown? x`
defined (`isSome = true`) when `x ∈ π.elems`, `π.isChainMin x = true`, and `x ∉ π.fixedMin`. -/
theorem frame_pred_children_decide_pred {n : Nat} (π : Frame n) {x : Nat} (hx : x ∈ π.elems)
    (hmin : π.isChainMin x = true) (hnf : x ∉ π.fixedMin) :
    (∀ (z : Nat) (hz : z < n) (hnz : z ∉ π.elems),
      ((π.prependToChain (π.chainIdx x) z hz hnz).predKnown? x).isSome = true) ∧
    (((if π.chainIdx x = 0 then π.lockMin x hx else π.mergeWithPrev (π.chainIdx x)).predKnown? x).isSome =
      true) := by
  obtain ⟨hidx_lt, Cx, hCx_get, hx_Cx, hCx_head⟩ := π.chainIdx_of_isChainMin hx hmin
  have hCx_mem := List.mem_of_getElem? hCx_get
  have hpos_x0 : listPos? x Cx = some 0 := by
    cases h : Cx with
    | nil => rw [h] at hCx_head; cases hCx_head
    | cons a _ => simp only [h, List.head?_cons, Option.some.injEq] at hCx_head; subst hCx_head; simp [listPos?]
  constructor
  · intro z hz hnz
    simp only [Frame.predKnown?, Frame.prependToChain, hCx_get, hnf, ↓reduceIte]
    have hnd_new := (π.prependToChain (π.chainIdx x) z hz hnz).nodup
    simp only [Frame.prependToChain, hCx_get] at hnd_new
    have hmem_new : (z :: Cx) ∈ π.chains.take (π.chainIdx x) ++ [z :: Cx] ++
        π.chains.drop (π.chainIdx x + 1) := by simp
    have hzx : z ≠ x := fun h => hnz (h ▸ hx)
    rw [find?_eq_some_of_mem hnd_new hmem_new (List.mem_cons_of_mem z hx_Cx)]
    simp [listPos?, hzx, hpos_x0]
  · cases hidx : π.chainIdx x with
    | zero => simp [Frame.predKnown?, Frame.lockMin]
    | succ idx' =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        have hlt1 : idx' < π.chains.length := by omega
        set C₁ := π.chains[idx']'hlt1
        have h1 : π.chains[idx']? = some C₁ := List.getElem?_eq_getElem hlt1
        have h2 : π.chains[idx' + 1]? = some Cx := hidx ▸ hCx_get
        have hC1_ne := π.nonempty_chains C₁ (List.getElem_mem hlt1)
        have hnin_c1 : x ∉ C₁ := fun hm => by
          have hnd' := π.nodup
          have hsplit := list_split_two_at_getElem? π.chains h1 h2
          change π.chains.flatten.Nodup at hnd'; rw [hsplit] at hnd'
          simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
            List.append_assoc] at hnd'
          exact (List.nodup_append.mp ((List.nodup_append.mp hnd').2.1)).2.2 x hm x
            (List.mem_append_left _ hx_Cx) rfl
        have hnd_new := (π.mergeWithPrev (idx' + 1)).nodup
        simp only [Frame.mergeWithPrev, mergeChainsAt, h1, h2] at hnd_new
        have hmem_m : (C₁ ++ Cx) ∈ π.chains.take idx' ++ [C₁ ++ Cx] ++ π.chains.drop (idx' + 2) := by simp
        simp only [Frame.predKnown?, Frame.mergeWithPrev, mergeChainsAt, h1, h2, hnf, ↓reduceIte]
        rw [find?_eq_some_of_mem hnd_new hmem_m (List.mem_append_right _ hx_Cx)]
        dsimp only
        rw [listPos?_append_right C₁ Cx hnin_c1 hpos_x0, Nat.add_zero]
        have hC1_pos := List.length_pos_of_ne_nil hC1_ne
        rw [show C₁.length = (C₁.length - 1) + 1 by omega]; dsimp only
        rw [List.getElem?_append_left (by omega : C₁.length - 1 < C₁.length),
          List.getElem?_eq_getElem (by omega : C₁.length - 1 < C₁.length)]
        rfl

/-- Main correctness, validity, and depth invariant for `relPV1ToFrameDTStep`. -/
theorem relPV1ToFrameDTStep_invariant (n : Nat) {k : Nat} (f : RelPV1Func k) (xs : Fin k → Nat) :
    ∀ (fuel : Nat) (π : Frame n),
      frameCompileCost n f xs π ≤ fuel →
      let T := relPV1ToFrameDTStep n f xs fuel π
      T.Valid ∧ T.depth ≤ fuel ∧
      ∀ {p q0 : Nat} (ρ : OrderRestr n p q0) (ord : TotalOrderList n),
        ρ.CompatibleOrder ord → π.CompatibleOrder ord →
        T.hasSurvivingLeaf ρ (evalRelPV1 (encodeTwoOracle (stdTwoOracle n ord)) f xs) := by
  have hleaf_agree : ∀ (π : Frame n),
      (evalRelPV1WithQueries f (frameOracle π) xs).2[
        firstUndecidedIdx π (evalRelPV1WithQueries f (frameOracle π) xs).2]? = none →
      ∀ {p q0 : Nat} (ρ : OrderRestr n p q0) (ord : TotalOrderList n),
        ρ.CompatibleOrder ord → π.CompatibleOrder ord →
        (FrameDT.leaf π (evalRelPV1 (frameOracle π) f xs)).hasSurvivingLeaf ρ
          (evalRelPV1 (encodeTwoOracle (stdTwoOracle n ord)) f xs) := by
    intro π hnone p q0 ρ ord hρ hπ
    have hidx_eq : firstUndecidedIdx π (evalRelPV1WithQueries f (frameOracle π) xs).2 =
        (evalRelPV1WithQueries f (frameOracle π) xs).2.length := by
      have hle : firstUndecidedIdx π (evalRelPV1WithQueries f (frameOracle π) xs).2 ≤
          (evalRelPV1WithQueries f (frameOracle π) xs).2.length := by
        clear hnone
        induction (evalRelPV1WithQueries f (frameOracle π) xs).2 with
        | nil => simp [firstUndecidedIdx]
        | cons a as ih =>
            simp only [firstUndecidedIdx]
            split_ifs
            · exact Nat.succ_le_succ ih
            · simp
      have hge := List.getElem?_eq_none_iff.mp hnone; omega
    refine ⟨⟨ord, hρ, hπ⟩, congrArg Prod.fst (relPV1_oracle_locality f _ _ xs fun q hq => ?_)⟩
    have hq_tk : q ∈ (evalRelPV1WithQueries f (frameOracle π) xs).2.take
        (firstUndecidedIdx π (evalRelPV1WithQueries f (frameOracle π) xs).2) := by
      rw [hidx_eq, List.take_length]; exact hq
    exact (frameOracle_agrees_of_decided hπ (firstUndecidedIdx_prefix π _ q hq_tk)).symm
  intro fuel; induction fuel with
  | zero =>
      intro π hcost
      simp only [relPV1ToFrameDTStep]
      have hnone : (evalRelPV1WithQueries f (frameOracle π) xs).2[
          firstUndecidedIdx π (evalRelPV1WithQueries f (frameOracle π) xs).2]? = none := by
        simp only [frameCompileCost] at hcost
        cases hg : (evalRelPV1WithQueries f (frameOracle π) xs).2[
            firstUndecidedIdx π (evalRelPV1WithQueries f (frameOracle π) xs).2]? with
        | none => rfl
        | some q =>
            rw [hg] at hcost; dsimp only at hcost
            obtain ⟨q0, hget0, hf0⟩ := firstUndecidedIdx_getElem π _ (List.getElem?_eq_some_iff.mp hg).1
            rw [hg] at hget0; injection hget0 with hq0; subst hq0
            have htr := (frameQueryGap_spec π q).1.mp (by omega : frameQueryGap π q = 0)
            rw [hf0] at htr; cases htr
      exact ⟨trivial, Nat.le_refl 0, fun ρ ord hρ hπ => hleaf_agree π hnone ρ ord hρ hπ⟩
  | succ fuel ih =>
      intro π hcost
      simp only [relPV1ToFrameDTStep]
      cases hget : (evalRelPV1WithQueries f (frameOracle π) xs).2[
          firstUndecidedIdx π (evalRelPV1WithQueries f (frameOracle π) xs).2]? with
      | none => exact ⟨trivial, Nat.zero_le _, fun ρ ord hρ hπ => hleaf_agree π hget ρ ord hρ hπ⟩
      | some q =>
          obtain ⟨q0, hget0, hdec⟩ := firstUndecidedIdx_getElem π _ (List.getElem?_eq_some_iff.mp hget).1
          change (evalRelPV1WithQueries f (frameOracle π) xs).2[
            firstUndecidedIdx π (evalRelPV1WithQueries f (frameOracle π) xs).2]? = some q0 at hget0
          rw [hget] at hget0; injection hget0 with hq0; subst hq0
          have horder_step : ∀ (v : Nat) (hv : v < n) (hnv : v ∉ π.elems),
              (∀ i : Fin (π.numChains + 1),
                frameQueryGap (π.insertSingleton v hv hnv i.val) q < frameQueryGap π q) →
              (FrameDT.orderQuery π v fun i =>
                relPV1ToFrameDTStep n f xs fuel (π.insertSingleton v hv hnv i.val)).Valid ∧
              (FrameDT.orderQuery π v fun i =>
                relPV1ToFrameDTStep n f xs fuel (π.insertSingleton v hv hnv i.val)).depth ≤ fuel + 1 ∧
              ∀ {p q0 : Nat} (ρ : OrderRestr n p q0) (ord : TotalOrderList n),
                ρ.CompatibleOrder ord → π.CompatibleOrder ord →
                (FrameDT.orderQuery π v fun i =>
                  relPV1ToFrameDTStep n f xs fuel (π.insertSingleton v hv hnv i.val)).hasSurvivingLeaf
                  ρ (evalRelPV1 (encodeTwoOracle (stdTwoOracle n ord)) f xs) := by
            intro v hv hnv hgap_lt
            have hchild : ∀ i : Fin (π.numChains + 1),
                let π' := π.insertSingleton v hv hnv i.val
                (relPV1ToFrameDTStep n f xs fuel π').Valid ∧
                (relPV1ToFrameDTStep n f xs fuel π').depth ≤ fuel ∧
                ∀ {p q0 : Nat} (ρ : OrderRestr n p q0) (ord : TotalOrderList n),
                  ρ.CompatibleOrder ord → π'.CompatibleOrder ord →
                  (relPV1ToFrameDTStep n f xs fuel π').hasSurvivingLeaf ρ
                    (evalRelPV1 (encodeTwoOracle (stdTwoOracle n ord)) f xs) := fun i => by
              apply ih
              have hdrop := frameCompileCost_drop f xs π (π.insertSingleton v hv hnv i.val) hget
                (fun q' hq' => (frame_transitions_preserve_decided π).1 v hv hnv i.val hq') (hgap_lt i)
              omega
            refine ⟨⟨hv, hnv, fun i => ⟨relPV1ToFrameDTStep_rootFrame n f xs fuel _, (hchild i).1⟩⟩,
              ?_, fun ρ ord hρ hπ => ?_⟩
            · simp only [FrameDT.depth]
              have hmax := foldl_max_le (List.finRange (π.numChains + 1))
                (fun i => (relPV1ToFrameDTStep n f xs fuel (π.insertSingleton v hv hnv i.val)).depth)
                0 fuel (Nat.zero_le _) fun i _ => (hchild i).2.1
              omega
            · obtain ⟨i, hi, _⟩ := sublist_insert_unique_slot π v hv hnv ord hπ
              exact ⟨⟨ord, hρ, hπ⟩, i, (hchild i).2.2 ρ ord hρ hi⟩
          have hlt4 : q % 4 < 4 := Nat.mod_lt q (by omega)
          dsimp only
          by_cases hq4_0 : q % 4 = 0
          · simp only [hq4_0, ↓reduceIte]
            by_cases hxy : fstNat (q / 4) < n ∧ sndNat (q / 4) < n
            · simp only [hxy]
              by_cases hnx : fstNat (q / 4) ∈ π.elems
              · simp only [hnx]
                by_cases hny : sndNat (q / 4) ∈ π.elems
                · simp only [hny]
                  exfalso; simp [frameQueryDecided, hq4_0, hxy, hnx, hny] at hdec
                · simp only [hny]
                  refine horder_step (sndNat (q / 4)) hxy.2 hny fun i => ?_
                  have hy_in : sndNat (q / 4) ∈ (π.insertSingleton (sndNat (q / 4)) hxy.2 hny i.val).elems := by
                    simp [Frame.elems, Frame.insertSingleton]
                  have hx_in := (π.insertSingleton_sublist (sndNat (q / 4)) hxy.2 hny i.val).subset hnx
                  simp [frameQueryGap, hq4_0, hxy, hnx, hny, hy_in, hx_in]
              · simp only [hnx]
                refine horder_step (fstNat (q / 4)) hxy.1 hnx fun i => ?_
                have hx_in : fstNat (q / 4) ∈ (π.insertSingleton (fstNat (q / 4)) hxy.1 hnx i.val).elems := by
                  simp [Frame.elems, Frame.insertSingleton]
                by_cases hy0 : sndNat (q / 4) ∈ π.elems
                · have hy1 := (π.insertSingleton_sublist (fstNat (q / 4)) hxy.1 hnx i.val).subset hy0
                  simp [frameQueryGap, hq4_0, hxy, hnx, hx_in, hy0, hy1]
                · by_cases hy' : sndNat (q / 4) ∈
                      (π.insertSingleton (fstNat (q / 4)) hxy.1 hnx i.val).elems
                  · simp [frameQueryGap, hq4_0, hxy, hnx, hy0, hx_in, hy']
                  · simp [frameQueryGap, hq4_0, hxy, hnx, hy0, hx_in, hy']
            · simp only [hxy]
              exfalso; simp [frameQueryDecided, hq4_0, hxy] at hdec
          · simp only [hq4_0, ↓reduceIte]
            by_cases hq4_1 : q % 4 = 1
            · simp only [hq4_1, ↓reduceIte]
              by_cases hxn : q / 4 < n
              · simp only [hxn, ↓reduceDIte]
                by_cases hxin : q / 4 ∈ π.elems
                · simp only [hxin, ↓reduceDIte]
                  by_cases hpk : (π.predKnown? (q / 4)).isSome = true
                  · simp only [hpk, ↓reduceIte]
                    exfalso; simp [frameQueryDecided, hq4_1, hxn, hxin, hpk] at hdec
                  · have hpk_false : (π.predKnown? (q / 4)).isSome = false := Bool.eq_false_iff.mpr hpk
                    simp only [hpk_false, Bool.false_eq_true, ↓reduceIte]
                    obtain ⟨hmin, hnf⟩ := π.predKnown_none_isChainMin hxin hpk_false
                    obtain ⟨hpred_new_dec, hpred_extra_dec⟩ := frame_pred_children_decide_pred π hxin hmin hnf
                    have hnew_ok : ∀ z : Fin n, ∀ hz : z.val ∉ π.elems,
                        let π' := π.prependToChain (π.chainIdx (q / 4)) z.val z.isLt hz
                        (relPV1ToFrameDTStep n f xs fuel π').Valid ∧
                        (relPV1ToFrameDTStep n f xs fuel π').depth ≤ fuel ∧
                        ∀ {p q0 : Nat} (ρ : OrderRestr n p q0) (ord : TotalOrderList n),
                          ρ.CompatibleOrder ord → π'.CompatibleOrder ord →
                          (relPV1ToFrameDTStep n f xs fuel π').hasSurvivingLeaf ρ
                            (evalRelPV1 (encodeTwoOracle (stdTwoOracle n ord)) f xs) := fun z hz => by
                      apply ih
                      have hx' := (π.prependToChain_sublist (π.chainIdx (q / 4)) z.val z.isLt hz).subset hxin
                      have hdrop := frameCompileCost_drop f xs π
                        (π.prependToChain (π.chainIdx (q / 4)) z.val z.isLt hz) hget
                        (fun _ hq' => (frame_transitions_preserve_decided π).2.1 _ z.val z.isLt hz hq') (by
                          simp [frameQueryGap, hq4_1, hxn, hxin, hx', hpk_false, hpred_new_dec z.val z.isLt hz])
                      omega
                    have hextra_ok :
                        let π' := if π.chainIdx (q / 4) = 0 then π.lockMin (q / 4) hxin
                          else π.mergeWithPrev (π.chainIdx (q / 4))
                        (relPV1ToFrameDTStep n f xs fuel π').Valid ∧
                        (relPV1ToFrameDTStep n f xs fuel π').depth ≤ fuel ∧
                        ∀ {p q0 : Nat} (ρ : OrderRestr n p q0) (ord : TotalOrderList n),
                          ρ.CompatibleOrder ord → π'.CompatibleOrder ord →
                          (relPV1ToFrameDTStep n f xs fuel π').hasSurvivingLeaf ρ
                            (evalRelPV1 (encodeTwoOracle (stdTwoOracle n ord)) f xs) := by
                      apply ih
                      have hpres_ex : ∀ q', frameQueryDecided π q' = true →
                          frameQueryDecided (if π.chainIdx (q / 4) = 0 then π.lockMin (q / 4) hxin
                            else π.mergeWithPrev (π.chainIdx (q / 4))) q' = true ∧
                          frameOracle (if π.chainIdx (q / 4) = 0 then π.lockMin (q / 4) hxin
                            else π.mergeWithPrev (π.chainIdx (q / 4))) q' = frameOracle π q' := fun q' hq' => by
                        split_ifs
                        · exact (frame_transitions_preserve_decided π).2.2.1 _ hxin hmin hq'
                        · exact (frame_transitions_preserve_decided π).2.2.2 _ hq'
                      have hx'_ex : q / 4 ∈ (if π.chainIdx (q / 4) = 0 then π.lockMin (q / 4) hxin
                          else π.mergeWithPrev (π.chainIdx (q / 4))).elems := by
                        split_ifs with h0
                        · exact hxin
                        · rw [π.mergeWithPrev_elems]; exact hxin
                      have hdrop := frameCompileCost_drop f xs π
                        (if π.chainIdx (q / 4) = 0 then π.lockMin (q / 4) hxin
                          else π.mergeWithPrev (π.chainIdx (q / 4))) hget hpres_ex (by
                        simp [frameQueryGap, hq4_1, hxn, hxin, hpk_false, hx'_ex, hpred_extra_dec])
                      omega
                    refine ⟨⟨hxin, hmin, hnf, fun z hz => ?_, relPV1ToFrameDTStep_rootFrame n f xs fuel _, hextra_ok.1⟩,
                      ?_, fun ρ ord hρ hπ => ?_⟩
                    · dsimp only
                      rw [dite_eq_right_of_eq_false (eq_false hz)]
                      exact ⟨relPV1ToFrameDTStep_rootFrame n f xs fuel _, (hnew_ok z hz).1⟩
                    · dsimp only [FrameDT.depth]
                      have hmax := foldl_max_le (List.finRange n) (fun z =>
                          (if hz : z.val ∈ π.elems then FrameDT.leaf π 0
                          else relPV1ToFrameDTStep n f xs fuel
                            (π.prependToChain (π.chainIdx (q / 4)) z.val z.isLt hz)).depth)
                        0 fuel (Nat.zero_le _) fun z _ => by
                          split_ifs with hz
                          · simp [FrameDT.depth]
                          · exact (hnew_ok z hz).2.1
                      have := hextra_ok.2.1; omega
                    · refine ⟨⟨ord, hρ, hπ⟩, ?_⟩
                      rcases frame_pred_child_compatible hπ hxin hmin with ⟨z, hz, hnz, _, hcomp⟩ | hcomp
                      · refine Or.inl ⟨⟨z, hz⟩, hnz, ?_⟩
                        dsimp only
                        rw [dite_eq_right_of_eq_false (eq_false hnz)]
                        exact (hnew_ok ⟨z, hz⟩ hnz).2.2 ρ ord hρ hcomp
                      · exact Or.inr (hextra_ok.2.2 ρ ord hρ hcomp)
                · simp only [hxin, ↓reduceDIte]
                  refine horder_step (q / 4) hxn hxin fun i => ?_
                  have hx_in : q / 4 ∈ (π.insertSingleton (q / 4) hxn hxin i.val).elems := by
                    simp [Frame.elems, Frame.insertSingleton]
                  by_cases hp : ((π.insertSingleton (q / 4) hxn hxin i.val).predKnown? (q / 4)).isSome = true
                  · simp [frameQueryGap, hq4_1, hxn, hxin, hx_in, hp]
                  · have hpf : ((π.insertSingleton (q / 4) hxn hxin i.val).predKnown? (q / 4)).isSome = false :=
                      Bool.eq_false_iff.mpr hp
                    simp [frameQueryGap, hq4_1, hxn, hxin, hx_in, hpf]
              · simp only [hxn, ↓reduceDIte]
                exfalso; simp [frameQueryDecided, hq4_1, hxn] at hdec
            · simp only [hq4_1, ↓reduceIte]
              exfalso
              rcases (by omega : q % 4 = 2 ∨ q % 4 = 3) with h2 | h3
              · simp [frameQueryDecided, h2] at hdec
              · simp [frameQueryDecided, h3] at hdec

/-- Initial compilation cost never exceeds `2 * (relQueryPoly f).eval (maxBitLen xs)`. -/
theorem frameCompileCost_le_two_mul (n : Nat) {k : Nat} (f : RelPV1Func k) (xs : Fin k → Nat)
    (π : Frame n) : frameCompileCost n f xs π ≤ 2 * (relQueryPoly f).eval (maxBitLen xs) := by
  simp only [frameCompileCost]
  set Q := (relQueryPoly f).eval (maxBitLen xs)
  set qs := (evalRelPV1WithQueries f (frameOracle π) xs).2
  set idx := firstUndecidedIdx π qs
  cases hget : qs[idx]? with
  | none => dsimp only; omega
  | some q =>
      dsimp only
      have hidx_lt := (List.getElem?_eq_some_iff.mp hget).1
      have hqs_le : qs.length ≤ Q := relPV1_query_count_bound (frameOracle π) f xs
      have hgap_le := (frameQueryGap_spec π q).2
      omega

/-- Root frame of `relPV1ToFrameDT n f xs` is `emptyFrame n`. -/
theorem relPV1ToFrameDT_rootFrame (n : Nat) {k : Nat} (f : RelPV1Func k) (xs : Fin k → Nat) :
    (relPV1ToFrameDT n f xs).rootFrame = emptyFrame n :=
  relPV1ToFrameDTStep_rootFrame n f xs _ _

/-- `relPV1ToFrameDT n f xs` is structurally valid. -/
theorem relPV1ToFrameDT_valid (n : Nat) {k : Nat} (f : RelPV1Func k) (xs : Fin k → Nat) :
    (relPV1ToFrameDT n f xs).Valid :=
  (relPV1ToFrameDTStep_invariant n f xs _ (emptyFrame n) (frameCompileCost_le_two_mul n f xs _)).1

/-- `relPV1ToFrameDT n f xs` has depth at most `2 * (relQueryPoly f).eval (maxBitLen xs)`. -/
theorem relPV1ToFrameDT_depth_le (n : Nat) {k : Nat} (f : RelPV1Func k) (xs : Fin k → Nat) :
    (relPV1ToFrameDT n f xs).depth ≤ 2 * (relQueryPoly f).eval (maxBitLen xs) :=
  (relPV1ToFrameDTStep_invariant n f xs _ (emptyFrame n) (frameCompileCost_le_two_mul n f xs _)).2.1

/-- For every restriction `ρ : OrderRestr n p q0` and compatible `ord`, `relPV1ToFrameDT n f xs`
reaches a surviving leaf outputting `evalRelPV1 (encodeTwoOracle (stdTwoOracle n ord)) f xs`. -/
theorem relPV1ToFrameDT_surviving_leaf (n : Nat) {k : Nat} (f : RelPV1Func k) (xs : Fin k → Nat)
    {p q0 : Nat} (ρ : OrderRestr n p q0) (ord : TotalOrderList n) (hρ : ρ.CompatibleOrder ord) :
    (relPV1ToFrameDT n f xs).hasSurvivingLeaf ρ
      (evalRelPV1 (encodeTwoOracle (stdTwoOracle n ord)) f xs) :=
  (relPV1ToFrameDTStep_invariant n f xs _ (emptyFrame n)
    (frameCompileCost_le_two_mul n f xs _)).2.2 ρ ord hρ
    ⟨List.nil_sublist _, fun _ h => by simp [emptyFrame] at h, fun _ h => by simp [emptyFrame] at h⟩

end PNP.AT13OPFrameDecisionTreeCore
