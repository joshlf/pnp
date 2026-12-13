/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AT13OPFrameDecisionTreeCore
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Block-Restriction Averaging & Frame-Tree Switching (`AT13_OP` §§2, 4)

Formalizes the constructive bijections (`Claims 1–2`), elementary rational Bernoulli bounds,
`s^8` (`M^40`) parameter schedule, subtree-size averaging (`Lemma 3`), and avoiding-pair existence
(`Lemma 2`) from Albert Atserias and Neil Thapen,
*The Ordering Principle in a Fragment of Approximate Counting*,
ECCC Report TR13-149 (2013) and *ACM Transactions on Computational Logic* 15(3), Art. 19 (2014),
`doi:10.1145/2629555`:

1. **Involutive Element & Slice Swaps (`swapNat`, `swapPairList`, `mapOrderRestr`):**
   - Pointwise involution swapping two vertices or two disjoint equal-length duplicate-free vertex
     lists across all blocks of an `OrderRestr n p q`, preserving block structure and re-sorting
     small blocks via `sortBlocksByMinNat`.
2. **Claim 1 (`claim1Forward`, `claim1Inverse`, `claim1_counting_bound`):**
   - Constructive injection `F : (A ∩ B) × [n - p - d] → A × [q + 1] × [m]` moving a queried
     small-block vertex `x` into `B₀ \ S` while recording the rank `b ∈ [q + 1]` of the modified
     block in `ρ'`, position `k ∈ [m]`, and recovering `j` from `(ρ'.bigBlock.filter (· ∉ S))`.
3. **Claim 2 (`claim2Forward`, `claim2Inverse`, `claim2_counting_bound`) & Negative Control:**
   - Constructive injection `G : (A ∩ C) × [m - d] → A × [q + 1]` under explicit `d < m` and `d < q`
     guards swapping the prefix `h`-chain `C_x = B_x.take C_x.length` into an `S`-disjoint small
     block, accompanied by an explicit negative control at `m = 2, d = 3, q = 2, n = 8`.
4. **Elementary Bernoulli, `Lemma 3`, & `Lemma 2` (`at13_lem3_tree_averaging`, `at13_lem2_avoiding_pair_exists`):**
   - Pure cross-multiplied integer and `ℚ` inequalities establishing `(s + 4)^d < 2 * s^d` for
     `s ≥ max 1 (8 * d)`, proving `E[restrictLeaves] < 2` under the `s^8` schedule (`n = s^8,
     p = s^4, q = s, m = s^3`, including the `M^40` `1 / M^4` corollary), and deducing for any
     `t ≥ 3` clocked `RelPV1Func 1` computations the existence of `(ρ, v)` (`v < t^2`) avoided on
     all `u < t` and all `ord` compatible with `ρ`.
-/

namespace PNP.AT13OPRestrictionAveraging

open PNP.AT13OPFrameDecisionTreeCore
open PNP.BKT14HerbrandizedOrderingAndStudentTeacherCore
open PNP.RelativizedBoundedArithmetic

/-! ## Section 1: Involutive Swaps & Reindexed Block Restrictions -/

/-- Swap two natural numbers `x` and `a`, fixing all other natural numbers. -/
def swapNat (x a u : Nat) : Nat :=
  if u = x then a else if u = a then x else u

/-- `swapNat x a` is an involution. -/
theorem swapNat_involutive (x a u : Nat) : swapNat x a (swapNat x a u) = u := by
  simp only [swapNat]
  split_ifs <;> simp_all

/-- `swapNat x a` is symmetric in `x` and `a`. -/
theorem swapNat_comm (x a u : Nat) : swapNat x a u = swapNat a x u := by
  simp only [swapNat]
  split_ifs <;> simp_all

/-- `swapNat x a` is injective. -/
theorem swapNat_inj (x a : Nat) : Function.Injective (swapNat x a) := fun u v h => by
  have := congrArg (swapNat x a) h
  rwa [swapNat_involutive, swapNat_involutive] at this

/-- If `u ≠ x` and `u ≠ a`, then `swapNat x a u = u`. -/
theorem swapNat_eq_self {x a u : Nat} (hx : u ≠ x) (ha : u ≠ a) : swapNat x a u = u := by
  simp [swapNat, hx, ha]

/-- `swapNat x a` sends elements `< n` to elements `< n` whenever `x < n` and `a < n`. -/
theorem swapNat_lt {n x a u : Nat} (hx : x < n) (ha : a < n) (hu : u < n) :
    swapNat x a u < n := by
  simp only [swapNat]; split_ifs <;> assumption

/-- `listPos? (φ u) (L.map φ) = listPos? u L` for any injective `φ : Nat → Nat`. -/
theorem listPos?_map_inj {φ : Nat → Nat} (hinj : Function.Injective φ) (u : Nat) :
    ∀ L : List Nat, listPos? (φ u) (L.map φ) = listPos? u L
  | [] => rfl
  | a :: as => by
      simp only [List.map_cons, listPos?]
      by_cases hau : a = u
      · subst hau; simp
      · have hne : φ a ≠ φ u := fun h => hau (hinj h)
        simp only [hau, hne, ↓reduceIte, listPos?_map_inj hinj u as]

/-- `L.filter p` commutes with `List.map φ` when `φ` preserves `p`. -/
theorem filter_map_of_iff {α : Type} (L : List α) (φ : α → α) (p q : α → Bool)
    (hpq : ∀ x ∈ L, q (φ x) = p x) :
    (L.map φ).filter q = (L.filter p).map φ := by
  induction L with
  | nil => rfl
  | cons a as ih =>
      simp only [List.map_cons, List.filter_cons]
      have h0 : q (φ a) = p a := hpq a List.mem_cons_self
      have ih' := ih (fun x hx => hpq x (List.mem_cons_of_mem a hx))
      rw [h0]
      cases p a with
      | true => simp [ih']
      | false => simp [ih']

/-- Swap equal-length lists `xs` and `ys` pointwise, fixing all elements outside `xs ∪ ys`. -/
def swapPairList : List Nat → List Nat → Nat → Nat
  | x :: xs, y :: ys, u =>
      if u = x then y else if u = y then x else swapPairList xs ys u
  | _, _, u => u

/-- Elements fixed by `swapPairList xs ys` when `u ∉ xs` and `u ∉ ys`. -/
theorem swapPairList_eq_self :
    ∀ {xs ys : List Nat} {u : Nat}, u ∉ xs → u ∉ ys → swapPairList xs ys u = u
  | [], _, _, _, _ => rfl
  | _ :: _, [], _, _, _ => rfl
  | x :: xs, y :: ys, u, hux, huy => by
      simp only [List.mem_cons, not_or] at hux huy
      simp only [swapPairList, hux.1, huy.1, ↓reduceIte]
      exact swapPairList_eq_self hux.2 huy.2

/-- If `(xs ++ ys).Nodup` and `xs.length = ys.length`, then `swapPairList xs ys` is an involution. -/
theorem swapPairList_involutive :
    ∀ {xs ys : List Nat} (_hnd : (xs ++ ys).Nodup) (_hlen : xs.length = ys.length) (u : Nat),
      swapPairList xs ys (swapPairList xs ys u) = u
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, hlen, _ => by cases hlen
  | _ :: _, [], _, hlen, _ => by cases hlen
  | x :: xs, y :: ys, hnd, hlen, u => by
      have hlen' : xs.length = ys.length := by simp at hlen; omega
      have hnd' : ((x :: xs) ++ (y :: ys)).Nodup := hnd
      rw [List.cons_append, List.nodup_cons] at hnd'
      obtain ⟨hx_nin, hrest_nd⟩ := hnd'
      have hxy : x ≠ y := fun h => hx_nin (by simp [h])
      have hdisj := List.nodup_append.mp hrest_nd
      have hx_xs : x ∉ xs := fun h => hx_nin (List.mem_append_left _ h)
      have hx_ys : x ∉ ys := fun h => hx_nin (List.mem_append_right _ (List.mem_cons_of_mem y h))
      obtain ⟨hy_nin, hys_nd⟩ := List.nodup_cons.mp hdisj.2.1
      have hy_xs : y ∉ xs := fun h => hdisj.2.2 y h y List.mem_cons_self rfl
      have hsub_nd : (xs ++ ys).Nodup := List.nodup_append.mpr ⟨hdisj.1, hys_nd, fun a ha b hb =>
        hdisj.2.2 a ha b (List.mem_cons_of_mem y hb)⟩
      have ih := swapPairList_involutive hsub_nd hlen' u
      simp only [swapPairList]
      by_cases hux : u = x
      · subst hux; simp [hxy.symm]
      · by_cases huy : u = y
        · subst huy; simp
        · simp only [hux, huy, ↓reduceIte]
          have h1 : swapPairList xs ys u ≠ x := by
            intro h
            have hc := congrArg (swapPairList xs ys) h
            rw [swapPairList_involutive hsub_nd hlen' u,
              swapPairList_eq_self hx_xs hx_ys] at hc
            exact hux hc
          have h2 : swapPairList xs ys u ≠ y := by
            intro h
            have hc := congrArg (swapPairList xs ys) h
            rw [swapPairList_involutive hsub_nd hlen' u,
              swapPairList_eq_self hy_xs hy_nin] at hc
            exact huy hc
          simp only [h1, h2, ↓reduceIte, ih]

/-- `swapPairList xs ys` maps `xs` identically onto `ys`. -/
theorem swapPairList_map_left :
    ∀ {xs ys : List Nat}, (xs ++ ys).Nodup → xs.length = ys.length →
      xs.map (swapPairList xs ys) = ys
  | [], [], _, _ => rfl
  | [], _ :: _, _, hlen => by cases hlen
  | _ :: _, [], _, hlen => by cases hlen
  | x :: xs, y :: ys, hnd, hlen => by
      have hlen' : xs.length = ys.length := by simp at hlen; omega
      have hnd' : ((x :: xs) ++ (y :: ys)).Nodup := hnd
      rw [List.cons_append, List.nodup_cons] at hnd'
      have hdisj := List.nodup_append.mp hnd'.2
      have hsub_nd : (xs ++ ys).Nodup := List.nodup_append.mpr
        ⟨hdisj.1, (List.nodup_cons.mp hdisj.2.1).2, fun a ha b hb =>
          hdisj.2.2 a ha b (List.mem_cons_of_mem y hb)⟩
      have htail : xs.map (swapPairList (x :: xs) (y :: ys)) = ys := by
        calc xs.map (swapPairList (x :: xs) (y :: ys))
            = xs.map (swapPairList xs ys) := List.map_congr_left fun z hz => by
                have hzx : z ≠ x := fun h => hnd'.1 (h ▸ List.mem_append_left _ hz)
                have hzy : z ≠ y := hdisj.2.2 z hz y List.mem_cons_self
                simp [swapPairList, hzx, hzy]
          _ = ys := swapPairList_map_left hsub_nd hlen'
      have hhead : swapPairList (x :: xs) (y :: ys) x = y := by simp [swapPairList]
      rw [List.map_cons, hhead, htail]

/-- `swapPairList xs ys` maps `ys` identically onto `xs`. -/
theorem swapPairList_map_right {xs ys : List Nat} (hnd : (xs ++ ys).Nodup)
    (hlen : xs.length = ys.length) :
    ys.map (swapPairList xs ys) = xs := by
  have hmap := swapPairList_map_left hnd hlen
  have hcomp : swapPairList xs ys ∘ swapPairList xs ys = id :=
    funext (swapPairList_involutive hnd hlen)
  exact (congrArg (·.map (swapPairList xs ys)) hmap.symm).trans
    (by rw [List.map_map, hcomp, List.map_id])

/-- `swapPairList xs ys` stays inside `[n]` whenever `xs ⊆ [n]` and `ys ⊆ [n]`. -/
theorem swapPairList_lt {n : Nat} :
    ∀ {xs ys : List Nat} {u : Nat}, (∀ x ∈ xs, x < n) → (∀ y ∈ ys, y < n) → u < n →
      swapPairList xs ys u < n
  | [], _, _, _, _, hu => hu
  | _ :: _, [], _, _, _, hu => hu
  | x :: xs, y :: ys, u, hxs, hys, hu => by
      simp only [swapPairList]; split_ifs
      · exact hys y List.mem_cons_self
      · exact hxs x List.mem_cons_self
      · exact swapPairList_lt (fun a ha => hxs a (List.mem_cons_of_mem x ha))
          (fun b hb => hys b (List.mem_cons_of_mem y hb)) hu

/-- Flattening `L.map (·.map f)` equals `(L.flatten).map f`. -/
theorem flatten_map_map {α β : Type} (f : α → β) :
    ∀ L : List (List α), (L.map (·.map f)).flatten = L.flatten.map f
  | [] => rfl
  | B :: Bs => by simp only [List.map_cons, List.flatten_cons, List.map_append, flatten_map_map f Bs]

/-- Reindex an entire `OrderRestr n p q` along any bijection `φ : Nat → Nat` on `[n]`,
re-sorting `smallBlocks` canonically by `listMinNat`. -/
def mapOrderRestr {n p q : Nat} (ρ : OrderRestr n p q) (φ : Nat → Nat)
    (hinj : ∀ u v, φ u = φ v → u = v)
    (hin : ∀ u < n, φ u < n)
    (hsurj : ∀ u < n, ∃ v < n, φ v = u) : OrderRestr n p q where
  bigBlock := ρ.bigBlock.map φ
  smallBlocks := sortBlocksByMinNat (ρ.smallBlocks.map (·.map φ))
  q_pos := ρ.q_pos
  m_pos := ρ.m_pos
  q_dvd_p := ρ.q_dvd_p
  m_lt_big := ρ.m_lt_big
  big_len := by simp [ρ.big_len]
  small_len := by
    rw [(sortBlocksByMinNat_perm _).length_eq, List.length_map, ρ.small_len]
  small_lens B hB := by
    have hB' := (sortBlocksByMinNat_perm _).mem_iff.mp hB
    rcases List.mem_map.mp hB' with ⟨B₀, hB₀, rfl⟩
    simp [ρ.small_lens B₀ hB₀]
  small_sorted := by
    apply sortBlocksByMinNat_sorted
    have hnd_orig : (ρ.bigBlock :: ρ.smallBlocks).flatten.Nodup := ρ.nodup
    have hflat_map : ((ρ.smallBlocks.map (·.map φ)).flatten).Nodup := by
      rw [flatten_map_map]
      rw [List.flatten_cons, List.nodup_append] at hnd_orig
      exact hnd_orig.2.1.map hinj
    have hne : ∀ B ∈ ρ.smallBlocks.map (·.map φ), B ≠ [] := by
      intro B hB; rcases List.mem_map.mp hB with ⟨B₀, hB₀, rfl⟩
      simp [ρ.block_ne_nil (List.mem_cons_of_mem _ hB₀)]
    have hdisj : ∀ L : List (List Nat), L.flatten.Nodup → (∀ B ∈ L, B ≠ []) →
        (L.map listMinNat).Nodup := by
      intro L hnd hnel; induction L with
      | nil => simp
      | cons B Bs ih =>
          simp only [List.flatten_cons, List.nodup_append] at hnd
          refine List.nodup_cons.mpr ⟨fun hmem => ?_,
            ih hnd.2.1 (fun C hC => hnel C (List.mem_cons_of_mem B hC))⟩
          rcases List.mem_map.mp hmem with ⟨C, hC, heq⟩
          exact hnd.2.2 _ (listMinNat_mem (hnel B List.mem_cons_self)) _
            (List.mem_flatten.mpr ⟨C, hC, listMinNat_mem (hnel C (List.mem_cons_of_mem B hC))⟩)
            heq.symm
    exact hdisj _ hflat_map hne
  nodup := by
    have hp := (sortBlocksByMinNat_perm (ρ.smallBlocks.map (·.map φ))).flatten
    have hflat_perm : ((ρ.bigBlock.map φ) :: sortBlocksByMinNat (ρ.smallBlocks.map (·.map φ))).flatten.Perm
        ((ρ.bigBlock :: ρ.smallBlocks).flatten.map φ) := by
      simp only [List.flatten_cons, List.map_append]
      rw [← flatten_map_map φ ρ.smallBlocks]
      exact List.Perm.append (List.Perm.refl _) hp
    exact (hflat_perm.nodup_iff).mpr (ρ.nodup.map hinj)
  inRange x hx := by
    simp only [List.flatten_cons, List.mem_append, List.mem_flatten] at hx
    rcases hx with hbig | ⟨B, hB, hxB⟩
    · rcases List.mem_map.mp hbig with ⟨u, hu, rfl⟩
      exact hin u (ρ.inRange u (by simp [List.flatten_cons, List.mem_append, hu]))
    · have hB' := (sortBlocksByMinNat_perm _).mem_iff.mp hB
      rcases List.mem_map.mp hB' with ⟨B₀, hB₀, rfl⟩
      rcases List.mem_map.mp hxB with ⟨u, hu, rfl⟩
      exact hin u (ρ.inRange u (by simp [List.flatten_cons, List.mem_append]; right; exact ⟨B₀, hB₀, hu⟩))
  complete x hx := by
    obtain ⟨v, hv, rfl⟩ := hsurj x hx
    have hmv := ρ.complete v hv
    simp only [List.flatten_cons, List.mem_append, List.mem_flatten] at hmv ⊢
    rcases hmv with hbig | ⟨B₀, hB₀, hvB₀⟩
    · exact Or.inl (List.mem_map.mpr ⟨v, hbig, rfl⟩)
    · right
      refine ⟨B₀.map φ, (sortBlocksByMinNat_perm _).mem_iff.mpr (List.mem_map.mpr ⟨B₀, hB₀, rfl⟩),
        List.mem_map.mpr ⟨v, hvB₀, rfl⟩⟩

/-- If `φ` is an involution on `Nat`, then `mapOrderRestr` applied twice returns `ρ` identically. -/
theorem mapOrderRestr_involutive {n p q : Nat} (ρ : OrderRestr n p q) (φ : Nat → Nat)
    (hinv : ∀ u, φ (φ u) = u)
    (hinj1 : ∀ u v, φ u = φ v → u = v) (hin1 : ∀ u < n, φ u < n)
    (hsurj1 : ∀ u < n, ∃ v < n, φ v = u)
    (hinj2 : ∀ u v, φ u = φ v → u = v) (hin2 : ∀ u < n, φ u < n)
    (hsurj2 : ∀ u < n, ∃ v < n, φ v = u) :
    mapOrderRestr (mapOrderRestr ρ φ hinj1 hin1 hsurj1) φ hinj2 hin2 hsurj2 = ρ := by
  have hcomp : φ ∘ φ = id := funext hinv
  apply OrderRestr.ext
  · simp [mapOrderRestr, List.map_map, hcomp]
  · dsimp only [mapOrderRestr]
    have hperm1 : ((sortBlocksByMinNat (ρ.smallBlocks.map (·.map φ))).map (·.map φ)).Perm ρ.smallBlocks := by
      have hp1 := (sortBlocksByMinNat_perm (ρ.smallBlocks.map (·.map φ))).map (fun B => B.map φ)
      have hmap : ((ρ.smallBlocks.map (·.map φ)).map (·.map φ)) = ρ.smallBlocks := by
        rw [List.map_map]
        conv_rhs => rw [← List.map_id ρ.smallBlocks]
        apply List.map_congr_left; intro B _
        dsimp only [Function.comp_def]
        rw [List.map_map, hcomp, List.map_id]; rfl
      rw [hmap] at hp1
      exact hp1
    have hperm2 := (sortBlocksByMinNat_perm _).trans hperm1
    have hnd_min : ((sortBlocksByMinNat (ρ.smallBlocks.map (·.map φ))).map (·.map φ)).map listMinNat |>.Nodup :=
      (hperm1.map listMinNat).nodup_iff.mpr (List.nodup_cons.mp ρ.allBlocks_min_nodup).2
    exact sorted_blocks_unique_of_perm hperm2 (sortBlocksByMinNat_sorted hnd_min) ρ.small_sorted

/-- Reindexing `ord : TotalOrderList n` by an involution `φ` on `[n]`. -/
def mapTotalOrder {n : Nat} (ord : TotalOrderList n) (φ : Nat → Nat)
    (hinj : ∀ u v, φ u = φ v → u = v)
    (hin : ∀ u < n, φ u < n)
    (hsurj : ∀ u < n, ∃ v < n, φ v = u) : TotalOrderList n where
  elems := ord.elems.map φ
  nodup := ord.nodup.map hinj
  inRange x hx := by
    rcases List.mem_map.mp hx with ⟨u, hu, rfl⟩
    exact hin u (ord.inRange u hu)
  complete x hx := by
    obtain ⟨v, hv, rfl⟩ := hsurj x hx
    exact List.mem_map.mpr ⟨v, ord.complete v hv, rfl⟩

/-- `mapOrderRestr` preserves compatibility with `mapTotalOrder` (via permutation `σ.map (·.map φ)`). -/
theorem mapOrderRestr_compatible {n p q : Nat} {ρ : OrderRestr n p q} {ord : TotalOrderList n}
    (hρ : ρ.CompatibleOrder ord) (φ : Nat → Nat)
    (hinj : ∀ u v, φ u = φ v → u = v) (hin : ∀ u < n, φ u < n)
    (hsurj : ∀ u < n, ∃ v < n, φ v = u) :
    (mapOrderRestr ρ φ hinj hin hsurj).CompatibleOrder (mapTotalOrder ord φ hinj hin hsurj) := by
  obtain ⟨σ, hσ, hord⟩ := hρ
  refine ⟨σ.map (·.map φ), (hσ.map (·.map φ)).trans (sortBlocksByMinNat_perm _).symm, ?_⟩
  simp only [mapTotalOrder, mapOrderRestr, hord, List.map_append]
  rw [flatten_map_map]

/-- If `φ` fixes every element of `π.elems`, then `mapTotalOrder ord φ` preserves `π.CompatibleOrder`. -/
theorem mapTotalOrder_compatible_frame {n : Nat} {π : Frame n} {ord : TotalOrderList n}
    (hπ : π.CompatibleOrder ord) (φ : Nat → Nat)
    (hinj : ∀ u v, φ u = φ v → u = v) (hin : ∀ u < n, φ u < n)
    (hsurj : ∀ u < n, ∃ v < n, φ v = u)
    (hfix : ∀ u ∈ π.elems, φ u = u) :
    π.CompatibleOrder (mapTotalOrder ord φ hinj hin hsurj) := by
  refine ⟨?_, ?_, ?_⟩
  · have hsub := hπ.1.map φ
    have heq : π.elems.map φ = π.elems := by
      conv_rhs => rw [← List.map_id π.elems]
      exact List.map_congr_left hfix
    simpa [mapTotalOrder, heq] using hsub
  · intro C hC
    obtain ⟨pre, suf, hord⟩ := hπ.2.1 C hC
    refine ⟨pre.map φ, suf.map φ, ?_⟩
    have hCeq : C.map φ = C := by
      conv_rhs => rw [← List.map_id C]
      exact List.map_congr_left (fun u hu => hfix u (List.mem_flatten.mpr ⟨C, hC, hu⟩))
    simp only [mapTotalOrder, hord, List.map_append, hCeq]
  · intro m₀ hm₀
    have hm := hπ.2.2 m₀ hm₀
    cases he : ord.elems with
    | nil => rw [he] at hm; cases hm
    | cons a as =>
        simp only [he, List.head?_cons, Option.some.injEq] at hm
        have hma : φ a = m₀ := hm ▸ hfix m₀ (π.fixedMin_mem m₀ hm₀)
        simp [mapTotalOrder, he, hma]

/-- Look up the `0`-based index of block `B` inside `L` (returns `0` if absent). -/
def blockIndexIn (B : List Nat) (L : List (List Nat)) : Nat :=
  L.findIdx (fun C => decide (C = B))

/-- If `L.Nodup` and `B ∈ L`, then `L[blockIndexIn B L]? = some B` and `blockIndexIn B L < L.length`. -/
theorem getElem?_blockIndexIn {L : List (List Nat)} {B : List Nat} (hB : B ∈ L) :
    blockIndexIn B L < L.length ∧ L[blockIndexIn B L]? = some B := by
  have hlt : blockIndexIn B L < L.length := by
    rw [blockIndexIn, List.findIdx_lt_length]
    exact ⟨B, hB, decide_eq_true rfl⟩
  have hget : decide (L[blockIndexIn B L]'hlt = B) = true := List.findIdx_getElem (w := hlt)
  exact ⟨hlt, (List.getElem?_eq_getElem hlt).trans (congrArg some (of_decide_eq_true hget))⟩

/-! ## Section 2: Filtering Restrictions & Claim 1 Injection (`AT13_OP` p. 12) -/

/-- Canonical duplicate-free list of all restrictions in `R(n, p, q)` compatible with frame `π`. -/
noncomputable def restrCompatList {n p q : Nat} (π : Frame n) : List (OrderRestr n p q) :=
  (allOrderRestr n p q).filter fun ρ =>
    @decide (RestrCompatFrame ρ π) (Classical.propDecidable _)

/-- Membership characterization for `restrCompatList π`. -/
theorem mem_restrCompatList {n p q : Nat} {π : Frame n} {ρ : OrderRestr n p q} :
    ρ ∈ restrCompatList π ↔ RestrCompatFrame ρ π := by
  simp only [restrCompatList, List.mem_filter, (allOrderRestr_spec n p q).2 ρ, true_and,
    @decide_eq_true_eq _ (Classical.propDecidable _)]

/-- `restrCompatList π` is duplicate-free. -/
theorem nodup_restrCompatList {n p q : Nat} (π : Frame n) : (restrCompatList (n := n) (p := p) (q := q) π).Nodup :=
  (allOrderRestr_spec n p q).1.filter _

/-- Subset `A ∩ B` of restrictions compatible with `π` where `x` lies in a small block (`x ∉ B₀`). -/
noncomputable def claim1SmallList {n p q : Nat} (π : Frame n) (x : Nat) : List (OrderRestr n p q) :=
  (restrCompatList π).filter fun ρ => !decide (x ∈ ρ.bigBlock)

/-- Membership characterization for `claim1SmallList π x`. -/
theorem mem_claim1SmallList {n p q : Nat} {π : Frame n} {x : Nat} {ρ : OrderRestr n p q} :
    ρ ∈ claim1SmallList π x ↔ RestrCompatFrame ρ π ∧ x ∉ ρ.bigBlock := by
  simp only [claim1SmallList, List.mem_filter, mem_restrCompatList, Bool.not_eq_true',
    decide_eq_false_iff_not]

/-- At an ordering query `v = (π, x?)`, `∑_{ρ ∈ A} C(v, ρ) ≤ |A| + |A ∩ B| · (π.size + 1)`. -/
theorem claim1_sum_children_le {n p q : Nat} (π : Frame n) (x : Nat)
    (ch : Fin (π.numChains + 1) → FrameDT n)
    (hch : ∀ i, ∃ (hx : x < n) (hn : x ∉ π.elems), (ch i).rootFrame = π.insertSingleton x hx hn i.val) :
    ((restrCompatList (n := n) (p := p) (q := q) π).map
      (fun ρ => (FrameDT.orderQuery π x ch).survivingChildCount ρ)).sum ≤
      (restrCompatList (n := n) (p := p) (q := q) π).length +
      (claim1SmallList (n := n) (p := p) (q := q) π x).length * (π.size + 1) := by
  have hgen : ∀ L : List (OrderRestr n p q),
      (L.map (fun ρ => (FrameDT.orderQuery π x ch).survivingChildCount ρ)).sum ≤
        L.length + (L.filter (fun ρ => !decide (x ∈ ρ.bigBlock))).length * (π.size + 1) := by
    intro L; induction L with
    | nil => simp
    | cons ρ Ls ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons]
        have hsmall_le : (FrameDT.orderQuery π x ch).survivingChildCount ρ ≤ π.size + 1 :=
          ordering_query_children_le ρ π x ch
        by_cases hx_big : x ∈ ρ.bigBlock
        · have hx' := hch ⟨0, Nat.zero_lt_succ _⟩
          have h1 : (FrameDT.orderQuery π x ch).survivingChildCount ρ ≤ 1 :=
            ordering_query_bigBlock_unique_child ρ π x hx'.1 hx'.2.1 hx_big ch
              (fun i => (hch i).2.2)
          simp only [hx_big, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          omega
        · simp only [hx_big, decide_false, Bool.not_false, ↓reduceIte, List.length_cons,
            Nat.succ_mul]
          omega
  exact hgen (restrCompatList π)

/-- Removing elements of `S` from a duplicate-free list `L` removes at most `S.length` items. -/
theorem length_filter_notin_ge {α : Type} [DecidableEq α] :
    ∀ {L : List α} (_hnd : L.Nodup) (S : List α),
      L.length ≤ (L.filter (fun u => !decide (u ∈ S))).length + S.length
  | [], _, _ => by simp
  | a :: as, hnd, S => by
      obtain ⟨ha_nin, has_nd⟩ := List.nodup_cons.mp hnd
      by_cases haS : a ∈ S
      · obtain ⟨s1, s2, hs⟩ := List.append_of_mem haS
        have has_nin : ∀ x ∈ as, (x ∈ s1 ++ s2 ↔ x ∈ S) := fun x hx => by
          rw [hs]; simp only [List.mem_append, List.mem_cons]
          constructor
          · rintro (h1 | h2); exact Or.inl h1; exact Or.inr (Or.inr h2)
          · rintro (h1 | rfl | h2); exact Or.inl h1; exact absurd hx ha_nin; exact Or.inr h2
        have hflt : as.filter (fun u => !decide (u ∈ S)) =
            as.filter (fun u => !decide (u ∈ s1 ++ s2)) := by
          apply List.filter_congr; intro u hu; simp [has_nin u hu]
        have ih := length_filter_notin_ge has_nd (s1 ++ s2)
        have hlen : (s1 ++ s2).length + 1 = S.length := by rw [hs]; simp; omega
        simp only [List.length_cons, List.filter_cons, haS, decide_true, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte]
        rw [hflt]; omega
      · have ih := length_filter_notin_ge has_nd S
        simp only [List.length_cons, List.filter_cons, haS, decide_false, Bool.not_false,
          ↓reduceIte]
        omega

/-- Under `π.size ≤ d`, every `ρ : OrderRestr n p q` has `n - p - d ≤ (ρ.bigBlock.filter (· ∉ π.elems)).length`. -/
theorem bigBlock_unqueried_length_ge {n p q d : Nat} (ρ : OrderRestr n p q) (π : Frame n)
    (hd : π.size ≤ d) :
    n - p - d ≤ (ρ.bigBlock.filter fun u => !decide (u ∈ π.elems)).length := by
  have hnd : ρ.bigBlock.Nodup := by
    have h := ρ.nodup; rw [List.flatten_cons] at h; exact (List.nodup_append.mp h).1
  have hge := length_filter_notin_ge hnd π.elems
  have hb := ρ.big_len
  have hs : π.elems.length ≤ d := hd
  omega

/-- Canonical `claim1Forward` output preserving the small-block index `k < m` when `x ∉ ρ.bigBlock`. -/
def claim1ForwardSmall {n p q d : Nat} (π : Frame n) (x : Nat) (hx : x < n)
    (hd : π.size ≤ d) (ρ : OrderRestr n p q) (hnb : x ∉ ρ.bigBlock) (j : Fin (n - p - d)) :
    OrderRestr n p q × Fin (q + 1) × Fin (p / q) :=
  let bigFree := ρ.bigBlock.filter (fun u => !decide (u ∈ π.elems))
  let a := bigFree[j.val]'(lt_of_lt_of_le j.isLt (bigBlock_unqueried_length_ge ρ π hd))
  let ha_big : a ∈ ρ.bigBlock := (List.mem_filter.mp (List.getElem_mem _)).1
  let ha_n : a < n := ρ.inRange a (by simp [List.flatten_cons, List.mem_append, ha_big])
  let ρ' := mapOrderRestr ρ (swapNat x a) (swapNat_inj x a)
    (fun _ hu => swapNat_lt hx ha_n hu)
    (fun u hu => ⟨swapNat x a u, swapNat_lt hx ha_n hu, swapNat_involutive x a u⟩)
  let B' := (ρ.blockOf x).map (swapNat x a)
  let b_nat := blockIndexIn B' ρ'.allBlocksSorted
  have hb : b_nat < q + 1 := by
    have hB_mem := (ρ.blockOf_spec hx).2.1
    have hB'_in : B' ∈ ρ'.bigBlock :: ρ'.smallBlocks := by
      dsimp only [ρ', mapOrderRestr]
      rw [List.mem_cons]
      rcases List.mem_cons.mp hB_mem with h1 | h2
      · exact Or.inl (congrArg (·.map (swapNat x a)) h1)
      · exact Or.inr ((sortBlocksByMinNat_perm _).mem_iff.mpr (List.mem_map.mpr ⟨_, h2, rfl⟩))
    have hB'_sorted : B' ∈ ρ'.allBlocksSorted := (ρ'.allBlocksSorted_spec.2.2).mem_iff.mpr hB'_in
    have hlt := (getElem?_blockIndexIn hB'_sorted).1
    rwa [ρ'.allBlocksSorted_spec.1] at hlt
  have hk_pos_ex : (listPos? a B').getD 0 < p / q := by
    have hxB := (ρ.blockOf_spec hx).1
    have haB' : a ∈ B' := List.mem_map.mpr ⟨x, hxB, by simp [swapNat]⟩
    obtain ⟨k, hk_pos⟩ := (listPos?_isSome_iff B' a).mpr haB'
    have hk_lt := (listPos?_eq_some hk_pos).1
    have hsmall : ρ.blockOf x ∈ ρ.smallBlocks :=
      (List.mem_cons.mp (ρ.blockOf_spec hx).2.1).resolve_left (fun h => hnb (h ▸ hxB))
    have hlen : B'.length = p / q := by simp [B', ρ.small_lens _ hsmall]
    simp only [hk_pos, Option.getD_some]; omega
  (ρ', ⟨b_nat, hb⟩, ⟨(listPos? a B').getD 0, hk_pos_ex⟩)

/-- Forward Claim 1 injection `F(ρ, j) = (ρ', b, k)` (`AT13_OP` p. 12, `[AT13-E1]`):
- picks `a` as the `j`-th vertex in `ρ.bigBlock.filter (· ∉ π.elems)`;
- builds `ρ'` by swapping `x ↔ a` and re-sorting `smallBlocks`;
- sets `b` to the rank of the modified small block `(ρ.blockOf x).map (swapNat x a)` inside
  `ρ'.allBlocksSorted` (`[q + 1]`), and `k` to the position of `a` inside that block (`[m]`). -/
def claim1Forward {n p q d : Nat} (π : Frame n) (x : Nat) (hx : x < n)
    (hd : π.size ≤ d) (ρ : OrderRestr n p q) (j : Fin (n - p - d)) :
    OrderRestr n p q × Fin (q + 1) × Fin (p / q) :=
  let bigFree := ρ.bigBlock.filter (fun u => !decide (u ∈ π.elems))
  let a := bigFree[j.val]'(lt_of_lt_of_le j.isLt (bigBlock_unqueried_length_ge ρ π hd))
  let ha_big : a ∈ ρ.bigBlock := (List.mem_filter.mp (List.getElem_mem _)).1
  let ha_n : a < n := ρ.inRange a (by simp [List.flatten_cons, List.mem_append, ha_big])
  let ρ' := mapOrderRestr ρ (swapNat x a) (swapNat_inj x a)
    (fun _ hu => swapNat_lt hx ha_n hu)
    (fun u hu => ⟨swapNat x a u, swapNat_lt hx ha_n hu, swapNat_involutive x a u⟩)
  let B' := (ρ.blockOf x).map (swapNat x a)
  let b_nat := blockIndexIn B' ρ'.allBlocksSorted
  let hb : b_nat < q + 1 := by
    have hB_mem := (ρ.blockOf_spec hx).2.1
    have hB'_in : B' ∈ ρ'.bigBlock :: ρ'.smallBlocks := by
      dsimp only [ρ', mapOrderRestr]
      rw [List.mem_cons]
      rcases List.mem_cons.mp hB_mem with h1 | h2
      · exact Or.inl (congrArg (·.map (swapNat x a)) h1)
      · exact Or.inr ((sortBlocksByMinNat_perm _).mem_iff.mpr (List.mem_map.mpr ⟨_, h2, rfl⟩))
    have hB'_sorted : B' ∈ ρ'.allBlocksSorted := (ρ'.allBlocksSorted_spec.2.2).mem_iff.mpr hB'_in
    have hlt := (getElem?_blockIndexIn hB'_sorted).1
    rwa [ρ'.allBlocksSorted_spec.1] at hlt
  if hnb : x ∈ ρ.bigBlock then (ρ', ⟨b_nat, hb⟩, ⟨0, ρ.m_pos⟩)
  else
    claim1ForwardSmall π x hx hd ρ hnb j

/-- Explicit inverse `G₁⁻¹(ρ', b, k)` recovering `(ρ, j)` from filtered `ρ'.bigBlock.filter (· ∉ π.elems)`. -/
def claim1Inverse {n p q d : Nat} (π : Frame n) (x : Nat) (hx : x < n)
    (out : OrderRestr n p q × Fin (q + 1) × Fin (p / q)) :
    Option (OrderRestr n p q × Fin (n - p - d)) :=
  let ρ' := out.1
  let b := out.2.1
  let k := out.2.2
  match ρ'.allBlocksSorted[b.val]? with
  | none => none
  | some B_b =>
      match B_b[k.val]? with
      | none => none
      | some a =>
          if ha : a < n then
            let bigFree' := ρ'.bigBlock.filter (fun u => !decide (u ∈ π.elems))
            match listPos? x bigFree' with
            | none => none
            | some j_val =>
                if hj : j_val < n - p - d then
                  let ρ := mapOrderRestr ρ' (swapNat x a) (swapNat_inj x a)
                    (fun _ hu => swapNat_lt hx ha hu)
                    (fun u hu => ⟨swapNat x a u, swapNat_lt hx ha hu, swapNat_involutive x a u⟩)
                  some (ρ, ⟨j_val, hj⟩)
                else none
          else none

/-- `claim1ForwardSmall` maps `claim1SmallList π x` into `restrCompatList π`. -/
theorem claim1ForwardSmall_compat {n p q d : Nat} (π : Frame n) (x : Nat) (hx : x < n)
    (hn : x ∉ π.elems) (hd : π.size ≤ d) {ρ : OrderRestr n p q} (hρ : RestrCompatFrame ρ π)
    (hnb : x ∉ ρ.bigBlock) (j : Fin (n - p - d)) :
    RestrCompatFrame (claim1ForwardSmall π x hx hd ρ hnb j).1 π := by
  obtain ⟨ord, hρ_ord, hπ_ord⟩ := hρ
  let bigFree := ρ.bigBlock.filter (fun u => !decide (u ∈ π.elems))
  let a := bigFree[j.val]'(lt_of_lt_of_le j.isLt (bigBlock_unqueried_length_ge ρ π hd))
  have ha_mem := List.getElem_mem (lt_of_lt_of_le j.isLt (bigBlock_unqueried_length_ge ρ π hd))
  have ha_big : a ∈ ρ.bigBlock := (List.mem_filter.mp ha_mem).1
  have ha_nin : a ∉ π.elems := by
    have h := (List.mem_filter.mp ha_mem).2
    simpa [Bool.not_eq_true', decide_eq_false_iff_not] using h
  have ha_n : a < n := ρ.inRange a (by simp [List.flatten_cons, List.mem_append, ha_big])
  let φ := swapNat x a
  refine ⟨mapTotalOrder ord φ (swapNat_inj x a) (fun _ hu => swapNat_lt hx ha_n hu)
      (fun u hu => ⟨φ u, swapNat_lt hx ha_n hu, swapNat_involutive x a u⟩),
    mapOrderRestr_compatible hρ_ord φ _ _ _,
    mapTotalOrder_compatible_frame hπ_ord φ _ _ _ fun u hu => ?_⟩
  exact swapNat_eq_self (fun heq => hn (heq ▸ hu)) (fun heq => ha_nin (heq ▸ hu))

/-- Exact left-inverse recovery `claim1Inverse π x (claim1ForwardSmall ...) = some (ρ, j)`. -/
theorem claim1_left_inverse {n p q d : Nat} (π : Frame n) (x : Nat) (hx : x < n) (hn : x ∉ π.elems)
    (hd : π.size ≤ d) (ρ : OrderRestr n p q) (hnb : x ∉ ρ.bigBlock) (j : Fin (n - p - d)) :
    claim1Inverse (d := d) π x hx (claim1ForwardSmall π x hx hd ρ hnb j) = some (ρ, j) := by
  dsimp only [claim1ForwardSmall, claim1Inverse]
  set bigFree := ρ.bigBlock.filter (fun u => !decide (u ∈ π.elems))
  have hlen_bf : n - p - d ≤ bigFree.length := bigBlock_unqueried_length_ge ρ π hd
  set a := bigFree[j.val]'(lt_of_lt_of_le j.isLt hlen_bf)
  have ha_mem : a ∈ bigFree := List.getElem_mem _
  have ha_big : a ∈ ρ.bigBlock := (List.mem_filter.mp ha_mem).1
  have ha_nin : a ∉ π.elems := by
    have h := (List.mem_filter.mp ha_mem).2
    simpa [Bool.not_eq_true', decide_eq_false_iff_not] using h
  have ha_n : a < n := ρ.inRange a (by simp [List.flatten_cons, List.mem_append, ha_big])
  let φ := swapNat x a
  set ρ' := mapOrderRestr ρ φ (swapNat_inj x a) (fun _ hu => swapNat_lt hx ha_n hu)
    (fun u hu => ⟨φ u, swapNat_lt hx ha_n hu, swapNat_involutive x a u⟩)
  set B' := (ρ.blockOf x).map φ
  have hB_mem := (ρ.blockOf_spec hx).2.1
  have hB'_in : B' ∈ ρ'.bigBlock :: ρ'.smallBlocks := by
    simp only [List.mem_cons, ρ', mapOrderRestr]
    rcases List.mem_cons.mp hB_mem with h1 | h2
    · exact Or.inl (congrArg (·.map φ) h1)
    · exact Or.inr ((sortBlocksByMinNat_perm _).mem_iff.mpr (List.mem_map.mpr ⟨_, h2, rfl⟩))
  have hB'_sorted : B' ∈ ρ'.allBlocksSorted := (ρ'.allBlocksSorted_spec.2.2).mem_iff.mpr hB'_in
  have hget_b : ρ'.allBlocksSorted[blockIndexIn B' ρ'.allBlocksSorted]? = some B' :=
    (getElem?_blockIndexIn hB'_sorted).2
  have hxB : x ∈ ρ.blockOf x := (ρ.blockOf_spec hx).1
  have hsmall : ρ.blockOf x ∈ ρ.smallBlocks :=
    (List.mem_cons.mp hB_mem).resolve_left (fun h => hnb (h ▸ hxB))
  have haB' : a ∈ B' := List.mem_map.mpr ⟨x, hxB, by simp [φ, swapNat]⟩
  obtain ⟨k_val, hk_pos⟩ := (listPos?_isSome_iff B' a).mpr haB'
  have hk_lt := (listPos?_eq_some hk_pos).1
  have hk_eq := (listPos?_eq_some hk_pos).2
  have hget_k : B'[k_val]? = some a := (List.getElem?_eq_getElem hk_lt).trans (congrArg some hk_eq)
  have hk_val_eq : (listPos? a B').getD 0 = k_val := by simp [hk_pos]
  have hbigFree'_eq : ρ'.bigBlock.filter (fun u => !decide (u ∈ π.elems)) = bigFree.map φ := by
    dsimp only [ρ', mapOrderRestr, bigFree]
    apply filter_map_of_iff
    intro u hu
    by_cases hua : u = a
    · subst hua
      have hax : a ≠ x := fun h => hnb (h ▸ ha_big)
      simp only [φ, swapNat, hax, ↓reduceIte, hn, decide_false, Bool.not_false, ha_nin]
    · have hux : u ≠ x := fun h => hnb (h ▸ hu)
      simp [φ, swapNat_eq_self hux hua]
  have hbf_nd : bigFree.Nodup := by
    have h := ρ.nodup; rw [List.flatten_cons] at h
    exact (List.nodup_append.mp h).1.filter _
  have hpos_x : listPos? x (ρ'.bigBlock.filter fun u => !decide (u ∈ π.elems)) = some j.val := by
    rw [hbigFree'_eq]
    have hx_eq : x = φ a := by
      have hax : a ≠ x := fun h => hnb (h ▸ ha_big)
      simp [φ, swapNat, hax]
    rw [hx_eq, listPos?_map_inj (swapNat_inj x a)]
    change listPos? bigFree[j.val] bigFree = some j.val
    exact listPos?_getElem hbf_nd (lt_of_lt_of_le j.isLt hlen_bf)
  rw [hget_b]; dsimp only
  rw [hk_val_eq, hget_k]; dsimp only
  simp only [ha_n, ↓reduceDIte, hpos_x, j.isLt]
  exact congrArg some (Prod.ext (mapOrderRestr_involutive ρ φ (swapNat_involutive x a)
    (swapNat_inj x a) (fun _ hu => swapNat_lt hx ha_n hu)
    (fun u hu => ⟨φ u, swapNat_lt hx ha_n hu, swapNat_involutive x a u⟩)
    (swapNat_inj x a) (fun _ hu => swapNat_lt hx ha_n hu)
    (fun u hu => ⟨φ u, swapNat_lt hx ha_n hu, swapNat_involutive x a u⟩)) rfl)

/-- `claim1ForwardSmall` is injective on `claim1SmallList π x × Fin (n - p - d)`. -/
theorem claim1ForwardSmall_inj {n p q d : Nat} (π : Frame n) (x : Nat) (hx : x < n)
    (hn : x ∉ π.elems) (hd : π.size ≤ d) :
    ∀ (p₁ p₂ : { ρ : OrderRestr n p q // x ∉ ρ.bigBlock } × Fin (n - p - d)),
      claim1ForwardSmall π x hx hd p₁.1.val p₁.1.property p₁.2 =
      claim1ForwardSmall π x hx hd p₂.1.val p₂.1.property p₂.2 → p₁ = p₂ := by
  rintro ⟨⟨ρ₁, h1⟩, j₁⟩ ⟨⟨ρ₂, h2⟩, j₂⟩ heq
  have hinv := congrArg (claim1Inverse (d := d) π x hx) heq
  rw [claim1_left_inverse π x hx hn hd ρ₁ h1 j₁,
    claim1_left_inverse π x hx hn hd ρ₂ h2 j₂] at hinv
  injection hinv with hp; injection hp with hρ hj; subst hρ; subst hj; rfl

/-- Cardinality inequality of **Claim 1 (`AT13_OP` p. 12)**:
`|A ∩ B| · (n - p - d) ≤ |A| · (q + 1) · m`. -/
theorem claim1_counting_bound {n p q d : Nat} (π : Frame n) (x : Nat) (hx : x < n)
    (hn : x ∉ π.elems) (hd : π.size ≤ d) :
    (claim1SmallList (n := n) (p := p) (q := q) π x).length * (n - p - d) ≤
      (restrCompatList (n := n) (p := p) (q := q) π).length * (q + 1) * (p / q) := by
  let A := restrCompatList (n := n) (p := p) (q := q) π
  let AB := claim1SmallList (n := n) (p := p) (q := q) π x
  let dom := AB.flatMap fun ρ => (List.finRange (n - p - d)).map fun j => (ρ, j)
  let cod := A.flatMap fun ρ' => (List.finRange (q + 1)).flatMap fun b =>
    (List.finRange (p / q)).map fun k => (ρ', b, k)
  have hdom_len : dom.length = AB.length * (n - p - d) := by
    have hgen : ∀ L : List (OrderRestr n p q),
        (L.flatMap fun ρ => (List.finRange (n - p - d)).map fun j => (ρ, j)).length =
          L.length * (n - p - d) := by
      intro L; induction L with
      | nil => simp
      | cons a as ih => simp [List.flatMap_cons, List.length_append, List.length_finRange, ih, Nat.succ_mul]; omega
    exact hgen AB
  have hcod_len : cod.length = A.length * (q + 1) * (p / q) := by
    have hinner : ∀ (ρ' : OrderRestr n p q),
        ((List.finRange (q + 1)).flatMap fun b =>
          (List.finRange (p / q)).map fun k => (ρ', b, k)).length = (q + 1) * (p / q) := by
      intro ρ'
      have hgen : ∀ L : List (Fin (q + 1)),
          (L.flatMap fun b => (List.finRange (p / q)).map fun k => (ρ', b, k)).length =
            L.length * (p / q) := by
        intro L; induction L with
        | nil => simp
        | cons b bs ih =>
            simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange,
              List.length_cons, ih]
            ring
      rw [hgen, List.length_finRange]
    have houter : ∀ L : List (OrderRestr n p q),
        (L.flatMap fun ρ' => (List.finRange (q + 1)).flatMap fun b =>
          (List.finRange (p / q)).map fun k => (ρ', b, k)).length = L.length * ((q + 1) * (p / q)) := by
      intro L; induction L with
      | nil => simp
      | cons a as ih => simp [List.flatMap_cons, List.length_append, hinner a, ih, Nat.succ_mul]; omega
    rw [houter A, Nat.mul_assoc]
  have hdom_nd : dom.Nodup := by
    have hgen : ∀ L : List (OrderRestr n p q), L.Nodup →
        (L.flatMap fun ρ => (List.finRange (n - p - d)).map fun j => (ρ, j)).Nodup := by
      intro L hL; induction L with
      | nil => simp
      | cons a as ih =>
          obtain ⟨ha_nin, has_nd⟩ := List.nodup_cons.mp hL
          simp only [List.flatMap_cons]
          refine List.nodup_append.mpr ⟨(List.nodup_finRange _).map (fun _ _ h => (Prod.mk.inj h).2),
            ih has_nd, fun u hu v hv heq => ?_⟩
          subst heq
          rcases List.mem_map.mp hu with ⟨_, _, rfl⟩
          rcases List.mem_flatMap.mp hv with ⟨b, hb, hbm⟩
          rcases List.mem_map.mp hbm with ⟨_, _, h2⟩
          injection h2 with hba _; exact ha_nin (hba ▸ hb)
    exact hgen AB ((nodup_restrCompatList π).filter _)
  let img := dom.pmap (fun pr h =>
      claim1ForwardSmall π x hx hd pr.1 (mem_claim1SmallList.mp (by
        rcases List.mem_flatMap.mp h with ⟨ρ, hρ, hjm⟩
        rcases List.mem_map.mp hjm with ⟨_, _, heq⟩
        have h1 : pr.1 = ρ := congrArg Prod.fst heq.symm
        exact h1 ▸ hρ)).2 pr.2)
    (fun _ h => h)
  have himg_len : img.length = dom.length := List.length_pmap
  have himg_nd : img.Nodup := by
    refine List.Nodup.pmap (fun a ha b hb heq => ?_) hdom_nd
    have ha1 := mem_claim1SmallList.mp (by
      rcases List.mem_flatMap.mp ha with ⟨ρ, hρ, hjm⟩
      rcases List.mem_map.mp hjm with ⟨_, _, he⟩
      have h1 : a.1 = ρ := congrArg Prod.fst he.symm
      exact h1 ▸ hρ)
    have hb1 := mem_claim1SmallList.mp (by
      rcases List.mem_flatMap.mp hb with ⟨ρ, hρ, hjm⟩
      rcases List.mem_map.mp hjm with ⟨_, _, he⟩
      have h1 : b.1 = ρ := congrArg Prod.fst he.symm
      exact h1 ▸ hρ)
    have hst := claim1ForwardSmall_inj π x hx hn hd (⟨a.1, ha1.2⟩, a.2) (⟨b.1, hb1.2⟩, b.2) heq
    injection hst with hf hs; exact Prod.ext (congrArg Subtype.val hf) hs
  have himg_sub : ∀ y ∈ img, y ∈ cod := by
    intro y hy
    rcases List.mem_pmap.mp hy with ⟨⟨ρ, j⟩, hmem, rfl⟩
    have hρ_AB : ρ ∈ AB := by
      rcases List.mem_flatMap.mp hmem with ⟨ρ₀, hρ₀, hjm⟩
      rcases List.mem_map.mp hjm with ⟨_, _, he⟩
      have h1 : ρ = ρ₀ := congrArg Prod.fst he.symm
      rw [h1]; exact hρ₀
    have hρ_mem := mem_claim1SmallList.mp hρ_AB
    have hcompat := mem_restrCompatList.mpr (claim1ForwardSmall_compat π x hx hn hd hρ_mem.1 hρ_mem.2 j)
    simp only [cod, List.mem_flatMap, List.mem_map]
    exact ⟨_, hcompat, _, List.mem_finRange _, _, List.mem_finRange _, rfl⟩
  have hle := (List.Nodup.subperm himg_nd himg_sub).length_le
  rw [himg_len, hdom_len, hcod_len] at hle
  exact hle

/-! ## Section 3: Claim 2 (`AT13_OP` p. 13, `[AT13-E2]`) & `m = 2, d = 3` Negative Control -/

/-- Subset `A ∩ C` of restrictions compatible with `π` where `x` is the `≺*`-minimum of its block in `ρ`. -/
noncomputable def claim2MinList {n p q : Nat} (π : Frame n) (x : Nat) : List (OrderRestr n p q) :=
  (restrCompatList π).filter fun ρ => decide (x = ρ.blockOrderMin x)

/-- Membership characterization for `claim2MinList π x`. -/
theorem mem_claim2MinList {n p q : Nat} {π : Frame n} {x : Nat} {ρ : OrderRestr n p q} :
    ρ ∈ claim2MinList π x ↔ RestrCompatFrame ρ π ∧ x = ρ.blockOrderMin x := by
  simp only [claim2MinList, List.mem_filter, mem_restrCompatList, decide_eq_true_eq]

/-- At a predecessor query `v = (π, h(x)?)`, `∑_{ρ ∈ A} C(v, ρ) ≤ |A| + |A ∩ C| · (q + 1)`. -/
theorem claim2_sum_children_le {n p q : Nat} (π : Frame n) (x : Nat)
    (onNew : Fin n → FrameDT n) (onExtra : FrameDT n)
    (hx : x ∈ π.elems) (hmin : π.isChainMin x = true)
    (hnew : ∀ z : Fin n, ∀ hz : z.val ∉ π.elems,
      (onNew z).rootFrame = π.prependToChain (π.chainIdx x) z.val z.isLt hz)
    (hextra : onExtra.rootFrame =
      (if π.chainIdx x = 0 then π.lockMin x hx else π.mergeWithPrev (π.chainIdx x))) :
    ((restrCompatList (n := n) (p := p) (q := q) π).map
      (fun ρ => (FrameDT.predQuery π x onNew onExtra).survivingChildCount ρ)).sum ≤
      (restrCompatList (n := n) (p := p) (q := q) π).length +
      (claim2MinList (n := n) (p := p) (q := q) π x).length * (q + 1) := by
  have hgen : ∀ L : List (OrderRestr n p q),
      (L.map (fun ρ => (FrameDT.predQuery π x onNew onExtra).survivingChildCount ρ)).sum ≤
        L.length + (L.filter (fun ρ => decide (x = ρ.blockOrderMin x))).length * (q + 1) := by
    intro L; induction L with
    | nil => simp
    | cons ρ Ls ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, List.filter_cons]
        have hbounds := predecessor_query_children_bounds ρ π x onNew onExtra hx hmin hnew hextra
        split_ifs with hc
        · simp only [List.length_cons, Nat.succ_mul]
          have h2 := hbounds.2
          omega
        · have hne_min : x ≠ ρ.blockOrderMin x := fun h => hc (decide_eq_true h)
          have h1 := hbounds.1 hne_min
          omega
  exact hgen (restrCompatList π)

/-- Pick the first small block of `ρ` disjoint from `π.elems` (`none` if none exists). -/
def firstDisjointSmallBlock {n p q : Nat} (ρ : OrderRestr n p q) (π : Frame n) : Option (List Nat) :=
  ρ.smallBlocks.find? fun B => B.all (fun u => !decide (u ∈ π.elems))

/-- Under `d < q` and `π.size ≤ d`, there always exists a small block of `ρ` disjoint from `π.elems`. -/
theorem firstDisjointSmallBlock_isSome {n p q d : Nat} (ρ : OrderRestr n p q) (π : Frame n)
    (hd : π.size ≤ d) (hdq : d < q) :
    ∃ B_i, firstDisjointSmallBlock ρ π = some B_i ∧
      B_i ∈ ρ.smallBlocks ∧ ∀ u ∈ B_i, u ∉ π.elems := by
  have hex : ∃ B ∈ ρ.smallBlocks, B.all (fun u => !decide (u ∈ π.elems)) = true := by
    by_contra hnone
    have hall : ∀ B ∈ ρ.smallBlocks, ∃ u ∈ B, u ∈ π.elems := fun B hB => by
      by_contra hnb
      exact hnone ⟨B, hB, List.all_eq_true.mpr fun u hu => by
        simp only [Bool.not_eq_true', decide_eq_false_iff_not]
        exact fun hm => hnb ⟨u, hu, hm⟩⟩
    have hdisj_small : ρ.smallBlocks.flatten.Nodup := by
      have h := ρ.nodup; rw [List.flatten_cons] at h; exact (List.nodup_append.mp h).2.1
    have hall_hit : ∀ L : List (List Nat), L.flatten.Nodup →
        (∀ B ∈ L, ∃ u ∈ B, u ∈ π.elems) →
        ∃ W : List Nat, W.Nodup ∧ W.length = L.length ∧
          (∀ w ∈ W, w ∈ L.flatten) ∧ (∀ w ∈ W, w ∈ π.elems) := by
      intro L hnd hexL; induction L with
      | nil => refine ⟨[], List.nodup_nil, rfl, (fun _ h => absurd h List.not_mem_nil),
          (fun _ h => absurd h List.not_mem_nil)⟩
      | cons B Bs ih =>
          rw [List.flatten_cons, List.nodup_append] at hnd
          obtain ⟨w, hwB, hwS⟩ := hexL B List.mem_cons_self
          obtain ⟨W, hWnd, hWlen, hWflat, hWS⟩ :=
            ih hnd.2.1 (fun C hC => hexL C (List.mem_cons_of_mem B hC))
          have hw_W : w ∉ W := fun hm => hnd.2.2 w hwB w (hWflat w hm) rfl
          refine ⟨w :: W, List.nodup_cons.mpr ⟨hw_W, hWnd⟩, by simp [hWlen], fun z hz => ?_, fun z hz => ?_⟩
          · rcases List.mem_cons.mp hz with rfl | hW
            · exact List.mem_append_left _ hwB
            · exact List.mem_append_right _ (hWflat z hW)
          · rcases List.mem_cons.mp hz with rfl | hW
            · exact hwS
            · exact hWS z hW
    obtain ⟨W, hWnd, hWlen, _, hWS⟩ := hall_hit ρ.smallBlocks hdisj_small hall
    have hle := (List.Nodup.subperm hWnd hWS).length_le
    have hq_eq : ρ.smallBlocks.length = q := ρ.small_len
    have hsz : π.elems.length ≤ d := hd
    omega
  cases hfd : firstDisjointSmallBlock ρ π with
  | none =>
      obtain ⟨B, hB, hBall⟩ := hex
      have hn := List.find?_eq_none.mp hfd B hB
      simp [hBall] at hn
  | some B_i =>
      have hfind_ok : ∀ (L : List (List Nat)) (P : List Nat → Bool) (r : List Nat),
          L.find? P = some r → r ∈ L ∧ P r = true := by
        intro L P r hL; induction L with
        | nil => simp at hL
        | cons hd tl ihf =>
            simp only [List.find?_cons] at hL
            cases hP : P hd with
            | true =>
                rw [hP] at hL; injection hL with heq; subst heq
                exact ⟨List.mem_cons_self, hP⟩
            | false =>
                rw [hP] at hL
                have htl := ihf hL
                exact ⟨List.mem_cons_of_mem hd htl.1, htl.2⟩
      obtain ⟨hBi_mem, hBi_all⟩ := hfind_ok ρ.smallBlocks _ B_i hfd
      refine ⟨B_i, rfl, hBi_mem, fun u hu hm => ?_⟩
      have ha := List.all_eq_true.mp hBi_all u hu
      simp [hm] at ha

/-- Chain-prefix lemma for **Claim 2 (`[AT13-E2]`)**: when `x = ρ.blockOrderMin x`, `x` is the
head of chain `C_x`, `ρ || π`, `π.size ≤ d`, and `d < p / q`, `C_x` is a strict prefix
`(ρ.blockOf x).take C_x.length` of `ρ.blockOf x`. -/
theorem claim2_chain_prefix {n p q d : Nat} {ρ : OrderRestr n p q} {π : Frame n} {x : Nat}
    (hcompat : RestrCompatFrame ρ π) (hx : x ∈ π.elems) (hmin : π.isChainMin x = true)
    (heq_min : x = ρ.blockOrderMin x) (hd : π.size ≤ d) (hdm : d < p / q)
    {Cx : List Nat} (hCx_mem : Cx ∈ π.chains) (hCx_head : Cx.head? = some x) :
    Cx = (ρ.blockOf x).take Cx.length ∧ Cx.length < (ρ.blockOf x).length := by
  obtain ⟨ord, hρ_ord, hπ_ord⟩ := hcompat
  have hxn : x < n := π.inRange x hx
  obtain ⟨_, hBx_mem, _⟩ := ρ.blockOf_spec hxn
  have hBx_ne := ρ.block_ne_nil hBx_mem
  obtain ⟨pre_C, suf_C, hord_C⟩ := hπ_ord.2.1 Cx hCx_mem
  have hCx_spl : ∃ rest, Cx = x :: rest := by
    cases h : Cx with
    | nil => rw [h] at hCx_head; cases hCx_head
    | cons a as => simp [h] at hCx_head; subst hCx_head; exact ⟨as, rfl⟩
  obtain ⟨rest_C, hCx_eq⟩ := hCx_spl
  have hpos_C : listPos? x ord.elems = some pre_C.length := by
    have h := listPos?_append_middle pre_C Cx suf_C hord_C ord.nodup (i := 0) (by rw [hCx_eq]; simp)
    simpa [hCx_eq] using h
  obtain ⟨σ, hσ, hord_eq⟩ := hρ_ord
  have hBx_sub : ∃ pre_B suf_B, ord.elems = pre_B ++ ρ.blockOf x ++ suf_B := by
    rw [hord_eq]
    rcases List.mem_cons.mp hBx_mem with hbig | hsmall
    · exact ⟨σ.flatten, [], by simp [hbig]⟩
    · obtain ⟨l1, l2, hspl⟩ := List.append_of_mem (hσ.mem_iff.mpr hsmall)
      exact ⟨l1.flatten, l2.flatten ++ ρ.bigBlock, by
        rw [hspl, List.flatten_append, List.flatten_cons]; simp [List.append_assoc]⟩
  obtain ⟨pre_B, suf_B, hord_B⟩ := hBx_sub
  have hBx_head : ∃ btail, ρ.blockOf x = x :: btail := by
    obtain ⟨b0, bs, hb_eq⟩ := List.exists_cons_of_ne_nil hBx_ne
    simp only [OrderRestr.blockOrderMin, hb_eq, List.headD_cons] at heq_min
    subst heq_min; exact ⟨bs, hb_eq⟩
  obtain ⟨btail, hBx_eq⟩ := hBx_head
  have hpos_B : listPos? x ord.elems = some pre_B.length := by
    have h := listPos?_append_middle pre_B (ρ.blockOf x) suf_B hord_B ord.nodup
      (i := 0) (by rw [hBx_eq]; simp)
    simpa [hBx_eq] using h
  rw [hpos_C] at hpos_B
  have hlen_eq : pre_C.length = pre_B.length := Option.some.inj hpos_B
  have hdrop_eq : Cx ++ suf_C = ρ.blockOf x ++ suf_B := by
    have h1 := congrArg (List.drop pre_C.length) hord_C
    have h2 := congrArg (List.drop pre_B.length) hord_B
    have hd1 : ord.elems.drop pre_C.length = Cx ++ suf_C := by
      have ha : ord.elems = pre_C ++ (Cx ++ suf_C) := by simpa [List.append_assoc] using hord_C
      rw [ha, List.drop_left' rfl]
    have hd2 : ord.elems.drop pre_B.length = ρ.blockOf x ++ suf_B := by
      have hb : ord.elems = pre_B ++ (ρ.blockOf x ++ suf_B) := by simpa [List.append_assoc] using hord_B
      rw [hb, List.drop_left' rfl]
    rw [← hlen_eq] at hd2; exact hd1.symm.trans hd2
  have hCx_le_size : Cx.length ≤ π.size := by
    obtain ⟨l1, l2, hsp⟩ := List.append_of_mem hCx_mem
    have hfl : π.elems = l1.flatten ++ Cx ++ l2.flatten := by
      show π.chains.flatten = _; rw [hsp, List.flatten_append, List.flatten_cons, List.append_assoc]
    change _ ≤ π.elems.length; rw [hfl]; simp only [List.length_append]; omega
  have hBx_len_gt : d < (ρ.blockOf x).length := by
    rcases List.mem_cons.mp hBx_mem with hbig | hsmall
    · rw [hbig, ρ.big_len]; have := ρ.m_lt_big; omega
    · rw [ρ.small_lens _ hsmall]; exact hdm
  have hCx_lt : Cx.length < (ρ.blockOf x).length := by omega
  have htk := congrArg (List.take Cx.length) hdrop_eq
  rw [List.take_left' rfl, List.take_append_of_le_length (Nat.le_of_lt hCx_lt)] at htk
  exact ⟨htk, hCx_lt⟩

/-- Disjointness helper: a list `L` whose elements are all outside `A ∪ B` maps identically under
`swapPairList A B`. -/
theorem map_swapPairList_disjoint {xs ys L : List Nat}
    (hxs : ∀ z ∈ L, z ∉ xs) (hys : ∀ z ∈ L, z ∉ ys) :
    L.map (swapPairList xs ys) = L := by
  conv_rhs => rw [← List.map_id L]
  exact List.map_congr_left fun z hz => swapPairList_eq_self (hxs z hz) (hys z hz)

/-- For `L` of length `k` inside `B_i`, replacing `sliceB = (B_i.drop j).take k` by `Cx` maps `B_i`
to `B_i.take j ++ Cx ++ B_i.drop (j + k)` under `swapPairList Cx sliceB`. -/
theorem map_block_swapPairList {Cx B_i : List Nat} {j : Nat}
    (hj : j + Cx.length ≤ B_i.length)
    (hnd_Cx : Cx.Nodup) (hnd_Bi : B_i.Nodup)
    (hdisj : ∀ u ∈ B_i, u ∉ Cx) :
    B_i.map (swapPairList Cx ((B_i.drop j).take Cx.length)) =
      B_i.take j ++ Cx ++ B_i.drop (j + Cx.length) := by
  set sliceB := (B_i.drop j).take Cx.length
  have hlen_s : sliceB.length = Cx.length := by
    simp [sliceB, List.length_take, List.length_drop]; omega
  have hBi_eq : B_i = B_i.take j ++ sliceB ++ B_i.drop (j + Cx.length) := by
    have h1 := (List.take_append_drop j B_i).symm
    have h2 := (List.take_append_drop Cx.length (B_i.drop j)).symm
    rw [List.drop_drop, Nat.add_comm j Cx.length] at h2
    have h2' : B_i.drop j = sliceB ++ B_i.drop (j + Cx.length) := by
      dsimp only [sliceB]
      rw [show j + Cx.length = Cx.length + j by omega]
      exact h2
    rw [h2'] at h1; simpa [List.append_assoc] using h1
  have hnd_Bi' := hnd_Bi
  rw [hBi_eq, List.nodup_append, List.nodup_append] at hnd_Bi'
  have hnd_both : (Cx ++ sliceB).Nodup := List.nodup_append.mpr ⟨hnd_Cx, hnd_Bi'.1.2.1, fun a ha b hb => by
    have hb_in : b ∈ B_i := by rw [hBi_eq]; simp [hb]
    exact fun heq => hdisj b hb_in (heq ▸ ha)⟩
  conv_lhs => rw [hBi_eq]
  simp only [List.map_append]
  have hp1 : (B_i.take j).map (swapPairList Cx sliceB) = B_i.take j :=
    map_swapPairList_disjoint
      (fun u hu => hdisj u (List.mem_of_mem_take hu))
      (fun u hu => fun hs => hnd_Bi'.1.2.2 u hu u hs rfl)
  have hp2 : sliceB.map (swapPairList Cx sliceB) = Cx :=
    swapPairList_map_right hnd_both hlen_s.symm
  have hp3 : (B_i.drop (j + Cx.length)).map (swapPairList Cx sliceB) =
      B_i.drop (j + Cx.length) :=
    map_swapPairList_disjoint
      (fun u hu => hdisj u (List.mem_of_mem_drop hu))
      (fun u hu => fun hs => hnd_Bi'.2.2 u (List.mem_append_right _ hs) u hu rfl)
  rw [hp1, hp2, hp3]

/-- Forward Claim 2 injection `G(ρ, j) = (ρ', b)` (`AT13_OP` p. 13, `[AT13-E2]`), requiring explicit
`d < p / q` and `d < q`: swaps chain prefix `C_x` with `sliceB = (B_i.drop j).take C_x.length` inside the
first `π`-disjoint small block `B_i`, and outputs `b` = min-rank of modified `(ρ.blockOf x).map φ` in `ρ'`. -/
def claim2Forward {n p q d : Nat} (π : Frame n) (x : Nat) (hx : x ∈ π.elems)
    (hmin : π.isChainMin x = true) (hd : π.size ≤ d) (hdm : d < p / q) (hdq : d < q)
    (ρ : OrderRestr n p q) (j : Fin (p / q - d)) :
    OrderRestr n p q × Fin (q + 1) :=
  let Cx := π.chains[π.chainIdx x]'(π.chainIdx_of_isChainMin hx hmin).1
  let B_i := (firstDisjointSmallBlock ρ π).getD ρ.bigBlock
  let sliceB := (B_i.drop j.val).take Cx.length
  let φ := swapPairList Cx sliceB
  have hxn : x < n := π.inRange x hx
  have hCx_mem : Cx ∈ π.chains := List.getElem_mem (π.chainIdx_of_isChainMin hx hmin).1
  have hCx_in : ∀ u ∈ Cx, u < n := fun u hu => π.inRange u (List.mem_flatten.mpr ⟨Cx, hCx_mem, hu⟩)
  have hBi_spec := Classical.choose_spec (firstDisjointSmallBlock_isSome ρ π hd hdq)
  have hBi_eq : B_i = Classical.choose (firstDisjointSmallBlock_isSome ρ π hd hdq) := by
    dsimp only [B_i]; exact congrArg (fun o => o.getD ρ.bigBlock) hBi_spec.1
  have hBi_mem : B_i ∈ ρ.smallBlocks := hBi_eq ▸ hBi_spec.2.1
  have hBi_disj : ∀ u ∈ B_i, u ∉ π.elems := hBi_eq ▸ hBi_spec.2.2
  have hBi_in : ∀ u ∈ B_i, u < n := fun u hu =>
    ρ.inRange u (by simp [List.flatten_cons, List.mem_append]; right; exact ⟨B_i, hBi_mem, hu⟩)
  have hs_in : ∀ u ∈ sliceB, u < n := fun u hu =>
    hBi_in u (List.mem_of_mem_drop (List.mem_of_mem_take hu))
  have hCx_len : Cx.length ≤ π.size := by
    obtain ⟨l1, l2, hsp⟩ := List.append_of_mem hCx_mem
    have hfl : π.elems = l1.flatten ++ Cx ++ l2.flatten := by
      show π.chains.flatten = _; rw [hsp, List.flatten_append, List.flatten_cons, List.append_assoc]
    change _ ≤ π.elems.length; rw [hfl]; simp only [List.length_append]; omega
  have hlen_s : sliceB.length = Cx.length := by
    have hBi_len : B_i.length = p / q := ρ.small_lens B_i hBi_mem
    dsimp only [sliceB]; rw [List.length_take, List.length_drop, hBi_len]; omega
  have hnd_Cx : Cx.Nodup := by
    obtain ⟨l1, l2, hsp⟩ := List.append_of_mem hCx_mem
    have hnd := π.nodup; change π.chains.flatten.Nodup at hnd
    rw [hsp, List.flatten_append, List.flatten_cons, List.nodup_append, List.nodup_append] at hnd
    exact hnd.2.1.1
  have hnd_Bi : B_i.Nodup := by
    obtain ⟨l1, l2, hsp⟩ := List.append_of_mem hBi_mem
    have hnd := ρ.nodup; rw [List.flatten_cons, hsp, List.flatten_append, List.flatten_cons,
      List.nodup_append, List.nodup_append, List.nodup_append] at hnd
    exact hnd.2.1.2.1.1
  have hnd_s : sliceB.Nodup := (hnd_Bi.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)
  have hnd_both : (Cx ++ sliceB).Nodup := List.nodup_append.mpr ⟨hnd_Cx, hnd_s, fun a ha b hb heq =>
    hBi_disj b (List.mem_of_mem_drop (List.mem_of_mem_take hb))
      (heq ▸ List.mem_flatten.mpr ⟨Cx, hCx_mem, ha⟩)⟩
  let ρ' := mapOrderRestr ρ φ
    (fun u v h => by
      dsimp only [φ] at h ⊢
      have := congrArg (swapPairList Cx sliceB) h
      rwa [swapPairList_involutive hnd_both hlen_s.symm,
        swapPairList_involutive hnd_both hlen_s.symm] at this)
    (fun u hu => swapPairList_lt hCx_in hs_in hu)
    (fun u hu => ⟨φ u, swapPairList_lt hCx_in hs_in hu, swapPairList_involutive hnd_both hlen_s.symm u⟩)
  let R1 := (ρ.blockOf x).map φ
  let b_nat := blockIndexIn R1 ρ'.allBlocksSorted
  have hb : b_nat < q + 1 := by
    have hB_mem := (ρ.blockOf_spec hxn).2.1
    have hR1_in : R1 ∈ ρ'.bigBlock :: ρ'.smallBlocks := by
      dsimp only [ρ', mapOrderRestr]
      rw [List.mem_cons]
      rcases List.mem_cons.mp hB_mem with h1 | h2
      · exact Or.inl (congrArg (·.map φ) h1)
      · exact Or.inr ((sortBlocksByMinNat_perm _).mem_iff.mpr (List.mem_map.mpr ⟨_, h2, rfl⟩))
    have hR1_sorted : R1 ∈ ρ'.allBlocksSorted := (ρ'.allBlocksSorted_spec.2.2).mem_iff.mpr hR1_in
    have hlt := (getElem?_blockIndexIn hR1_sorted).1
    rwa [ρ'.allBlocksSorted_spec.1] at hlt
  (ρ', ⟨b_nat, hb⟩)

/-- Explicit inverse `G₂⁻¹(ρ', b)` for **Claim 2**: finds `R₁ = ρ'.allBlocksSorted[b]`, takes
`sliceB = R₁.take C_x.length`, recovers `j` via `listPos? x (ρ'.blockOf x)`, and applies `swapPairList`
back to `ρ'`. -/
def claim2Inverse {n p q d : Nat} (π : Frame n) (x : Nat) (hx : x ∈ π.elems)
    (hmin : π.isChainMin x = true)
    (out : OrderRestr n p q × Fin (q + 1)) :
    Option (OrderRestr n p q × Fin (p / q - d)) :=
  let ρ' := out.1
  let b := out.2
  let Cx := π.chains[π.chainIdx x]'(π.chainIdx_of_isChainMin hx hmin).1
  match ρ'.allBlocksSorted[b.val]? with
  | none => none
  | some R1 =>
      let sliceB := R1.take Cx.length
      if hs_len : sliceB.length = Cx.length then
        if hnd_both : (Cx ++ sliceB).Nodup then
          if hs_in : ∀ u ∈ sliceB, u < n then
            match listPos? x (ρ'.blockOf x) with
            | none => none
            | some j_val =>
                if hj : j_val < p / q - d then
                  let hCx_mem : Cx ∈ π.chains :=
                    List.getElem_mem (π.chainIdx_of_isChainMin hx hmin).1
                  let hCx_in : ∀ u ∈ Cx, u < n := fun u hu =>
                    π.inRange u (List.mem_flatten.mpr ⟨Cx, hCx_mem, hu⟩)
                  let φ := swapPairList Cx sliceB
                  let ρ := mapOrderRestr ρ' φ
                    (fun u v h => by
                      dsimp only [φ] at h ⊢
                      have := congrArg (swapPairList Cx sliceB) h
                      rwa [swapPairList_involutive hnd_both hs_len.symm,
                        swapPairList_involutive hnd_both hs_len.symm] at this)
                    (fun u hu => swapPairList_lt hCx_in hs_in hu)
                    (fun u hu => ⟨φ u, swapPairList_lt hCx_in hs_in hu,
                      swapPairList_involutive hnd_both hs_len.symm u⟩)
                  some (ρ, ⟨j_val, hj⟩)
                else none
          else none
        else none
      else none

/-- Removing an intermediate list `B` from a superlist preserves `L.Sublist` whenever `L` is
disjoint from `B`. -/
theorem sublist_erase_middle {α : Type} [DecidableEq α] {L a B c : List α}
    (hsub : L.Sublist (a ++ B ++ c)) (hdisj : ∀ z ∈ L, z ∉ B) :
    L.Sublist (a ++ c) := by
  let p : α → Bool := fun z => !decide (z ∈ B)
  have hfL : L.filter p = L :=
    List.filter_eq_self.mpr fun z hz => by simp [p, hdisj z hz]
  have hfB : B.filter p = [] :=
    List.filter_eq_nil_iff.mpr fun z hz => by simp [p, hz]
  have hf_sub := hsub.filter p
  rw [hfL, List.filter_append, List.filter_append, hfB, List.append_nil] at hf_sub
  exact List.Sublist.trans hf_sub (List.Sublist.append List.filter_sublist List.filter_sublist)

/-- Removing a disjoint contiguous segment `B` from `ord = a ++ B ++ c` preserves
`IsContiguousIn C (a ++ c)` for every nonempty list `C` disjoint from `B`. -/
theorem isContiguousIn_erase_middle {C a B c : List Nat}
    (hc : IsContiguousIn C (a ++ B ++ c)) (hne : C ≠ []) (hdisj : ∀ z ∈ C, z ∉ B) :
    IsContiguousIn C (a ++ c) := by
  obtain ⟨u, v, heq⟩ := hc
  rw [List.append_assoc] at heq
  have hlen : u.length + C.length + v.length = a.length + B.length + c.length := by
    have h1 := congrArg List.length heq
    simp only [List.length_append] at h1; omega
  by_cases hleft : u.length + C.length ≤ a.length
  · have htk := congrArg (List.take (u.length + C.length)) heq.symm
    rw [List.take_left' (by simp [List.length_append]), List.take_append_of_le_length hleft] at htk
    have ha_spl : a = (u ++ C) ++ a.drop (u.length + C.length) := by
      rw [htk, List.take_append_drop]
    refine ⟨u, a.drop (u.length + C.length) ++ c, ?_⟩
    conv_lhs => rw [ha_spl]
    simp [List.append_assoc]
  · by_cases hright : a.length + B.length ≤ u.length
    · have htk := congrArg (List.take (a.length + B.length)) heq
      have h1 : (u ++ C ++ v).take (a.length + B.length) = u.take (a.length + B.length) := by
        rw [List.append_assoc, List.take_append_of_le_length hright]
      have h2 : (a ++ (B ++ c)).take (a.length + B.length) = a ++ B := by
        rw [← List.append_assoc, List.take_left' (by simp)]
      rw [h1, h2] at htk
      have hu_spl : u = (a ++ B) ++ u.drop (a.length + B.length) := by
        rw [htk, List.take_append_drop]
      have hdp := congrArg (List.drop (a.length + B.length)) heq
      have hd1 : (a ++ (B ++ c)).drop (a.length + B.length) = c := by
        rw [← List.append_assoc, List.drop_left' (by simp)]
      have hd2 : (u ++ C ++ v).drop (a.length + B.length) =
          u.drop (a.length + B.length) ++ C ++ v := by
        have hu_l : (a ++ B).length = a.length + B.length := by simp
        conv_lhs => rw [hu_spl, List.append_assoc, List.append_assoc, List.drop_left' hu_l]
        simp [List.append_assoc]
      rw [hd1, hd2] at hdp
      refine ⟨a ++ u.drop (a.length + B.length), v, ?_⟩
      rw [hdp]; simp only [List.append_assoc]
    · by_cases hB_nil : B = []
      · subst hB_nil; refine ⟨u, v, by simpa using heq⟩
      · exfalso
        have hB_pos : 0 < B.length := List.length_pos_of_ne_nil hB_nil
        let uCv := u ++ C ++ v
        let aBc := a ++ (B ++ c)
        have heq' : uCv = aBc := heq.symm
        by_cases hca : a.length ≤ u.length
        · have hidx_lt : u.length - a.length < B.length := by omega
          have hC_pos : 0 < C.length := List.length_pos_of_ne_nil hne
          have he1 := congrArg (fun l => l[u.length]?) heq'
          have hl1 : uCv[u.length]? = some (C[0]'hC_pos) := by
            dsimp only [uCv]
            rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_eq_getElem hC_pos]
          have hl2 : aBc[u.length]? = some (B[u.length - a.length]'hidx_lt) := by
            dsimp only [aBc]
            rw [List.getElem?_append_right hca, List.getElem?_append_left hidx_lt,
              List.getElem?_eq_getElem hidx_lt]
          rw [hl1, hl2] at he1; injection he1 with hval
          exact hdisj (C[0]'hC_pos) (List.getElem_mem hC_pos) (hval ▸ List.getElem_mem hidx_lt)
        · have hidx_lt : a.length - u.length < C.length := by omega
          have he1 := congrArg (fun l => l[a.length]?) heq'
          have hl1 : uCv[a.length]? = some (C[a.length - u.length]'hidx_lt) := by
            dsimp only [uCv]
            rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega),
              List.getElem?_eq_getElem hidx_lt]
          have hl2 : aBc[a.length]? = some (B[0]'hB_pos) := by
            dsimp only [aBc]
            rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
              List.getElem?_append_left hB_pos, List.getElem?_eq_getElem hB_pos]
          rw [hl1, hl2] at he1; injection he1 with hval
          exact hdisj (C[a.length - u.length]'hidx_lt) (List.getElem_mem hidx_lt)
            (hval ▸ List.getElem_mem hB_pos)

/-- Inserting `B_i'` right before `B_x'` (or at the end if `B_x = ρ.bigBlock`) preserves `π`-compatibility
under **Claim 2**'s swap. -/
theorem claim2Forward_compat {n p q d : Nat} (π : Frame n) (x : Nat) (hx : x ∈ π.elems)
    (hmin : π.isChainMin x = true) (hnf : x ∉ π.fixedMin)
    (hd : π.size ≤ d) (hdm : d < p / q) (hdq : d < q)
    {ρ : OrderRestr n p q} (hρ : RestrCompatFrame ρ π) (heq_min : x = ρ.blockOrderMin x)
    (j : Fin (p / q - d)) :
    RestrCompatFrame (claim2Forward π x hx hmin hd hdm hdq ρ j).1 π := by
  obtain ⟨ord, hρ_ord, hπ_ord⟩ := hρ
  obtain ⟨σ, hσ, hord_eq⟩ := hρ_ord
  have hxn : x < n := π.inRange x hx
  have hCx_idx := π.chainIdx_of_isChainMin hx hmin
  let Cx := π.chains[π.chainIdx x]'hCx_idx.1
  have hCx_mem : Cx ∈ π.chains := List.getElem_mem hCx_idx.1
  obtain ⟨Cx', hCx_get, hx_Cx', hCx_head'⟩ := hCx_idx.2
  have hCx_eq_sp : Cx' = Cx := Option.some.inj (hCx_get.symm.trans (List.getElem?_eq_getElem hCx_idx.1))
  have hx_Cx : x ∈ Cx := hCx_eq_sp ▸ hx_Cx'
  have hCx_head : Cx.head? = some x := hCx_eq_sp ▸ hCx_head'
  obtain ⟨hCx_pref, hCx_lt⟩ :=
    claim2_chain_prefix ⟨ord, ⟨σ, hσ, hord_eq⟩, hπ_ord⟩ hx hmin heq_min hd hdm hCx_mem hCx_head
  have hBi_spec := Classical.choose_spec (firstDisjointSmallBlock_isSome ρ π hd hdq)
  let B_i := (firstDisjointSmallBlock ρ π).getD ρ.bigBlock
  have hBi_eq : B_i = Classical.choose (firstDisjointSmallBlock_isSome ρ π hd hdq) := by
    dsimp only [B_i]; exact congrArg (fun o => o.getD ρ.bigBlock) hBi_spec.1
  have hBi_mem : B_i ∈ ρ.smallBlocks := hBi_eq ▸ hBi_spec.2.1
  have hBi_disj : ∀ u ∈ B_i, u ∉ π.elems := hBi_eq ▸ hBi_spec.2.2
  have hBi_len : B_i.length = p / q := ρ.small_lens B_i hBi_mem
  have hCx_in : ∀ u ∈ Cx, u < n := fun u hu => π.inRange u (List.mem_flatten.mpr ⟨Cx, hCx_mem, hu⟩)
  let sliceB := (B_i.drop j.val).take Cx.length
  let φ := swapPairList Cx sliceB
  have hBi_in : ∀ u ∈ B_i, u < n := fun u hu =>
    ρ.inRange u (by simp [List.flatten_cons, List.mem_append]; right; exact ⟨B_i, hBi_mem, hu⟩)
  have hs_in : ∀ u ∈ sliceB, u < n := fun u hu =>
    hBi_in u (List.mem_of_mem_drop (List.mem_of_mem_take hu))
  have hCx_len_le : Cx.length ≤ π.size := by
    obtain ⟨l1, l2, hsp⟩ := List.append_of_mem hCx_mem
    have hfl : π.elems = l1.flatten ++ Cx ++ l2.flatten := by
      show π.chains.flatten = _; rw [hsp, List.flatten_append, List.flatten_cons, List.append_assoc]
    change _ ≤ π.elems.length; rw [hfl]; simp only [List.length_append]; omega
  have hlen_s : sliceB.length = Cx.length := by
    dsimp only [sliceB]; rw [List.length_take, List.length_drop, hBi_len]; omega
  have hnd_Cx : Cx.Nodup := by
    obtain ⟨l1, l2, hsp⟩ := List.append_of_mem hCx_mem
    have hnd := π.nodup; change π.chains.flatten.Nodup at hnd
    rw [hsp, List.flatten_append, List.flatten_cons, List.nodup_append, List.nodup_append] at hnd
    exact hnd.2.1.1
  have hnd_Bi : B_i.Nodup := by
    obtain ⟨l1, l2, hsp⟩ := List.append_of_mem hBi_mem
    have hnd := ρ.nodup; rw [List.flatten_cons, hsp, List.flatten_append, List.flatten_cons,
      List.nodup_append, List.nodup_append, List.nodup_append] at hnd
    exact hnd.2.1.2.1.1
  have hnd_s : sliceB.Nodup := (hnd_Bi.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)
  have hnd_both : (Cx ++ sliceB).Nodup := List.nodup_append.mpr ⟨hnd_Cx, hnd_s, fun a ha b hb heq =>
    hBi_disj b (List.mem_of_mem_drop (List.mem_of_mem_take hb))
      (heq ▸ List.mem_flatten.mpr ⟨Cx, hCx_mem, ha⟩)⟩
  have hφ_inv : ∀ u, φ (φ u) = u := swapPairList_involutive hnd_both hlen_s.symm
  have hφ_inj : ∀ u v, φ u = φ v → u = v := fun u v h => by
    have := congrArg φ h; rwa [hφ_inv, hφ_inv] at this
  have hBi_map : B_i.map φ = B_i.take j.val ++ Cx ++ B_i.drop (j.val + Cx.length) :=
    map_block_swapPairList (by omega) hnd_Cx hnd_Bi fun u hu hmem =>
      hBi_disj u hu (List.mem_flatten.mpr ⟨Cx, hCx_mem, hmem⟩)
  have hBx_spec := ρ.blockOf_spec hxn
  set Bx := ρ.blockOf x
  have hBx_spl : Bx = Cx ++ Bx.drop Cx.length := by
    conv_lhs => rw [← List.take_append_drop Cx.length Bx, ← hCx_pref]
  set Bx_tail := Bx.drop Cx.length
  have hBx_ne_Bi : Bx ≠ B_i := fun h => hBi_disj x (h ▸ hBx_spec.1) hx
  have hBx_map : Bx.map φ = sliceB ++ Bx_tail := by
    conv_lhs => rw [hBx_spl, List.map_append]
    have hm1 : Cx.map φ = sliceB := swapPairList_map_left hnd_both hlen_s.symm
    have hm2 : Bx_tail.map φ = Bx_tail := by
      have hnd_Bx : Bx.Nodup := by
        rcases List.mem_cons.mp hBx_spec.2.1 with hbig | hsm
        · have hnd := ρ.nodup; rw [List.flatten_cons] at hnd; rw [hbig]; exact (List.nodup_append.mp hnd).1
        · obtain ⟨l1, l2, hsp⟩ := List.append_of_mem hsm
          have hnd := ρ.nodup; rw [List.flatten_cons, hsp, List.flatten_append, List.flatten_cons,
            List.nodup_append, List.nodup_append, List.nodup_append] at hnd
          exact hnd.2.1.2.1.1
      have hnd_Bx' : (Cx ++ Bx_tail).Nodup := hBx_spl ▸ hnd_Bx
      have hdisj_tail : ∀ u ∈ Bx_tail, u ∉ Cx := fun u hu hmem =>
        (List.nodup_append.mp hnd_Bx').2.2 u hmem u hu rfl
      have hdisj_s : ∀ u ∈ Bx_tail, u ∉ sliceB := fun u hu hmem => by
        have hBi_u : u ∈ B_i := List.mem_of_mem_drop (List.mem_of_mem_take hmem)
        have hBx_u : u ∈ Bx := hBx_spl ▸ List.mem_append_right _ hu
        have hnd := ρ.nodup
        rcases List.mem_cons.mp hBx_spec.2.1 with hbig | hsm
        · rw [List.flatten_cons, List.nodup_append] at hnd
          exact hnd.2.2 u (hbig ▸ hBx_u) u (List.mem_flatten.mpr ⟨B_i, hBi_mem, hBi_u⟩) rfl
        · exact hBx_ne_Bi (chains_nodup_unique_mem hnd (List.mem_cons_of_mem _ hsm)
            (List.mem_cons_of_mem _ hBi_mem) hBx_u hBi_u)
      exact map_swapPairList_disjoint hdisj_tail hdisj_s
    rw [hm1, hm2]
  have hBi_σ : B_i ∈ σ := hσ.mem_iff.mpr hBi_mem
  obtain ⟨sb1, sb2, hσ_Bi⟩ := List.append_of_mem hBi_σ
  let σ_no_Bi := sb1 ++ sb2
  have hσ_perm_Bi : (B_i :: σ_no_Bi).Perm σ := by
    rw [hσ_Bi]; exact List.perm_middle.symm
  have hσ_nodup : σ.Nodup := by
    have hnd := (hσ.map listMinNat).nodup_iff.mpr (List.nodup_cons.mp ρ.allBlocks_min_nodup).2
    exact List.Nodup.of_map listMinNat hnd
  have h_no_Bi_disj : ∀ B ∈ σ_no_Bi, B ≠ B_i ∧ ∀ u ∈ B, u ∉ B_i := by
    intro B hB
    have hBσ : B ∈ σ := hσ_Bi ▸ List.mem_append.mpr
      ((List.mem_append.mp hB).elim Or.inl (fun h => Or.inr (List.mem_cons_of_mem _ h)))
    have hne : B ≠ B_i := fun h => by
      subst h
      have hnd := hσ_nodup; rw [hσ_Bi, List.nodup_append] at hnd
      rcases List.mem_append.mp hB with h1 | h2
      · exact hnd.2.2 _ h1 _ List.mem_cons_self rfl
      · exact (List.nodup_cons.mp hnd.2.1).1 h2
    refine ⟨hne, fun u hu hBi => hne (chains_nodup_unique_mem ρ.nodup
      (List.mem_cons_of_mem _ (hσ.mem_iff.mp hBσ)) (List.mem_cons_of_mem _ hBi_mem) hu hBi)⟩
  have hspliced : ∃ (σ' : List (List Nat)) (preL postL : List Nat),
      σ'.Perm ((claim2Forward π x hx hmin hd hdm hdq ρ j).1.smallBlocks) ∧
      σ'.flatten ++ (claim2Forward π x hx hmin hd hdm hdq ρ j).1.bigBlock =
        preL ++ (B_i.map φ) ++ (sliceB ++ Bx_tail) ++ postL ∧
      (∀ C ∈ π.chains, C ≠ Cx → IsContiguousIn C (preL ++ Cx ++ (Bx_tail ++ postL))) ∧
      (π.elems.Sublist (preL ++ Cx ++ (Bx_tail ++ postL))) ∧
      (∀ m₀ ∈ π.fixedMin, (preL ++ B_i.map φ ++ (sliceB ++ Bx_tail) ++ postL).head? = some m₀) := by
    have hord_Bi : ord.elems = sb1.flatten ++ B_i ++ (sb2.flatten ++ ρ.bigBlock) := by
      rw [hord_eq, hσ_Bi, List.flatten_append, List.flatten_cons]; simp [List.append_assoc]
    have hnoBi_eq : σ_no_Bi.flatten ++ ρ.bigBlock = sb1.flatten ++ (sb2.flatten ++ ρ.bigBlock) := by
      simp [σ_no_Bi, List.flatten_append, List.append_assoc]
    have hπ_sub_noBi : π.elems.Sublist (σ_no_Bi.flatten ++ ρ.bigBlock) := by
      rw [hnoBi_eq]
      have hsub0 : π.elems.Sublist (sb1.flatten ++ B_i ++ (sb2.flatten ++ ρ.bigBlock)) := by
        have h0 := hπ_ord.1
        rw [hord_Bi] at h0
        exact h0
      exact sublist_erase_middle hsub0 (fun z hz hBi => hBi_disj z hBi hz)
    have hC_contig_noBi : ∀ C ∈ π.chains, IsContiguousIn C (σ_no_Bi.flatten ++ ρ.bigBlock) := fun C hC => by
      rw [hnoBi_eq]
      exact isContiguousIn_erase_middle (by rw [← hord_Bi]; exact hπ_ord.2.1 C hC)
        (π.nonempty_chains C hC) (fun z hz hBi => hBi_disj z hBi (List.mem_flatten.mpr ⟨C, hC, hz⟩))
    have hmap_noBi_block : ∀ B ∈ σ_no_Bi, (∀ u ∈ B, u ∉ Cx) → B.map φ = B := fun B hB hBx_disj =>
      map_swapPairList_disjoint hBx_disj fun u hu hmem =>
        (h_no_Bi_disj B hB).2 u hu (List.mem_of_mem_drop (List.mem_of_mem_take hmem))
    rcases List.mem_cons.mp hBx_spec.2.1 with hbig | hsmall
    · have hBx_disj : ∀ B ∈ σ_no_Bi, ∀ u ∈ B, u ∉ Cx := fun B hB u hu hCx => by
        have hB_mem : B ∈ ρ.smallBlocks := hσ.mem_iff.mp (hσ_Bi ▸ List.mem_append.mpr
          ((List.mem_append.mp hB).elim Or.inl (fun h => Or.inr (List.mem_cons_of_mem _ h))))
        have hBx_u : u ∈ ρ.bigBlock := hbig ▸ hBx_spl ▸ List.mem_append_left _ hCx
        have hnd := ρ.nodup; rw [List.flatten_cons, List.nodup_append] at hnd
        exact hnd.2.2 u hBx_u u (List.mem_flatten.mpr ⟨B, hB_mem, hu⟩) rfl
      have hσ_noBi_map : σ_no_Bi.map (·.map φ) = σ_no_Bi := by
        conv_rhs => rw [← List.map_id σ_no_Bi]
        exact List.map_congr_left fun B hB => hmap_noBi_block B hB (hBx_disj B hB)
      refine ⟨σ_no_Bi.map (·.map φ) ++ [B_i.map φ], σ_no_Bi.flatten, [], ?_, ?_, ?_, ?_, ?_⟩
      · have h1 : (σ_no_Bi.map (·.map φ) ++ [B_i.map φ]).Perm (σ.map (·.map φ)) := by
          have hp := (hσ_perm_Bi.map (·.map φ))
          simp only [List.map_cons] at hp
          exact List.Perm.trans List.perm_append_comm hp
        dsimp only [claim2Forward, mapOrderRestr]
        exact (h1.trans (hσ.map (·.map φ))).trans
          (sortBlocksByMinNat_perm (ρ.smallBlocks.map (·.map φ))).symm
      · dsimp only [claim2Forward, mapOrderRestr]
        change (σ_no_Bi.map (·.map φ) ++ [B_i.map φ]).flatten ++ ρ.bigBlock.map φ =
          σ_no_Bi.flatten ++ B_i.map φ ++ (sliceB ++ Bx_tail) ++ []
        rw [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, hσ_noBi_map,
          ← hbig, hBx_map, List.append_nil]
      · intro C hC _
        simpa [hbig, ← hBx_spl, List.append_assoc] using hC_contig_noBi C hC
      · simpa [hbig, ← hBx_spl, List.append_assoc] using hπ_sub_noBi
      · intro m₀ hm₀
        have hm := hπ_ord.2.2 m₀ hm₀
        cases hsb1 : sb1 with
        | nil =>
            exfalso; have hBi_ne := ρ.block_ne_nil (List.mem_cons_of_mem _ hBi_mem)
            cases hBi_eq' : B_i with
            | nil => exact absurd hBi_eq' hBi_ne
            | cons a _ =>
                rw [hsb1, List.flatten_nil, List.nil_append, hBi_eq', List.cons_append] at hord_Bi
                rw [hord_Bi, List.head?_cons] at hm; injection hm with ham
                exact hBi_disj a (by rw [hBi_eq']; exact List.mem_cons_self)
                  (ham ▸ π.fixedMin_mem m₀ hm₀)
        | cons B₀ Bs =>
            have hB₀_ne : B₀ ≠ [] := ρ.block_ne_nil (List.mem_cons_of_mem _ (hσ.mem_iff.mp
              (hσ_Bi ▸ List.mem_append_left _ (by rw [hsb1]; exact List.mem_cons_self))))
            cases hB₀ : B₀ with
            | nil => exact absurd hB₀ hB₀_ne
            | cons a as =>
                have hhd : ord.elems.head? = some a := by
                  rw [hord_Bi, hsb1, List.flatten_cons, hB₀, List.cons_append, List.cons_append]; rfl
                rw [hhd] at hm; injection hm with ham; subst ham
                simp [σ_no_Bi, hsb1, List.flatten_cons, hB₀]
    · have hBx_noBi : Bx ∈ σ_no_Bi := by
        have hBx_σ := hσ.mem_iff.mpr hsmall
        rw [hσ_Bi, List.mem_append, List.mem_cons] at hBx_σ
        rcases hBx_σ with h1 | heq_Bi | h2
        · exact List.mem_append_left _ h1
        · exact absurd heq_Bi hBx_ne_Bi
        · exact List.mem_append_right _ h2
      obtain ⟨l1, l2, hnoBi_spl⟩ := List.append_of_mem hBx_noBi
      have hBx_disj_l12 : ∀ B ∈ l1 ++ l2, ∀ u ∈ B, u ∉ Cx := fun B hB u hu hCx => by
        have hB_noBi : B ∈ σ_no_Bi := by
          rw [hnoBi_spl]; rcases List.mem_append.mp hB with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2)
        have hB_mem : B ∈ ρ.smallBlocks := hσ.mem_iff.mp (hσ_Bi ▸ List.mem_append.mpr
          ((List.mem_append.mp hB_noBi).elim Or.inl (fun h => Or.inr (List.mem_cons_of_mem _ h))))
        have hB_ne_Bx : B ≠ Bx := fun heq => by
          subst heq
          have hnd_nb : σ_no_Bi.Nodup := by
            have h := hσ_nodup; rw [hσ_Bi, List.nodup_append] at h
            exact List.nodup_append.mpr ⟨h.1, (List.nodup_cons.mp h.2.1).2, fun a ha b hb =>
              h.2.2 a ha b (List.mem_cons_of_mem _ hb)⟩
          rw [hnoBi_spl, List.nodup_append] at hnd_nb
          rcases List.mem_append.mp hB with h1 | h2
          · exact hnd_nb.2.2 _ h1 _ List.mem_cons_self rfl
          · exact (List.nodup_cons.mp hnd_nb.2.1).1 h2
        have hBx_u : u ∈ Bx := hBx_spl ▸ List.mem_append_left _ hCx
        exact hB_ne_Bx (chains_nodup_unique_mem ρ.nodup
          (List.mem_cons_of_mem _ hB_mem) (List.mem_cons_of_mem _ hsmall) hu hBx_u)
      have hl1_map : l1.map (·.map φ) = l1 := by
        conv_rhs => rw [← List.map_id l1]
        exact List.map_congr_left fun B hB => hmap_noBi_block B
          (by rw [hnoBi_spl]; exact List.mem_append_left _ hB)
          (hBx_disj_l12 B (List.mem_append_left _ hB))
      have hl2_map : l2.map (·.map φ) = l2 := by
        conv_rhs => rw [← List.map_id l2]
        exact List.map_congr_left fun B hB => hmap_noBi_block B
          (by rw [hnoBi_spl]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hB))
          (hBx_disj_l12 B (List.mem_append_right _ hB))
      have hbig_map : ρ.bigBlock.map φ = ρ.bigBlock := by
        apply map_swapPairList_disjoint
        · intro u hu hCx
          have hBx_u : u ∈ Bx := hBx_spl ▸ List.mem_append_left _ hCx
          have hnd := ρ.nodup; rw [List.flatten_cons, List.nodup_append] at hnd
          exact hnd.2.2 u hu u (List.mem_flatten.mpr ⟨Bx, hsmall, hBx_u⟩) rfl
        · intro u hu hsB
          have hBi_u : u ∈ B_i := List.mem_of_mem_drop (List.mem_of_mem_take hsB)
          have hnd := ρ.nodup; rw [List.flatten_cons, List.nodup_append] at hnd
          exact hnd.2.2 u hu u (List.mem_flatten.mpr ⟨B_i, hBi_mem, hBi_u⟩) rfl
      refine ⟨l1.map (·.map φ) ++ [B_i.map φ, Bx.map φ] ++ l2.map (·.map φ),
          l1.flatten, l2.flatten ++ ρ.bigBlock, ?_, ?_, ?_, ?_, ?_⟩
      · have hp1 : (l1 ++ [B_i, Bx] ++ l2).Perm σ := by
          have ha : (l1 ++ [B_i, Bx] ++ l2).Perm (B_i :: σ_no_Bi) := by
            rw [hnoBi_spl]
            have h1 : (l1 ++ [B_i, Bx] ++ l2).Perm (l1 ++ B_i :: (Bx :: l2)) := by
              simp only [List.append_assoc, List.cons_append, List.nil_append]; exact List.Perm.refl _
            exact h1.trans List.perm_middle
          exact ha.trans hσ_perm_Bi
        have hp2 := hp1.map (·.map φ)
        simp only [List.map_append, List.map_cons, List.map_nil] at hp2
        dsimp only [claim2Forward, mapOrderRestr]
        exact (hp2.trans (hσ.map (·.map φ))).trans
          (sortBlocksByMinNat_perm (ρ.smallBlocks.map (·.map φ))).symm
      · dsimp only [claim2Forward, mapOrderRestr]
        change (l1.map (·.map φ) ++ [B_i.map φ, Bx.map φ] ++ l2.map (·.map φ)).flatten ++ ρ.bigBlock.map φ =
          l1.flatten ++ B_i.map φ ++ (sliceB ++ Bx_tail) ++ (l2.flatten ++ ρ.bigBlock)
        rw [hl1_map, hl2_map, hbig_map, hBx_map]
        simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
          List.append_assoc]
      · intro C hC _
        have heq_nb : σ_no_Bi.flatten ++ ρ.bigBlock =
            l1.flatten ++ Cx ++ (Bx_tail ++ (l2.flatten ++ ρ.bigBlock)) := by
          rw [hnoBi_spl, List.flatten_append, List.flatten_cons, hBx_spl]; simp [List.append_assoc]
        simpa [← heq_nb] using hC_contig_noBi C hC
      · have heq_nb : σ_no_Bi.flatten ++ ρ.bigBlock =
            l1.flatten ++ Cx ++ (Bx_tail ++ (l2.flatten ++ ρ.bigBlock)) := by
          rw [hnoBi_spl, List.flatten_append, List.flatten_cons, hBx_spl]; simp [List.append_assoc]
        simpa [← heq_nb] using hπ_sub_noBi
      · intro m₀ hm₀
        have hm := hπ_ord.2.2 m₀ hm₀
        have hl1_ne : l1 ≠ [] := by
          intro hnil; rw [hnil, List.nil_append] at hnoBi_spl
          have h0 : σ_no_Bi.flatten.head? = some x := by
            rw [hnoBi_spl, List.flatten_cons, hBx_spl]
            cases hCx_eq : Cx with
            | nil => rw [hCx_eq] at hCx_head; cases hCx_head
            | cons a as => simp [hCx_eq] at hCx_head; subst hCx_head; simp
          have hsb1_ne : sb1 ≠ [] := by
            intro hsn; rw [hsn, List.flatten_nil, List.nil_append] at hord_Bi
            have hBi_ne := ρ.block_ne_nil (List.mem_cons_of_mem _ hBi_mem)
            cases hBi_eq' : B_i with
            | nil => exact absurd hBi_eq' hBi_ne
            | cons a _ =>
                rw [hBi_eq', List.cons_append] at hord_Bi; rw [hord_Bi, List.head?_cons] at hm
                injection hm with ham
                exact hBi_disj a (by rw [hBi_eq']; exact List.mem_cons_self)
                  (ham ▸ π.fixedMin_mem m₀ hm₀)
          cases hsb1 : sb1 with
          | nil => exact absurd hsb1 hsb1_ne
          | cons B₀ Bs =>
              have hB₀_ne := ρ.block_ne_nil (List.mem_cons_of_mem _ (hσ.mem_iff.mp
                (hσ_Bi ▸ List.mem_append_left _ (by rw [hsb1]; exact List.mem_cons_self))))
              cases hB₀ : B₀ with
              | nil => exact absurd hB₀ hB₀_ne
              | cons a as =>
                  have hh1 : ord.elems.head? = some a := by
                    rw [hord_Bi, hsb1, List.flatten_cons, hB₀, List.cons_append, List.cons_append]; rfl
                  have hh2 : σ_no_Bi.flatten.head? = some a := by
                    simp [σ_no_Bi, hsb1, List.flatten_cons, hB₀]
                  rw [hh1] at hm; rw [hh2] at h0; rw [hm] at h0; injection h0 with hmx
                  exact hnf (hmx ▸ hm₀)
        cases hl1_eq : l1 with
        | nil => exact absurd hl1_eq hl1_ne
        | cons B₀ Bs =>
            have hB₀_noBi : B₀ ∈ σ_no_Bi := by rw [hnoBi_spl, hl1_eq]; simp
            have hB₀_mem : B₀ ∈ ρ.smallBlocks := hσ.mem_iff.mp (hσ_Bi ▸ List.mem_append.mpr
              ((List.mem_append.mp hB₀_noBi).elim Or.inl (fun h => Or.inr (List.mem_cons_of_mem _ h))))
            have hB₀_ne := ρ.block_ne_nil (List.mem_cons_of_mem _ hB₀_mem)
            cases hB₀ : B₀ with
            | nil => exact absurd hB₀ hB₀_ne
            | cons a as =>
                have hh_nobi : (σ_no_Bi.flatten ++ ρ.bigBlock).head? = some a := by
                  rw [hnoBi_spl, hl1_eq, List.cons_append, List.flatten_cons, hB₀]; simp
                have hh_sb : sb1 ≠ [] := by
                  intro hsn; rw [hsn, List.flatten_nil, List.nil_append] at hord_Bi
                  have hBi_ne := ρ.block_ne_nil (List.mem_cons_of_mem _ hBi_mem)
                  cases hBi_eq' : B_i with
                  | nil => exact absurd hBi_eq' hBi_ne
                  | cons u _ =>
                      rw [hBi_eq', List.cons_append] at hord_Bi; rw [hord_Bi, List.head?_cons] at hm
                      injection hm with hum
                      exact hBi_disj u (by rw [hBi_eq']; exact List.mem_cons_self)
                        (hum ▸ π.fixedMin_mem m₀ hm₀)
                cases hsb1 : sb1 with
                | nil => exact absurd hsb1 hh_sb
                | cons B₁ Bs₁ =>
                    have hB₁_ne := ρ.block_ne_nil (List.mem_cons_of_mem _ (hσ.mem_iff.mp
                      (hσ_Bi ▸ List.mem_append_left _ (by rw [hsb1]; exact List.mem_cons_self))))
                    cases hB₁ : B₁ with
                    | nil => exact absurd hB₁ hB₁_ne
                    | cons b bs =>
                        have h1 : ord.elems.head? = some b := by
                          rw [hord_Bi, hsb1, List.flatten_cons, hB₁, List.cons_append, List.cons_append]; rfl
                        have h2 : (σ_no_Bi.flatten ++ ρ.bigBlock).head? = some b := by
                          simp [σ_no_Bi, hsb1, List.flatten_cons, hB₁]
                        rw [h1] at hm; rw [h2] at hh_nobi; rw [hm] at hh_nobi; injection hh_nobi with hab
                        subst hab
                        simp
  obtain ⟨σ', preL, postL, hσ'_perm, hσ'_eq, hC_orig, hsub_orig, hhead_orig⟩ := hspliced
  let ord' : TotalOrderList n :=
    { elems := σ'.flatten ++ (claim2Forward π x hx hmin hd hdm hdq ρ j).1.bigBlock
      nodup := by
        have hnd := (claim2Forward π x hx hmin hd hdm hdq ρ j).1.nodup
        rw [List.flatten_cons, List.nodup_append] at hnd
        have hp : (σ'.flatten ++ (claim2Forward π x hx hmin hd hdm hdq ρ j).1.bigBlock).Perm
            ((claim2Forward π x hx hmin hd hdm hdq ρ j).1.smallBlocks.flatten ++
              (claim2Forward π x hx hmin hd hdm hdq ρ j).1.bigBlock) :=
          hσ'_perm.flatten.append_right _
        rw [hp.nodup_iff, List.nodup_append]
        exact ⟨hnd.2.1, hnd.1, fun a ha b hb heq => hnd.2.2 b hb a ha heq.symm⟩
      inRange u hu := by
        have hm : u ∈ ((claim2Forward π x hx hmin hd hdm hdq ρ j).1.bigBlock ::
            (claim2Forward π x hx hmin hd hdm hdq ρ j).1.smallBlocks).flatten := by
          rw [List.flatten_cons, List.mem_append]
          rcases List.mem_append.mp hu with h1 | h2
          · exact Or.inr ((hσ'_perm.flatten.mem_iff).mp h1)
          · exact Or.inl h2
        exact (claim2Forward π x hx hmin hd hdm hdq ρ j).1.inRange u hm
      complete u hu := by
        have hm := (claim2Forward π x hx hmin hd hdm hdq ρ j).1.complete u hu
        rw [List.flatten_cons, List.mem_append] at hm
        rw [List.mem_append]
        rcases hm with h1 | h2
        · exact Or.inr h1
        · exact Or.inl ((hσ'_perm.flatten.mem_iff).mpr h2) }
  refine ⟨ord', ⟨σ', hσ'_perm, rfl⟩, ?_, ?_, ?_⟩
  · show π.elems.Sublist ord'.elems
    have heq_e : ord'.elems = preL ++ (B_i.map φ) ++ (sliceB ++ Bx_tail) ++ postL := hσ'_eq
    rw [heq_e]
    obtain ⟨pk, pd, hpk_spl⟩ := List.append_of_mem hCx_mem
    have hfl_π : π.elems = pk.flatten ++ Cx ++ pd.flatten := by
      change π.chains.flatten = _; rw [hpk_spl, List.flatten_append, List.flatten_cons, List.append_assoc]
    have hnoBi_nd : (preL ++ Cx ++ (Bx_tail ++ postL)).Nodup := by
      have hnd := ord'.nodup; rw [heq_e] at hnd
      have hsub1 : (preL ++ Cx ++ (Bx_tail ++ postL)).Sublist
          (preL ++ B_i.map φ ++ (sliceB ++ Bx_tail) ++ postL) := by
        rw [hBi_map]
        have s1 : Cx.Sublist (B_i.take j.val ++ Cx ++ B_i.drop (j.val + Cx.length)) := by
          rw [List.append_assoc]; exact List.sublist_append_of_sublist_right (List.sublist_append_left _ _)
        have s2 : Bx_tail.Sublist (sliceB ++ Bx_tail) := List.sublist_append_right _ _
        simpa [List.append_assoc] using List.Sublist.append (List.Sublist.refl preL)
          (List.Sublist.append s1 (List.Sublist.append s2 (List.Sublist.refl postL)))
      exact hnd.sublist hsub1
    have hpk_sub : pk.flatten.Sublist preL := by
      have htk := sublist_take_of_pos_lt pk.flatten (preL ++ Cx ++ (Bx_tail ++ postL)) preL.length
        (List.Sublist.trans (by rw [hfl_π, List.append_assoc]; exact List.sublist_append_left _ _) hsub_orig)
        hnoBi_nd
        (fun y hy => by
          obtain ⟨py, hpy⟩ := (listPos?_isSome_iff _ y).mpr ((hsub_orig.subset (by rw [hfl_π]; simp [hy])))
          have hcx_pos : 0 < Cx.length := List.length_pos_of_ne_nil (π.nonempty_chains Cx hCx_mem)
          have hpx : listPos? x (preL ++ Cx ++ (Bx_tail ++ postL)) = some preL.length := by
            have hp := listPos?_append_middle preL Cx (Bx_tail ++ postL) rfl hnoBi_nd hcx_pos
            cases hCx_eq : Cx with
            | nil => rw [hCx_eq] at hCx_head; cases hCx_head
            | cons a _ => simp [hCx_eq] at hCx_head; subst hCx_head; simpa [hCx_eq] using hp
          have hsub_yx : [y, x].Sublist (preL ++ Cx ++ (Bx_tail ++ postL)) := by
            refine List.Sublist.trans ?_ hsub_orig
            rw [hfl_π, List.append_assoc]
            exact sublist_pair_of_mem_append hy (List.mem_append_left _ hx_Cx)
          exact ⟨py, hpy, sublist_two_pos_lt hnoBi_nd hsub_yx hpy hpx⟩)
      have heq_tk : (preL ++ Cx ++ (Bx_tail ++ postL)).take preL.length = preL := by
        rw [List.append_assoc, List.take_left' rfl]
      exact heq_tk ▸ htk
    have hpd_sub : pd.flatten.Sublist (Bx_tail ++ postL) := by
      have hdp := sublist_drop_of_pos_ge pd.flatten (preL ++ Cx ++ (Bx_tail ++ postL))
        (preL.length + Cx.length)
        (List.Sublist.trans (by rw [hfl_π]; exact List.sublist_append_right _ _) hsub_orig)
        hnoBi_nd
        (fun y hy => by
          obtain ⟨py, hpy⟩ := (listPos?_isSome_iff _ y).mpr ((hsub_orig.subset (by rw [hfl_π]; simp [hy])))
          have hcx_pos : 0 < Cx.length := List.length_pos_of_ne_nil (π.nonempty_chains Cx hCx_mem)
          set clast := Cx.getLast (π.nonempty_chains Cx hCx_mem)
          have hpl : listPos? clast (preL ++ Cx ++ (Bx_tail ++ postL)) = some (preL.length + (Cx.length - 1)) := by
            have hp := listPos?_append_middle preL Cx (Bx_tail ++ postL) rfl hnoBi_nd
              (by omega : Cx.length - 1 < Cx.length)
            simpa [clast, List.getLast_eq_getElem] using hp
          have hsub_ly : [clast, y].Sublist (preL ++ Cx ++ (Bx_tail ++ postL)) := by
            refine List.Sublist.trans ?_ hsub_orig
            rw [hfl_π]
            exact sublist_pair_of_mem_append
              (List.mem_append_right _ (List.getLast_mem (π.nonempty_chains Cx hCx_mem))) hy
          have hlt := sublist_two_pos_lt hnoBi_nd hsub_ly hpl hpy
          exact ⟨py, hpy, by omega⟩)
      have heq_dp : (preL ++ Cx ++ (Bx_tail ++ postL)).drop (preL.length + Cx.length) = Bx_tail ++ postL := by
        rw [List.drop_left' (by simp)]
      exact heq_dp ▸ hdp
    rw [hfl_π]
    have hCx_sub_Bi : Cx.Sublist (B_i.map φ) := by
      rw [hBi_map, List.append_assoc]
      exact List.sublist_append_of_sublist_right (List.sublist_append_left _ _)
    have hpd_sub' : pd.flatten.Sublist ((sliceB ++ Bx_tail) ++ postL) := by
      rw [List.append_assoc]
      exact List.Sublist.trans hpd_sub (List.sublist_append_right _ _)
    have hs1 := List.Sublist.append hpk_sub hCx_sub_Bi
    simpa [List.append_assoc] using List.Sublist.append hs1 hpd_sub'
  · intro C hC
    show IsContiguousIn C ord'.elems
    have heq_e : ord'.elems = preL ++ (B_i.map φ) ++ (sliceB ++ Bx_tail) ++ postL := hσ'_eq
    rw [heq_e]
    by_cases hC_eq : C = Cx
    · subst hC_eq; rw [hBi_map]
      refine ⟨preL ++ B_i.take j.val, B_i.drop (j.val + Cx.length) ++ ((sliceB ++ Bx_tail) ++ postL), ?_⟩
      simp [List.append_assoc]
    · have hnd_C := hC_orig C hC hC_eq
      have hCx_disj : ∀ z ∈ C, z ∉ Cx := fun z hz hzx => by
        obtain ⟨p1, p2, hsp⟩ := List.append_of_mem hCx_mem
        have hC_sub : C ∈ p1 ++ p2 := by
          rw [hsp, List.mem_append, List.mem_cons] at hC
          rcases hC with h1 | rfl | h2
          · exact List.mem_append_left _ h1
          · exact absurd rfl hC_eq
          · exact List.mem_append_right _ h2
        have hnd := π.nodup; change π.chains.flatten.Nodup at hnd
        rw [hsp, List.flatten_append, List.flatten_cons] at hnd
        have hnd1 := List.nodup_append.mp hnd
        have hnd2 := List.nodup_append.mp hnd1.2.1
        rcases List.mem_append.mp hC_sub with h1 | h2
        · exact hnd1.2.2 z (List.mem_flatten.mpr ⟨C, h1, hz⟩) z (List.mem_append_left _ hzx) rfl
        · exact hnd2.2.2 z hzx z (List.mem_flatten.mpr ⟨C, h2, hz⟩) rfl
      have hcont := isContiguousIn_erase_middle hnd_C (π.nonempty_chains C hC) hCx_disj
      obtain ⟨u, v, huv⟩ := hcont
      have hlen : u.length + C.length + v.length = preL.length + (Bx_tail.length + postL.length) := by
        have h := congrArg List.length huv; simp only [List.length_append] at h; omega
      by_cases hul : u.length + C.length ≤ preL.length
      · have htk := congrArg (List.take (u.length + C.length)) huv.symm
        rw [List.take_left' (by simp [List.length_append]), List.take_append_of_le_length hul] at htk
        have hpre : preL = u ++ C ++ preL.drop (u.length + C.length) := by
          rw [htk, List.take_append_drop]
        refine ⟨u, preL.drop (u.length + C.length) ++ B_i.map φ ++ (sliceB ++ Bx_tail) ++ postL, ?_⟩
        conv_lhs => rw [hpre]
        simp only [List.append_assoc]
      · by_cases hur : preL.length ≤ u.length
        · have htk := congrArg (List.take preL.length) huv.symm
          rw [List.append_assoc, List.take_append_of_le_length hur, List.take_left' rfl] at htk
          have hu_spl : u = preL ++ u.drop preL.length := by
            have h1 := List.take_append_drop preL.length u
            rw [htk] at h1
            exact h1.symm
          have hdp := congrArg (List.drop preL.length) huv
          rw [List.drop_left' rfl] at hdp
          have hdp2 : (u ++ C ++ v).drop preL.length = u.drop preL.length ++ C ++ v := by
            conv_lhs => rw [hu_spl, List.append_assoc, List.append_assoc]
            rw [List.drop_left' rfl, ← List.append_assoc]
          rw [hdp2] at hdp
          refine ⟨preL ++ B_i.map φ ++ sliceB ++ u.drop preL.length, v, ?_⟩
          have h_mid : sliceB ++ Bx_tail ++ postL = sliceB ++ (u.drop preL.length ++ C ++ v) := by
            rw [← hdp]; simp only [List.append_assoc]
          simp only [List.append_assoc, h_mid]
        · exfalso
          have hC_pos : 0 < C.length := List.length_pos_of_ne_nil (π.nonempty_chains C hC)
          have hnd_nb : (preL ++ Cx ++ (Bx_tail ++ postL)).Nodup := by
            have hnd := ord'.nodup; rw [heq_e] at hnd
            have hs1 : (preL ++ Cx ++ (Bx_tail ++ postL)).Sublist
                (preL ++ B_i.map φ ++ (sliceB ++ Bx_tail) ++ postL) := by
              rw [hBi_map]
              have s1 : Cx.Sublist (B_i.take j.val ++ Cx ++ B_i.drop (j.val + Cx.length)) := by
                rw [List.append_assoc]; exact List.sublist_append_of_sublist_right (List.sublist_append_left _ _)
              have s2 : Bx_tail.Sublist (sliceB ++ Bx_tail) := List.sublist_append_right _ _
              simpa [List.append_assoc] using List.Sublist.append (List.Sublist.refl preL)
                (List.Sublist.append s1 (List.Sublist.append s2 (List.Sublist.refl postL)))
            exact hnd.sublist hs1
          obtain ⟨u0, v0, huv0⟩ := hnd_C
          let bp := Bx_tail ++ postL
          let uCv := u ++ C ++ v
          let u0Cv0 := u0 ++ C ++ v0
          let pB := preL ++ bp
          let pCb := preL ++ Cx ++ bp
          have hbp_pos : 0 < bp.length := by simp only [bp, List.length_append]; omega
          have hCx_pos : 0 < Cx.length := List.length_pos_of_ne_nil (π.nonempty_chains Cx hCx_mem)
          have hmem_a : (preL[u.length]'(by omega)) ∈ C := by
            have he := congrArg (fun l => l[u.length]?) (huv.symm : uCv = pB)
            have h1 : pB[u.length]? = some (preL[u.length]'(by omega)) := by
              dsimp only [pB]
              rw [List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
            have h2 : uCv[u.length]? = some (C[0]'hC_pos) := by
              dsimp only [uCv]
              rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (Nat.le_refl _),
                Nat.sub_self, List.getElem?_eq_getElem hC_pos]
            rw [h1, h2] at he; injection he with h; rw [← h]; exact List.getElem_mem _
          have hmem_b : (bp[0]'hbp_pos) ∈ C := by
            have he := congrArg (fun l => l[preL.length]?) (huv.symm : uCv = pB)
            have h1 : pB[preL.length]? = some (bp[0]'hbp_pos) := by
              dsimp only [pB]
              rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_eq_getElem hbp_pos]
            have h2 : uCv[preL.length]? = some (C[preL.length - u.length]'(by omega)) := by
              dsimp only [uCv]
              rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega),
                List.getElem?_eq_getElem (by omega)]
            rw [h1, h2] at he; injection he with h; rw [← h]; exact List.getElem_mem _
          have ha_pCb : (preL[u.length]'(by omega)) ∈ pCb :=
            List.mem_append_left _ (List.mem_append_left _ (List.getElem_mem _))
          have hb_pCb : (bp[0]'hbp_pos) ∈ pCb :=
            List.mem_append_right _ (List.getElem_mem hbp_pos)
          have hx_pCb : (Cx[0]'hCx_pos) ∈ pCb :=
            List.mem_append_left _ (List.mem_append_right _ (List.getElem_mem hCx_pos))
          obtain ⟨pa, hpa⟩ := (listPos?_isSome_iff pCb _).mpr ha_pCb
          obtain ⟨pb, hpb⟩ := (listPos?_isSome_iff pCb _).mpr hb_pCb
          obtain ⟨px, hpx⟩ := (listPos?_isSome_iff pCb _).mpr hx_pCb
          have hs_ax : [preL[u.length]'(by omega), Cx[0]'hCx_pos].Sublist pCb :=
            List.Sublist.append (sublist_pair_of_mem_append (List.getElem_mem _) (List.getElem_mem hCx_pos))
              (List.nil_sublist _)
          have hs_xb : [Cx[0]'hCx_pos, bp[0]'hbp_pos].Sublist pCb := by
            dsimp only [pCb]; rw [List.append_assoc]
            exact List.Sublist.append (List.nil_sublist _)
              (sublist_pair_of_mem_append (List.getElem_mem hCx_pos) (List.getElem_mem hbp_pos))
          have hlt1 := sublist_two_pos_lt hnd_nb hs_ax hpa hpx
          have hlt2 := sublist_two_pos_lt hnd_nb hs_xb hpx hpb
          obtain ⟨ia, hia_lt, hia_eq⟩ := List.getElem_of_mem hmem_a
          obtain ⟨ib, hib_lt, hib_eq⟩ := List.getElem_of_mem hmem_b
          have hp_a2 := listPos?_append_middle u0 C v0 huv0 hnd_nb hia_lt
          have hp_b2 := listPos?_append_middle u0 C v0 huv0 hnd_nb hib_lt
          rw [hia_eq, hpa] at hp_a2; rw [hib_eq, hpb] at hp_b2
          have e1 := Option.some.inj hp_a2; have e2 := Option.some.inj hp_b2
          have hx_mem_C : Cx[0]'hCx_pos ∈ C := by
            have he := congrArg (fun l => l[px]?) (huv0.symm : u0Cv0 = pCb)
            have h1 : u0Cv0[px]? = some (C[px - u0.length]'(by omega)) := by
              dsimp only [u0Cv0]
              rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega),
                List.getElem?_eq_getElem (by omega)]
            obtain ⟨hpx_lt, hpx_eq⟩ := listPos?_eq_some hpx
            have hpx_eq' : pCb[px] = Cx[0]'hCx_pos := hpx_eq
            rw [List.getElem?_eq_getElem hpx_lt, hpx_eq'] at he
            rw [h1] at he; injection he with hval; rw [← hval]; exact List.getElem_mem _
          exact hCx_disj (Cx[0]'hCx_pos) hx_mem_C (List.getElem_mem hCx_pos)
  · intro m₀ hm₀
    have heq_e' : ord'.elems = preL ++ B_i.map φ ++ (sliceB ++ Bx_tail) ++ postL := hσ'_eq
    rw [heq_e']
    exact hhead_orig m₀ hm₀

/-- Replacing the map function in `mapOrderRestr` with an extensionally equal function leaves it unchanged. -/
theorem mapOrderRestr_congr_fn {n p q : Nat} (ρ : OrderRestr n p q) {φ ψ : Nat → Nat}
    (hfg : φ = ψ)
    (h1 : ∀ u v, φ u = φ v → u = v) (hin1 : ∀ u < n, φ u < n) (hs1 : ∀ v < n, ∃ u < n, φ u = v)
    (h2 : ∀ u v, ψ u = ψ v → u = v) (hin2 : ∀ u < n, ψ u < n) (hs2 : ∀ v < n, ∃ u < n, ψ u = v) :
    mapOrderRestr ρ φ h1 hin1 hs1 = mapOrderRestr ρ ψ h2 hin2 hs2 := by
  subst hfg; rfl

/-- Exact left-inverse recovery `claim2Inverse π x (claim2Forward ... ρ j) = some (ρ, j)`. -/
theorem claim2_left_inverse {n p q d : Nat} (π : Frame n) (x : Nat) (hx : x ∈ π.elems)
    (hmin : π.isChainMin x = true) (hd : π.size ≤ d) (hdm : d < p / q) (hdq : d < q)
    (ρ : OrderRestr n p q) (hcompat : RestrCompatFrame ρ π) (heq_min : x = ρ.blockOrderMin x)
    (j : Fin (p / q - d)) :
    claim2Inverse (d := d) π x hx hmin (claim2Forward π x hx hmin hd hdm hdq ρ j) = some (ρ, j) := by
  dsimp only [claim2Forward, claim2Inverse]
  have hxn : x < n := π.inRange x hx
  have hCx_idx := π.chainIdx_of_isChainMin hx hmin
  let Cx := π.chains[π.chainIdx x]'hCx_idx.1
  have hCx_mem : Cx ∈ π.chains := List.getElem_mem hCx_idx.1
  obtain ⟨Cx', hCx_get, hx_Cx', hCx_head'⟩ := hCx_idx.2
  have hCx_eq_sp : Cx' = Cx := Option.some.inj (hCx_get.symm.trans (List.getElem?_eq_getElem hCx_idx.1))
  have hx_Cx : x ∈ Cx := hCx_eq_sp ▸ hx_Cx'
  have hCx_head : Cx.head? = some x := hCx_eq_sp ▸ hCx_head'
  obtain ⟨hCx_pref, hCx_lt⟩ := claim2_chain_prefix hcompat hx hmin heq_min hd hdm hCx_mem hCx_head
  have hBi_spec := Classical.choose_spec (firstDisjointSmallBlock_isSome ρ π hd hdq)
  let B_i := (firstDisjointSmallBlock ρ π).getD ρ.bigBlock
  have hBi_eq : B_i = Classical.choose (firstDisjointSmallBlock_isSome ρ π hd hdq) := by
    dsimp only [B_i]; exact congrArg (fun o => o.getD ρ.bigBlock) hBi_spec.1
  have hBi_mem : B_i ∈ ρ.smallBlocks := hBi_eq ▸ hBi_spec.2.1
  have hBi_disj : ∀ u ∈ B_i, u ∉ π.elems := hBi_eq ▸ hBi_spec.2.2
  have hBi_len : B_i.length = p / q := ρ.small_lens B_i hBi_mem
  have hCx_in : ∀ u ∈ Cx, u < n := fun u hu => π.inRange u (List.mem_flatten.mpr ⟨Cx, hCx_mem, hu⟩)
  let sliceB := (B_i.drop j.val).take Cx.length
  let φ := swapPairList Cx sliceB
  have hBi_in : ∀ u ∈ B_i, u < n := fun u hu =>
    ρ.inRange u (by simp [List.flatten_cons, List.mem_append]; right; exact ⟨B_i, hBi_mem, hu⟩)
  have hs_in : ∀ u ∈ sliceB, u < n := fun u hu =>
    hBi_in u (List.mem_of_mem_drop (List.mem_of_mem_take hu))
  have hCx_len_le : Cx.length ≤ π.size := by
    obtain ⟨l1, l2, hsp⟩ := List.append_of_mem hCx_mem
    have hfl : π.elems = l1.flatten ++ Cx ++ l2.flatten := by
      show π.chains.flatten = _; rw [hsp, List.flatten_append, List.flatten_cons, List.append_assoc]
    change _ ≤ π.elems.length; rw [hfl]; simp only [List.length_append]; omega
  have hlen_s : sliceB.length = Cx.length := by
    dsimp only [sliceB]; rw [List.length_take, List.length_drop, hBi_len]; omega
  have hnd_Cx : Cx.Nodup := by
    obtain ⟨l1, l2, hsp⟩ := List.append_of_mem hCx_mem
    have hnd := π.nodup; change π.chains.flatten.Nodup at hnd
    rw [hsp, List.flatten_append, List.flatten_cons, List.nodup_append, List.nodup_append] at hnd
    exact hnd.2.1.1
  have hnd_Bi : B_i.Nodup := by
    obtain ⟨l1, l2, hsp⟩ := List.append_of_mem hBi_mem
    have hnd := ρ.nodup; rw [List.flatten_cons, hsp, List.flatten_append, List.flatten_cons,
      List.nodup_append, List.nodup_append, List.nodup_append] at hnd
    exact hnd.2.1.2.1.1
  have hnd_s : sliceB.Nodup := (hnd_Bi.sublist (List.drop_sublist _ _)).sublist (List.take_sublist _ _)
  have hnd_both : (Cx ++ sliceB).Nodup := List.nodup_append.mpr ⟨hnd_Cx, hnd_s, fun a ha b hb heq =>
    hBi_disj b (List.mem_of_mem_drop (List.mem_of_mem_take hb))
      (heq ▸ List.mem_flatten.mpr ⟨Cx, hCx_mem, ha⟩)⟩
  have hφ_inv : ∀ u, φ (φ u) = u := swapPairList_involutive hnd_both hlen_s.symm
  have hφ_inj : ∀ u v, φ u = φ v → u = v := fun u v h => by
    have := congrArg φ h; rwa [hφ_inv, hφ_inv] at this
  let ρ' := mapOrderRestr ρ φ hφ_inj (fun u hu => swapPairList_lt hCx_in hs_in hu)
    (fun u hu => ⟨φ u, swapPairList_lt hCx_in hs_in hu, hφ_inv u⟩)
  let R1 := (ρ.blockOf x).map φ
  have hB_mem := (ρ.blockOf_spec hxn).2.1
  have hR1_in : R1 ∈ ρ'.bigBlock :: ρ'.smallBlocks := by
    dsimp only [ρ', mapOrderRestr]
    rw [List.mem_cons]
    rcases List.mem_cons.mp hB_mem with h1 | h2
    · exact Or.inl (congrArg (·.map φ) h1)
    · exact Or.inr ((sortBlocksByMinNat_perm _).mem_iff.mpr (List.mem_map.mpr ⟨_, h2, rfl⟩))
  have hR1_sorted : R1 ∈ ρ'.allBlocksSorted := (ρ'.allBlocksSorted_spec.2.2).mem_iff.mpr hR1_in
  have hget_b : ρ'.allBlocksSorted[blockIndexIn R1 ρ'.allBlocksSorted]? = some R1 :=
    (getElem?_blockIndexIn hR1_sorted).2
  have hBx_spl : ρ.blockOf x = Cx ++ (ρ.blockOf x).drop Cx.length := by
    conv_lhs => rw [← List.take_append_drop Cx.length (ρ.blockOf x), ← hCx_pref]
  have hR1_pref : R1.take Cx.length = sliceB := by
    have : R1 = sliceB ++ ((ρ.blockOf x).drop Cx.length).map φ := by
      dsimp only [R1]; conv_lhs => rw [hBx_spl, List.map_append]
      rw [swapPairList_map_left hnd_both hlen_s.symm]
    rw [this, List.take_left' hlen_s]
  have hBi_map : B_i.map φ = B_i.take j.val ++ Cx ++ B_i.drop (j.val + Cx.length) :=
    map_block_swapPairList (by omega) hnd_Cx hnd_Bi fun u hu hmem =>
      hBi_disj u hu (List.mem_flatten.mpr ⟨Cx, hCx_mem, hmem⟩)
  have hBi'_mem : B_i.map φ ∈ ρ'.smallBlocks :=
    (sortBlocksByMinNat_perm _).mem_iff.mpr (List.mem_map.mpr ⟨B_i, hBi_mem, rfl⟩)
  have hx_Bi' : x ∈ B_i.map φ := by rw [hBi_map]; simp [hx_Cx]
  have hblock_x' : ρ'.blockOf x = B_i.map φ :=
    (ρ'.blockOf_spec hxn).2.2 (B_i.map φ) (List.mem_cons_of_mem _ hBi'_mem) hx_Bi'
  have hnd_Bi' : (B_i.map φ).Nodup := hnd_Bi.map hφ_inj
  have hpos_x : listPos? x (ρ'.blockOf x) = some j.val := by
    rw [hblock_x', hBi_map]
    have hBi_tk : (B_i.take j.val).length = j.val := by simp; omega
    have hcx_pos : 0 < Cx.length := List.length_pos_of_ne_nil (π.nonempty_chains Cx hCx_mem)
    have hp := listPos?_append_middle (B_i.take j.val) Cx (B_i.drop (j.val + Cx.length)) rfl
      (hBi_map ▸ hnd_Bi') hcx_pos
    cases hCx_eq : Cx with
    | nil => rw [hCx_eq] at hCx_head; cases hCx_head
    | cons a _ => simp [hCx_eq] at hCx_head; subst hCx_head; simpa [hCx_eq, hBi_tk] using hp
  rw [hget_b]; dsimp only
  split_ifs with hs_len' hnd_both' hs_in'
  · rw [hpos_x]; dsimp only
    split_ifs with hj'
    · refine congrArg some (Prod.ext ?_ (Fin.ext rfl))
      have hcg := mapOrderRestr_congr_fn ρ' (congrArg (swapPairList Cx) hR1_pref)
        (fun u v heq => by rw [hR1_pref] at heq; exact hφ_inj u v heq)
        (fun u hu => by rw [hR1_pref]; exact swapPairList_lt hCx_in hs_in hu)
        (fun u hu => ⟨swapPairList Cx (R1.take Cx.length) u,
          by rw [hR1_pref]; exact swapPairList_lt hCx_in hs_in hu,
          by rw [hR1_pref]; exact hφ_inv u⟩)
        hφ_inj (fun u hu => swapPairList_lt hCx_in hs_in hu)
        (fun u hu => ⟨φ u, swapPairList_lt hCx_in hs_in hu, hφ_inv u⟩)
      rw [hcg]
      exact mapOrderRestr_involutive ρ φ hφ_inv
        hφ_inj (fun u hu => swapPairList_lt hCx_in hs_in hu)
        (fun u hu => ⟨φ u, swapPairList_lt hCx_in hs_in hu, hφ_inv u⟩)
        hφ_inj (fun u hu => swapPairList_lt hCx_in hs_in hu)
        (fun u hu => ⟨φ u, swapPairList_lt hCx_in hs_in hu, hφ_inv u⟩)
    · exact absurd j.isLt hj'
  · rw [hR1_pref] at hs_in'; exact absurd hs_in hs_in'
  · rw [hR1_pref] at hnd_both'; exact absurd hnd_both hnd_both'
  · rw [hR1_pref] at hs_len'; exact absurd hlen_s hs_len'

/-- Cardinality inequality of **Claim 2 (`AT13_OP` p. 13, `[AT13-E2]`)**:
under `π.size ≤ d`, `d < m`, and `d < q`, `|A ∩ C| · (m - d) ≤ |A| · (q + 1)`. -/
theorem claim2_counting_bound {n p q d : Nat} (π : Frame n) (x : Nat) (hx : x ∈ π.elems)
    (hmin : π.isChainMin x = true) (hnf : x ∉ π.fixedMin)
    (hd : π.size ≤ d) (hdm : d < p / q) (hdq : d < q) :
    (claim2MinList (n := n) (p := p) (q := q) π x).length * (p / q - d) ≤
      (restrCompatList (n := n) (p := p) (q := q) π).length * (q + 1) := by
  let A := restrCompatList (n := n) (p := p) (q := q) π
  let AC := claim2MinList (n := n) (p := p) (q := q) π x
  let dom := AC.flatMap fun ρ => (List.finRange (p / q - d)).map fun j => (ρ, j)
  let cod := A.flatMap fun ρ' => (List.finRange (q + 1)).map fun b => (ρ', b)
  have hdom_len : dom.length = AC.length * (p / q - d) := by
    have hgen : ∀ L : List (OrderRestr n p q),
        (L.flatMap fun ρ => (List.finRange (p / q - d)).map fun j => (ρ, j)).length =
          L.length * (p / q - d) := by
      intro L; induction L with
      | nil => simp
      | cons a as ih => simp [List.flatMap_cons, List.length_append, List.length_finRange, ih, Nat.succ_mul]; omega
    exact hgen AC
  have hcod_len : cod.length = A.length * (q + 1) := by
    have hgen : ∀ L : List (OrderRestr n p q),
        (L.flatMap fun ρ' => (List.finRange (q + 1)).map fun b => (ρ', b)).length =
          L.length * (q + 1) := by
      intro L; induction L with
      | nil => simp
      | cons a as ih => simp [List.flatMap_cons, List.length_append, List.length_finRange, ih, Nat.succ_mul]; omega
    exact hgen A
  have hdom_nd : dom.Nodup := by
    have hgen : ∀ L : List (OrderRestr n p q), L.Nodup →
        (L.flatMap fun ρ => (List.finRange (p / q - d)).map fun j => (ρ, j)).Nodup := by
      intro L hL; induction L with
      | nil => simp
      | cons a as ih =>
          obtain ⟨ha_nin, has_nd⟩ := List.nodup_cons.mp hL
          simp only [List.flatMap_cons]
          refine List.nodup_append.mpr ⟨(List.nodup_finRange _).map (fun _ _ h => (Prod.mk.inj h).2),
            ih has_nd, fun u hu v hv heq => ?_⟩
          subst heq
          rcases List.mem_map.mp hu with ⟨_, _, rfl⟩
          rcases List.mem_flatMap.mp hv with ⟨b, hb, hbm⟩
          rcases List.mem_map.mp hbm with ⟨_, _, h2⟩
          injection h2 with hba _; exact ha_nin (hba ▸ hb)
    exact hgen AC ((nodup_restrCompatList π).filter _)
  let img := dom.map fun pr => claim2Forward π x hx hmin hd hdm hdq pr.1 pr.2
  have himg_len : img.length = dom.length := List.length_map _
  have himg_nd : img.Nodup := by
    have hdom_sub_mem : ∀ pr ∈ dom, RestrCompatFrame pr.1 π ∧ pr.1.blockOrderMin x = x := by
      intro ⟨ρ, j⟩ hpr
      rcases List.mem_flatMap.mp hpr with ⟨ρ₀, hρ₀, hjm⟩
      rcases List.mem_map.mp hjm with ⟨_, _, heq⟩
      have h1 : ρ = ρ₀ := congrArg Prod.fst heq.symm
      rw [h1]
      have hm := mem_claim2MinList.mp hρ₀
      exact ⟨hm.1, hm.2.symm⟩
    have hgen : ∀ L : List ({ r : OrderRestr n p q // True } × Unit), True := fun _ => trivial
    have hnd_gen : ∀ L : List (OrderRestr n p q × Fin (p / q - d)),
        L.Nodup → (∀ pr ∈ L, RestrCompatFrame pr.1 π ∧ pr.1.blockOrderMin x = x) →
        (L.map fun pr => claim2Forward π x hx hmin hd hdm hdq pr.1 pr.2).Nodup := by
      intro L hL hmemL; induction L with
      | nil => simp
      | cons a as ih =>
          obtain ⟨ha_nin, has_nd⟩ := List.nodup_cons.mp hL
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨fun hmem => ?_,
            ih has_nd (fun pr hpr => hmemL pr (List.mem_cons_of_mem a hpr))⟩
          rcases List.mem_map.mp hmem with ⟨b, hb, heq⟩
          have ha_s := hmemL a List.mem_cons_self
          have hb_s := hmemL b (List.mem_cons_of_mem a hb)
          have hinv := congrArg (claim2Inverse (d := d) π x hx hmin) heq
          rw [claim2_left_inverse π x hx hmin hd hdm hdq b.1 hb_s.1 hb_s.2.symm b.2,
            claim2_left_inverse π x hx hmin hd hdm hdq a.1 ha_s.1 ha_s.2.symm a.2] at hinv
          injection hinv with hp
          have hp' : b = a := Prod.ext (congrArg Prod.fst hp) (congrArg Prod.snd hp)
          exact ha_nin (hp' ▸ hb)
    exact hnd_gen dom hdom_nd hdom_sub_mem
  have himg_sub : ∀ y ∈ img, y ∈ cod := by
    intro y hy
    rcases List.mem_map.mp hy with ⟨⟨ρ, j⟩, hmem, rfl⟩
    have hρ_AC : ρ ∈ AC := by
      rcases List.mem_flatMap.mp hmem with ⟨ρ₀, hρ₀, hjm⟩
      rcases List.mem_map.mp hjm with ⟨_, _, he⟩
      have h1 : ρ = ρ₀ := congrArg Prod.fst he.symm
      exact h1 ▸ hρ₀
    have hm := mem_claim2MinList.mp hρ_AC
    have hcompat := mem_restrCompatList.mpr
      (claim2Forward_compat π x hx hmin hnf hd hdm hdq hm.1 hm.2 j)
    simp only [cod, List.mem_flatMap, List.mem_map]
    exact ⟨_, hcompat, _, List.mem_finRange _, rfl⟩
  have hle := (List.Nodup.subperm himg_nd himg_sub).length_le
  rw [himg_len, hdom_len, hcod_len] at hle
  exact hle

/-- **Explicit Claim 2 Negative Control (`[AT13-E2]`):** at `n = 8, p = 4, q = 2` (`m = 2 < d = 3`),
a frame `π` of size `3` (`C₀ = [0, 1, 2]`) compatible with `ρ` (`B₀ = [4,5,6,7], B₁ = [0,1],
B₂ = [2,3]`) satisfies `0 = ρ.blockOrderMin 0` while `C₀` spills outside `B₁` and `m - d = 0`. -/
theorem claim2_negctrl_d_ge_m :
    let m : Nat := 2
    let d : Nat := 3
    let B₀ : List Nat := [4, 5, 6, 7]
    let B₁ : List Nat := [0, 1]
    let B₂ : List Nat := [2, 3]
    let ρ : OrderRestr 8 4 2 :=
      { bigBlock := B₀
        smallBlocks := [B₁, B₂]
        q_pos := by decide
        m_pos := by decide
        q_dvd_p := by decide
        m_lt_big := by decide
        big_len := by decide
        small_len := by decide
        small_lens := fun B hB => by simp at hB; rcases hB with rfl | rfl <;> decide
        small_sorted := by decide
        nodup := by decide
        inRange := fun x hx => by
          simp only [B₀, B₁, B₂, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append,
            List.mem_cons, List.not_mem_nil, or_false] at hx
          omega
        complete := fun x hx => by
          rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7) with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide }
    let π : Frame 8 :=
      { chains := [[0, 1, 2]]
        fixedMin := []
        nonempty_chains := fun C hC => by simp at hC; rw [hC]; decide
        nodup := by decide
        inRange := fun x hx => by
          simp only [List.flatten_cons, List.flatten_nil, List.append_nil,
            List.mem_cons, List.not_mem_nil, or_false] at hx
          omega
        fixedMin_mem := fun _ h => nomatch h }
    RestrCompatFrame ρ π ∧ π.size ≤ d ∧ m < d ∧
      0 = ρ.blockOrderMin 0 ∧ m - d = 0 ∧ ¬ ([0, 1, 2] ⊆ ρ.blockOf 0) := by
  refine ⟨⟨{ elems := [0, 1, 2, 3, 4, 5, 6, 7]
             nodup := by decide
             inRange := fun x hx => by
               simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
               omega
             complete := fun x hx => by
               rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7) with
                 rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide },
    ⟨[[0, 1], [2, 3]], List.Perm.refl _, rfl⟩,
    ⟨by decide, fun C hC => by simp at hC; subst hC; exact ⟨[], [3, 4, 5, 6, 7], rfl⟩,
      fun _ h => nomatch h⟩⟩,
    by decide, by decide, ?_, by decide, ?_⟩
  · simp [OrderRestr.blockOrderMin, OrderRestr.blockOf]
  · intro hsub; have h2 : 2 ∈ ([0, 1, 2] : List Nat) := by simp
    have hm := hsub h2; simp [OrderRestr.blockOf] at hm

/-! ## Section 4: Elementary Bernoulli, `s^8` Schedule, `Lemma 3`, & `Lemma 2` -/

/-- Elementary integer Bernoulli bound (`[AT13-E3]`): for `s ≥ max 1 (8 * d)`, `(s + 4)^d < 2 * s^d`. -/
theorem elementary_bernoulli_bound (d s : Nat) (hs : max 1 (8 * d) ≤ s) :
    (s + 4) ^ d < 2 * s ^ d := by
  rcases d with _ | d'
  · simp
  · have hd : 1 ≤ d' + 1 := Nat.le_add_left 1 d'
    have h8 : 8 * (d' + 1) ≤ s := le_trans (le_max_right _ _) hs
    have hinv : ∀ k ≤ d' + 1, 1 ≤ k →
        (s + 4) ^ k * (2 * (d' + 1) - k) < s ^ k * (2 * (d' + 1)) := by
      intro k hk hk1
      induction k with
      | zero => omega
      | succ k' ih =>
          cases k' with
          | zero =>
              rw [pow_one, pow_one, show 2 * (d' + 1) - 1 = 2 * d' + 1 by omega]
              have hstep : (s + 4) * (2 * d' + 1) < s * (2 * (d' + 1)) := by nlinarith
              exact hstep
          | succ m =>
              have ihm := ih (by omega) (by omega)
              have hk'_le : 2 * (d' + 1) - (m + 1) = (2 * (d' + 1) - (m + 2)) + 1 := by omega
              have hstep : (s + 4) * (2 * (d' + 1) - (m + 2)) <
                  s * (2 * (d' + 1) - (m + 1)) := by
                have hA : 4 * (2 * (d' + 1) - (m + 2)) < s := by omega
                nlinarith
              have hpow_pos : 0 < (s + 4) ^ (m + 1) := pow_pos (by omega) _
              calc (s + 4) ^ (m + 2) * (2 * (d' + 1) - (m + 2))
                  = (s + 4) ^ (m + 1) * ((s + 4) * (2 * (d' + 1) - (m + 2))) := by ring
                _ < (s + 4) ^ (m + 1) * (s * (2 * (d' + 1) - (m + 1))) :=
                    Nat.mul_lt_mul_of_pos_left hstep hpow_pos
                _ = s * ((s + 4) ^ (m + 1) * (2 * (d' + 1) - (m + 1))) := by ring
                _ < s * (s ^ (m + 1) * (2 * (d' + 1))) :=
                    Nat.mul_lt_mul_of_pos_left ihm (by omega)
                _ = s ^ (m + 2) * (2 * (d' + 1)) := by ring
    have hfin := hinv (d' + 1) (Nat.le_refl _) hd
    have hsub : 2 * (d' + 1) - (d' + 1) = d' + 1 := by omega
    rw [hsub] at hfin
    nlinarith

/-- Exact rational form of the elementary Bernoulli bound: `((1 : ℚ) + 4 / (s : ℚ)) ^ d < 2`. -/
theorem bernoulli_rat_lt_two (d s : Nat) (hs : max 1 (8 * d) ≤ s) :
    ((1 : ℚ) + 4 / (s : ℚ)) ^ d < 2 := by
  have hs0 : (0 : ℚ) < s := Nat.cast_pos.mpr (by have := le_trans (le_max_left 1 (8 * d)) hs; omega)
  have hs_pow : (0 : ℚ) < (s : ℚ) ^ d := pow_pos hs0 d
  have h1 : ((1 : ℚ) + 4 / (s : ℚ)) = ((s + 4 : Nat) : ℚ) / (s : ℚ) := by
    rw [show (1 : ℚ) = (s : ℚ) / (s : ℚ) from (div_self hs0.ne').symm, ← add_div]
    push_cast; rfl
  rw [h1, div_pow, ← Nat.cast_pow, div_lt_iff₀ hs_pow, ← Nat.cast_pow,
    show (2 : ℚ) * ((s ^ d : Nat) : ℚ) = ((2 * s ^ d : Nat) : ℚ) by push_cast; ring]
  exact Nat.cast_lt.mpr (elementary_bernoulli_bound d s hs)

/-- Parameter validity and per-step rational slack bounds for the `s^8` schedule
(`n = s^8, p = s^4, q = s, m = s^3`, `[AT13-E3]`). -/
theorem eighthPowerSchedule_spec (d s : Nat) (hs : max 2 (8 * d) ≤ s) :
    let n := s ^ 8
    let p := s ^ 4
    let q := s
    0 < q ∧ 0 < p / q ∧ q * (p / q) = p ∧ p / q < n - p ∧ d < p / q ∧ d < q ∧ d < n - p ∧
    (d + 1) * (q + 1) * (p / q) * s ≤ 4 * (n - p - d) ∧
    (q + 1) * (q + 1) * s ≤ 4 * (p / q - d) := by
  have hs2 : 2 ≤ s := le_trans (le_max_left _ _) hs
  have h8d : 8 * d ≤ s := le_trans (le_max_right _ _) hs
  have hs4 : s ^ 4 = s * s ^ 3 := by ring
  have hdiv : s ^ 4 / s = s ^ 3 := by
    rw [hs4, Nat.mul_div_cancel_left _ (by omega)]
  have hpow3 : 8 ≤ s ^ 3 := by
    have : 2 ^ 3 ≤ s ^ 3 := Nat.pow_le_pow_left hs2 3; omega
  have hpow4 : 16 ≤ s ^ 4 := by
    have : 2 ^ 4 ≤ s ^ 4 := Nat.pow_le_pow_left hs2 4; omega
  have hpow8 : s ^ 8 = s ^ 4 * s ^ 4 := by ring
  have hsub1 : d + 1 ≤ s := by
    cases d with
    | zero => omega
    | succ d' => omega
  have hclaim2_mul : (s + 1) * (s + 1) * s ≤ 4 * (s ^ 3 - d) := by
    have hs3 : s ^ 3 = s * s * s := by ring
    have hd_le3 : d ≤ s ^ 3 := by nlinarith
    have hmul_sub : 4 * (s ^ 3 - d) = 4 * s ^ 3 - 4 * d := Nat.mul_sub_left_distrib 4 (s ^ 3) d
    have hnlin : (s + 1) * (s + 1) * s + 4 * d ≤ 4 * s ^ 3 := by
      have h4d : 4 * d ≤ 2 * s ^ 3 := by
        have : 8 * d ≤ s ^ 3 := by nlinarith
        omega
      nlinarith
    omega
  have hclaim1_mul : (d + 1) * (s + 1) * s ^ 3 * s ≤ 4 * (s ^ 8 - s ^ 4 - d) := by
    have hlhs : (d + 1) * (s + 1) * s ^ 3 * s ≤ s * (2 * s) * s ^ 4 := by
      have hm1 : (d + 1) * (s + 1) ≤ s * (2 * s) := Nat.mul_le_mul hsub1 (by omega)
      nlinarith
    have hs86 : 4 * s ^ 6 ≤ s ^ 8 := by
      have : s ^ 8 = s ^ 2 * s ^ 6 := by ring
      nlinarith
    have hs4d : s ^ 4 + d ≤ 2 * s ^ 4 := by
      have : d ≤ s ^ 4 := by nlinarith
      omega
    have h2s4 : 2 * s ^ 4 ≤ 2 * s ^ 6 := by nlinarith
    have hpow6 : s * (2 * s) * s ^ 4 = 2 * s ^ 6 := by ring
    have hsub_le : s ^ 4 + d ≤ s ^ 8 := by omega
    have hmul_sub : 4 * (s ^ 8 - s ^ 4 - d) = 4 * s ^ 8 - 4 * (s ^ 4 + d) := by
      rw [Nat.sub_sub, Nat.mul_sub_left_distrib]
    omega
  refine ⟨by omega, ?_, ?_, ?_, ?_, by omega, ?_, ?_, ?_⟩
  · rw [hdiv]; omega
  · rw [hdiv]; ring
  · rw [hdiv]; have : s ^ 3 + s ^ 4 < s ^ 4 * s ^ 4 := by nlinarith
    rw [← hpow8] at this; omega
  · rw [hdiv]; have : d < s ^ 3 := by nlinarith
    omega
  · have h1 : s ^ 4 + d < s ^ 4 * s ^ 4 := by nlinarith
    rw [← hpow8] at h1; omega
  · rw [hdiv]; exact hclaim1_mul
  · rw [hdiv]; exact hclaim2_mul

/-- `M^40` parameter schedule specialization (`s = M^5`, `n = M^40`, error `4 / M^5 ≤ 1 / M^4` for `M ≥ 4`). -/
theorem fortyPowerSchedule_error_le (M : Nat) (hM : 4 ≤ M) :
    ((4 : ℚ) / (M ^ 5 : Nat)) ≤ 1 / (M ^ 4 : Nat) := by
  have hpos5 : (0 : ℚ) < ((M ^ 5 : Nat) : ℚ) := Nat.cast_pos.mpr (pow_pos (by omega) 5)
  have hpos4 : (0 : ℚ) < ((M ^ 4 : Nat) : ℚ) := Nat.cast_pos.mpr (pow_pos (by omega) 4)
  rw [div_le_div_iff₀ hpos5 hpos4]
  norm_cast
  have hpow : M ^ 5 = M * M ^ 4 := by ring
  rw [hpow, one_mul]
  exact Nat.mul_le_mul_right (M ^ 4) hM

/-- Filter equivalence on `restrCompatList`: whenever every `ρ` compatible with `π'` is also
compatible with `π`, filtering `restrCompatList π` by `RestrCompatFrame · π'` equals `restrCompatList π'`. -/
theorem filter_restrCompatList_eq {n p q : Nat} {π π' : Frame n}
    (himp : ∀ ρ : OrderRestr n p q, RestrCompatFrame ρ π' → RestrCompatFrame ρ π) :
    ((restrCompatList (n := n) (p := p) (q := q) π).filter fun ρ =>
      @decide (RestrCompatFrame ρ π') (Classical.propDecidable _)) =
    restrCompatList (n := n) (p := p) (q := q) π' := by
  classical
  simp only [restrCompatList, List.filter_filter]
  apply List.filter_congr
  intro ρ _
  by_cases h' : RestrCompatFrame ρ π'
  · have h := himp ρ h'
    simp [h, h']
  · simp [h']

/-- Swapping nested sums over filter lengths and indicator sums. -/
theorem sum_filter_length_eq_map_count {α β : Type} (L : List α) (xs : List β) (P : α → β → Bool) :
    (xs.map fun b => (L.filter fun a => P a b).length).sum =
    (L.map fun a => (xs.map fun b => if P a b then 1 else 0).sum).sum := by
  induction L with
  | nil =>
      simp only [List.filter_nil, List.length_nil, List.map_nil, List.sum_nil]
      induction xs with
      | nil => simp
      | cons b bs ih => simp only [List.map_cons, List.sum_cons, Nat.zero_add]; exact ih
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, ← ih]
      clear ih
      induction xs with
      | nil => simp
      | cons b bs ihb =>
          simp only [List.map_cons, List.sum_cons]
          cases hP : P a b <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

/-- Core inductive algebra helper combining `ih_sum * s^(k-1) ≤ (s+4)^(k-1) * childSum` and
`childSum * s ≤ (s+4) * numA` into `ih_sum * s^k ≤ (s+4)^k * numA`. -/
theorem lem3_combine_pow_step {k s lhs childSum numA : Nat} (hk : 1 ≤ k)
    (h1 : lhs * s ^ (k - 1) ≤ (s + 4) ^ (k - 1) * childSum)
    (h2 : childSum * s ≤ (s + 4) * numA) :
    lhs * s ^ k ≤ (s + 4) ^ k * numA := by
  have hpow_k : s ^ k = s ^ (k - 1) * s := by
    rw [← pow_succ, show (k - 1) + 1 = k by omega]
  have hs4_pow : (s + 4) ^ k = (s + 4) ^ (k - 1) * (s + 4) := by
    rw [← pow_succ, show (k - 1) + 1 = k by omega]
  rw [hpow_k, hs4_pow]
  calc lhs * (s ^ (k - 1) * s)
      = (lhs * s ^ (k - 1)) * s := by ring
    _ ≤ ((s + 4) ^ (k - 1) * childSum) * s := Nat.mul_le_mul_right s h1
    _ = (s + 4) ^ (k - 1) * (childSum * s) := by ring
    _ ≤ (s + 4) ^ (k - 1) * ((s + 4) * numA) := Nat.mul_le_mul_left _ h2
    _ = (s + 4) ^ (k - 1) * (s + 4) * numA := by ring

/-- When `¬ RestrCompatFrame ρ T.rootFrame`, `T.restrictLeaves ρ = 0`. -/
theorem FrameDT.restrictLeaves_eq_zero_of_not_compat {n p q : Nat} {ρ : OrderRestr n p q} :
    ∀ T : FrameDT n, ¬ RestrCompatFrame ρ T.rootFrame → T.restrictLeaves ρ = 0
  | .leaf _ _, hnc => by
      dsimp only [FrameDT.rootFrame] at hnc
      simp only [FrameDT.restrictLeaves]
      rw [@decide_eq_false _ (Classical.propDecidable _) hnc]
      simp only [Bool.false_eq_true, ↓reduceIte]
  | .orderQuery _ _ _, hnc => by
      dsimp only [FrameDT.rootFrame] at hnc
      simp only [FrameDT.restrictLeaves]
      rw [@decide_eq_false _ (Classical.propDecidable _) hnc]
      simp only [Bool.false_eq_true, ↓reduceIte]
  | .predQuery _ _ _ _, hnc => by
      dsimp only [FrameDT.rootFrame] at hnc
      simp only [FrameDT.restrictLeaves]
      rw [@decide_eq_false _ (Classical.propDecidable _) hnc]
      simp only [Bool.false_eq_true, ↓reduceIte]

/-- Helper computing `(L.map f).sum` when `L` is mapped and summed by `foldl`. -/
theorem foldl_add_eq_map_sum {α : Type} (L : List α) (f : α → Nat) :
    ∀ acc : Nat, L.foldl (fun a x => a + f x) acc = acc + (L.map f).sum := by
  induction L with
  | nil => intro acc; simp
  | cons a as ih => intro acc; simp [List.foldl_cons, List.sum_cons, ih, Nat.add_assoc]

/-- Helper bounding `(B * C) ≤ X * D` from `B * M ≤ D * E` and `C * E * s ≤ 4 * M` (`M > 0`),
specialized for Claims 1 and 2 in `Lemma 3`:
given `numSmall * M ≤ numAll * E`, `C * E * s ≤ 4 * M`, and `sumChild ≤ numAll + numSmall * C`,
yields `sumChild * s ≤ (s + 4) * numAll`. -/
theorem lem3_step_ratio_mul {sumChild numAll numSmall C M E s : Nat}
    (hM : 0 < M)
    (hsum : sumChild ≤ numAll + numSmall * C)
    (hcount : numSmall * M ≤ numAll * E)
    (hslack : C * E * s ≤ 4 * M) :
    sumChild * s ≤ (s + 4) * numAll := by
  have h1 : sumChild * s * M ≤ numAll * s * M + (numSmall * M) * (C * s) := by
    have ha : sumChild * s * M ≤ (numAll + numSmall * C) * s * M :=
      Nat.mul_le_mul_right M (Nat.mul_le_mul_right s hsum)
    nlinarith
  have h2 : (numSmall * M) * (C * s) ≤ (numAll * E) * (C * s) :=
    Nat.mul_le_mul_right (C * s) hcount
  have h3 : (numAll * E) * (C * s) = numAll * (C * E * s) := by ring
  have h4 : numAll * (C * E * s) ≤ numAll * (4 * M) :=
    Nat.mul_le_mul_left numAll hslack
  have h5 : sumChild * s * M ≤ ((s + 4) * numAll) * M := by nlinarith
  exact Nat.le_of_mul_le_mul_right h5 hM

/-- Helper swapping nested sums over `(ρ ∈ L)` and `(c ∈ cs)` where each `c` filters by compatibility. -/
theorem sum_filter_children_eq {n p q : Nat} (cs : List (FrameDT n)) (L : List (OrderRestr n p q)) :
    (cs.map fun T =>
      ((L.filter fun ρ => @decide (RestrCompatFrame ρ T.rootFrame) (Classical.propDecidable _)).map
        fun ρ => T.restrictLeaves ρ).sum).sum =
    (L.map fun ρ => (cs.map fun T => T.restrictLeaves ρ).sum).sum := by
  induction L with
  | nil =>
      simp only [List.filter_nil, List.map_nil, List.sum_nil]
      induction cs with
      | nil => rfl
      | cons t ts ih => simp only [List.map_cons, List.sum_cons, Nat.zero_add]; exact ih
  | cons ρ Ls ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [← ih]
      clear ih
      induction cs with
      | nil => simp
      | cons T Ts iht =>
          simp only [List.map_cons, List.sum_cons]
          cases hd : @decide (RestrCompatFrame ρ T.rootFrame) (Classical.propDecidable _) with
          | true =>
              have hf : (ρ :: Ls).filter
                  (fun ρ' => @decide (RestrCompatFrame ρ' T.rootFrame) (Classical.propDecidable _)) =
                  ρ :: Ls.filter
                    (fun ρ' => @decide (RestrCompatFrame ρ' T.rootFrame) (Classical.propDecidable _)) := by
                rw [List.filter_cons]; simp only [hd, ↓reduceIte]
              rw [hf, List.map_cons, List.sum_cons]
              omega
          | false =>
              have hnc : ¬ RestrCompatFrame ρ T.rootFrame := fun h => by
                rw [@decide_eq_true _ (Classical.propDecidable _) h] at hd
                cases hd
              have h0 := FrameDT.restrictLeaves_eq_zero_of_not_compat T hnc
              have hf : (ρ :: Ls).filter
                  (fun ρ' => @decide (RestrCompatFrame ρ' T.rootFrame) (Classical.propDecidable _)) =
                  Ls.filter
                    (fun ρ' => @decide (RestrCompatFrame ρ' T.rootFrame) (Classical.propDecidable _)) := by
                rw [List.filter_cons]; simp only [hd, Bool.false_eq_true, ↓reduceIte]
              rw [hf, h0]
              omega

/-- Padding an averaging bound from smaller depth `T'.depth` up to parent depth `D` using `s ≤ s + 4`. -/
theorem lem3_pad_depth {s : Nat} (T' : FrameDT (s ^ 8)) (D : Nat) (hD : T'.depth ≤ D)
    (hih : ((restrCompatList (n := s ^ 8) (p := s ^ 4) (q := s) T'.rootFrame).map
      (fun ρ => T'.restrictLeaves ρ)).sum * s ^ T'.depth ≤
    (s + 4) ^ T'.depth *
      (restrCompatList (n := s ^ 8) (p := s ^ 4) (q := s) T'.rootFrame).length) :
    ((restrCompatList (n := s ^ 8) (p := s ^ 4) (q := s) T'.rootFrame).map
      (fun ρ => T'.restrictLeaves ρ)).sum * s ^ D ≤
    (s + 4) ^ D *
      (restrCompatList (n := s ^ 8) (p := s ^ 4) (q := s) T'.rootFrame).length := by
  set d0 := T'.depth
  calc ((restrCompatList (n := s ^ 8) (p := s ^ 4) (q := s) T'.rootFrame).map
        (fun ρ => T'.restrictLeaves ρ)).sum * s ^ D
      = (((restrCompatList (n := s ^ 8) (p := s ^ 4) (q := s) T'.rootFrame).map
          (fun ρ => T'.restrictLeaves ρ)).sum * s ^ d0) * s ^ (D - d0) := by
          rw [Nat.mul_assoc, ← pow_add, show d0 + (D - d0) = D by omega]
    _ ≤ ((s + 4) ^ d0 *
          (restrCompatList (n := s ^ 8) (p := s ^ 4) (q := s) T'.rootFrame).length) * s ^ (D - d0) :=
          Nat.mul_le_mul_right _ hih
    _ ≤ ((s + 4) ^ d0 *
          (restrCompatList (n := s ^ 8) (p := s ^ 4) (q := s) T'.rootFrame).length) *
          (s + 4) ^ (D - d0) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = (s + 4) ^ D *
          (restrCompatList (n := s ^ 8) (p := s ^ 4) (q := s) T'.rootFrame).length := by
          rw [Nat.mul_right_comm, ← pow_add, show d0 + (D - d0) = D by omega]

/-- Rewriting a guarded indicator sum over a list `L` to a sum over `L.filter`. -/
theorem sum_ite_notin_eq_filter_map {n : Nat} (S : List Nat) (f : Fin n → Nat) :
    ∀ L : List (Fin n),
      (L.map fun z => if z.val ∈ S then 0 else f z).sum =
      ((L.filter fun z => !decide (z.val ∈ S)).map f).sum
  | [] => rfl
  | z :: zs => by
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      by_cases hz : z.val ∈ S
      · simp only [hz, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact sum_ite_notin_eq_filter_map S f zs
      · simp only [hz, decide_false, Bool.not_false, ↓reduceIte, List.map_cons, List.sum_cons,
          sum_ite_notin_eq_filter_map S f zs]

/-- Splitting a conjunctive list filter into an outer filter followed by a mapped indicator sum. -/
theorem length_filter_and_eq_filter_map {α : Type} (Q P : α → Bool) :
    ∀ L : List α,
      (L.filter fun z => Q z && P z).length =
      ((L.filter Q).map fun z => if P z then 1 else 0).sum
  | [] => rfl
  | z :: zs => by
      simp only [List.filter_cons]
      cases hQ : Q z <;> cases hP : P z
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          length_filter_and_eq_filter_map Q P zs]
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          length_filter_and_eq_filter_map Q P zs]
      · simp only [hP, Bool.true_and, Bool.false_eq_true, ↓reduceIte, List.map_cons,
          List.sum_cons, Nat.zero_add, length_filter_and_eq_filter_map Q P zs]
      · simp only [hP, Bool.true_and, ↓reduceIte, List.length_cons, List.map_cons,
          List.sum_cons, length_filter_and_eq_filter_map Q P zs]; omega

/-- Rewriting `(L.filter Q).length` as a sum of `0/1` indicators. -/
theorem length_filter_eq_map_ite {α : Type} (Q : α → Bool) :
    ∀ L : List α,
      (L.filter Q).length = (L.map fun x => if Q x then 1 else 0).sum
  | [] => rfl
  | x :: xs => by
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases hQ : Q x <;>
        simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons,
          length_filter_eq_map_ite Q xs] <;> omega

/-- Summing two mapped functions elementwise over a list equals mapping their sum. -/
theorem sum_map_add {α : Type} (f g : α → Nat) :
    ∀ L : List α, (L.map f).sum + (L.map g).sum = (L.map fun x => f x + g x).sum
  | [] => rfl
  | x :: xs => by
      simp only [List.map_cons, List.sum_cons]
      have := sum_map_add f g xs
      omega

/-- **Lemma 3 (`AT13_OP` p. 10–13, `at13_lem3_tree_averaging`):**
For every valid `FrameDT (s^8)` `T` with `T.rootFrame.size + T.depth ≤ k`, `max 2 (8 * k) ≤ s`,
and `n = s^8, p = s^4, q = s`:
`(A_{T.rootFrame}.map (T.restrictLeaves)).sum * s ^ T.depth ≤ (s + 4) ^ T.depth * |A_{T.rootFrame}|`. -/
theorem at13_lem3_tree_averaging {k s : Nat} (hs : max 2 (8 * k) ≤ s) :
    ∀ (T : FrameDT (s ^ 8)), T.Valid → T.rootFrame.size + T.depth ≤ k →
      ((restrCompatList (n := s ^ 8) (p := s ^ 4) (q := s) T.rootFrame).map
        (fun ρ => T.restrictLeaves ρ)).sum * s ^ T.depth ≤
      (s + 4) ^ T.depth *
        (restrCompatList (n := s ^ 8) (p := s ^ 4) (q := s) T.rootFrame).length
  | .leaf π out, hval, hbound => by
      simp only [FrameDT.rootFrame, FrameDT.depth, pow_zero, Nat.mul_one, Nat.one_mul]
      have hgen : ∀ L : List (OrderRestr (s ^ 8) (s ^ 4) s),
          (∀ ρ ∈ L, RestrCompatFrame ρ π) →
          (L.map fun ρ => (FrameDT.leaf π out).restrictLeaves ρ).sum ≤ L.length := by
        intro L hL; induction L with
        | nil => simp
        | cons ρ Ls ih =>
            have h1 := hL ρ List.mem_cons_self
            simp only [FrameDT.restrictLeaves, List.map_cons, List.sum_cons, List.length_cons,
              @decide_eq_true _ (Classical.propDecidable _) h1, ↓reduceIte]
            have hih := ih fun r hr => hL r (List.mem_cons_of_mem ρ hr)
            dsimp only [FrameDT.restrictLeaves] at hih
            omega
      exact hgen _ fun _ h => mem_restrCompatList.mp h
  | .orderQuery π x ch, hval, hbound => by
      have ⟨hx, hnx, hch_spec⟩ := hval
      dsimp only [FrameDT.rootFrame] at hbound
      have hd_pos : 1 ≤ (FrameDT.orderQuery π x ch).depth := by simp [FrameDT.depth]
      have hk_ge1 : 1 ≤ k := by omega
      have hsched := eighthPowerSchedule_spec (k - 1) s (le_trans (max_le_max_left 2 (by omega)) hs)
      have hchild_ih : ∀ i : Fin (π.numChains + 1),
          ((restrCompatList (n := s ^ 8) (p := s ^ 4) (q := s) (ch i).rootFrame).map
            (fun ρ => (ch i).restrictLeaves ρ)).sum * s ^ ((FrameDT.orderQuery π x ch).depth - 1) ≤
          (s + 4) ^ ((FrameDT.orderQuery π x ch).depth - 1) *
            (restrCompatList (n := s ^ 8) (p := s ^ 4) (q := s) (ch i).rootFrame).length := by
        intro i
        have hci_dep : (ch i).depth ≤ (FrameDT.orderQuery π x ch).depth - 1 := by
          have hfold_ge : ∀ (L : List (Fin (π.numChains + 1))) (init : Nat) (x : Fin (π.numChains + 1)),
              x ∈ L → (ch x).depth ≤ L.foldl (fun m j => max m (ch j).depth) init := by
            intro L; induction L with
            | nil => intro _ _ hx'; cases hx'
            | cons a as ihf =>
                intro init z hz
                simp only [List.foldl_cons]
                rcases List.mem_cons.mp hz with rfl | hmem
                · have hmono : ∀ (M : List (Fin (π.numChains + 1))) (m₀ : Nat),
                      m₀ ≤ M.foldl (fun m j => max m (ch j).depth) m₀ := by
                    intro M; induction M with
                    | nil => intro m₀; exact Nat.le_refl m₀
                    | cons b bs ihm =>
                        intro m₀; simp only [List.foldl_cons]
                        exact le_trans (le_max_left _ _) (ihm _)
                  exact le_trans (le_max_right init _) (hmono as _)
                · exact ihf _ z hmem
          have h1 := hfold_ge (List.finRange (π.numChains + 1)) 0 i (List.mem_finRange i)
          simp only [FrameDT.depth] at *; omega
        have hci_sz : (ch i).rootFrame.size ≤ π.size + 1 := by
          rw [(hch_spec i).1]; exact π.size_insertSingleton x hx hnx i.val |> Nat.le_of_eq
        have hci_bd : (ch i).rootFrame.size + (ch i).depth ≤ k := by omega
        exact lem3_pad_depth (ch i) ((FrameDT.orderQuery π x ch).depth - 1) hci_dep
          (at13_lem3_tree_averaging hs (ch i) (hch_spec i).2 hci_bd)
      let cs := (List.finRange (π.numChains + 1)).map ch
      let Aπ := restrCompatList (n := s ^ 8) (p := s ^ 4) (q := s) π
      have hcompat_parent : ∀ i : Fin (π.numChains + 1),
          ∀ ρ : OrderRestr (s ^ 8) (s ^ 4) s, RestrCompatFrame ρ (ch i).rootFrame → RestrCompatFrame ρ π := by
        intro i ρ ⟨ord, hρ, hci⟩
        rw [(hch_spec i).1] at hci
        refine ⟨ord, hρ, List.Sublist.trans (π.insertSingleton_sublist x hx hnx i.val) hci.1,
          fun C hC => hci.2.1 C (by
            have hs' := List.take_append_drop i.val π.chains; rw [← hs', List.mem_append] at hC
            simp only [Frame.insertSingleton, List.mem_append]; exact hC.elim (fun h1 => Or.inl (Or.inl h1)) Or.inr),
          hci.2.2⟩
      have hLHS_eq : (Aπ.map fun ρ => (FrameDT.orderQuery π x ch).restrictLeaves ρ).sum =
          (cs.map fun T =>
            ((restrCompatList (n := s ^ 8) (p := s ^ 4) (q := s) T.rootFrame).map
              fun ρ => T.restrictLeaves ρ).sum).sum := by
        have h1 : (Aπ.map fun ρ => (FrameDT.orderQuery π x ch).restrictLeaves ρ).sum =
            (Aπ.map fun ρ => (cs.map fun T => T.restrictLeaves ρ).sum).sum := by
          apply congrArg List.sum; apply List.map_congr_left; intro ρ hρ
          have hc := mem_restrCompatList.mp hρ
          simp only [FrameDT.restrictLeaves, @decide_eq_true _ (Classical.propDecidable _) hc, ↓reduceIte, cs]
          rw [foldl_add_eq_map_sum _ (fun i => (ch i).restrictLeaves ρ) 0, Nat.zero_add, List.map_map]
          rfl
        rw [h1, ← sum_filter_children_eq cs Aπ]
        apply congrArg List.sum; simp only [cs, List.map_map]
        apply List.map_congr_left; intro i _
        dsimp only [Function.comp_def, Aπ]
        rw [filter_restrCompatList_eq (hcompat_parent i)]
      have hsum_ih : (Aπ.map fun ρ => (FrameDT.orderQuery π x ch).restrictLeaves ρ).sum *
          s ^ ((FrameDT.orderQuery π x ch).depth - 1) ≤
          (s + 4) ^ ((FrameDT.orderQuery π x ch).depth - 1) *
            ((List.finRange (π.numChains + 1)).map fun i =>
              (restrCompatList (n := s ^ 8) (p := s ^ 4) (q := s) (ch i).rootFrame).length).sum := by
        rw [hLHS_eq]
        have hgen : ∀ (fs : List (Fin (π.numChains + 1))),
            ((fs.map ch).map fun T =>
              ((restrCompatList (n := s ^ 8) (p := s ^ 4) (q := s) T.rootFrame).map
                fun ρ => T.restrictLeaves ρ).sum).sum * s ^ ((FrameDT.orderQuery π x ch).depth - 1) ≤
            (s + 4) ^ ((FrameDT.orderQuery π x ch).depth - 1) *
              (fs.map fun i =>
                (restrCompatList (n := s ^ 8) (p := s ^ 4) (q := s) (ch i).rootFrame).length).sum := by
          intro fs; induction fs with
          | nil => simp
          | cons i is ihi =>
              simp only [List.map_cons, List.sum_cons, Nat.add_mul, Nat.mul_add]
              exact Nat.add_le_add (hchild_ih i) ihi
        exact hgen (List.finRange (π.numChains + 1))
      have hchildSum_eq : ((List.finRange (π.numChains + 1)).map fun i =>
          (restrCompatList (n := s ^ 8) (p := s ^ 4) (q := s) (ch i).rootFrame).length).sum =
          (Aπ.map fun ρ => (FrameDT.orderQuery π x ch).survivingChildCount ρ).sum := by
        have hperm_eq : ∀ i : Fin (π.numChains + 1),
            (restrCompatList (n := s ^ 8) (p := s ^ 4) (q := s) (ch i).rootFrame).length =
            (Aπ.filter fun ρ => @decide (RestrCompatFrame ρ (ch i).rootFrame) (Classical.propDecidable _)).length :=
          fun i => congrArg List.length (filter_restrCompatList_eq (hcompat_parent i)).symm
        simp_rw [hperm_eq]
        rw [sum_filter_length_eq_map_count Aπ (List.finRange (π.numChains + 1))
          (fun ρ i => @decide (RestrCompatFrame ρ (ch i).rootFrame) (Classical.propDecidable _))]
        apply congrArg List.sum; apply List.map_congr_left; intro ρ _
        simp only [FrameDT.survivingChildCount]
        exact (length_filter_eq_map_ite _ (List.finRange (π.numChains + 1))).symm
      have hclaim1_sum := claim1_sum_children_le (n := s ^ 8) (p := s ^ 4) (q := s) π x ch
        (fun i => ⟨hx, hnx, (hch_spec i).1⟩)
      have hclaim1_cnt := claim1_counting_bound (n := s ^ 8) (p := s ^ 4) (q := s) (d := k - 1)
        π x hx hnx (by omega)
      have hslack : (π.size + 1) * ((s + 1) * (s ^ 4 / s)) * s ≤ 4 * (s ^ 8 - s ^ 4 - (k - 1)) := by
        have hsz1 : π.size + 1 ≤ (k - 1) + 1 := by omega
        have h1 := Nat.mul_le_mul_right ((s + 1) * (s ^ 4 / s) * s) hsz1
        have h2 : (π.size + 1) * ((s + 1) * (s ^ 4 / s)) * s ≤
            ((k - 1) + 1) * (s + 1) * (s ^ 4 / s) * s := by nlinarith
        exact le_trans h2 hsched.2.2.2.2.2.2.2.1
      have hstep_ratio := lem3_step_ratio_mul (M := s ^ 8 - s ^ 4 - (k - 1)) (E := (s + 1) * (s ^ 4 / s))
        (by have := hsched.2.2.2.2.2.2.1; omega) hclaim1_sum
        (by rw [← Nat.mul_assoc]; exact hclaim1_cnt) hslack
      dsimp only [Aπ] at hsum_ih
      rw [← hchildSum_eq] at hstep_ratio
      dsimp only [FrameDT.rootFrame]
      exact lem3_combine_pow_step hd_pos hsum_ih hstep_ratio
  | .predQuery π x onNew onExtra, hval, hbound => by
      have ⟨hx, hmin, hnf, hnew_spec, hextra_root, hextra_val⟩ := hval
      dsimp only [FrameDT.rootFrame] at hbound
      have hd_pos : 1 ≤ (FrameDT.predQuery π x onNew onExtra).depth := by simp [FrameDT.depth]
      have hk_ge1 : 1 ≤ k := by omega
      have hsched := eighthPowerSchedule_spec (k - 1) s (le_trans (max_le_max_left 2 (by omega)) hs)
      have hdep_new : ∀ z : Fin (s ^ 8), z.val ∉ π.elems →
          (onNew z).depth ≤ (FrameDT.predQuery π x onNew onExtra).depth - 1 := fun z _ => by
        have hfold_ge : ∀ (L : List (Fin (s ^ 8))) (init : Nat) (z₀ : Fin (s ^ 8)),
            z₀ ∈ L → (onNew z₀).depth ≤ L.foldl (fun m w => max m (onNew w).depth) init := by
          intro L; induction L with
          | nil => intro _ _ hz'; cases hz'
          | cons a as ihf =>
              intro init w hw
              simp only [List.foldl_cons]
              rcases List.mem_cons.mp hw with rfl | hmem
              · have hmono : ∀ (M : List (Fin (s ^ 8))) (m₀ : Nat),
                      m₀ ≤ M.foldl (fun m j => max m (onNew j).depth) m₀ := by
                  intro M; induction M with
                  | nil => intro m₀; exact Nat.le_refl m₀
                  | cons b bs ihm =>
                      intro m₀; simp only [List.foldl_cons]
                      exact le_trans (le_max_left _ _) (ihm _)
                exact le_trans (le_max_right init _) (hmono as _)
              · exact ihf _ w hmem
        have h1 := hfold_ge (List.finRange (s ^ 8)) 0 z (List.mem_finRange z)
        simp only [FrameDT.depth] at *; omega
      have hdep_ext : onExtra.depth ≤ (FrameDT.predQuery π x onNew onExtra).depth - 1 := by
        simp only [FrameDT.depth]; omega
      have hih_new : ∀ z : Fin (s ^ 8), ∀ hz : z.val ∉ π.elems,
          ((restrCompatList (n := s ^ 8) (p := s ^ 4) (q := s) (onNew z).rootFrame).map
            (fun ρ => (onNew z).restrictLeaves ρ)).sum *
            s ^ ((FrameDT.predQuery π x onNew onExtra).depth - 1) ≤
          (s + 4) ^ ((FrameDT.predQuery π x onNew onExtra).depth - 1) *
            (restrCompatList (n := s ^ 8) (p := s ^ 4) (q := s) (onNew z).rootFrame).length :=
        fun z hz => by
          have hsz_new : (onNew z).rootFrame.size ≤ π.size + 1 := by
            rw [(hnew_spec z hz).1]; exact π.size_prependToChain_le _ _ _ _
          have hdl := hdep_new z hz
          exact lem3_pad_depth (onNew z) ((FrameDT.predQuery π x onNew onExtra).depth - 1) hdl
            (at13_lem3_tree_averaging hs (onNew z) (hnew_spec z hz).2 (by omega))
      have hih_ext :
          ((restrCompatList (n := s ^ 8) (p := s ^ 4) (q := s) onExtra.rootFrame).map
            (fun ρ => onExtra.restrictLeaves ρ)).sum *
            s ^ ((FrameDT.predQuery π x onNew onExtra).depth - 1) ≤
          (s + 4) ^ ((FrameDT.predQuery π x onNew onExtra).depth - 1) *
            (restrCompatList (n := s ^ 8) (p := s ^ 4) (q := s) onExtra.rootFrame).length :=
        have hsz_ext : onExtra.rootFrame.size ≤ π.size + 1 := by
          rw [hextra_root]; split_ifs
          · simp only [Frame.lockMin, Frame.size, Frame.elems]; exact Nat.le_succ _
          · rw [π.size_mergeWithPrev]; exact Nat.le_succ _
        lem3_pad_depth onExtra ((FrameDT.predQuery π x onNew onExtra).depth - 1) hdep_ext
          (at13_lem3_tree_averaging hs onExtra hextra_val (by omega))
      let Aπ := restrCompatList (n := s ^ 8) (p := s ^ 4) (q := s) π
      have hcompat_new : ∀ z : Fin (s ^ 8), ∀ hz : z.val ∉ π.elems,
          ∀ ρ : OrderRestr (s ^ 8) (s ^ 4) s, RestrCompatFrame ρ (onNew z).rootFrame → RestrCompatFrame ρ π := by
        intro z hz ρ ⟨ord, hρ, hci⟩
        rw [(hnew_spec z hz).1] at hci
        refine ⟨ord, hρ, List.Sublist.trans (π.prependToChain_sublist _ z.val z.isLt hz) hci.1,
          fun C hC => ?_, fun m₀ hm₀ => hci.2.2 m₀ (by
            cases hget : π.chains[π.chainIdx x]? with
            | none => simpa [Frame.prependToChain, hget] using hm₀
            | some C₀ => simpa [Frame.prependToChain, hget] using hm₀)⟩
        cases hget : π.chains[π.chainIdx x]? with
        | none =>
            have hC' : C ∈ (π.prependToChain (π.chainIdx x) z.val z.isLt hz).chains := by
              simp [Frame.prependToChain, hget, hC]
            exact hci.2.1 C hC'
        | some C₀ =>
            have hsp := list_split_at_getElem? π.chains hget
            rw [hsp, List.mem_append, List.mem_append, List.mem_singleton] at hC
            rcases hC with (h1 | rfl) | h2
            · exact hci.2.1 C (by simp [Frame.prependToChain, hget, h1])
            · obtain ⟨pre, suf, hord_eq⟩ := hci.2.1 (z.val :: C) (by simp [Frame.prependToChain, hget])
              exact ⟨pre ++ [z.val], suf, by simpa [List.append_assoc] using hord_eq⟩
            · exact hci.2.1 C (by simp [Frame.prependToChain, hget, h2])
      have hcompat_ext : ∀ ρ : OrderRestr (s ^ 8) (s ^ 4) s,
          RestrCompatFrame ρ onExtra.rootFrame → RestrCompatFrame ρ π := by
        intro ρ ⟨ord, hρ, hci⟩
        rw [hextra_root] at hci
        split_ifs at hci with h0
        · exact ⟨ord, hρ, hci.1, hci.2.1, fun m₀ hm₀ => hci.2.2 m₀ (List.mem_cons_of_mem x hm₀)⟩
        · have hflat := π.mergeWithPrev_elems (π.chainIdx x)
          refine ⟨ord, hρ, by rw [← hflat]; exact hci.1, fun C hC => ?_, fun m₀ hm₀ => ?_⟩
          · cases hidx_eq : π.chainIdx x with
            | zero =>
                have hcm : (π.mergeWithPrev (π.chainIdx x)).chains = π.chains := by
                  simp [Frame.mergeWithPrev, mergeChainsAt, hidx_eq]
                exact hci.2.1 C (by rw [hcm]; exact hC)
            | succ idx' =>
                cases h1 : π.chains[idx']? with
                | none =>
                    have hcm : (π.mergeWithPrev (π.chainIdx x)).chains = π.chains := by
                      simp [Frame.mergeWithPrev, mergeChainsAt, hidx_eq, h1]
                    exact hci.2.1 C (by rw [hcm]; exact hC)
                | some C₁ =>
                    cases h2 : π.chains[idx' + 1]? with
                    | none =>
                        have hcm : (π.mergeWithPrev (π.chainIdx x)).chains = π.chains := by
                          simp [Frame.mergeWithPrev, mergeChainsAt, hidx_eq, h1, h2]
                        exact hci.2.1 C (by rw [hcm]; exact hC)
                    | some C₂ =>
                        have hsp := list_split_two_at_getElem? π.chains h1 h2
                        rw [hsp, List.mem_append, List.mem_append, List.mem_cons, List.mem_singleton] at hC
                        rcases hC with (ha | rfl | rfl) | hd
                        · exact hci.2.1 C (by simp [Frame.mergeWithPrev, mergeChainsAt, hidx_eq, h1, h2, ha])
                        · obtain ⟨pre, suf, hord_eq⟩ := hci.2.1 (C ++ C₂)
                            (by simp [Frame.mergeWithPrev, mergeChainsAt, hidx_eq, h1, h2])
                          exact ⟨pre, C₂ ++ suf, by simpa [List.append_assoc] using hord_eq⟩
                        · obtain ⟨pre, suf, hord_eq⟩ := hci.2.1 (C₁ ++ C)
                            (by simp [Frame.mergeWithPrev, mergeChainsAt, hidx_eq, h1, h2])
                          exact ⟨pre ++ C₁, suf, by simpa [List.append_assoc] using hord_eq⟩
                        · exact hci.2.1 C (by simp [Frame.mergeWithPrev, mergeChainsAt, hidx_eq, h1, h2, hd])
          · cases hidx_eq : π.chainIdx x with
            | zero =>
                have hfm : (π.mergeWithPrev (π.chainIdx x)).fixedMin = π.fixedMin := by
                  simp [Frame.mergeWithPrev]
                exact hci.2.2 m₀ (by rw [hfm]; exact hm₀)
            | succ idx' =>
                have hfm : (π.mergeWithPrev (π.chainIdx x)).fixedMin = π.fixedMin := by
                  simp [Frame.mergeWithPrev]
                exact hci.2.2 m₀ (by rw [hfm]; exact hm₀)
      let freshZs := (List.finRange (s ^ 8)).filter (fun z => !decide (z.val ∈ π.elems))
      let freshChildren := freshZs.map onNew
      let allChildren := onExtra :: freshChildren
      have hLHS_eq : (Aπ.map fun ρ => (FrameDT.predQuery π x onNew onExtra).restrictLeaves ρ).sum =
          (allChildren.map fun T =>
            ((restrCompatList (n := s ^ 8) (p := s ^ 4) (q := s) T.rootFrame).map
              fun ρ => T.restrictLeaves ρ).sum).sum := by
        have h1 : (Aπ.map fun ρ => (FrameDT.predQuery π x onNew onExtra).restrictLeaves ρ).sum =
            (Aπ.map fun ρ => (allChildren.map fun T => T.restrictLeaves ρ).sum).sum := by
          apply congrArg List.sum; apply List.map_congr_left; intro ρ hρ
          have hc := mem_restrCompatList.mp hρ
          simp only [FrameDT.restrictLeaves, @decide_eq_true _ (Classical.propDecidable _) hc,
            ↓reduceIte, allChildren, List.map_cons, List.sum_cons]
          rw [foldl_add_eq_map_sum _ (fun z => if z.val ∈ π.elems then 0 else (onNew z).restrictLeaves ρ) 0,
            Nat.zero_add, Nat.add_comm]
          congr 1
          simp only [freshChildren, List.map_map]
          exact sum_ite_notin_eq_filter_map π.elems (fun z => (onNew z).restrictLeaves ρ) (List.finRange (s ^ 8))
        rw [h1, ← sum_filter_children_eq allChildren Aπ]
        apply congrArg List.sum
        simp only [allChildren, freshChildren, List.map_cons, List.map_map]
        congr 1
        · exact congrArg (fun L => (L.map onExtra.restrictLeaves).sum) (filter_restrCompatList_eq hcompat_ext)
        · apply List.map_congr_left; intro z hz
          have hnz : z.val ∉ π.elems := by
            have := (List.mem_filter.mp hz).2
            simpa [Bool.not_eq_true', decide_eq_false_iff_not] using this
          exact congrArg (fun L => (L.map (onNew z).restrictLeaves).sum)
            (filter_restrCompatList_eq (hcompat_new z hnz))
      have hsum_ih : (Aπ.map fun ρ => (FrameDT.predQuery π x onNew onExtra).restrictLeaves ρ).sum *
          s ^ ((FrameDT.predQuery π x onNew onExtra).depth - 1) ≤
          (s + 4) ^ ((FrameDT.predQuery π x onNew onExtra).depth - 1) *
            ((restrCompatList (n := s ^ 8) (p := s ^ 4) (q := s) onExtra.rootFrame).length +
              (freshZs.map fun z =>
                (restrCompatList (n := s ^ 8) (p := s ^ 4) (q := s) (onNew z).rootFrame).length).sum) := by
        rw [hLHS_eq]
        simp only [allChildren, List.map_cons, List.sum_cons, Nat.add_mul, Nat.mul_add]
        refine Nat.add_le_add hih_ext ?_
        have hgen : ∀ fs : List (Fin (s ^ 8)),
            (∀ z ∈ fs, z.val ∉ π.elems) →
            ((fs.map onNew).map fun T =>
              ((restrCompatList (n := s ^ 8) (p := s ^ 4) (q := s) T.rootFrame).map
                fun ρ => T.restrictLeaves ρ).sum).sum *
              s ^ ((FrameDT.predQuery π x onNew onExtra).depth - 1) ≤
            (s + 4) ^ ((FrameDT.predQuery π x onNew onExtra).depth - 1) *
              (fs.map fun z =>
                (restrCompatList (n := s ^ 8) (p := s ^ 4) (q := s) (onNew z).rootFrame).length).sum := by
          intro fs hfs; induction fs with
          | nil => simp
          | cons z zs ihz =>
              simp only [List.map_cons, List.sum_cons, Nat.add_mul, Nat.mul_add]
              exact Nat.add_le_add (hih_new z (hfs z List.mem_cons_self))
                (ihz fun w hw => hfs w (List.mem_cons_of_mem z hw))
        exact hgen freshZs fun z hz => by
          have := (List.mem_filter.mp hz).2
          simpa [Bool.not_eq_true', decide_eq_false_iff_not] using this
      have hchildSum_eq :
          ((restrCompatList (n := s ^ 8) (p := s ^ 4) (q := s) onExtra.rootFrame).length +
            (freshZs.map fun z =>
              (restrCompatList (n := s ^ 8) (p := s ^ 4) (q := s) (onNew z).rootFrame).length).sum) =
          (Aπ.map fun ρ => (FrameDT.predQuery π x onNew onExtra).survivingChildCount ρ).sum := by
        rw [(filter_restrCompatList_eq hcompat_ext).symm |> congrArg List.length]
        have hfeq : (freshZs.map fun z =>
            (restrCompatList (n := s ^ 8) (p := s ^ 4) (q := s) (onNew z).rootFrame).length) =
            (freshZs.map fun z => (Aπ.filter fun ρ =>
              @decide (RestrCompatFrame ρ (onNew z).rootFrame) (Classical.propDecidable _)).length) := by
          apply List.map_congr_left; intro z hz
          have hnz : z.val ∉ π.elems := by
            have := (List.mem_filter.mp hz).2
            simpa [Bool.not_eq_true', decide_eq_false_iff_not] using this
          exact congrArg List.length (filter_restrCompatList_eq (hcompat_new z hnz)).symm
        rw [hfeq, sum_filter_length_eq_map_count Aπ freshZs
          (fun ρ z => @decide (RestrCompatFrame ρ (onNew z).rootFrame) (Classical.propDecidable _)),
          length_filter_eq_map_ite _ Aπ, sum_map_add]
        apply congrArg List.sum; apply List.map_congr_left; intro ρ _
        simp only [FrameDT.survivingChildCount, freshZs]
        rw [length_filter_and_eq_filter_map]
        exact Nat.add_comm _ _
      have hclaim2_sum := claim2_sum_children_le (n := s ^ 8) (p := s ^ 4) (q := s) π x onNew onExtra
        hx hmin (fun z hz => (hnew_spec z hz).1) hextra_root
      have hclaim2_cnt := claim2_counting_bound (n := s ^ 8) (p := s ^ 4) (q := s) (d := k - 1)
        π x hx hmin hnf (by omega) hsched.2.2.2.2.1 hsched.2.2.2.2.2.1
      have hstep_ratio := lem3_step_ratio_mul (M := s ^ 4 / s - (k - 1)) (E := s + 1)
        (by have := hsched.2.2.2.2.1; omega) hclaim2_sum hclaim2_cnt hsched.2.2.2.2.2.2.2.2
      dsimp only [Aπ] at hsum_ih
      rw [← hchildSum_eq] at hstep_ratio
      dsimp only [FrameDT.rootFrame]
      exact lem3_combine_pow_step hd_pos hsum_ih hstep_ratio

/-- Root specialization of **Lemma 3** (`π = emptyFrame (s^8)`): under `max 2 (8 * T.depth) ≤ s`,
the total surviving leaves over all restrictions in `R(s^8, s^4, s)` is strictly less than
`2 * |allOrderRestr (s^8) (s^4) s|` (strict `< 2` rational average). -/
theorem at13_lem3_root_strict_lt_two {s : Nat} (T : FrameDT (s ^ 8)) (hval : T.Valid)
    (hroot : T.rootFrame = emptyFrame (s ^ 8)) (hs : max 2 (8 * T.depth) ≤ s) :
    ((allOrderRestr (s ^ 8) (s ^ 4) s).map (fun ρ => T.restrictLeaves ρ)).sum <
      2 * (allOrderRestr (s ^ 8) (s ^ 4) s).length ∧
    (((allOrderRestr (s ^ 8) (s ^ 4) s).map (fun ρ => T.restrictLeaves ρ)).sum : ℚ) /
      ((allOrderRestr (s ^ 8) (s ^ 4) s).length : ℚ) < 2 := by
  have hsched := eighthPowerSchedule_spec T.depth s hs
  have hempty : restrCompatList (n := s ^ 8) (p := s ^ 4) (q := s) (emptyFrame (s ^ 8)) =
      allOrderRestr (s ^ 8) (s ^ 4) s := by
    simp only [restrCompatList]
    exact List.filter_eq_self.mpr fun ρ _ =>
      @decide_eq_true _ (Classical.propDecidable _) (restrCompat_emptyFrame ρ)
  have hbound : T.rootFrame.size + T.depth ≤ T.depth := by
    rw [hroot]; simp [emptyFrame, Frame.size, Frame.elems]
  have hlem := at13_lem3_tree_averaging (k := T.depth) (s := s) hs T hval hbound
  rw [hroot, hempty] at hlem
  have hbern := elementary_bernoulli_bound T.depth s
    (Nat.max_le.mpr ⟨by have := le_trans (le_max_left 2 _) hs; omega, le_trans (le_max_right 2 _) hs⟩)
  have hne : allOrderRestr (s ^ 8) (s ^ 4) s ≠ [] :=
    allOrderRestr_nonempty hsched.1 hsched.2.1 hsched.2.2.1 hsched.2.2.2.1
  have hlen_pos : 0 < (allOrderRestr (s ^ 8) (s ^ 4) s).length := List.length_pos_of_ne_nil hne
  have hs_pow_pos : 0 < s ^ T.depth := pow_pos (by have := le_trans (le_max_left _ _) hs; omega) _
  have hmul_lt : ((allOrderRestr (s ^ 8) (s ^ 4) s).map (fun ρ => T.restrictLeaves ρ)).sum * s ^ T.depth <
      (2 * (allOrderRestr (s ^ 8) (s ^ 4) s).length) * s ^ T.depth := by
    calc _ ≤ (s + 4) ^ T.depth * (allOrderRestr (s ^ 8) (s ^ 4) s).length := hlem
      _ < (2 * s ^ T.depth) * (allOrderRestr (s ^ 8) (s ^ 4) s).length :=
          Nat.mul_lt_mul_of_pos_right hbern hlen_pos
      _ = (2 * (allOrderRestr (s ^ 8) (s ^ 4) s).length) * s ^ T.depth := by ring
  have hlt_nat : ((allOrderRestr (s ^ 8) (s ^ 4) s).map (fun ρ => T.restrictLeaves ρ)).sum <
      2 * (allOrderRestr (s ^ 8) (s ^ 4) s).length :=
    Nat.lt_of_mul_lt_mul_right hmul_lt
  refine ⟨hlt_nat, ?_⟩
  have hlen_q : (0 : ℚ) < ((allOrderRestr (s ^ 8) (s ^ 4) s).length : ℚ) := Nat.cast_pos.mpr hlen_pos
  rw [div_lt_iff₀ hlen_q]
  norm_cast

/-- **Lemma 2 (`AT13_OP` p. 8–10, `at13_lem2_avoiding_pair_exists`):**
Given `t ≥ 3`, depth bound `d`, `s ≥ max 2 (8 * d)`, and `t` clocked functions `f_fn : Fin t → RelPV1Func 1`
whose compiled `FrameDT (s^8)` trees have depth `≤ d`, there exist a restriction
`ρ ∈ R(s^8, s^4, s)` and a target `v < t * t` such that NO `u : Fin t` and NO total order
`ord` compatible with `ρ` outputs `v` on `f_fn u` evaluated at `u`! -/
theorem at13_lem2_avoiding_pair_exists {t d s : Nat} (ht : 3 ≤ t) (hs : max 2 (8 * d) ≤ s)
    (f_fn : Fin t → RelPV1Func 1)
    (hdepth : ∀ u : Fin t, (relPV1ToFrameDT (s ^ 8) (f_fn u) (fun _ => u.val)).depth ≤ d) :
    ∃ (ρ : OrderRestr (s ^ 8) (s ^ 4) s) (v : Nat), v < t * t ∧
      ∀ (u : Fin t) (ord : TotalOrderList (s ^ 8)), ρ.CompatibleOrder ord →
        evalRelPV1 (encodeTwoOracle (stdTwoOracle (s ^ 8) ord)) (f_fn u) (fun _ => u.val) ≠ v := by
  let Ts : Fin t → FrameDT (s ^ 8) := fun u => relPV1ToFrameDT (s ^ 8) (f_fn u) (fun _ => u.val)
  let R := allOrderRestr (s ^ 8) (s ^ 4) s
  have hsched := eighthPowerSchedule_spec d s hs
  have hR_ne : R ≠ [] := allOrderRestr_nonempty hsched.1 hsched.2.1 hsched.2.2.1 hsched.2.2.2.1
  have hR_pos : 0 < R.length := List.length_pos_of_ne_nil hR_ne
  have hsum_u : ∀ u : Fin t, (R.map fun ρ => (Ts u).restrictLeaves ρ).sum < 2 * R.length := fun u =>
    at13_lem3_root_strict_lt_two (Ts u) (relPV1ToFrameDT_valid _ _ _) (relPV1ToFrameDT_rootFrame _ _ _)
      (le_trans (max_le_max_left 2 (Nat.mul_le_mul_left 8 (hdepth u))) hs) |>.1
  have hsum_total : (R.map fun ρ => ((List.finRange t).map fun u => (Ts u).restrictLeaves ρ).sum).sum <
      2 * t * R.length := by
    have hswap : (R.map fun ρ => ((List.finRange t).map fun u => (Ts u).restrictLeaves ρ).sum).sum =
        ((List.finRange t).map fun u => (R.map fun ρ => (Ts u).restrictLeaves ρ).sum).sum := by
      clear hsum_u
      induction R with
      | nil =>
          simp only [List.map_nil, List.sum_nil]
          induction (List.finRange t) with
          | nil => simp
          | cons a as ih => rw [List.map_cons, List.sum_cons, ← ih]; rfl
      | cons ρ Ls ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          clear ih
          induction (List.finRange t) with
          | nil => simp
          | cons a as iha => simp only [List.map_cons, List.sum_cons]; omega
    rw [hswap]
    have hlt_all : ∀ us : List (Fin t), us ≠ [] →
        (us.map fun u => (R.map fun ρ => (Ts u).restrictLeaves ρ).sum).sum <
        us.length * (2 * R.length) := by
      intro us hus; induction us with
      | nil => exact absurd rfl hus
      | cons a as ih =>
          cases as with
          | nil => simpa using hsum_u a
          | cons b bs =>
              have iha := ih (by simp)
              rw [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul,
                Nat.add_comm ((b :: bs).length * (2 * R.length))]
              exact Nat.add_lt_add (hsum_u a) iha
    have hfne : List.finRange t ≠ [] := by
      intro hemp; have := congrArg List.length hemp; simp at this; omega
    have hres := hlt_all (List.finRange t) hfne
    rw [List.length_finRange] at hres
    simpa [Nat.mul_comm, Nat.mul_assoc] using hres
  have hex_rho : ∃ ρ ∈ R, ((List.finRange t).map fun u => (Ts u).restrictLeaves ρ).sum < 2 * t := by
    by_contra hnone
    have hge_all : ∀ ρ ∈ R, 2 * t ≤ ((List.finRange t).map fun u => (Ts u).restrictLeaves ρ).sum :=
      fun ρ hρ => by by_contra hlt; exact hnone ⟨ρ, hρ, by omega⟩
    have hge_sum : ∀ L : List (OrderRestr (s ^ 8) (s ^ 4) s),
        (∀ ρ ∈ L, 2 * t ≤ ((List.finRange t).map fun u => (Ts u).restrictLeaves ρ).sum) →
        2 * t * L.length ≤ (L.map fun ρ => ((List.finRange t).map fun u => (Ts u).restrictLeaves ρ).sum).sum := by
      intro L hL; induction L with
      | nil => simp
      | cons ρ Ls ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
          have h1 := hL ρ List.mem_cons_self
          have h2 := ih (fun r hr => hL r (List.mem_cons_of_mem ρ hr))
          omega
    have := hge_sum R hge_all
    omega
  obtain ⟨ρ, _, hρ_sum⟩ := hex_rho
  let outs := (List.finRange t).flatMap fun u => (Ts u).survivingOutputs ρ
  have houts_len : outs.length < t * t := by
    have hlen_eq : outs.length = ((List.finRange t).map fun u => (Ts u).restrictLeaves ρ).sum := by
      have hlen_gen : ∀ L : List (Fin t),
          (L.flatMap fun u => (Ts u).survivingOutputs ρ).length =
          (L.map fun u => (Ts u).restrictLeaves ρ).sum := fun L => by
        induction L with
        | nil => simp
        | cons u us ih =>
            simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
              (Ts u).survivingOutputs_length_eq ρ, ih]
      exact hlen_gen (List.finRange t)
    have ht2 : 2 * t ≤ t * t := by nlinarith
    omega
  have hex_v : ∃ v ∈ List.range (t * t), v ∉ outs := by
    by_contra hall
    have hsub : ∀ v ∈ List.range (t * t), v ∈ outs := fun v hv => by
      by_contra hnout; exact hall ⟨v, hv, hnout⟩
    have hle := (List.Nodup.subperm List.nodup_range hsub).length_le
    rw [List.length_range] at hle
    omega
  obtain ⟨v, hv_range, hv_out⟩ := hex_v
  refine ⟨ρ, v, List.mem_range.mp hv_range, fun u ord hρ_ord heq => ?_⟩
  have hleaf := relPV1ToFrameDT_surviving_leaf (s ^ 8) (f_fn u) (fun _ => u.val) ρ ord hρ_ord
  rw [heq] at hleaf
  have hmem := ((Ts u).hasSurvivingLeaf_iff_mem_survivingOutputs ρ v).mp hleaf
  exact hv_out (List.mem_flatMap.mpr ⟨u, List.mem_finRange u, hmem⟩)

end PNP.AT13OPRestrictionAveraging

