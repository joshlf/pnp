/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ReadOnceNBPProofCore
import PNP.AlekhnovichRazborovTseitinWidthLB

/-!
# Exponential `2 ^ Ω(n)` Expander-Tseitin Lower Bounds for `1-NBP(∧)` and `OBDD(∧, reorder)`

Formalizes the unconditional exponential `2 ^ Ω(n)` lower bound on constant-degree expander
Tseitin tautologies (with arbitrary satisfiable extension axioms) for projection-free `1-NBP(∧)`,
`1-BP(∧)`, `OBDD(∧, reorder)`, and `OBDD(∧)` (Itsykson, Knop, Romashchenko, & Sokolov 2020,
`doi:10.1017/jsl.2019.53`):

1. **Explicit Mixing & Two-Hop Connectivity Expander (`Section 1`):**
   - Constructs `explicitMixExpanderGraph n` (`n ≥ 144`) from deterministic cycle shifts
     `1 .. 15` (`30` cycle neighbors) together with `128` canonical permutations (`Δ ≤ 286`).
   - Proves small-set expansion (`|extNbrs G U| > min |U| (n / 4)` for `1 ≤ |U| ≤ n / 2`),
     linear-set edge mixing (every two disjoint vertex sets of size `≥ n / 12` share an edge),
     and connectivity of `G[V \ I]` after removing any `2`-hop independent set `I` of size
     `≤ n / 4`.
2. **Tseitin Progress Measure & Uniform Cycle-Space Marginals (`Section 2`):**
   - Tracks scaled unsatisfied wrong-parity configurations `badScaled S v` and total progress
     `phiScaled G charge S`.
   - Identifies the first proof step `k*` exceeding `(4 / 9) * n * 2 ^ 286`, proves `9 * |W| ≥ |W₀|`
     for a minimum-loss vertex `v₀`, and extracts `≥ (55 / 144) * n - 1` active vertices `U_good`.
3. **Conditioned Rectangle AM-GM Bound (`Section 3`):**
   - Constructs a cycle-space homomorphism `ψ : H_prod → ker(∂)` over any `2`-hop independent
     set `I ⊆ B_U` (`|I| ≤ n / 4`) via connected walks in `G[V \ I]`, proves the integer
     AM-GM bound `512 * (x₀ * y₀ + x₁ * y₁) ≤ 481 * (2 * N)`, and inductively proves
     `512 ^ |I| * |P_mid| ≤ 481 ^ |I| * |W₀|`.
4. **Vertex-Touch Splitting & Main Lower Bounds (`Section 4`):**
   - Splits accepting traces by touched vertex count inside `U_good \ {v₀}`, forces a
     `≥ n / 12` cut boundary `B_U` via expander mixing, extracts a linear-size `2`-hop
     independent set `I`, and deduces `2 ^ (n / 64000000) ≤ P.totalSize` for `1-NBP(∧)` (even
     with arbitrary satisfiable extension axioms), `1-BP(∧)`, `OBDD(∧, reorder)`, and `OBDD(∧)`.
-/

namespace PNP.OBDDReorderExpanderTseitinLB

open Classical
open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.GraphOrderingPrincipleCore
open PNP.ABSRWGenerator (fallPow fallPow_succ_succ succ_pow_le_three_mul_pow)
open PNP.AlekhnovichRazborovTseitinWidthLB
open PNP.ReadOnceNBPProofCore

/-! ## Section 1: Explicit Mixing Expander Graph and Two-Hop Removal Connectivity -/

private def mixLookupBij {n : Nat} (f : List (Fin n × Fin n)) (u : Fin n) : Fin n :=
  (f.find? (fun p => p.1 == u)).elim u Prod.snd

private def mixLookupBijInv {n : Nat} (f : List (Fin n × Fin n)) (v : Fin n) : Fin n :=
  (f.find? (fun p => p.2 == v)).elim v Prod.fst

private def mixMapsInto {n : Nat} (U T : List (Fin n)) (f : List (Fin n × Fin n)) : Bool :=
  U.all fun u => f.any fun p => decide (p.1 = u) && decide (p.2 ∈ T)

private theorem mix_mem_allBijMaps_spec {n : Nat} :
    ∀ (dom avail : List (Fin n)) (f : List (Fin n × Fin n)),
      avail.Nodup → f ∈ allBijMaps dom avail →
      f.map Prod.fst = dom ∧ (f.map Prod.snd).Nodup ∧ ∀ v ∈ f.map Prod.snd, v ∈ avail
  | [], _, f, _, hf => by obtain rfl := List.mem_singleton.mp hf; exact ⟨rfl, List.nodup_nil, fun _ h => nomatch h⟩
  | u :: us, avail, f, hav, hf => by
      obtain ⟨v, hv, hf1⟩ := List.mem_flatMap.mp hf; obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.mp hf1
      obtain ⟨h1, h2, h3⟩ := mix_mem_allBijMaps_spec us (avail.erase v) f₀ (mix_nodup_erase v hav) hf₀
      refine ⟨by simp [h1], List.nodup_cons.mpr ⟨fun hmem =>
        ((mix_mem_erase_iff hav).mp (h3 v hmem)).2 rfl, h2⟩, fun z hz => ?_⟩
      simp only [List.map_cons, List.mem_cons] at hz
      rcases hz with rfl | hz0
      · exact hv
      · exact List.mem_of_mem_erase (h3 z hz0)

private theorem mix_allBijMaps_nodup {n : Nat} :
    ∀ (dom avail : List (Fin n)), avail.Nodup → (allBijMaps dom avail).Nodup
  | [], _, _ => List.nodup_singleton []
  | _ :: us, avail, hav => by
      dsimp only [allBijMaps]
      refine mix_nodup_flatMap hav
        (fun v _ => (mix_allBijMaps_nodup us (avail.erase v) (mix_nodup_erase v hav)).map
          (fun _ _ h => (List.cons.inj h).2))
        (fun v1 _ v2 _ hne b hb1 hb2 => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb1; obtain ⟨_, _, hcons⟩ := List.mem_map.mp hb2
          exact hne (Prod.mk.inj (List.cons.inj hcons).1).2.symm)

private theorem mix_mapsInto_cons_of_not_mem {n : Nat} (x v : Fin n)
    (dom avail U T : List (Fin n)) (hav : avail.Nodup) (hx : x ∉ dom)
    (f : List (Fin n × Fin n)) (hf : f ∈ allBijMaps dom avail) :
    mixMapsInto U T ((x, v) :: f) =
      if x ∈ U then (if v ∈ T then mixMapsInto (U.filter (fun u => decide (u ≠ x))) T f else false)
      else mixMapsInto U T f := by
  have hno_x : ∀ p ∈ f, p.1 ≠ x := fun p hp heq => by
    have hmem : p.1 ∈ f.map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩
    rw [(mix_mem_allBijMaps_spec dom avail f hav hf).1, heq] at hmem; exact hx hmem
  by_cases hxU : x ∈ U
  · simp only [hxU, ↓reduceIte]
    by_cases hvT : v ∈ T
    · simp only [hvT, ↓reduceIte, mixMapsInto]; apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, List.mem_filter, decide_eq_true_eq, List.any_cons, Bool.or_eq_true,
        Bool.and_eq_true, List.any_eq_true]
      exact ⟨fun h u ⟨hu, hux⟩ => (h u hu).elim (fun hhd => absurd hhd.1.symm hux) id,
        fun h u hu => if hux : u = x then Or.inl ⟨hux.symm, hvT⟩ else Or.inr (h u ⟨hu, hux⟩)⟩
    · simp only [hvT, ↓reduceIte]; apply Bool.eq_false_iff.mpr; intro h
      have hx' := (List.all_eq_true.mp h) x hxU
      simp only [List.any_cons, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hx'
      rcases hx' with ⟨_, hv'⟩ | ⟨p, hp, hpx, _⟩; exact hvT hv'; exact hno_x p hp hpx
  · simp only [hxU, ↓reduceIte, mixMapsInto]; apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true, List.any_cons, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
    exact ⟨fun h u hu => (h u hu).elim (fun ⟨hxu, _⟩ => absurd (hxu ▸ hu) hxU) id, fun h u hu => Or.inr (h u hu)⟩

private theorem mix_allBijMaps_swap_le {n : Nat} (a b : Fin n) (us avail U T : List (Fin n)) (hav : avail.Nodup) :
    ((allBijMaps (a :: b :: us) avail).filter (mixMapsInto U T)).length ≤
      ((allBijMaps (b :: a :: us) avail).filter (mixMapsInto U T)).length := by
  let g : List (Fin n × Fin n) → List (Fin n × Fin n)
    | (x1, v1) :: (x2, v2) :: rest => (x2, v2) :: (x1, v1) :: rest | other => other
  let l1 := (allBijMaps (a :: b :: us) avail).filter (mixMapsInto U T)
  let l2 := (allBijMaps (b :: a :: us) avail).filter (mixMapsInto U T)
  have hg : ∀ f ∈ allBijMaps (a :: b :: us) avail,
      g f ∈ allBijMaps (b :: a :: us) avail ∧ mixMapsInto U T (g f) = mixMapsInto U T f ∧ g (g f) = f := by
    intro f hf; dsimp only [allBijMaps] at hf
    obtain ⟨va, hva, hf1⟩ := List.mem_flatMap.mp hf; obtain ⟨f1, hf1m, rfl⟩ := List.mem_map.mp hf1
    obtain ⟨vb, hvb, hf2⟩ := List.mem_flatMap.mp hf1m; obtain ⟨f0, hf0, rfl⟩ := List.mem_map.mp hf2
    obtain ⟨hvb_av, hne_ba⟩ := (mix_mem_erase_iff hav).mp hvb
    have hva_er : va ∈ avail.erase vb := (mix_mem_erase_iff hav).mpr ⟨hva, hne_ba.symm⟩
    have hf0' : f0 ∈ allBijMaps us ((avail.erase vb).erase va) := by rwa [mix_erase_comm vb va avail]
    refine ⟨List.mem_flatMap.mpr ⟨vb, hvb_av, List.mem_map.mpr ⟨(a, va) :: f0,
      List.mem_flatMap.mpr ⟨va, hva_er, List.mem_map.mpr ⟨f0, hf0', rfl⟩⟩, rfl⟩⟩, ?_, rfl⟩
    dsimp only [g, mixMapsInto]; congr 1; funext u; simp only [List.any_cons, Bool.or_left_comm]
  have hmap_nd : (l1.map g).Nodup := mix_nodup_map_on ((mix_allBijMaps_nodup (a :: b :: us) avail hav).filter _)
    fun x hx y hy hxy => by
      have hx' := (hg x (List.mem_filter.mp hx).1).2.2; have hy' := (hg y (List.mem_filter.mp hy).1).2.2
      calc x = g (g x) := hx'.symm
        _ = g (g y) := congrArg g hxy
        _ = y := hy'
  have hsub : ∀ z ∈ l1.map g, z ∈ l2 := fun z hz => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hz; obtain ⟨hfm, hfo⟩ := List.mem_filter.mp hf
    obtain ⟨hgm, heq, _⟩ := hg f hfm; exact List.mem_filter.mpr ⟨hgm, heq ▸ hfo⟩
  simpa [List.length_map] using mix_nodup_len_le _ _ hmap_nd hsub

private theorem mix_allBijMaps_swap_filter {n : Nat} (a b : Fin n) (us avail U T : List (Fin n)) (hav : avail.Nodup) :
    ((allBijMaps (a :: b :: us) avail).filter (mixMapsInto U T)).length =
      ((allBijMaps (b :: a :: us) avail).filter (mixMapsInto U T)).length :=
  Nat.le_antisymm (mix_allBijMaps_swap_le a b us avail U T hav) (mix_allBijMaps_swap_le b a us avail U T hav)

private theorem mix_allBijMaps_perm_filter {n : Nat} :
    ∀ {dom₁ dom₂ : List (Fin n)}, dom₁.Perm dom₂ → dom₁.Nodup → ∀ (avail U T : List (Fin n)), avail.Nodup →
      ((allBijMaps dom₁ avail).filter (mixMapsInto U T)).length =
        ((allBijMaps dom₂ avail).filter (mixMapsInto U T)).length
  | [], [], .nil, _, _, _, _, _ => rfl
  | x :: l₁, _ :: l₂, .cons _ h, hnd, avail, U, T, hav => by
      obtain ⟨hx1, hl1⟩ := List.nodup_cons.mp hnd
      have hx2 : x ∉ l₂ := fun hx => hx1 (h.mem_iff.mpr hx)
      have hterm : ∀ v ∈ avail,
          (((allBijMaps l₁ (avail.erase v)).map (fun f => (x, v) :: f)).filter (mixMapsInto U T)).length =
          (((allBijMaps l₂ (avail.erase v)).map (fun f => (x, v) :: f)).filter (mixMapsInto U T)).length := by
        intro v _
        have hhelp : ∀ (l : List (Fin n)), x ∉ l →
            (((allBijMaps l (avail.erase v)).map (fun f => (x, v) :: f)).filter (mixMapsInto U T)).length =
            ((allBijMaps l (avail.erase v)).filter (fun f => if x ∈ U then
              (if v ∈ T then mixMapsInto (U.filter (fun u => decide (u ≠ x))) T f else false)
              else mixMapsInto U T f)).length := fun l hl_no => by
          rw [List.filter_map, List.length_map]; congr 1
          exact List.filter_congr fun f hf =>
            mix_mapsInto_cons_of_not_mem x v l (avail.erase v) U T (mix_nodup_erase v hav) hl_no f hf
        rw [hhelp l₁ hx1, hhelp l₂ hx2]
        by_cases hxU : x ∈ U
        · simp only [hxU, ↓reduceIte]
          by_cases hvT : v ∈ T
          · simp only [hvT, ↓reduceIte]
            exact mix_allBijMaps_perm_filter h hl1 (avail.erase v)
              (U.filter (fun u => decide (u ≠ x))) T (mix_nodup_erase v hav)
          · simp only [hvT, ↓reduceIte, List.filter_false]
        · simp only [hxU, ↓reduceIte]
          exact mix_allBijMaps_perm_filter h hl1 (avail.erase v) U T (mix_nodup_erase v hav)
      dsimp only [allBijMaps]; rw [mix_filter_flatMap_length, mix_filter_flatMap_length]
      congr 1; exact List.map_congr_left hterm
  | _, _, .swap x y l, _, avail, U, T, hav => mix_allBijMaps_swap_filter y x l avail U T hav
  | _, _, .trans h12 h23, hnd1, avail, U, T, hav =>
      (mix_allBijMaps_perm_filter h12 hnd1 avail U T hav).trans
        (mix_allBijMaps_perm_filter h23 (h12.nodup_iff.mp hnd1) avail U T hav)

private theorem mix_fallPow_mono_left {A₁ A₂ : Nat} (hA : A₁ ≤ A₂) : ∀ k : Nat, fallPow A₁ k ≤ fallPow A₂ k
  | 0 => Nat.le_refl 1 | k + 1 => Nat.mul_le_mul (mix_fallPow_mono_left hA k) (Nat.sub_le_sub_right hA k)

private theorem mix_fallPow_add (A u : Nat) : ∀ r : Nat, fallPow A (u + r) = fallPow A u * fallPow (A - u) r
  | 0 => by simp [fallPow]
  | r + 1 => by rw [← Nat.add_assoc, fallPow, mix_fallPow_add A u r, fallPow, Nat.mul_assoc]; congr 2; omega

private theorem mix_fallPow_self_eq_fact : ∀ m : Nat, fallPow m m = m.factorial
  | 0 => rfl | m + 1 => by rw [fallPow_succ_succ m m, mix_fallPow_self_eq_fact m, Nat.factorial_succ]

private theorem mix_hitAvail_erase_le {n : Nat} (v : Fin n) (T avail : List (Fin n)) (hav : avail.Nodup)
    (hv_av : v ∈ avail) (hv_T : v ∈ T) :
    ((avail.erase v).filter (fun z => decide (z ∈ T))).length ≤
      (avail.filter (fun z => decide (z ∈ T))).length - 1 := by
  have hv_in : v ∈ avail.filter (fun z => decide (z ∈ T)) := List.mem_filter.mpr ⟨hv_av, decide_eq_true hv_T⟩
  have hle2 := mix_length_erase_mem hv_in
  have hsub2 : ∀ z ∈ ((avail.erase v).filter (fun z => decide (z ∈ T))),
      z ∈ (avail.filter (fun z => decide (z ∈ T))).erase v := fun z hz => by
    obtain ⟨hz_er, hz_T⟩ := List.mem_filter.mp hz; obtain ⟨hz_av, hzv⟩ := (mix_mem_erase_iff hav).mp hz_er
    exact (mix_mem_erase_iff (hav.filter _)).mpr ⟨List.mem_filter.mpr ⟨hz_av, hz_T⟩, hzv⟩
  exact (mix_nodup_len_le _ _ ((mix_nodup_erase v hav).filter _) hsub2).trans_eq hle2

private theorem mix_allBijMaps_append_filter_le {n : Nat} :
    ∀ (U rest avail T : List (Fin n)), (U ++ rest).Nodup → avail.Nodup →
      ((allBijMaps (U ++ rest) avail).filter (mixMapsInto U T)).length ≤
        fallPow (avail.filter (fun z => decide (z ∈ T))).length U.length *
          fallPow (avail.length - U.length) rest.length
  | [], rest, avail, T, _, hav => by
      have hall : ∀ f ∈ allBijMaps rest avail, mixMapsInto [] T f = true := fun _ _ => rfl
      rw [List.nil_append, List.filter_congr hall, List.filter_true, allBijMaps_length rest avail hav]; simp [fallPow]
  | u :: us, rest, avail, T, hnd, hav => by
      obtain ⟨hu, hus⟩ := List.nodup_cons.mp hnd
      let cnt := (avail.filter fun z => decide (z ∈ T)).length - 1
      let B := fallPow cnt us.length * fallPow (avail.length - 1 - us.length) rest.length
      have hterm : ∀ v ∈ avail,
          (((allBijMaps (us ++ rest) (avail.erase v)).map (fun f => (u, v) :: f)).filter
            (mixMapsInto (u :: us) T)).length ≤ if decide (v ∈ T) = true then B else 0 := by
        intro v hv; rw [List.filter_map, List.length_map]
        have hcongr : ∀ f ∈ allBijMaps (us ++ rest) (avail.erase v),
            mixMapsInto (u :: us) T ((u, v) :: f) = if decide (v ∈ T) = true then mixMapsInto us T f else false := by
          intro f hf; rw [mix_mapsInto_cons_of_not_mem u v (us ++ rest) (avail.erase v) (u :: us) T
            (mix_nodup_erase v hav) hu f hf]
          simp only [List.mem_cons_self, ↓reduceIte]
          by_cases hvT : v ∈ T
          · simp only [hvT, decide_eq_true_eq, ↓reduceIte]; congr 1
            rw [List.filter_cons, decide_eq_false (fun h => h rfl)]
            exact List.filter_eq_self.mpr fun z hz => decide_eq_true fun h => hu (List.mem_append_left rest (h ▸ hz))
          · simp [hvT]
        change ((allBijMaps (us ++ rest) (avail.erase v)).filter
          (fun f => mixMapsInto (u :: us) T ((u, v) :: f))).length ≤ _
        rw [List.filter_congr (fun f hf => hcongr f hf)]
        by_cases hvT : v ∈ T
        · simp only [hvT, decide_eq_true_eq, ↓reduceIte]
          have hle := mix_allBijMaps_append_filter_le us rest (avail.erase v) T hus (mix_nodup_erase v hav)
          rw [mix_length_erase_mem hv] at hle
          exact hle.trans
            (Nat.mul_le_mul_right _ (mix_fallPow_mono_left (mix_hitAvail_erase_le v T avail hav hv hvT) _))
        · simp [hvT]
      change ((avail.flatMap fun v => (allBijMaps (us ++ rest) (avail.erase v)).map
        (fun f => (u, v) :: f)).filter (mixMapsInto (u :: us) T)).length ≤ _
      rw [mix_filter_flatMap_length]
      have hbound := (mix_sum_map_le_map _ _ avail hterm).trans
        (mix_sum_filter_ite_bound (fun v => decide (v ∈ T)) (fun _ => B) B (fun _ _ => Nat.le_refl _) avail)
      refine hbound.trans_eq ?_; dsimp only [B, cnt]; rw [List.length_cons,
        show avail.length - 1 - us.length = avail.length - (us.length + 1) by omega, ← Nat.mul_assoc]; congr 1
      cases hk : (avail.filter (fun z => decide (z ∈ T))).length with
      | zero => simp [fallPow] | succ m => exact (fallPow_succ_succ m us.length).symm

private theorem mix_allBijMaps_count_mapsInto {n : Nat} (U T : List (Fin n)) (hU : U.Nodup) :
    ((allBijMaps (List.finRange n) (List.finRange n)).filter (mixMapsInto U T)).length ≤
      fallPow T.length U.length * (n - U.length).factorial := by
  obtain ⟨rest, hperm, hnd⟩ := mix_perm_of_nodup_subset U (List.finRange n) hU
    (List.nodup_finRange n) fun u _ => List.mem_finRange u
  have heq := mix_allBijMaps_perm_filter hperm (List.nodup_finRange n) (List.finRange n) U T (List.nodup_finRange n)
  have hle := mix_allBijMaps_append_filter_le U rest (List.finRange n) T hnd (List.nodup_finRange n)
  have hlen_perm : (U ++ rest).length = n := by rw [← hperm.length_eq, List.length_finRange]
  have hrest_len : rest.length = n - U.length := by rw [List.length_append] at hlen_perm; omega
  rw [List.length_finRange] at hle; rw [hrest_len, mix_fallPow_self_eq_fact] at hle
  have hfilt : ((List.finRange n).filter (fun z => decide (z ∈ T))).length ≤ T.length :=
    mix_nodup_len_le _ _ ((List.nodup_finRange n).filter _) fun _ hz => decide_eq_true_eq.mp (List.mem_filter.mp hz).2
  exact (Nat.le_of_eq heq).trans (hle.trans (Nat.mul_le_mul_right _ (mix_fallPow_mono_left hfilt U.length)))

private theorem mix_pow_le_three_pow_mul_fact : ∀ k : Nat, k ^ k ≤ 3 ^ k * k.factorial
  | 0 => by simp | 1 => by simp
  | k + 2 => by
      have ih := mix_pow_le_three_pow_mul_fact (k + 1)
      have hstep : (k + 2) ^ (k + 1) ≤ 3 * (k + 1) ^ (k + 1) := succ_pow_le_three_mul_pow (k + 1) (by omega)
      calc (k + 2) ^ (k + 2) = (k + 2) * (k + 2) ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        _ ≤ (k + 2) * (3 * (k + 1) ^ (k + 1)) := Nat.mul_le_mul_left _ hstep
        _ ≤ (k + 2) * (3 * (3 ^ (k + 1) * (k + 1).factorial)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)
        _ = 3 ^ (k + 2) * (k + 2).factorial := by rw [Nat.pow_succ 3 (k + 1), Nat.factorial_succ (k + 1)]; ring

private theorem mix_choose_mul_pow_le {n k : Nat} : n.choose k * k ^ k ≤ (3 * n) ^ k := by
  have h1 : k.factorial * n.choose k = n.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose n k).symm
  have hmul : k.factorial * (n.choose k * k ^ k) ≤ k.factorial * ((3 * n) ^ k) := calc
    _ = (k.factorial * n.choose k) * k ^ k := by ring
    _ = n.descFactorial k * k ^ k := by rw [h1]
    _ ≤ n ^ k * (3 ^ k * k.factorial) := Nat.mul_le_mul (Nat.descFactorial_le_pow n k) (mix_pow_le_three_pow_mul_fact k)
    _ = k.factorial * (3 * n) ^ k := by rw [Nat.mul_pow]; ring
  exact Nat.le_of_mul_le_mul_left hmul (Nat.factorial_pos k)

private theorem mix_pow_mul_fallPow_le : ∀ (s n t : Nat), t ≤ n → n ^ s * fallPow t s ≤ t ^ s * fallPow n s
  | 0, _, _, _ => by simp [fallPow]
  | s + 1, n, t, htn => by
      rw [fallPow, fallPow, Nat.pow_succ, Nat.pow_succ]; have ih := mix_pow_mul_fallPow_le s n t htn
      by_cases hts : t ≤ s
      · rw [show t - s = 0 by omega]; simp
      · have h0 : n * (t - s) ≤ t * (n - s) := by
          rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, Nat.mul_comm n t]
          exact Nat.sub_le_sub_left (Nat.mul_le_mul_right s htn) (t * n)
        calc n ^ s * n * (fallPow t s * (t - s)) = (n ^ s * fallPow t s) * (n * (t - s)) := by ring
          _ ≤ (t ^ s * fallPow n s) * (t * (n - s)) := Nat.mul_le_mul ih h0
          _ = t ^ s * t * (fallPow n s * (n - s)) := by ring

private theorem mix_fallPow_pos : ∀ (a k : Nat), k ≤ a → 0 < fallPow a k
  | _, 0, _ => by simp [fallPow]
  | a, k + 1, _ => by rw [fallPow]; exact Nat.mul_pos (mix_fallPow_pos a k (by omega)) (by omega)

private theorem mix_nine_pow_le (k : Nat) : 9 ^ k ≤ 2 ^ (4 * k) :=
  (Nat.pow_le_pow_left (by decide : 9 ≤ 16) k).trans_eq (by rw [show (16 : Nat) = 2 ^ 4 by decide, ← Nat.pow_mul])

private theorem mix_three_mul_sq_pow (n k : Nat) : (3 * n) ^ k * (3 * n) ^ k = 9 ^ k * n ^ (2 * k) := by
  rw [Nat.mul_pow 3 n k, show (3 ^ k * n ^ k) * (3 ^ k * n ^ k) =
    (3 * 3) ^ k * (n ^ k * n ^ k) by rw [Nat.mul_pow]; ring,
    show (3 * 3 : Nat) = 9 by decide, ← Nat.pow_add, show k + k = 2 * k by omega]

private theorem mix_counting_ev1 {n s : Nat} (hs1 : 16 ≤ s) (hs2 : s ≤ n / 4) :
    4 * n * (n.choose s * n.choose s * (fallPow (2 * s) s) ^ 128) < (fallPow n s) ^ 128 := by
  have h4s_n : 4 * s ≤ n := by omega
  have h2s_n : 2 * s ≤ n := by omega
  have hn_pos : 0 < n := by omega
  have hfp_pos : 0 < (fallPow n s) ^ 128 := Nat.pow_pos (mix_fallPow_pos n s (by omega))
  have hs_pos : 0 < s ^ (2 * s) := Nat.pow_pos (by omega)
  have h9 := mix_nine_pow_le s
  have hsub_core : 4 * n * (9 ^ s * 2 ^ (128 * s) * s ^ (128 * s)) < s ^ (2 * s) * n ^ (126 * s) := by
    by_cases hcase : 4 * n < 2 ^ (110 * s)
    · have hc252 : 2 ^ (110 * s) * (9 ^ s * 2 ^ (128 * s)) < 4 ^ (126 * s) := calc
        2 ^ (110 * s) * (9 ^ s * 2 ^ (128 * s)) ≤ 2 ^ (110 * s) * (2 ^ (4 * s) * 2 ^ (128 * s)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h9)
        _ = 2 ^ (110 * s + (4 * s + 128 * s)) := by rw [← Nat.pow_add, ← Nat.pow_add]
        _ < 2 ^ (252 * s) := Nat.pow_lt_pow_right (by decide) (by omega)
        _ = 4 ^ (126 * s) := by rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul]; congr 1; ring
      have hs128 : 0 < s ^ (128 * s) := Nat.pow_pos (by omega)
      calc 4 * n * (9 ^ s * 2 ^ (128 * s) * s ^ (128 * s))
          = (4 * n * (9 ^ s * 2 ^ (128 * s))) * s ^ (128 * s) := by ring
        _ < (2 ^ (110 * s) * (9 ^ s * 2 ^ (128 * s))) * s ^ (128 * s) := Nat.mul_lt_mul_of_pos_right
            (Nat.mul_lt_mul_of_pos_right hcase (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))) hs128
        _ < 4 ^ (126 * s) * s ^ (128 * s) := Nat.mul_lt_mul_of_pos_right hc252 hs128
        _ = s ^ (2 * s) * (4 * s) ^ (126 * s) := by
            rw [Nat.mul_pow 4 s (126 * s), show s ^ (128 * s) = s ^ (2 * s) * s ^ (126 * s) by
              rw [← Nat.pow_add]; congr 1; omega]; ring
        _ ≤ s ^ (2 * s) * n ^ (126 * s) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4s_n (126 * s))
    · have hn_big : 2 ^ (108 * s) ≤ n := by
        have hge : 2 ^ (110 * s) ≤ 4 * n := Nat.le_of_not_lt hcase
        rw [show 2 ^ (110 * s) = 4 * 2 ^ (110 * s - 2) by
          rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_add]; congr 1; omega] at hge
        exact (Nat.pow_le_pow_right (by decide) (by omega : 108 * s ≤ 110 * s - 2)).trans (by omega)
      have hs4_n : s ^ 4 ≤ n := (mix_pow_four_le_pow_two s (by omega)).trans
        ((Nat.pow_le_pow_right (by decide) (by omega)).trans hn_big)
      have hn124 : 4 ^ (124 * s) * s ^ (124 * s) ≤ n ^ (124 * s) := by
        rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left h4s_n (124 * s)
      have hn2 : n * s ^ (2 * s) ≤ n ^ (2 * s) := by
        have hpow := Nat.pow_le_pow_left hs4_n (2 * s - 1); rw [← Nat.pow_mul] at hpow
        have h1 : s ^ (2 * s) ≤ n ^ (2 * s - 1) :=
          (Nat.pow_le_pow_right (by omega) (by omega : 2 * s ≤ 4 * (2 * s - 1))).trans hpow
        calc n * s ^ (2 * s) ≤ n * n ^ (2 * s - 1) := Nat.mul_le_mul_left n h1
          _ = n ^ (2 * s) := by rw [← Nat.pow_succ']; congr 1; omega
      have hc248 : 4 * 9 ^ s * 2 ^ (128 * s) < 4 ^ (124 * s) := calc
        4 * 9 ^ s * 2 ^ (128 * s) ≤ 2 ^ 2 * 2 ^ (4 * s) * 2 ^ (128 * s) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by decide) h9) le_rfl
        _ = 2 ^ (2 + 4 * s + 128 * s) := by rw [← Nat.pow_add, ← Nat.pow_add]
        _ < 2 ^ (248 * s) := Nat.pow_lt_pow_right (by decide) (by omega)
        _ = 4 ^ (124 * s) := by rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul]; congr 1; ring
      have hns_pos : 0 < n * s ^ (128 * s) := Nat.mul_pos hn_pos (Nat.pow_pos (by omega))
      calc 4 * n * (9 ^ s * 2 ^ (128 * s) * s ^ (128 * s))
          = (4 * 9 ^ s * 2 ^ (128 * s)) * (n * s ^ (128 * s)) := by ring
        _ < 4 ^ (124 * s) * (n * s ^ (128 * s)) := Nat.mul_lt_mul_of_pos_right hc248 hns_pos
        _ = (4 ^ (124 * s) * s ^ (124 * s)) * s ^ (2 * s) * (n * s ^ (2 * s)) := by
            rw [show s ^ (128 * s) = s ^ (124 * s) * s ^ (2 * s) * s ^ (2 * s) by
              rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega]; ring
        _ ≤ n ^ (124 * s) * s ^ (2 * s) * n ^ (2 * s) := Nat.mul_le_mul (Nat.mul_le_mul_right _ hn124) hn2
        _ = s ^ (2 * s) * n ^ (126 * s) := by
            rw [show n ^ (126 * s) = n ^ (124 * s) * n ^ (2 * s) by rw [← Nat.pow_add]; congr 1; omega]; ring
  have hcore : 4 * n * ((3 * n) ^ s * (3 * n) ^ s * (2 * s) ^ (128 * s)) < s ^ (2 * s) * n ^ (128 * s) := by
    have hlt := Nat.mul_lt_mul_of_pos_right hsub_core (Nat.pow_pos hn_pos : 0 < n ^ (2 * s))
    rw [show (s ^ (2 * s) * n ^ (126 * s)) * n ^ (2 * s) = s ^ (2 * s) * n ^ (128 * s) by
      rw [Nat.mul_assoc, ← Nat.pow_add]; congr 2; omega,
      show 4 * n * (9 ^ s * 2 ^ (128 * s) * s ^ (128 * s)) * n ^ (2 * s) =
        4 * n * ((3 * n) ^ s * (3 * n) ^ s * (2 * s) ^ (128 * s)) by
        rw [mix_three_mul_sq_pow, Nat.mul_pow 2 s (128 * s)]; ring] at hlt
    exact hlt
  have hchs := mix_choose_mul_pow_le (n := n) (k := s)
  have hfp := Nat.pow_le_pow_left (mix_pow_mul_fallPow_le s n (2 * s) h2s_n) 128
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm s 128] at hfp
  have hbig : (s ^ (2 * s) * n ^ (128 * s)) * (4 * n * (n.choose s * n.choose s * (fallPow (2 * s) s) ^ 128)) <
      (s ^ (2 * s) * n ^ (128 * s)) * (fallPow n s) ^ 128 := calc
    _ = 4 * n * ((n.choose s * s ^ s) * (n.choose s * s ^ s) * (n ^ (128 * s) * (fallPow (2 * s) s) ^ 128)) := by
        rw [show s ^ (2 * s) = s ^ s * s ^ s by rw [← Nat.pow_add]; congr 1; omega]; ring
    _ ≤ 4 * n * ((3 * n) ^ s * (3 * n) ^ s * ((2 * s) ^ (128 * s) * (fallPow n s) ^ 128)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul hchs hchs) hfp)
    _ = (4 * n * ((3 * n) ^ s * (3 * n) ^ s * (2 * s) ^ (128 * s))) * (fallPow n s) ^ 128 := by ring
    _ < (s ^ (2 * s) * n ^ (128 * s)) * (fallPow n s) ^ 128 := Nat.mul_lt_mul_of_pos_right hcore hfp_pos
  exact Nat.lt_of_mul_lt_mul_left hbig

private theorem mix_counting_ev2 {n s : Nat} (hn : 144 ≤ n) (hs1 : n / 4 < s) (hs2 : s ≤ n / 2) :
    4 * n * (n.choose s * n.choose (n / 4) * (fallPow (s + n / 4) s) ^ 128) < (fallPow n s) ^ 128 := by
  let u := s + n / 4
  have hu_n : u ≤ n := by omega
  have h4u_3n : 4 * u ≤ 3 * n := by dsimp [u]; omega
  have hfp_pos : 0 < (fallPow n s) ^ 128 := Nat.pow_pos (mix_fallPow_pos n s (by omega))
  have hn128_pos : 0 < n ^ (128 * s) := Nat.pow_pos (by omega)
  have hch1 := mix_choose_le_two_pow n s; have hch2 := mix_choose_le_two_pow n (n / 4)
  have h4n_pow : 4 ^ n ≤ 2 ^ (8 * s) := by
    rw [show (4 : Nat) ^ n = 2 ^ (2 * n) by rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul]]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h3s : 3 ^ (128 * s) < 2 ^ (224 * s) := by
    rw [Nat.pow_mul 3 128 s, Nat.pow_mul 2 224 s]; exact Nat.pow_lt_pow_left (by decide) (by omega)
  have h4n_lt : 4 * n < 2 ^ (4 * s) := by
    have h16s : 16 * s < 16 ^ s := by
      have hs2_ge : 2 ≤ s := by omega
      clear * - hs2_ge; induction s, hs2_ge using Nat.le_induction with
      | base => decide
      | succ k hk ih => calc
          16 * (k + 1) ≤ 2 * (16 * k) := by omega
          _ < 2 * 16 ^ k := Nat.mul_lt_mul_of_pos_left ih (by decide)
          _ ≤ 16 * 16 ^ k := Nat.mul_le_mul_right _ (by decide)
          _ = 16 ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [show 16 ^ s = 2 ^ (4 * s) by rw [show (16 : Nat) = 2 ^ 4 by decide, ← Nat.pow_mul]] at h16s; omega
  have h4u_pow : (4 * u) ^ (128 * s) ≤ 3 ^ (128 * s) * n ^ (128 * s) :=
    (Nat.pow_le_pow_left h4u_3n _).trans_eq (Nat.mul_pow _ _ _)
  have h4_128 : 4 ^ (128 * s) = 2 ^ (256 * s) := by
    rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul]; congr 1; ring
  have hpow_244 : 2 ^ (4 * s) * 2 ^ (8 * s) * 3 ^ (128 * s) < 2 ^ (256 * s) := calc
    2 ^ (4 * s) * 2 ^ (8 * s) * 3 ^ (128 * s) < 2 ^ (4 * s) * 2 ^ (8 * s) * 2 ^ (224 * s) :=
      Nat.mul_lt_mul_of_pos_left h3s (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
    _ = 2 ^ (4 * s + 8 * s + 224 * s) := by rw [← Nat.pow_add, ← Nat.pow_add]
    _ < 2 ^ (256 * s) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hcore : 4 * n * (2 ^ n * 2 ^ n * (4 * u) ^ (128 * s)) < 4 ^ (128 * s) * n ^ (128 * s) := calc
    _ = (4 * n) * 4 ^ n * (4 * u) ^ (128 * s) := by
        rw [show 2 ^ n * 2 ^ n = (2 * 2) ^ n by rw [Nat.mul_pow], show (2 * 2 : Nat) = 4 by decide]; ring
    _ ≤ (4 * n) * 2 ^ (8 * s) * (3 ^ (128 * s) * n ^ (128 * s)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ h4n_pow) h4u_pow
    _ < 2 ^ (4 * s) * 2 ^ (8 * s) * (3 ^ (128 * s) * n ^ (128 * s)) := Nat.mul_lt_mul_of_pos_right
        (Nat.mul_lt_mul_of_pos_right h4n_lt (Nat.pow_pos (by decide))) (Nat.mul_pos (Nat.pow_pos (by decide)) hn128_pos)
    _ = (2 ^ (4 * s) * 2 ^ (8 * s) * 3 ^ (128 * s)) * n ^ (128 * s) := by ring
    _ < 2 ^ (256 * s) * n ^ (128 * s) := Nat.mul_lt_mul_of_pos_right hpow_244 hn128_pos
    _ = 4 ^ (128 * s) * n ^ (128 * s) := by rw [h4_128]
  have hfp := Nat.pow_le_pow_left (mix_pow_mul_fallPow_le s n u hu_n) 128
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm s 128] at hfp
  have hbig : (4 ^ (128 * s) * n ^ (128 * s)) * (4 * n * (n.choose s * n.choose (n / 4) * (fallPow u s) ^ 128)) <
      (4 ^ (128 * s) * n ^ (128 * s)) * (fallPow n s) ^ 128 := calc
    _ = 4 * n * (n.choose s * n.choose (n / 4) * (4 ^ (128 * s) * (n ^ (128 * s) * (fallPow u s) ^ 128))) := by ring
    _ ≤ 4 * n * (2 ^ n * 2 ^ n * (4 ^ (128 * s) * (u ^ (128 * s) * (fallPow n s) ^ 128))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul hch1 hch2) (Nat.mul_le_mul_left _ hfp))
    _ = (4 * n * (2 ^ n * 2 ^ n * (4 * u) ^ (128 * s))) * (fallPow n s) ^ 128 := by
        rw [Nat.mul_pow 4 u (128 * s)]; ring
    _ < (4 ^ (128 * s) * n ^ (128 * s)) * (fallPow n s) ^ 128 := Nat.mul_lt_mul_of_pos_right hcore hfp_pos
  exact Nat.lt_of_mul_lt_mul_left hbig

private theorem mix_counting_ev3 {n : Nat} (hn : 144 ≤ n) :
    let t := n / 12; 4 * (n.choose t * n.choose t * (fallPow (n - t) t) ^ 128) < (fallPow n t) ^ 128 := by
  intro t; have h13t : n ≤ 13 * t := by dsimp [t]; omega
  have h13sub : 13 * (n - t) ≤ 12 * n := by dsimp [t] at *; omega
  have hfp_pos : 0 < (fallPow n t) ^ 128 := Nat.pow_pos (mix_fallPow_pos n t (by omega))
  have hpow_const : 4 * 1521 ^ t * 12 ^ (128 * t) < 13 ^ (128 * t) := by
    have hle1 : 4 * 1521 ^ t ≤ (4 * 1521) ^ t := by
      rw [Nat.mul_pow]; exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 4)
    have hpow_t := Nat.pow_lt_pow_left (by decide : 4 * 1521 * 12 ^ 128 < 13 ^ 128) (by omega : t ≠ 0)
    rw [Nat.mul_pow, ← Nat.pow_mul 12 128 t, ← Nat.pow_mul 13 128 t] at hpow_t
    exact (Nat.mul_le_mul_right _ hle1).trans_lt hpow_t
  have hn2t : n ^ (2 * t) ≤ 169 ^ t * t ^ (2 * t) := (Nat.pow_le_pow_left h13t (2 * t)).trans_eq
    (by rw [Nat.mul_pow, Nat.pow_mul 13 2 t, show 13 ^ 2 = 169 by decide])
  have h13p : (13 * (n - t)) ^ (128 * t) ≤ 12 ^ (128 * t) * n ^ (128 * t) :=
    (Nat.pow_le_pow_left h13sub _).trans_eq (Nat.mul_pow _ _ _)
  have htn_pos : 0 < t ^ (2 * t) * n ^ (128 * t) :=
    Nat.mul_pos (Nat.pow_pos (by dsimp [t]; omega)) (Nat.pow_pos (by omega))
  have hcore : 4 * ((3 * n) ^ t * (3 * n) ^ t * (13 * (n - t)) ^ (128 * t)) <
      13 ^ (128 * t) * t ^ (2 * t) * n ^ (128 * t) := calc
    _ = 4 * (9 ^ t * n ^ (2 * t)) * (13 * (n - t)) ^ (128 * t) := by rw [mix_three_mul_sq_pow]; ring
    _ ≤ 4 * (9 ^ t * (169 ^ t * t ^ (2 * t))) * (12 ^ (128 * t) * n ^ (128 * t)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.mul_le_mul_left _ hn2t)) h13p
    _ = (4 * 1521 ^ t * 12 ^ (128 * t)) * (t ^ (2 * t) * n ^ (128 * t)) := by
        rw [← Nat.mul_assoc (9 ^ t), ← Nat.mul_pow 9 169 t, show (9 * 169 : Nat) = 1521 by decide]; ring
    _ < 13 ^ (128 * t) * (t ^ (2 * t) * n ^ (128 * t)) := Nat.mul_lt_mul_of_pos_right hpow_const htn_pos
    _ = 13 ^ (128 * t) * t ^ (2 * t) * n ^ (128 * t) := by ring
  have hchs := mix_choose_mul_pow_le (n := n) (k := t)
  have hfp := Nat.pow_le_pow_left (mix_pow_mul_fallPow_le t n (n - t) (Nat.sub_le n t)) 128
  rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm t 128] at hfp
  have hbig : (13 ^ (128 * t) * t ^ (2 * t) * n ^ (128 * t)) *
      (4 * (n.choose t * n.choose t * (fallPow (n - t) t) ^ 128)) <
      (13 ^ (128 * t) * t ^ (2 * t) * n ^ (128 * t)) * (fallPow n t) ^ 128 := calc
    _ = 4 * ((n.choose t * t ^ t) * (n.choose t * t ^ t) *
          (13 ^ (128 * t) * (n ^ (128 * t) * (fallPow (n - t) t) ^ 128))) := by
        rw [show t ^ (2 * t) = t ^ t * t ^ t by rw [← Nat.pow_add]; congr 1; omega]; ring
    _ ≤ 4 * ((3 * n) ^ t * (3 * n) ^ t * (13 ^ (128 * t) * ((n - t) ^ (128 * t) * (fallPow n t) ^ 128))) :=
        Nat.mul_le_mul_left 4 (Nat.mul_le_mul (Nat.mul_le_mul hchs hchs) (Nat.mul_le_mul_left _ hfp))
    _ = (4 * ((3 * n) ^ t * (3 * n) ^ t * (13 * (n - t)) ^ (128 * t))) * (fallPow n t) ^ 128 := by
        rw [Nat.mul_pow 13 (n - t) (128 * t)]; ring
    _ < (13 ^ (128 * t) * t ^ (2 * t) * n ^ (128 * t)) * (fallPow n t) ^ 128 :=
        Nat.mul_lt_mul_of_pos_right hcore hfp_pos
  exact Nat.lt_of_mul_lt_mul_left hbig

private def badMixPerms (n : Nat) (ps : List (List (Fin n × Fin n))) : Bool :=
  (List.range (n / 4 + 1)).any (fun s => decide (16 ≤ s) &&
    (mixSubsets s (List.finRange n)).any fun U =>
      (mixSubsets s (List.finRange n)).any fun T => ps.all (mixMapsInto U (U ++ T))) ||
  (List.range (n / 2 + 1)).any (fun s => decide (n / 4 < s) &&
    (mixSubsets s (List.finRange n)).any fun U =>
      (mixSubsets (n / 4) (List.finRange n)).any fun T => ps.all (mixMapsInto U (U ++ T))) ||
  ((mixSubsets (n / 12) (List.finRange n)).any fun S₁ =>
    (mixSubsets (n / 12) (List.finRange n)).any fun S₂ =>
      ps.all (mixMapsInto S₁ ((List.finRange n).filter fun v => decide (v ∉ S₂))))

private theorem exists_good_mix_perms (n : Nat) (hn : 144 ≤ n) :
    ∃ ps ∈ mixTuples (allBijMaps (List.finRange n) (List.finRange n)) 128, badMixPerms n ps = false := by
  let L := allBijMaps (List.finRange n) (List.finRange n); let Tup := mixTuples L 128
  have hLlen : L.length = n.factorial := by
    dsimp [L]; rw [allBijMaps_length _ _ (List.nodup_finRange n), List.length_finRange, mix_fallPow_self_eq_fact]
  have hTupLen : Tup.length = n.factorial ^ 128 := by dsimp [Tup]; rw [mixTuples_length, hLlen]
  have hTupPos : 0 < Tup.length := by rw [hTupLen]; exact Nat.pow_pos (Nat.factorial_pos n)
  have hconst_sum : ∀ {α : Type} (xs : List α) (v : Nat), (xs.map fun _ => v).sum = xs.length * v := by
    intro α xs v; induction xs with
    | nil => simp | cons _ xs ih => rw [List.map_cons, List.sum_cons, ih, List.length_cons]; ring
  have hmul_sum : ∀ {α : Type} (xs : List α) (f : α → Nat) (c : Nat),
      (xs.map f).sum * c = (xs.map fun x => f x * c).sum := by
    intro α xs f c; induction xs with | nil => simp | cons _ _ ih => simp [ih, Nat.add_mul]
  have hcmul_sum : ∀ {α : Type} (c : Nat) (xs : List α) (f : α → Nat),
      c * (xs.map f).sum = (xs.map fun x => c * f x).sum := by
    intro α c xs f; induction xs with | nil => simp | cons _ _ ih => simp [ih, Nat.mul_add]
  let p1 : Nat → List (List (Fin n × Fin n)) → Bool := fun s ps => decide (16 ≤ s) &&
    (mixSubsets s (List.finRange n)).any fun U => (mixSubsets s (List.finRange n)).any fun T =>
      ps.all (mixMapsInto U (U ++ T))
  let p2 : Nat → List (List (Fin n × Fin n)) → Bool := fun s ps => decide (n / 4 < s) &&
    (mixSubsets s (List.finRange n)).any fun U => (mixSubsets (n / 4) (List.finRange n)).any fun T =>
      ps.all (mixMapsInto U (U ++ T))
  let p3 : List (List (Fin n × Fin n)) → Bool := fun ps => (mixSubsets (n / 12) (List.finRange n)).any fun S₁ =>
    (mixSubsets (n / 12) (List.finRange n)).any fun S₂ =>
      ps.all (mixMapsInto S₁ ((List.finRange n).filter fun v => decide (v ∉ S₂)))
  have hpair_prod : ∀ (s t : Nat) (R : List (Fin n) → List (Fin n) → List (Fin n)) (M : Nat),
      (∀ U ∈ mixSubsets s (List.finRange n), ∀ T ∈ mixSubsets t (List.finRange n), (R U T).length ≤ M) →
      ∀ U ∈ mixSubsets s (List.finRange n), (Tup.filter fun ps => (mixSubsets t (List.finRange n)).any fun T =>
          ps.all (mixMapsInto U (R U T))).length * (fallPow n s) ^ 128 ≤
        n.choose t * (fallPow M s) ^ 128 * Tup.length := by
    intro s t R M hRlen U hU
    obtain ⟨hUlen, hUsub⟩ := (mem_mixSubsets_iff s (List.finRange n) U).mp hU
    have hUnd : U.Nodup := hUsub.nodup (List.nodup_finRange n)
    have h2 := mix_filter_any Tup (mixSubsets t (List.finRange n)) (fun T ps => ps.all (mixMapsInto U (R U T)))
    have hT_term : ∀ T ∈ mixSubsets t (List.finRange n),
        (Tup.filter fun ps => ps.all (mixMapsInto U (R U T))).length * (fallPow n s) ^ 128 ≤
          (fallPow M s) ^ 128 * Tup.length := by
      intro T hT; dsimp only [Tup]; rw [filter_all_mixTuples_length L (mixMapsInto U (R U T)) 128]
      have hcnt' := (mix_allBijMaps_count_mapsInto U (R U T) hUnd).trans
        (Nat.mul_le_mul_right _ (mix_fallPow_mono_left (hRlen U hU T hT) U.length))
      rw [hUlen] at hcnt'
      have hfn : fallPow n s * (n - s).factorial = n.factorial := by
        rw [← mix_fallPow_self_eq_fact (n - s), ← mix_fallPow_add n s (n - s)]
        have hle := mix_nodup_len_le U (List.finRange n) hUnd fun _ _ => List.mem_finRange _
        rw [List.length_finRange, hUlen] at hle; rw [show s + (n - s) = n by omega, mix_fallPow_self_eq_fact]
      have hmul_cnt : (L.filter (mixMapsInto U (R U T))).length * fallPow n s ≤ fallPow M s * n.factorial := calc
        _ ≤ (fallPow M s * (n - s).factorial) * fallPow n s := Nat.mul_le_mul_right _ hcnt'
        _ = fallPow M s * (fallPow n s * (n - s).factorial) := by ring
        _ = fallPow M s * n.factorial := by rw [hfn]
      have hpow := Nat.pow_le_pow_left hmul_cnt 128
      rw [Nat.mul_pow, Nat.mul_pow, ← hTupLen] at hpow; exact hpow
    calc (Tup.filter _).length * (fallPow n s) ^ 128
        ≤ ((mixSubsets t (List.finRange n)).map _).sum * (fallPow n s) ^ 128 := Nat.mul_le_mul_right _ h2
      _ = ((mixSubsets t (List.finRange n)).map fun T =>
            (Tup.filter fun ps => ps.all (mixMapsInto U (R U T))).length * (fallPow n s) ^ 128).sum := hmul_sum _ _ _
      _ ≤ ((mixSubsets t (List.finRange n)).map fun _ => (fallPow M s) ^ 128 * Tup.length).sum :=
          mix_sum_map_le_map _ _ _ hT_term
      _ = n.choose t * (fallPow M s) ^ 128 * Tup.length := by
          rw [hconst_sum, mixSubsets_length, List.length_finRange]; ring
  have hb_step : ∀ (s t c M : Nat) (R : List (Fin n) → List (Fin n) → List (Fin n)),
      (∀ U ∈ mixSubsets s (List.finRange n), ∀ T ∈ mixSubsets t (List.finRange n), (R U T).length ≤ M) →
      c * (n.choose s * n.choose t * (fallPow M s) ^ 128) < (fallPow n s) ^ 128 →
      c * (Tup.filter fun ps => (mixSubsets s (List.finRange n)).any fun U =>
        (mixSubsets t (List.finRange n)).any fun T => ps.all (mixMapsInto U (R U T))).length < Tup.length := by
    intro s t c M R hRlen hcnt
    have h1 := mix_filter_any Tup (mixSubsets s (List.finRange n))
      (fun U ps => (mixSubsets t (List.finRange n)).any fun T => ps.all (mixMapsInto U (R U T)))
    have htot : c * (Tup.filter _).length * (fallPow n s) ^ 128 < Tup.length * (fallPow n s) ^ 128 := calc
      _ ≤ c * (((mixSubsets s (List.finRange n)).map _).sum * (fallPow n s) ^ 128) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h1)
      _ = c * ((mixSubsets s (List.finRange n)).map _).sum := by rw [hmul_sum]
      _ ≤ c * ((mixSubsets s (List.finRange n)).map fun _ => n.choose t * (fallPow M s) ^ 128 * Tup.length).sum :=
          Nat.mul_le_mul_left _ (mix_sum_map_le_map _ _ _ fun U hU => hpair_prod s t R M hRlen U hU)
      _ = (c * (n.choose s * n.choose t * (fallPow M s) ^ 128)) * Tup.length := by
          rw [hconst_sum, mixSubsets_length, List.length_finRange]; ring
      _ < (fallPow n s) ^ 128 * Tup.length := Nat.mul_lt_mul_of_pos_right hcnt hTupPos
      _ = Tup.length * (fallPow n s) ^ 128 := Nat.mul_comm _ _
    exact Nat.lt_of_mul_lt_mul_right htot
  have hb1_s : ∀ s ∈ List.range (n / 4 + 1), 4 * n * (Tup.filter (p1 s)).length < Tup.length := by
    intro s hs_rng; have hs_le : s ≤ n / 4 := Nat.lt_succ_iff.mp (List.mem_range.mp hs_rng)
    by_cases hs16 : 16 ≤ s
    · rw [show p1 s = fun ps => (mixSubsets s (List.finRange n)).any fun U =>
          (mixSubsets s (List.finRange n)).any fun T => ps.all (mixMapsInto U (U ++ T)) from
        funext fun _ => by dsimp only [p1]; rw [decide_eq_true hs16, Bool.true_and]]
      exact hb_step s s (4 * n) (2 * s) (fun U T => U ++ T) (fun U hU T hT => by
        rw [List.length_append, ((mem_mixSubsets_iff _ _ _).mp hU).1, ((mem_mixSubsets_iff _ _ _).mp hT).1]; omega)
        (mix_counting_ev1 hs16 hs_le)
    · rw [show p1 s = fun _ => false from funext fun _ => by
        dsimp only [p1]; rw [decide_eq_false hs16, Bool.false_and]]; simp [hTupPos]
  have hb2_s : ∀ s ∈ List.range (n / 2 + 1), 4 * n * (Tup.filter (p2 s)).length < Tup.length := by
    intro s hs_rng; have hs_le : s ≤ n / 2 := Nat.lt_succ_iff.mp (List.mem_range.mp hs_rng)
    by_cases hsgt : n / 4 < s
    · rw [show p2 s = fun ps => (mixSubsets s (List.finRange n)).any fun U =>
          (mixSubsets (n / 4) (List.finRange n)).any fun T => ps.all (mixMapsInto U (U ++ T)) from
        funext fun _ => by dsimp only [p2]; rw [decide_eq_true hsgt, Bool.true_and]]
      exact hb_step s (n / 4) (4 * n) (s + n / 4) (fun U T => U ++ T) (fun U hU T hT => by
        rw [List.length_append, ((mem_mixSubsets_iff _ _ _).mp hU).1, ((mem_mixSubsets_iff _ _ _).mp hT).1])
        (mix_counting_ev2 hn hsgt hs_le)
    · rw [show p2 s = fun _ => false from funext fun _ => by
        dsimp only [p2]; rw [decide_eq_false hsgt, Bool.false_and]]; simp [hTupPos]
  have hb3 : 4 * (Tup.filter p3).length < Tup.length := by
    let t := n / 12
    exact hb_step t t 4 (n - t) (fun _ S₂ => (List.finRange n).filter fun v => decide (v ∉ S₂)) (fun _ _ S₂ hS₂ => by
      obtain ⟨hS₂len, hS₂sub⟩ := (mem_mixSubsets_iff t (List.finRange n) S₂).mp hS₂
      have hcomp : ((List.finRange n).filter fun v => decide (v ∈ S₂)).length +
          ((List.finRange n).filter fun v => decide (v ∉ S₂)).length = n := by
        simpa [List.length_finRange] using mix_length_filter_add_not (List.finRange n) (fun v => decide (v ∈ S₂))
      have hle1 := mix_nodup_len_le S₂ _ (hS₂sub.nodup (List.nodup_finRange n)) fun v hv =>
        List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hv⟩
      omega) (mix_counting_ev3 hn)
  have hb_rng_tot : ∀ (m : Nat) (q : Nat → List (List (Fin n × Fin n)) → Bool), 0 < m → m ≤ n →
      (∀ s ∈ List.range m, 4 * n * (Tup.filter (q s)).length < Tup.length) →
      4 * (Tup.filter (fun ps => (List.range m).any (q · ps))).length < Tup.length := by
    intro m q hm0 hmn hqs; have hsplit := mix_filter_any Tup (List.range m) q
    have hle : n * (4 * (Tup.filter (fun ps => (List.range m).any (q · ps))).length) ≤
        (List.range m).length * (Tup.length - 1) := calc
      _ ≤ (4 * n) * ((List.range m).map fun s => (Tup.filter (q s)).length).sum := by
          rw [show (4 * n) * ((List.range m).map _).sum = n * (4 * ((List.range m).map _).sum) by ring]
          exact Nat.mul_le_mul_left n (Nat.mul_le_mul_left 4 hsplit)
      _ = ((List.range m).map fun s => 4 * n * (Tup.filter (q s)).length).sum := hcmul_sum _ _ _
      _ ≤ ((List.range m).map fun _ => Tup.length - 1).sum :=
          mix_sum_map_le_map _ _ _ fun s hs => Nat.le_pred_of_lt (hqs s hs)
      _ = (List.range m).length * (Tup.length - 1) := hconst_sum _ _
    have hlt : n * (4 * (Tup.filter (fun ps => (List.range m).any (q · ps))).length) < n * Tup.length := calc
      _ ≤ (List.range m).length * (Tup.length - 1) := hle
      _ < (List.range m).length * Tup.length :=
          Nat.mul_lt_mul_of_pos_left (by omega) (by rw [List.length_range]; exact hm0)
      _ ≤ n * Tup.length := Nat.mul_le_mul_right Tup.length (by rw [List.length_range]; exact hmn)
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hb1_tot := hb_rng_tot (n / 4 + 1) p1 (Nat.succ_pos _) (by omega) hb1_s
  have hb2_tot := hb_rng_tot (n / 2 + 1) p2 (Nat.succ_pos _) (by omega) hb2_s
  have hbad_le_sum : (Tup.filter (badMixPerms n)).length ≤
      (Tup.filter (fun ps => (List.range (n / 4 + 1)).any (p1 · ps))).length +
      (Tup.filter (fun ps => (List.range (n / 2 + 1)).any (p2 · ps))).length + (Tup.filter p3).length := by
    let q1 : List (List (Fin n × Fin n)) → Bool := fun ps => (List.range (n / 4 + 1)).any (p1 · ps)
    let q2 : List (List (Fin n × Fin n)) → Bool := fun ps => (List.range (n / 2 + 1)).any (p2 · ps)
    have hsum : ∀ xs : List (List (List (Fin n × Fin n))),
        (xs.filter (fun ps => q1 ps || q2 ps || p3 ps)).length ≤
          (xs.filter q1).length + (xs.filter q2).length + (xs.filter p3).length := by
      intro xs; induction xs with
      | nil => simp | cons x xs ih =>
          rw [List.filter_cons, List.filter_cons, List.filter_cons, List.filter_cons]
          cases q1 x <;> cases q2 x <;> cases p3 x <;> simp at ih ⊢ <;> omega
    exact hsum Tup
  have hbad_lt : (Tup.filter (badMixPerms n)).length < Tup.length := by omega
  by_contra hnone; have hall : ∀ ps ∈ Tup, badMixPerms n ps = true := fun ps hps => by
    cases hb : badMixPerms n ps with | false => exact absurd ⟨ps, hps, hb⟩ hnone | true => rfl
  rw [List.filter_congr hall, List.filter_true] at hbad_lt; exact Nat.lt_irrefl _ hbad_lt

private theorem mixLookupBij_mem {n : Nat} (f : List (Fin n × Fin n))
    (hf : f ∈ allBijMaps (List.finRange n) (List.finRange n)) (u : Fin n) :
    (u, mixLookupBij f u) ∈ f := by
  dsimp only [mixLookupBij]
  have h1 := (mix_mem_allBijMaps_spec (List.finRange n) (List.finRange n) f
    (List.nodup_finRange n) hf).1
  have hu : u ∈ f.map Prod.fst := by rw [h1]; exact List.mem_finRange u
  obtain ⟨p, hp, hpu⟩ := List.mem_map.mp hu
  cases hfnd : f.find? (fun q => q.1 == u) with
  | none => exfalso; have := List.find?_eq_none.mp hfnd p hp; simp [hpu] at this
  | some q =>
      have hq_mem : q ∈ f := List.mem_of_find?_eq_some hfnd
      have hq_ok : q.1 = u := by simpa using List.find?_some hfnd
      rw [Option.elim_some]
      have hqp : (u, q.2) = q := Prod.ext hq_ok.symm rfl
      rwa [hqp]

private theorem mixLookupBij_eq_imp_inv {n : Nat} (f : List (Fin n × Fin n))
    (hf : f ∈ allBijMaps (List.finRange n) (List.finRange n)) (u v : Fin n)
    (h : mixLookupBij f v = u) : v = mixLookupBijInv f u := by
  have hv : (v, u) ∈ f := h ▸ mixLookupBij_mem f hf v
  have hnd : (f.map Prod.snd).Nodup :=
    (mix_mem_allBijMaps_spec (List.finRange n) (List.finRange n) f (List.nodup_finRange n) hf).2.1
  dsimp only [mixLookupBijInv]
  cases hfnd : f.find? (fun q => q.2 == u) with
  | none => exfalso; have := List.find?_eq_none.mp hfnd (v, u) hv; simp at this
  | some q =>
      rw [Option.elim_some]
      have hinj : ∀ l : List (Fin n × Fin n), (l.map Prod.snd).Nodup → ∀ a b, a ∈ l → b ∈ l → a.2 = b.2 → a = b := by
        intro l; induction l with
        | nil => intro _ _ _ ha; cases ha
        | cons x xs ih =>
            intro hl a b ha hb hab; obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hl
            rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
            · rfl
            · exact absurd (hab ▸ List.mem_map.mpr ⟨b, hb', rfl⟩) hx
            · exact absurd (hab.symm ▸ List.mem_map.mpr ⟨a, ha', rfl⟩) hx
            · exact ih hxs a b ha' hb' hab
      exact congrArg Prod.fst (hinj f hnd (v, u) q hv (List.mem_of_find?_eq_some hfnd)
        (Eq.symm (by simpa using List.find?_some hfnd)))

/-- Canonical `128`-permutation tuple for `explicitMixExpanderGraph n`. -/
def canonicalMixPerms (n : Nat) : List (List (Fin n × Fin n)) :=
  match (mixTuples (allBijMaps (List.finRange n) (List.finRange n)) 128).find?
      (fun ps => !(badMixPerms n ps)) with
  | some ps => ps
  | none => List.replicate 128 ((List.finRange n).map fun u => (u, u))

/-- Specification of `canonicalMixPerms n`: belongs to `mixTuples` and avoids all 3 bad events
for `n ≥ 144`. -/
theorem canonicalMixPerms_spec (n : Nat) (hn : 144 ≤ n) :
    canonicalMixPerms n ∈ mixTuples (allBijMaps (List.finRange n) (List.finRange n)) 128 ∧
    badMixPerms n (canonicalMixPerms n) = false := by
  dsimp only [canonicalMixPerms]
  cases hf : (mixTuples (allBijMaps (List.finRange n) (List.finRange n)) 128).find?
      (fun ps => !(badMixPerms n ps)) with
  | some ps =>
      have hok := List.find?_some hf
      exact ⟨List.mem_of_find?_eq_some hf, by cases hb : badMixPerms n ps <;> simp_all⟩
  | none =>
      exfalso; obtain ⟨ps, hmem, hfalse⟩ := exists_good_mix_perms n hn
      have h1 := List.find?_eq_none.mp hf ps hmem; simp [hfalse] at h1

/-- Symmetric cycle-shift adjacency for distances `1 .. 15`. -/
def cycleShiftAdj (n : Nat) (u v : Fin n) : Bool :=
  (List.range 15).any fun j =>
    let d := j + 1; decide ((u.val + d) % n = v.val) || decide ((v.val + d) % n = u.val)

/-- **Explicit Computable Mixing Expander Graph (`explicitMixExpanderGraph`):**
Combines cycle shifts `1 .. 15` (`30` deterministic neighbors) with `128` canonical
permutations (`Δ ≤ 286`), yielding small-set expansion, linear-set edge mixing, and connectivity
after deleting any `2`-hop independent set of size `≤ n / 4`. -/
def explicitMixExpanderGraph (n : Nat) : SimpleGraphSpec n where
  adj u v := decide (u ≠ v) && (cycleShiftAdj n u v ||
    (canonicalMixPerms n).any fun f => decide (mixLookupBij f u = v) || decide (mixLookupBij f v = u))
  irrefl u := by simp
  symm u v := by
    have hne : decide (u ≠ v) = decide (v ≠ u) := Bool.eq_iff_iff.mpr (by simp [ne_comm])
    have hcyc : cycleShiftAdj n u v = cycleShiftAdj n v u := by
      dsimp only [cycleShiftAdj]; congr 1; funext j; exact Bool.or_comm _ _
    have hper : ((canonicalMixPerms n).any fun f =>
        decide (mixLookupBij f u = v) || decide (mixLookupBij f v = u)) =
        ((canonicalMixPerms n).any fun f =>
          decide (mixLookupBij f v = u) || decide (mixLookupBij f u = v)) := by
      congr 1; funext f; exact Bool.or_comm _ _
    rw [hne, hcyc, hper]

private theorem add_mod_ne_self (n x k : Nat) (hx : x < n) (hk1 : 1 ≤ k) (hk2 : k < n) : (x + k) % n ≠ x := by
  intro h; by_cases hlt : x + k < n
  · rw [Nat.mod_eq_of_lt hlt] at h; omega
  · have hlt2 : x + k - n < n := by omega
    rw [show x + k = (x + k - n) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2] at h; omega

/-- Every vertex of `explicitMixExpanderGraph n` (`n ≥ 144`) has degree at most `286`. -/
theorem explicitMixExpanderGraph_deg_le_286 (n : Nat) (hn : 144 ≤ n) :
    HasMaxDeg (explicitMixExpanderGraph n) 286 := by
  obtain ⟨hmem, _⟩ := canonicalMixPerms_spec n hn
  obtain ⟨hplen, hpall⟩ := (mem_mixTuples_iff _ 128 (canonicalMixPerms n)).mp hmem
  intro u
  let cycFwd : List (Fin n) := (List.range 15).map fun j => ⟨(u.val + (j + 1)) % n, Nat.mod_lt _ (by omega)⟩
  let cycBwd : List (Fin n) := (List.range 15).map fun j => ⟨(u.val + n - (j + 1)) % n, Nat.mod_lt _ (by omega)⟩
  let cand := cycFwd ++ cycBwd ++ (canonicalMixPerms n).map (fun f => mixLookupBij f u) ++
    (canonicalMixPerms n).map (fun f => mixLookupBijInv f u)
  have hcand_len : cand.length ≤ 286 := by
    simp only [cand, cycFwd, cycBwd, List.length_append, List.length_map, List.length_range, hplen]; omega
  have hsub : ∀ v ∈ nbrs (explicitMixExpanderGraph n) u, v ∈ cand := by
    intro v hv; have hadj := (mem_nbrs_iff (explicitMixExpanderGraph n) u v).mp hv
    simp only [explicitMixExpanderGraph, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hadj
    rcases hadj.2 with hcyc | ⟨f, hf, hfb⟩
    · obtain ⟨j, hj, hjd⟩ := List.any_eq_true.mp hcyc; rw [List.mem_range] at hj
      rcases Bool.or_eq_true_iff.mp hjd with h1 | h2
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, Fin.ext (decide_eq_true_eq.mp h1)⟩)))
      · refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, Fin.ext ?_⟩)))
        have hvu := decide_eq_true_eq.mp h2
        have h2' : ((v.val + (j + 1)) % n + (n - (j + 1))) % n = (v.val + n) % n := by
          rw [← show (v.val + (j + 1) + (n - (j + 1))) % n = (v.val + n) % n from by congr 1; omega,
            Nat.add_mod ((v.val + (j + 1)) % n), Nat.mod_mod, ← Nat.add_mod]
        exact show (u.val + n - (j + 1)) % n = v.val by
          rw [show u.val + n - (j + 1) = u.val + (n - (j + 1)) from by omega, ← hvu, h2',
            Nat.add_mod_right, Nat.mod_eq_of_lt v.isLt]
    · rcases hfb with hfu | hfv
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨f, hf, hfu⟩))
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨f, hf, (mixLookupBij_eq_imp_inv f (hpall f hf) u v hfv).symm⟩)
  exact (mix_nodup_len_le _ cand (nodup_nbrs _ u) hsub).trans hcand_len

/-- Every vertex of `explicitMixExpanderGraph n` (`n ≥ 144`) has at least `30` cycle-shift
neighbors (`1 .. 15` forward and backward), all distinct and distinct from `u`. -/
theorem explicitMixExpanderGraph_minDeg_ge_30 (n : Nat) (hn : 144 ≤ n) (u : Fin n) :
    30 ≤ (nbrs (explicitMixExpanderGraph n) u).length := by
  let cycFwd : List (Fin n) := (List.range 15).map fun j => ⟨(u.val + (j + 1)) % n, Nat.mod_lt _ (by omega)⟩
  let cycBwd : List (Fin n) := (List.range 15).map fun j => ⟨(u.val + n - (j + 1)) % n, Nat.mod_lt _ (by omega)⟩
  have hmod_ne : ∀ (a b d : Nat), 1 ≤ d → d < n → (a + d) % n = b % n → a % n ≠ b % n :=
    fun a b d h1 h2 heq hv => add_mod_ne_self n (a % n) d (Nat.mod_lt _ (by omega)) h1 h2
      (by rw [Nat.add_mod (a % n), Nat.mod_mod, ← Nat.add_mod, heq, ← hv])
  have hcycFwd_nd : cycFwd.Nodup := mix_nodup_map_on List.nodup_range fun j₁ hj₁ j₂ hj₂ heq => by
    rw [List.mem_range] at hj₁ hj₂; by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact hmod_ne (u.val + (j₁ + 1)) (u.val + (j₂ + 1)) (j₂ - j₁) (by omega) (by omega)
        (by congr 1; omega) (congrArg Fin.val heq)
    · exact hmod_ne (u.val + (j₂ + 1)) (u.val + (j₁ + 1)) (j₁ - j₂) (by omega) (by omega)
        (by congr 1; omega) (congrArg Fin.val heq).symm
  have hcycBwd_nd : cycBwd.Nodup := mix_nodup_map_on List.nodup_range fun j₁ hj₁ j₂ hj₂ heq => by
    rw [List.mem_range] at hj₁ hj₂; by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact hmod_ne (u.val + n - (j₂ + 1)) (u.val + n - (j₁ + 1)) (j₂ - j₁) (by omega) (by omega)
        (by congr 1; omega) (congrArg Fin.val heq).symm
    · exact hmod_ne (u.val + n - (j₁ + 1)) (u.val + n - (j₂ + 1)) (j₁ - j₂) (by omega) (by omega)
        (by congr 1; omega) (congrArg Fin.val heq)
  have hdisj : ∀ w ∈ cycFwd, w ∉ cycBwd := fun w hw1 hw2 => by
    obtain ⟨j₁, hj₁, rfl⟩ := List.mem_map.mp hw1; obtain ⟨j₂, hj₂, heq⟩ := List.mem_map.mp hw2
    rw [List.mem_range] at hj₁ hj₂
    exact hmod_ne (u.val + n - (j₂ + 1)) (u.val + (j₁ + 1)) (j₁ + j₂ + 2) (by omega) (by omega)
      (by rw [show u.val + n - (j₂ + 1) + (j₁ + j₂ + 2) = (u.val + (j₁ + 1)) + n by omega, Nat.add_mod_right])
      (congrArg Fin.val heq)
  have hnd : (cycFwd ++ cycBwd).Nodup :=
    List.nodup_append.mpr ⟨hcycFwd_nd, hcycBwd_nd, fun a ha b hb heq => hdisj a ha (heq ▸ hb)⟩
  have hsub : ∀ v ∈ cycFwd ++ cycBwd, v ∈ nbrs (explicitMixExpanderGraph n) u := fun v hv => by
    rw [mem_nbrs_iff]; dsimp only [explicitMixExpanderGraph]
    rw [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
    rcases List.mem_append.mp hv with hf | hb
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hf; rw [List.mem_range] at hj
      exact ⟨fun heq => add_mod_ne_self n u.val (j + 1) u.isLt (by omega) (by omega)
        (congrArg Fin.val heq).symm, Or.inl (List.any_eq_true.mpr
          ⟨j, List.mem_range.mpr hj, (Bool.or_eq_true _ _).mpr (Or.inl (decide_eq_true rfl))⟩)⟩
    · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb; rw [List.mem_range] at hj
      have hcyc_eq : ((u.val + n - (j + 1)) % n + (j + 1)) % n = u.val := by
        rw [Nat.add_mod ((u.val + n - (j + 1)) % n), Nat.mod_mod, ← Nat.add_mod,
          show u.val + n - (j + 1) + (j + 1) = u.val + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
      refine ⟨fun heq => add_mod_ne_self n ((u.val + n - (j + 1)) % n) (j + 1)
        (Nat.mod_lt _ (by omega)) (by omega) (by omega) (hcyc_eq.trans (congrArg Fin.val heq)),
        Or.inl (List.any_eq_true.mpr ⟨j, List.mem_range.mpr hj,
          (Bool.or_eq_true _ _).mpr (Or.inr (decide_eq_true hcyc_eq))⟩)⟩
  rw [show (30 : Nat) = (cycFwd ++ cycBwd).length from by simp [cycFwd, cycBwd]]
  exact mix_nodup_len_le _ _ hnd hsub

private theorem list_filter_finRange_len {n : Nat} (U : List (Fin n)) (hU : U.Nodup) :
    ((List.finRange n).filter fun v => decide (v ∈ U)).length = U.length :=
  Nat.le_antisymm
    (mix_nodup_len_le _ U ((List.nodup_finRange n).filter _) fun _ hv => decide_eq_true_eq.mp (List.mem_filter.mp hv).2)
    (mix_nodup_len_le U _ hU fun v hv => List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true hv⟩)

private theorem pad_sublist_of_sub_finRange {n t : Nat} (E : List (Fin n))
    (hE_sub : E.Sublist (List.finRange n)) (ht1 : E.length ≤ t) (ht2 : t ≤ n) :
    ∃ T : List (Fin n), T.Sublist (List.finRange n) ∧ T.length = t ∧ ∀ v ∈ E, v ∈ T := by
  let avail := (List.finRange n).filter fun v => decide (v ∉ E)
  have hEnd := hE_sub.nodup (List.nodup_finRange n)
  have hsum : ((List.finRange n).filter fun v => decide (v ∈ E)).length + avail.length = n := by
    simpa [avail, List.length_finRange] using mix_length_filter_add_not (List.finRange n) (fun v => decide (v ∈ E))
  have hav_len : avail.length = n - E.length := by rw [list_filter_finRange_len E hEnd] at hsum; omega
  let P := avail.take (t - E.length)
  have hP_len : P.length = t - E.length := by dsimp [P]; rw [List.length_take]; omega
  have hP_nd : P.Nodup := (List.take_sublist _ avail).nodup ((List.nodup_finRange n).filter _)
  have hdisj : ∀ v ∈ E, v ∉ P := fun v hv hvP => by
    have := (List.mem_filter.mp (List.mem_of_mem_take hvP)).2; simp [hv] at this
  let T := (List.finRange n).filter fun v => decide (v ∈ E ∨ v ∈ P)
  refine ⟨T, List.filter_sublist, ?_, fun v hv => List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true (Or.inl hv)⟩⟩
  have hEP_nd : (E ++ P).Nodup := List.nodup_append.mpr ⟨hEnd, hP_nd, fun a ha b hb heq => hdisj a ha (heq ▸ hb)⟩
  have h1 := mix_nodup_len_le T (E ++ P) ((List.nodup_finRange n).filter _) fun v hv =>
    List.mem_append.mpr (decide_eq_true_eq.mp (List.mem_filter.mp hv).2)
  have h2 := mix_nodup_len_le (E ++ P) T hEP_nd fun v hv =>
    List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true (List.mem_append.mp hv)⟩
  have hlen_ep : (E ++ P).length = t := by rw [List.length_append, hP_len]; omega
  omega

/-- **Expansion & Linear-Set Edge Mixing of `explicitMixExpanderGraph n` (`n ≥ 144`):**
1. For `1 ≤ |U| ≤ n / 4`, `|U| + 1 ≤ |extNbrs G U|`.
2. For `n / 4 < |U| ≤ n / 2`, `n / 4 + 1 ≤ |extNbrs G U|`.
3. Every two disjoint subsets `S₁, S₂` of size `≥ n / 12` share at least one edge. -/
theorem explicitMixExpanderGraph_expansion_and_mixing (n : Nat) (hn : 144 ≤ n) :
    (∀ U : List (Fin n), U.Nodup → 1 ≤ U.length → U.length ≤ n / 4 →
      U.length + 1 ≤ (extNbrs (explicitMixExpanderGraph n) U).length) ∧
    (∀ U : List (Fin n), U.Nodup → n / 4 < U.length → U.length ≤ n / 2 →
      n / 4 + 1 ≤ (extNbrs (explicitMixExpanderGraph n) U).length) ∧
    (∀ S₁ S₂ : List (Fin n), S₁.Nodup → S₂.Nodup → (∀ u ∈ S₁, u ∉ S₂) →
      n / 12 ≤ S₁.length → n / 12 ≤ S₂.length →
      ∃ u ∈ S₁, ∃ v ∈ S₂, (explicitMixExpanderGraph n).adj u v = true) := by
  let G := explicitMixExpanderGraph n; obtain ⟨hmem, hbad⟩ := canonicalMixPerms_spec n hn
  have hpall := ((mem_mixTuples_iff _ 128 (canonicalMixPerms n)).mp hmem).2
  have hperm_maps : ∀ (U E : List (Fin n)), (∀ v, v ∈ extNbrs G U → v ∈ E) →
      ∀ f ∈ canonicalMixPerms n, mixMapsInto U (U ++ E) f = true := fun U E hsub f hf => by
    rw [mixMapsInto, List.all_eq_true]; intro u hu
    refine List.any_eq_true.mpr ⟨(u, mixLookupBij f u), mixLookupBij_mem f (hpall f hf) u, ?_⟩
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; refine ⟨rfl, List.mem_append.mpr ?_⟩
    by_cases hmem_u : mixLookupBij f u ∈ U
    · exact Or.inl hmem_u
    · by_cases heq : mixLookupBij f u = u
      · exact absurd (heq.symm ▸ hu) hmem_u
      · have hadj : G.adj u (mixLookupBij f u) = true := by
          dsimp only [G, explicitMixExpanderGraph]; rw [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
          exact ⟨fun h => heq h.symm, Or.inr (List.any_eq_true.mpr ⟨f, hf, by simp⟩)⟩
        exact Or.inr (hsub _ ((mem_extNbrs_iff G U (mixLookupBij f u)).mpr ⟨hmem_u, u, hu, hadj⟩))
  have hperm_bad_le : ∀ (s t : Nat) (U E T : List (Fin n)),
      U.Nodup → U.length = s → (∀ v, v ∈ extNbrs G U → v ∈ E) →
      T.Sublist (List.finRange n) → T.length = t → (∀ v ∈ E, v ∈ T) →
      ∃ U' ∈ mixSubsets s (List.finRange n),
        (mixSubsets t (List.finRange n)).any (fun T' => (canonicalMixPerms n).all (mixMapsInto U' (U' ++ T'))) = true :=
    fun s t U E T hUnd hUs hE hTsub hTlen hET => by
      let U' := (List.finRange n).filter fun v => decide (v ∈ U)
      have hall := hperm_maps U' T fun v hv => hET v (hE v (by simpa [U', mem_extNbrs_iff] using hv))
      exact ⟨U', (mem_mixSubsets_iff s _ U').mpr ⟨(list_filter_finRange_len U hUnd).trans hUs, List.filter_sublist⟩,
        List.any_eq_true.mpr ⟨T, (mem_mixSubsets_iff t _ T).mpr ⟨hTlen, hTsub⟩, List.all_eq_true.mpr hall⟩⟩
  have hev1 : ∀ U : List (Fin n), U.Nodup → 1 ≤ U.length → U.length ≤ n / 4 →
      U.length + 1 ≤ (extNbrs G U).length := by
    intro U hUnd hlo hhi; by_cases h16 : 16 ≤ U.length
    · by_contra hle; have hcard_le : (extNbrs G U).length ≤ U.length := by omega
      obtain ⟨T, hT_sub, hT_len, hET⟩ :=
        pad_sublist_of_sub_finRange (extNbrs G U) List.filter_sublist hcard_le (by omega)
      obtain ⟨U', hU'm, hTm⟩ :=
        hperm_bad_le U.length U.length U (extNbrs G U) T hUnd rfl (fun _ h => h) hT_sub hT_len hET
      have hbad1 : badMixPerms n (canonicalMixPerms n) = true := by
        dsimp only [badMixPerms]; apply Bool.or_eq_true _ _ |>.mpr; left; apply Bool.or_eq_true _ _ |>.mpr; left
        refine List.any_eq_true.mpr ⟨U.length, List.mem_range.mpr (by omega), ?_⟩
        rw [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h16, List.any_eq_true.mpr ⟨U', hU'm, hTm⟩⟩
      rw [hbad1] at hbad; cases hbad
    · obtain ⟨u, hu⟩ := List.exists_mem_of_ne_nil U (by intro h; simp [h] at hlo)
      have hmind := explicitMixExpanderGraph_minDeg_ge_30 n hn u
      let N_in := (nbrs G u).filter (fun v => decide (v ∈ U))
      let N_out := (nbrs G u).filter (fun v => decide (v ∉ U))
      have hin_le : N_in.length ≤ U.length - 1 := by
        have hle := mix_nodup_len_le N_in (U.erase u) ((nodup_nbrs G u).filter _) fun v hv => by
          obtain ⟨hvn, hvU⟩ := List.mem_filter.mp hv
          exact (List.mem_erase_of_ne fun h => self_not_mem_nbrs G u (by rw [h] at hvn; exact hvn)).mpr
            (decide_eq_true_eq.mp hvU)
        rwa [mix_length_erase_mem hu] at hle
      have hout_le : N_out.length ≤ (extNbrs G U).length :=
        mix_nodup_len_le N_out (extNbrs G U) ((nodup_nbrs G u).filter _) fun v hv => by
          obtain ⟨hvn, hvU⟩ := List.mem_filter.mp hv
          exact (mem_extNbrs_iff G U v).mpr ⟨by simpa using hvU, u, hu, (mem_nbrs_iff G u v).mp hvn⟩
      have hsum2 : N_in.length + N_out.length = (nbrs G u).length := by
        rw [show N_out = (nbrs G u).filter (fun v => !decide (v ∈ U)) from by dsimp [N_out]; congr 1; funext v; simp]
        exact mix_length_filter_add_not (nbrs G u) (fun v => decide (v ∈ U))
      change 30 ≤ (nbrs G u).length at hmind; omega
  have hev2 : ∀ U : List (Fin n), U.Nodup → n / 4 < U.length → U.length ≤ n / 2 →
      n / 4 + 1 ≤ (extNbrs G U).length := by
    intro U hUnd hgt hhi; by_contra hle; have hcard_le : (extNbrs G U).length ≤ n / 4 := by omega
    obtain ⟨T, hT_sub, hT_len, hET⟩ := pad_sublist_of_sub_finRange (extNbrs G U) List.filter_sublist hcard_le (by omega)
    obtain ⟨U', hU'm, hTm⟩ := hperm_bad_le U.length (n / 4) U (extNbrs G U) T hUnd rfl (fun _ h => h) hT_sub hT_len hET
    have hbad2 : badMixPerms n (canonicalMixPerms n) = true := by
      dsimp only [badMixPerms]; apply Bool.or_eq_true _ _ |>.mpr; left; apply Bool.or_eq_true _ _ |>.mpr; right
      refine List.any_eq_true.mpr ⟨U.length, List.mem_range.mpr (by omega), ?_⟩
      rw [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hgt, List.any_eq_true.mpr ⟨U', hU'm, hTm⟩⟩
    rw [hbad2] at hbad; cases hbad
  have hev3 : ∀ S₁ S₂ : List (Fin n), S₁.Nodup → S₂.Nodup → (∀ u ∈ S₁, u ∉ S₂) →
      n / 12 ≤ S₁.length → n / 12 ≤ S₂.length → ∃ u ∈ S₁, ∃ v ∈ S₂, G.adj u v = true := by
    intro S₁ S₂ hnd1 hnd2 hdisj h1len h2len; by_contra hno
    have hno' : ∀ u ∈ S₁, ∀ v ∈ S₂, G.adj u v = false :=
      fun u hu v hv => Bool.eq_false_iff.mpr fun hadj => hno ⟨u, hu, v, hv, hadj⟩
    let S₁₀ := S₁.take (n / 12); let S₂₀ := S₂.take (n / 12)
    let S₁' := (List.finRange n).filter fun v => decide (v ∈ S₁₀)
    let S₂' := (List.finRange n).filter fun v => decide (v ∈ S₂₀)
    have h1_len : S₁'.length = n / 12 := by
      rw [list_filter_finRange_len S₁₀ ((List.take_sublist _ S₁).nodup hnd1)]; simp [S₁₀, h1len]
    have h2_len : S₂'.length = n / 12 := by
      rw [list_filter_finRange_len S₂₀ ((List.take_sublist _ S₂).nodup hnd2)]; simp [S₂₀, h2len]
    have hall : ∀ f ∈ canonicalMixPerms n,
        mixMapsInto S₁' ((List.finRange n).filter fun v => decide (v ∉ S₂')) f = true := fun f hf => by
      rw [mixMapsInto, List.all_eq_true]; intro u hu
      have hu1 := List.mem_of_mem_take (decide_eq_true_eq.mp (List.mem_filter.mp hu).2)
      refine List.any_eq_true.mpr ⟨(u, mixLookupBij f u), mixLookupBij_mem f (hpall f hf) u,
        (Bool.and_eq_true _ _).mpr ⟨decide_eq_true rfl, decide_eq_true (List.mem_filter.mpr
          ⟨List.mem_finRange _, decide_eq_true fun hm2 => by
            have hm2_o := List.mem_of_mem_take (decide_eq_true_eq.mp (List.mem_filter.mp hm2).2)
            have hadj : G.adj u (mixLookupBij f u) = true := (Bool.and_eq_true _ _).mpr
              ⟨decide_eq_true fun heq => hdisj u hu1 (heq ▸ hm2_o),
               (Bool.or_eq_true _ _).mpr (Or.inr (List.any_eq_true.mpr ⟨f, hf, by simp⟩))⟩
            exact absurd (hno' u hu1 (mixLookupBij f u) hm2_o) (by rw [hadj]; decide)⟩)⟩⟩
    have hbad3 : badMixPerms n (canonicalMixPerms n) = true := by
      dsimp only [badMixPerms]; apply Bool.or_eq_true _ _ |>.mpr; right
      exact List.any_eq_true.mpr ⟨S₁', (mem_mixSubsets_iff (n / 12) _ S₁').mpr ⟨h1_len, List.filter_sublist⟩,
        List.any_eq_true.mpr ⟨S₂', (mem_mixSubsets_iff (n / 12) _ S₂').mpr ⟨h2_len, List.filter_sublist⟩,
          List.all_eq_true.mpr hall⟩⟩
    rw [hbad3] at hbad; cases hbad
  exact ⟨hev1, hev2, hev3⟩

/-- A `2`-hop independent set `I` in `G`: no edge inside `I`, and no two distinct vertices in
`I` share a common neighbor. -/
def TwoHopIS {n : Nat} (G : SimpleGraphSpec n) (I : Finset (Fin n)) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, u ≠ v → G.adj u v = false ∧ ∀ w : Fin n, ¬(G.adj u w = true ∧ G.adj v w = true)

/-- **Two-Hop Deletion Connectivity (`explicitMixExpanderGraph_subgraph_connected`):**
Deleting any `2`-hop independent set `I` of size `≤ n / 4` from `explicitMixExpanderGraph n`
(`n ≥ 144`) leaves a connected subgraph `G[V \ I]`. -/
theorem explicitMixExpanderGraph_subgraph_connected (n : Nat) (hn : 144 ≤ n)
    (I : Finset (Fin n)) (hIS : TwoHopIS (explicitMixExpanderGraph n) I) (hcard : I.card ≤ n / 4) :
    ∀ u v : Fin n, u ∉ I → v ∉ I → GraphReachIn (explicitMixExpanderGraph n) (fun w => decide (w ∉ I)) u v := by
  let G := explicitMixExpanderGraph n; have ⟨hev1, hev2, _⟩ := explicitMixExpanderGraph_expansion_and_mixing n hn
  intro u v huI hvI; by_contra hnot
  let comp (x : Fin n) : List (Fin n) :=
    (List.finRange n).filter fun w => decide (GraphReachIn G (fun z => decide (z ∉ I)) x w)
  have hcomp_nd : ∀ x, (comp x).Nodup := fun x => (List.nodup_finRange n).filter _
  have hcomp_nin : ∀ x, x ∉ I → ∀ w ∈ comp x, w ∉ I := fun x _ w hw => by
    have hdest : ∀ {a b : Fin n}, GraphReachIn G (fun z => decide (z ∉ I)) a b → b ∉ I := by
      intro a b hr0; induction hr0 with | refl hz => exact decide_eq_true_eq.mp hz | step _ _ _ ih => exact ih
    exact hdest (decide_eq_true_eq.mp (List.mem_filter.mp hw).2)
  have h_ext : ∀ x, x ∉ I → ∀ w ∈ extNbrs G (comp x), w ∈ I := fun x hxI w hw => by
    obtain ⟨hw_nc, y, hy, hadj⟩ := (mem_extNbrs_iff G (comp x) w).mp hw; by_contra hwI
    have hrw := (decide_eq_true_eq.mp (List.mem_filter.mp hy).2).trans
      (.step (decide_eq_true (hcomp_nin x hxI y hy)) hadj (.refl (decide_eq_true hwI)))
    exact hw_nc (List.mem_filter.mpr ⟨List.mem_finRange w, decide_eq_true hrw⟩)
  have hsum_le : (comp u).length + (comp v).length ≤ n := by
    rw [← List.length_append]
    have hnd_app : (comp u ++ comp v).Nodup := List.nodup_append.mpr ⟨hcomp_nd u, hcomp_nd v, fun a ha b hb heq => by
      have hru := decide_eq_true_eq.mp (List.mem_filter.mp ha).2
      have hrv := decide_eq_true_eq.mp (List.mem_filter.mp (by rw [← heq] at hb; exact hb : a ∈ comp v)).2
      exact hnot (hru.trans hrv.symm)⟩
    have := mix_nodup_len_le (comp u ++ comp v) (List.finRange n) hnd_app fun _ _ => List.mem_finRange _
    rwa [List.length_finRange] at this
  have hkill : ∀ K : List (Fin n), K.Nodup → 1 ≤ K.length → K.length ≤ n / 2 →
      (∀ w ∈ extNbrs G K, w ∈ I) → False := fun K hKnd hKpos hKhalf hK_ext => by
    have hext_nd : (extNbrs G K).Nodup := (List.nodup_finRange n).filter _
    have hext_le_I : (extNbrs G K).length ≤ I.card := by
      rw [← List.toFinset_card_of_nodup hext_nd]
      exact Finset.card_le_card fun w hw => hK_ext w (List.mem_toFinset.mp hw)
    have hchoice : ∀ w ∈ extNbrs G K, ∃ x ∈ K, G.adj w x = true := fun w hw => by
      obtain ⟨_, x, hx, hadj⟩ := (mem_extNbrs_iff G K w).mp hw; exact ⟨x, hx, by rw [G.symm]; exact hadj⟩
    let wit : Fin n → Fin n := fun w => if hw : w ∈ extNbrs G K then Classical.choose (hchoice w hw) else w
    have hwit_inj : ∀ w₁ ∈ extNbrs G K, ∀ w₂ ∈ extNbrs G K, wit w₁ = wit w₂ → w₁ = w₂ := by
      intro w₁ hw₁ w₂ hw₂ heq; by_contra hne
      have hadj1 : G.adj w₁ (wit w₁) = true := by
        dsimp only [wit]; simp only [hw₁, ↓reduceDIte]; exact (Classical.choose_spec (hchoice w₁ hw₁)).2
      have hadj2 : G.adj w₂ (wit w₂) = true := by
        dsimp only [wit]; simp only [hw₂, ↓reduceDIte]; exact (Classical.choose_spec (hchoice w₂ hw₂)).2
      exact (hIS w₁ (hK_ext w₁ hw₁) w₂ (hK_ext w₂ hw₂) hne).2 (wit w₁) ⟨hadj1, heq ▸ hadj2⟩
    have hext_le_K : (extNbrs G K).length ≤ K.length := by
      have hlen := mix_nodup_len_le ((extNbrs G K).map wit) K (mix_nodup_map_on hext_nd hwit_inj) fun z hz => by
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
        dsimp only [wit]; simp only [hw, ↓reduceDIte]; exact (Classical.choose_spec (hchoice w hw)).1
      rwa [List.length_map] at hlen
    dsimp only [G] at hext_le_I hext_le_K
    by_cases hq : K.length ≤ n / 4
    · have hexp := hev1 K hKnd hKpos hq; omega
    · have hexp := hev2 K hKnd (by omega) hKhalf; omega
  have hu_mem : u ∈ comp u := List.mem_filter.mpr ⟨List.mem_finRange u, decide_eq_true (.refl (decide_eq_true huI))⟩
  have hv_mem : v ∈ comp v := List.mem_filter.mpr ⟨List.mem_finRange v, decide_eq_true (.refl (decide_eq_true hvI))⟩
  by_cases hu_half : (comp u).length ≤ n / 2
  · exact hkill (comp u) (hcomp_nd u) (List.length_pos_of_mem hu_mem) hu_half (h_ext u huI)
  · exact hkill (comp v) (hcomp_nd v) (List.length_pos_of_mem hv_mem) (by omega) (h_ext v hvI)

/-! ## Section 2: Tseitin Progress Measure `Φ_scaled`, `W₀`, and Active Vertices `U_good` -/

private theorem mix_mem_incEdges {G : TseitinGraph} {v : Fin G.numV} {e : Fin G.numE} :
    e ∈ incEdges G v ↔ (G.endpoints e).1 = v ∨ (G.endpoints e).2 = v := by
  simp only [incEdges, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, Bool.or_eq_true]

private theorem mix_nodup_incEdges (G : TseitinGraph) (v : Fin G.numV) : (incEdges G v).Nodup :=
  (List.nodup_finRange G.numE).filter _

private theorem mix_mem_simpleGraphEdges {n : Nat} (G : SimpleGraphSpec n) (p : Fin n × Fin n) :
    p ∈ simpleGraphEdges G ↔ p.1.val < p.2.val ∧ G.adj p.1 p.2 = true := by
  simp only [simpleGraphEdges, List.mem_filter, List.mem_flatMap, List.mem_map, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩,
    fun ⟨h1, h2⟩ => ⟨⟨p.1, List.mem_finRange p.1, p.2, List.mem_finRange p.2, Prod.eta p⟩, h1, h2⟩⟩

private theorem mix_simpleGraphEdges_nodup {n : Nat} (G : SimpleGraphSpec n) : (simpleGraphEdges G).Nodup := by
  refine List.Nodup.filter _ (List.nodup_flatMap.mpr ⟨fun u _ =>
    (List.nodup_finRange n).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩)
  refine (List.nodup_finRange n).pairwise_of_forall_ne fun u₁ _ u₂ _ hne p h1 h2 => ?_
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; obtain ⟨_, _, hp⟩ := List.mem_map.mp h2; exact hne (Prod.mk.inj hp).1.symm

/-- For any `SimpleGraphSpec n`, `(incEdges (simpleGraphToTseitin H) v).length = (nbrs H v).length`. -/
theorem simpleGraphToTseitin_incEdges_length {n : Nat} (H : SimpleGraphSpec n) (v : Fin n) :
    (incEdges (simpleGraphToTseitin H) v).length = (nbrs H v).length := by
  let G := simpleGraphToTseitin H; let es := simpleGraphEdges H
  let other : Fin G.numE → Fin n := fun e => let p := es[e.val]'e.isLt; if p.1 = v then p.2 else p.1
  have hinj : ∀ e₁ ∈ incEdges G v, ∀ e₂ ∈ incEdges G v, other e₁ = other e₂ → e₁ = e₂ := fun e₁ he₁ e₂ he₂ heq => by
    have hi₁ := mix_mem_incEdges.mp he₁; have hi₂ := mix_mem_incEdges.mp he₂
    have hp₁ := ((mix_mem_simpleGraphEdges H _).mp (List.getElem_mem e₁.isLt)).1
    have hp₂ := ((mix_mem_simpleGraphEdges H _).mp (List.getElem_mem e₂.isLt)).1
    have hpe : es[e₁.val]'e₁.isLt = es[e₂.val]'e₂.isLt := by
      change (es[e₁.val]'e₁.isLt).1 = v ∨ (es[e₁.val]'e₁.isLt).2 = v at hi₁
      change (es[e₂.val]'e₂.isLt).1 = v ∨ (es[e₂.val]'e₂.isLt).2 = v at hi₂
      dsimp only [other] at heq
      by_cases h1 : (es[e₁.val]'e₁.isLt).1 = v <;> by_cases h2 : (es[e₂.val]'e₂.isLt).1 = v <;>
        simp only [h1, h2, ↓reduceIte] at heq
      · exact Prod.ext (h1.trans h2.symm) heq
      · have h2b := hi₂.resolve_left h2; have : v.val < (es[e₁.val]'e₁.isLt).2.val := h1 ▸ hp₁
        have : (es[e₂.val]'e₂.isLt).1.val < v.val := h2b ▸ hp₂; omega
      · have h1b := hi₁.resolve_left h1; have : (es[e₁.val]'e₁.isLt).1.val < v.val := h1b ▸ hp₁
        have : v.val < (es[e₂.val]'e₂.isLt).2.val := h2 ▸ hp₂; omega
      · exact Prod.ext heq ((hi₁.resolve_left h1).trans (hi₂.resolve_left h2).symm)
    exact Fin.ext ((List.Nodup.getElem_inj_iff (mix_simpleGraphEdges_nodup H)).mp hpe)
  have h1 : (incEdges G v).length ≤ (nbrs H v).length := by
    have hmnd : ((incEdges G v).map other).Nodup := mix_nodup_map_on (mix_nodup_incEdges G v) hinj
    refine (List.length_map other).symm.trans_le (mix_nodup_len_le _ _ hmnd fun w hw => ?_)
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
    have hi := mix_mem_incEdges.mp he; have hadj := ((mix_mem_simpleGraphEdges H _).mp (List.getElem_mem e.isLt)).2
    rw [mem_nbrs_iff]; dsimp only [other]; change (es[e.val]'e.isLt).1 = v ∨ (es[e.val]'e.isLt).2 = v at hi
    split_ifs with h
    · exact h ▸ hadj
    · exact (hi.resolve_left h) ▸ (H.symm _ _ ▸ hadj)
  have h2 : (nbrs H v).length ≤ (incEdges G v).length := by
    refine (mix_nodup_len_le (nbrs H v) ((incEdges G v).map other) (nodup_nbrs H v) fun w hw => ?_).trans_eq
      (List.length_map other)
    have hadj := (mem_nbrs_iff H v w).mp hw
    have hne : v ≠ w := fun h => by subst h; rw [H.irrefl] at hadj; cases hadj
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · obtain ⟨idx, hi, hget⟩ :=
        List.mem_iff_getElem.mp ((mix_mem_simpleGraphEdges H (v, w)).mpr ⟨hlt, hadj⟩)
      let e : Fin G.numE := ⟨idx, hi⟩; have hget' : es[e.val]'e.isLt = (v, w) := hget
      exact List.mem_map.mpr ⟨e, mix_mem_incEdges.mpr (Or.inl (congrArg Prod.fst hget)),
        by dsimp only [other]; rw [hget']; simp⟩
    · obtain ⟨idx, hi, hget⟩ :=
        List.mem_iff_getElem.mp ((mix_mem_simpleGraphEdges H (w, v)).mpr ⟨hgt, H.symm v w ▸ hadj⟩)
      let e : Fin G.numE := ⟨idx, hi⟩; have hget' : es[e.val]'e.isLt = (w, v) := hget
      exact List.mem_map.mpr ⟨e, mix_mem_incEdges.mpr (Or.inr (congrArg Prod.snd hget)),
        by dsimp only [other]; rw [hget']; simp [hne.symm]⟩
  dsimp only [G] at h1 h2; omega

/-- Graph-vertex-typed version of `simpleGraphToTseitin_incEdges_length`. -/
theorem simpleGraphToTseitin_incEdges_length' {n : Nat} (H : SimpleGraphSpec n)
    (v : Fin (simpleGraphToTseitin H).numV) :
    (incEdges (simpleGraphToTseitin H) v).length = (nbrs H v).length :=
  simpleGraphToTseitin_incEdges_length H v

/-- Every edge of `simpleGraphToTseitin H` has distinct endpoints whose adjacency holds in `H`. -/
theorem simpleGraphToTseitin_edge_adj {n : Nat} (H : SimpleGraphSpec n)
    (e : Fin (simpleGraphToTseitin H).numE) :
    let ep := (simpleGraphToTseitin H).endpoints e; ep.1.val < ep.2.val ∧ H.adj ep.1 ep.2 = true :=
  (mix_mem_simpleGraphEdges H _).mp (List.getElem_mem e.isLt)

/-- Two distinct vertices `u ≠ v` share at most one edge in `simpleGraphToTseitin H`. -/
theorem simpleGraphToTseitin_shared_edge_unique {n : Nat} (H : SimpleGraphSpec n)
    {u v : Fin n} (hne : u ≠ v) {e₁ e₂ : Fin (simpleGraphToTseitin H).numE}
    (h1u : e₁ ∈ incEdges (simpleGraphToTseitin H) u) (h1v : e₁ ∈ incEdges (simpleGraphToTseitin H) v)
    (h2u : e₂ ∈ incEdges (simpleGraphToTseitin H) u) (h2v : e₂ ∈ incEdges (simpleGraphToTseitin H) v) :
    e₁ = e₂ := by
  have hep : ∀ e ∈ incEdges (simpleGraphToTseitin H) u, e ∈ incEdges (simpleGraphToTseitin H) v →
      (simpleGraphToTseitin H).endpoints e = if u.val < v.val then (u, v) else (v, u) := fun e heu hev => by
    have hlt := (simpleGraphToTseitin_edge_adj H e).1
    rcases mix_mem_incEdges.mp heu with hu1 | hu2 <;> rcases mix_mem_incEdges.mp hev with hv1 | hv2
    · exact absurd (hu1.symm.trans hv1) hne
    · have hlt' : u.val < v.val := hu1 ▸ hv2 ▸ hlt; simp only [hlt', ↓reduceIte]; exact Prod.ext hu1 hv2
    · have hgt' : ¬ (u.val < v.val) := by have : v.val < u.val := hv1 ▸ hu2 ▸ hlt; omega
      simp only [hgt', ↓reduceIte]; exact Prod.ext hv1 hu2
    · exact absurd (hu2.symm.trans hv2) hne
  exact Fin.ext ((mix_simpleGraphEdges_nodup H).getElem_inj_iff.mp ((hep e₁ h1u h1v).trans (hep e₂ h2u h2v).symm))

/-- Other endpoint of an edge `e` incident to `u` in `simpleGraphToTseitin H`. -/
def edgeOtherEndpoint {n : Nat} (H : SimpleGraphSpec n) (e : Fin (simpleGraphToTseitin H).numE) (u : Fin n) : Fin n :=
  let ep := (simpleGraphToTseitin H).endpoints e; if ep.1 == u then ep.2 else ep.1

/-- `edgeOtherEndpoint` returns the other endpoint of an incident edge. -/
theorem edgeOtherEndpoint_spec {n : Nat} {H : SimpleGraphSpec n}
    {e : Fin (simpleGraphToTseitin H).numE} {u : Fin n} (he : e ∈ incEdges (simpleGraphToTseitin H) u) :
    let w := edgeOtherEndpoint H e u
    w ≠ u ∧ H.adj u w = true ∧
    ((simpleGraphToTseitin H).endpoints e = (u, w) ∨ (simpleGraphToTseitin H).endpoints e = (w, u)) := by
  have hi := mix_mem_incEdges.mp he; have ⟨hlt, hadj⟩ := simpleGraphToTseitin_edge_adj H e
  dsimp only [edgeOtherEndpoint]; cases h1b : ((simpleGraphToTseitin H).endpoints e).1 == u with
  | true =>
      have h1 : ((simpleGraphToTseitin H).endpoints e).1 = u := beq_iff_eq.mp h1b
      refine ⟨fun h => ?_, h1 ▸ hadj, Or.inl (Prod.ext h1 rfl)⟩
      change ((simpleGraphToTseitin H).endpoints e).2 = u at h
      have hv1 : ((simpleGraphToTseitin H).endpoints e).1.val = u.val := congrArg Fin.val h1
      have hv2 : ((simpleGraphToTseitin H).endpoints e).2.val = u.val := congrArg Fin.val h
      change ((simpleGraphToTseitin H).endpoints e).1.val < ((simpleGraphToTseitin H).endpoints e).2.val at hlt; omega
  | false =>
      have h1 : ((simpleGraphToTseitin H).endpoints e).1 ≠ u := fun h => by rw [beq_iff_eq.mpr h] at h1b; cases h1b
      have h2 : ((simpleGraphToTseitin H).endpoints e).2 = u := hi.resolve_left h1
      refine ⟨fun h => ?_, ?_, Or.inr (Prod.ext rfl h2)⟩
      · change ((simpleGraphToTseitin H).endpoints e).1 = u at h
        have hv1 : ((simpleGraphToTseitin H).endpoints e).1.val = u.val := congrArg Fin.val h
        have hv2 : ((simpleGraphToTseitin H).endpoints e).2.val = u.val := congrArg Fin.val h2
        change ((simpleGraphToTseitin H).endpoints e).1.val < ((simpleGraphToTseitin H).endpoints e).2.val at hlt; omega
      · have hsym := H.symm ((simpleGraphToTseitin H).endpoints e).1 ((simpleGraphToTseitin H).endpoints e).2
        rw [hadj] at hsym; exact h2 ▸ hsym.symm

/-- If `u ≠ v` and `H.adj u v = false`, then `incEdges G u` and `incEdges G v` are disjoint. -/
theorem simpleGraphToTseitin_incEdges_disj {n : Nat} {H : SimpleGraphSpec n} {u v : Fin n}
    (hne : u ≠ v) (hadj : H.adj u v = false) :
    ∀ e : Fin (simpleGraphToTseitin H).numE,
      e ∈ incEdges (simpleGraphToTseitin H) u → e ∉ incEdges (simpleGraphToTseitin H) v := fun e heu hev => by
  obtain ⟨_, hadjw, hep⟩ := edgeOtherEndpoint_spec heu; have h1 := mix_mem_incEdges.mp hev
  let w := edgeOtherEndpoint H e u; change H.adj u w = true at hadjw
  change (simpleGraphToTseitin H).endpoints e = (u, w) ∨ (simpleGraphToTseitin H).endpoints e = (w, u) at hep
  rcases hep with h | h <;> rw [h] at h1 <;> dsimp only at h1
  · rcases h1 with hu | hw
    · exact hne hu
    · rw [hw, hadj] at hadjw; cases hadjw
  · rcases h1 with hw | hu
    · rw [hw, hadj] at hadjw; cases hadjw
    · exact hne hu

/-- Walk inside `TseitinGraph G` avoiding vertex set `I`. -/
inductive WalkAvoid (G : TseitinGraph) (I : Finset (Fin G.numV)) :
    Fin G.numV → Fin G.numV → Type
  | nil (u : Fin G.numV) : u ∉ I → WalkAvoid G I u u
  | step {u m v : Fin G.numV} (hu : u ∉ I) (e : Fin G.numE) :
      (G.endpoints e = (u, m) ∨ G.endpoints e = (m, u)) →
      WalkAvoid G I m v → WalkAvoid G I u v

/-- Edge list traversed by a `WalkAvoid`. -/
def WalkAvoid.edges {G : TseitinGraph} {I : Finset (Fin G.numV)} :
    ∀ {u v : Fin G.numV}, WalkAvoid G I u v → List (Fin G.numE)
  | _, _, .nil _ _ => []
  | _, _, .step _ e _ rest => e :: rest.edges

/-- Every edge traversed by `WalkAvoid G I u v` touches zero vertices in `I`. -/
theorem WalkAvoid.edges_avoid {G : TseitinGraph} {I : Finset (Fin G.numV)} :
    ∀ {u v : Fin G.numV} (w : WalkAvoid G I u v),
      ∀ e ∈ w.edges, ∀ x ∈ I, e ∉ incEdges G x
  | _, _, .nil _ _, _, he, _, _ => by cases he
  | u, _, .step hu e hep rest, e', he', x, hx => by
      have hstart : ∀ {a b : Fin G.numV}, WalkAvoid G I a b → a ∉ I
        | _, _, .nil _ ha => ha
        | _, _, .step ha _ _ _ => ha
      have hm : _ ∉ I := hstart rest
      rcases List.mem_cons.mp he' with rfl | hrest
      · intro hex
        have hxep := mix_mem_incEdges.mp hex
        rcases hep with h | h <;> rw [h] at hxep <;> rcases hxep with rfl | rfl
        · exact hu hx
        · exact hm hx
        · exact hm hx
        · exact hu hx
      · exact rest.edges_avoid e' hrest x hx

/-- Existence of a `WalkAvoid` from `GraphReachIn` avoiding `I`. -/
theorem exists_walkAvoid_of_reachIn {n : Nat} {H : SimpleGraphSpec n}
    (I : Finset (Fin n)) {u v : Fin n}
    (hr : GraphReachIn H (fun z => decide (z ∉ I)) u v) :
    Nonempty (WalkAvoid (simpleGraphToTseitin H) I u v) := by
  induction hr with
  | refl hz => exact ⟨.nil _ (by by_contra hm; simp at hz; exact hz hm)⟩
  | @step a b c ha hadj hrest ih =>
      obtain ⟨w⟩ := ih
      have ha' : a ∉ I := by by_contra hm; simp at ha; exact ha hm
      have hne : a ≠ b := fun h => by subst h; rw [H.irrefl] at hadj; cases hadj
      have hex : ∃ e : Fin (simpleGraphToTseitin H).numE,
          (simpleGraphToTseitin H).endpoints e = (a, b) ∨
          (simpleGraphToTseitin H).endpoints e = (b, a) := by
        rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
        · obtain ⟨idx, hi, hget⟩ := List.mem_iff_getElem.mp
            ((mix_mem_simpleGraphEdges H (a, b)).mpr ⟨hlt, hadj⟩)
          exact ⟨⟨idx, hi⟩, Or.inl hget⟩
        · obtain ⟨idx, hi, hget⟩ := List.mem_iff_getElem.mp
            ((mix_mem_simpleGraphEdges H (b, a)).mpr ⟨hgt, H.symm a b ▸ hadj⟩)
          exact ⟨⟨idx, hi⟩, Or.inr hget⟩
      obtain ⟨e, he⟩ := hex
      exact ⟨.step ha' e he w⟩

/-- Extract an explicit `WalkAvoid` in `simpleGraphToTseitin H` from `GraphReachIn`. -/
noncomputable def walkAvoid_of_reachIn {n : Nat} {H : SimpleGraphSpec n}
    (I : Finset (Fin n)) {u v : Fin n}
    (hr : GraphReachIn H (fun z => decide (z ∉ I)) u v) :
    WalkAvoid (simpleGraphToTseitin H) I u v :=
  Classical.choice (exists_walkAvoid_of_reachIn I hr)

/-- Clean XOR of a list of assignments `Fin E → Bool`. -/
def xorAssigns {E : Nat} : List (Assignment E) → Assignment E
  | [] => fun _ => false
  | a :: as => fun e => xor (a e) (xorAssigns as e)

/-- Indicator assignment flipping single edge `e`. -/
def singleEdgeAssign {E : Nat} (e : Fin E) : Assignment E :=
  fun e' => decide (e' = e)

/-- `parityAt G v (fun e => xor (a e) (b e)) = xor (parityAt G v a) (parityAt G v b)` (linearity). -/
theorem parityAt_xor {G : TseitinGraph} (v : Fin G.numV) (a b : Assignment G.numE) :
    parityAt G v (fun e => xor (a e) (b e)) = xor (parityAt G v a) (parityAt G v b) := by
  dsimp only [parityAt]
  induction incEdges G v with
  | nil => rfl
  | cons e es ih =>
      dsimp only [xorList]; rw [ih]
      cases a e <;> cases b e <;> cases xorList a es <;> cases xorList b es <;> rfl

private theorem parityAt_false_const {G : TseitinGraph} (w : Fin G.numV) :
    parityAt G w (fun _ => false) = false := by
  dsimp only [parityAt]
  induction incEdges G w with | nil => rfl | cons _ _ ih => dsimp only [xorList]; rw [ih]; rfl

/-- `parityAt G w (singleEdgeAssign e)` is `true` iff `w` is an endpoint of `e`. -/
theorem parityAt_singleEdgeAssign {G : TseitinGraph} (e : Fin G.numE) (w : Fin G.numV) :
    parityAt G w (singleEdgeAssign e) =
      xor (decide ((G.endpoints e).1 = w)) (decide ((G.endpoints e).2 = w)) := by
  have hfl : flipEdge (fun _ : Fin G.numE => false) e = singleEdgeAssign e := by
    funext e'; dsimp only [flipEdge, singleEdgeAssign]
    by_cases h : e' = e <;> simp [h]
  rw [← hfl, parityAt_flipEdge, parityAt_false_const, Bool.xor_false]

/-- Linearity of `parityAt` across `xorAssigns`. -/
theorem parityAt_xorAssigns {G : TseitinGraph} (v : Fin G.numV) :
    ∀ as : List (Assignment G.numE),
      parityAt G v (xorAssigns as) =
        as.foldr (fun a acc => xor (parityAt G v a) acc) false
  | [] => parityAt_false_const v
  | a :: as => by
      change parityAt G v (fun e => xor (a e) (xorAssigns as e)) =
        xor (parityAt G v a) (as.foldr (fun a acc => xor (parityAt G v a) acc) false)
      rw [parityAt_xor, parityAt_xorAssigns v as]

/-- XORing all edges along `WalkAvoid G I u v` changes `parityAt` only at `u` and `v`. -/
def walkEdgesAssign {G : TseitinGraph} {I : Finset (Fin G.numV)} {u v : Fin G.numV}
    (w : WalkAvoid G I u v) : Assignment G.numE :=
  xorAssigns (w.edges.map singleEdgeAssign)

private theorem walkEdgesAssign_eq_false_of_not_mem {G : TseitinGraph} {I : Finset (Fin G.numV)}
    {u v : Fin G.numV} (wk : WalkAvoid G I u v) {e : Fin G.numE} (he : e ∉ wk.edges) :
    walkEdgesAssign wk e = false := by
  dsimp only [walkEdgesAssign]
  suffices ∀ es : List (Fin G.numE), e ∉ es → xorAssigns (es.map singleEdgeAssign) e = false from
    this wk.edges he
  intro es hes; induction es with
  | nil => rfl
  | cons a as ih =>
      change xor (singleEdgeAssign a e) (xorAssigns (as.map singleEdgeAssign) e) = false
      rw [singleEdgeAssign, decide_eq_false (fun h => hes (by subst h; exact List.mem_cons_self)),
        Bool.false_xor]
      exact ih (fun h => hes (List.mem_cons_of_mem _ h))

/-- Parity of `walkEdgesAssign w` at `x` is `xor (decide (x = u)) (decide (x = v))`. -/
theorem parityAt_walkEdgesAssign {G : TseitinGraph} {I : Finset (Fin G.numV)} :
    ∀ {u v : Fin G.numV} (w : WalkAvoid G I u v) (x : Fin G.numV),
      parityAt G x (walkEdgesAssign w) = xor (decide (x = u)) (decide (x = v))
  | u, _, .nil _ _, x => by
      have h0 := parityAt_xorAssigns x ([] : List (Assignment G.numE))
      change parityAt G x (xorAssigns ([] : List (Assignment G.numE))) =
        xor (decide (x = u)) (decide (x = u))
      rw [h0, List.foldr_nil]
      cases decide (x = u) <;> rfl
  | u, v, .step (m := m) hu e hep rest, x => by
      have hsub : walkEdgesAssign (.step hu e hep rest) =
          fun e' => xor (singleEdgeAssign e e') (walkEdgesAssign rest e') := rfl
      rw [hsub, parityAt_xor, parityAt_singleEdgeAssign, parityAt_walkEdgesAssign rest x]
      have hed : xor (decide ((G.endpoints e).1 = x)) (decide ((G.endpoints e).2 = x)) =
          xor (decide (x = u)) (decide (x = m)) := by
        rcases hep with h | h <;> rw [h] <;>
          simp only [@eq_comm _ u x, @eq_comm _ m x]
        all_goals (cases decide (x = u) <;> cases decide (x = m) <;> rfl)
      rw [hed]
      cases decide (x = u) <;> cases decide (x = m) <;> cases decide (x = v) <;> rfl

/-! ### Enumerating Local Parity Words `mixAllWords` and Scaled Progress `Φ_scaled` -/

/-- Exhaustive duplicate-free list of all `2 ^ d` Boolean lists of length `d`. -/
def mixAllWords : Nat → List (List Bool)
  | 0 => [[]]
  | d + 1 => (mixAllWords d).map (false :: ·) ++ (mixAllWords d).map (true :: ·)

/-- Membership in `mixAllWords d` characterizes length `d`. -/
theorem mem_mixAllWords_iff : ∀ (d : Nat) (w : List Bool),
    w ∈ mixAllWords d ↔ w.length = d
  | 0, [] => by simp [mixAllWords]
  | 0, _ :: _ => by simp [mixAllWords]
  | d + 1, [] => by simp [mixAllWords]
  | d + 1, b :: w => by
      simp only [mixAllWords, List.mem_append, List.mem_map, List.cons.injEq, List.length_cons]
      constructor
      · rintro (⟨u, hu, _, rfl⟩ | ⟨u, hu, _, rfl⟩)
        · exact congrArg Nat.succ ((mem_mixAllWords_iff d u).mp hu)
        · exact congrArg Nat.succ ((mem_mixAllWords_iff d u).mp hu)
      · intro h
        have hu := (mem_mixAllWords_iff d w).mpr (Nat.succ.inj h)
        cases b
        · exact Or.inl ⟨w, hu, rfl, rfl⟩
        · exact Or.inr ⟨w, hu, rfl, rfl⟩

/-- `mixAllWords d` has no duplicates and length `2 ^ d`. -/
theorem mixAllWords_nodup_and_length : ∀ d : Nat,
    (mixAllWords d).Nodup ∧ (mixAllWords d).length = 2 ^ d
  | 0 => by simp [mixAllWords]
  | d + 1 => by
      obtain ⟨hnd, hlen⟩ := mixAllWords_nodup_and_length d
      refine ⟨List.nodup_append.mpr ⟨hnd.map (fun _ _ h => (List.cons.inj h).2),
        hnd.map (fun _ _ h => (List.cons.inj h).2), fun a ha b hb heq => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
          obtain ⟨_, _, hc⟩ := List.mem_map.mp hb
          rw [← heq] at hc; cases hc⟩, ?_⟩
      dsimp only [mixAllWords]
      rw [List.length_append, List.length_map, List.length_map, hlen, Nat.pow_succ]; ring

/-- XOR of a Boolean list. -/
def xorBoolList : List Bool → Bool
  | [] => false
  | b :: bs => xor b (xorBoolList bs)

/-- Half of `mixAllWords d` (`d ≥ 1`) has any fixed Boolean parity `target`. -/
theorem filter_xorBoolList_length : ∀ (d : Nat), 1 ≤ d → ∀ target : Bool,
    ((mixAllWords d).filter fun w => decide (xorBoolList w = target)).length = 2 ^ (d - 1)
  | 0, h, _ => by omega
  | 1, _, target => by cases target <;> decide
  | d + 2, _, target => by
      have ih0 := filter_xorBoolList_length (d + 1) (by omega) target
      have ih1 := filter_xorBoolList_length (d + 1) (by omega) (!target)
      have h0 : ((fun w => decide (xorBoolList w = target)) ∘ fun x => false :: x) =
          (fun w => decide (xorBoolList w = target)) := by
        funext w; simp [xorBoolList]
      have h1 : ((fun w => decide (xorBoolList w = target)) ∘ fun x => true :: x) =
          (fun w => decide (xorBoolList w = !target)) := by
        funext w; dsimp only [Function.comp_def, xorBoolList]
        by_cases hx : xorBoolList w = true <;> cases target <;> simp [hx]
      change (((mixAllWords (d + 1)).map (false :: ·) ++
          (mixAllWords (d + 1)).map (true :: ·)).filter
            fun w => decide (xorBoolList w = target)).length = 2 ^ (d + 2 - 1)
      rw [List.filter_append, List.length_append, List.filter_map, List.length_map,
        List.filter_map, List.length_map, h0, h1, ih0, ih1]
      rw [show d + 2 - 1 = (d + 1 - 1) + 1 by omega, Nat.pow_succ]; ring

/-- Assign local edge values `w` to edges `es` (zero elsewhere). -/
def wordToIncAux {E : Nat} : List (Fin E) → List Bool → Assignment E
  | [], _ => fun _ => false
  | _, [] => fun _ => false
  | e :: es, b :: bs => fun x => if x = e then b else wordToIncAux es bs x

/-- `xorList (wordToIncAux es w) es = xorBoolList w` when `es.Nodup` and `w.length = es.length`. -/
theorem xorList_wordToIncAux {E : Nat} :
    ∀ (es : List (Fin E)) (w : List Bool), es.Nodup → w.length = es.length →
      xorList (wordToIncAux es w) es = xorBoolList w
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | e :: es, b :: bs, hnd, hlen => by
      obtain ⟨he_nin, hes_nd⟩ := List.nodup_cons.mp hnd
      have hsub : ∀ (ys : List (Fin E)) (a : Assignment E),
          (∀ x ∈ ys, x ≠ e) →
          xorList (fun x => if x = e then b else a x) ys = xorList a ys := by
        intro ys a hys
        induction ys with
        | nil => rfl
        | cons x xs ih =>
            dsimp only [xorList]
            rw [ite_eq_right_iff.mpr (fun hc => absurd hc (hys x List.mem_cons_self)),
              ih (fun z hz => hys z (List.mem_cons_of_mem _ hz))]
      dsimp only [xorList, xorBoolList]
      rw [show wordToIncAux (e :: es) (b :: bs) = fun x => if x = e then b else wordToIncAux es bs x from rfl]
      rw [hsub es (wordToIncAux es bs) (fun z hz hc => he_nin (hc ▸ hz)),
        xorList_wordToIncAux es bs hes_nd (Nat.succ.inj hlen)]
      simp

/-- Clauses of `S` belonging to vertex `v`'s parity constraint. -/
def vertexClauses (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (S : CNF G.numE) (v : Fin G.numV) : CNF G.numE :=
  S.filter fun c => decide (c ∈ parityClausesAux (incEdges G v) (charge v))

/-- Unsatisfied wrong-parity local words for vertex `v` under `S`. -/
def badWords (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (S : CNF G.numE) (v : Fin G.numV) : List (List Bool) :=
  (mixAllWords (incEdges G v).length).filter fun w =>
    decide (xorBoolList w = !charge v) &&
      !(CNF.eval (vertexClauses G charge S v) (wordToIncAux (incEdges G v) w))

/-- Scaled integer progress contribution of vertex `v` (`∈ [0, 2 ^ 286]`). -/
def badScaled (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (S : CNF G.numE) (v : Fin G.numV) : Nat :=
  (badWords G charge S v).length * 2 ^ (287 - (incEdges G v).length)

/-- Total scaled Tseitin progress `Φ_scaled` across all vertices of `G`. -/
def phiScaled (G : TseitinGraph) (charge : Fin G.numV → Bool) (S : CNF G.numE) : Nat :=
  ((List.finRange G.numV).map (badScaled G charge S)).sum

/-- Upper bound `badScaled G charge S v ≤ 2 ^ 286` when `1 ≤ deg(v) ≤ 286`. -/
theorem badScaled_le {G : TseitinGraph} (charge : Fin G.numV → Bool) (S : CNF G.numE)
    (v : Fin G.numV) (h1 : 1 ≤ (incEdges G v).length) (h2 : (incEdges G v).length ≤ 286) :
    badScaled G charge S v ≤ 2 ^ 286 := by
  dsimp only [badScaled, badWords]
  have hle : ((mixAllWords (incEdges G v).length).filter fun w =>
      decide (xorBoolList w = !charge v) &&
        !(CNF.eval (vertexClauses G charge S v) (wordToIncAux (incEdges G v) w))).length ≤
      ((mixAllWords (incEdges G v).length).filter fun w => decide (xorBoolList w = !charge v)).length := by
    induction mixAllWords (incEdges G v).length with
    | nil => simp
    | cons x xs ih =>
        rw [List.filter_cons, List.filter_cons]
        cases decide (xorBoolList x = !charge v) <;>
          cases !(CNF.eval (vertexClauses G charge S v) (wordToIncAux (incEdges G v) x)) <;> simp at ih ⊢ <;> omega
  rw [filter_xorBoolList_length (incEdges G v).length h1 (!charge v)] at hle
  calc _ ≤ 2 ^ ((incEdges G v).length - 1) * 2 ^ (287 - (incEdges G v).length) := Nat.mul_le_mul_right _ hle
    _ = 2 ^ ((incEdges G v).length - 1 + (287 - (incEdges G v).length)) := (Nat.pow_add _ _ _).symm
    _ = 2 ^ 286 := by congr 1; omega

/-- Subadditivity of `phiScaled` under clause-list concatenation `S₁ ++ S₂`. -/
theorem phiScaled_append_le (G : TseitinGraph) (charge : Fin G.numV → Bool) (S₁ S₂ : CNF G.numE) :
    phiScaled G charge (S₁ ++ S₂) ≤ phiScaled G charge S₁ + phiScaled G charge S₂ := by
  have hv : ∀ v : Fin G.numV, badScaled G charge (S₁ ++ S₂) v ≤ badScaled G charge S₁ v + badScaled G charge S₂ v :=
    fun v => by
      dsimp only [badScaled, badWords, vertexClauses]; rw [← Nat.add_mul]; apply Nat.mul_le_mul_right
      have hfilt : (S₁ ++ S₂).filter (fun c => decide (c ∈ parityClausesAux (incEdges G v) (charge v))) =
          (S₁.filter fun c => decide (c ∈ parityClausesAux (incEdges G v) (charge v))) ++
          (S₂.filter fun c => decide (c ∈ parityClausesAux (incEdges G v) (charge v))) := @List.filter_append _ _ S₁ S₂
      induction mixAllWords (incEdges G v).length with
      | nil => simp
      | cons w ws ih =>
          rw [List.filter_cons, List.filter_cons, List.filter_cons]
          cases hx : decide (xorBoolList w = !charge v)
          · simpa [hx] using ih
          · have hev : CNF.eval ((S₁ ++ S₂).filter (fun c =>
                decide (c ∈ parityClausesAux (incEdges G v) (charge v)))) (wordToIncAux (incEdges G v) w) =
                (CNF.eval (S₁.filter fun c => decide (c ∈ parityClausesAux (incEdges G v) (charge v)))
                  (wordToIncAux (incEdges G v) w) &&
                 CNF.eval (S₂.filter fun c => decide (c ∈ parityClausesAux (incEdges G v) (charge v)))
                  (wordToIncAux (incEdges G v) w)) := by rw [hfilt]; simp [CNF.eval, List.all_append]
            simp only [Bool.true_and, hev]
            cases CNF.eval (S₁.filter _) (wordToIncAux (incEdges G v) w) <;>
              cases CNF.eval (S₂.filter _) (wordToIncAux (incEdges G v) w) <;> simp at ih ⊢ <;> omega
  dsimp only [phiScaled]; induction List.finRange G.numV with
  | nil => simp
  | cons v vs ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
      have := hv v; omega

private theorem mem_parityClausesAux_vars {E : Nat} :
    ∀ (es : List (Fin E)) (target : Bool) (c : Clause E),
      c ∈ parityClausesAux es target → ∀ e ∈ es, ∃ sg : Bool, ⟨e, sg⟩ ∈ c
  | [], _, _, _, _, he => by cases he
  | _ :: xs, target, _, hc, e, he => by
      simp only [parityClausesAux, List.mem_append, List.mem_map] at hc
      rcases hc with ⟨c₀, hc₀, rfl⟩ | ⟨c₀, hc₀, rfl⟩ <;> rcases List.mem_cons.mp he with rfl | hxs
      · exact ⟨false, List.mem_cons_self⟩
      · obtain ⟨sg, hsg⟩ := mem_parityClausesAux_vars xs (!target) c₀ hc₀ e hxs; exact ⟨sg, List.mem_cons_of_mem _ hsg⟩
      · exact ⟨true, List.mem_cons_self⟩
      · obtain ⟨sg, hsg⟩ := mem_parityClausesAux_vars xs target c₀ hc₀ e hxs; exact ⟨sg, List.mem_cons_of_mem _ hsg⟩

/-- Every literal in `c ∈ parityClausesAux es target` has its variable in `es`. -/
theorem parityClausesAux_vars_subset {E : Nat} :
    ∀ (es : List (Fin E)) (target : Bool) (c : Clause E), c ∈ parityClausesAux es target → ∀ l ∈ c, l.var ∈ es
  | [], false, _, hc, _, _ => by simp [parityClausesAux] at hc
  | [], true, c, hc, _, hl => by simp only [parityClausesAux, ite_true, List.mem_singleton] at hc; subst hc; cases hl
  | _ :: xs, target, _, hc, l, hl => by
      simp only [parityClausesAux, List.mem_append, List.mem_map] at hc
      rcases hc with ⟨c₀, hc₀, rfl⟩ | ⟨c₀, hc₀, rfl⟩ <;> rcases List.mem_cons.mp hl with rfl | hc₀l
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (parityClausesAux_vars_subset xs (!target) c₀ hc₀ l hc₀l)
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (parityClausesAux_vars_subset xs target c₀ hc₀ l hc₀l)

/-- Vertex parity clause sets are pairwise disjoint whenever `minDeg ≥ 2`. -/
theorem simpleGraphToTseitin_parityClauses_disj {n : Nat} {H : SimpleGraphSpec n}
    (hmin : ∀ v : Fin n, 2 ≤ (nbrs H v).length) (charge : Fin n → Bool) {u v : Fin n} (hne : u ≠ v)
    (c : Clause (simpleGraphToTseitin H).numE)
    (hu : c ∈ parityClausesAux (incEdges (simpleGraphToTseitin H) u) (charge u)) :
    c ∉ parityClausesAux (incEdges (simpleGraphToTseitin H) v) (charge v) := by
  let G := simpleGraphToTseitin H
  have hlen : 2 ≤ (incEdges G u).length := by rw [simpleGraphToTseitin_incEdges_length]; exact hmin u
  cases hinc : incEdges G u with
  | nil => simp [hinc] at hlen
  | cons e₁ rest => cases rest with
    | nil => simp [hinc] at hlen
    | cons e₂ _ =>
        have hnd := mix_nodup_incEdges G u; rw [hinc] at hnd
        have he12 : e₁ ≠ e₂ := fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self)
        have he₁_in : e₁ ∈ incEdges G u := hinc ▸ List.mem_cons_self
        have he₂_in : e₂ ∈ incEdges G u := hinc ▸ List.mem_cons_of_mem _ List.mem_cons_self
        intro hv
        have he_ex : ∃ e ∈ incEdges G u, e ∉ incEdges G v := by
          by_cases h1v : e₁ ∈ incEdges G v
          · exact ⟨e₂, he₂_in, fun h2v => he12 (simpleGraphToTseitin_shared_edge_unique H hne he₁_in h1v he₂_in h2v)⟩
          · exact ⟨e₁, he₁_in, h1v⟩
        obtain ⟨e, heu, hev⟩ := he_ex; obtain ⟨sg, hsg⟩ := mem_parityClausesAux_vars _ _ c hu e heu
        exact hev (parityClausesAux_vars_subset _ _ c hv ⟨e, sg⟩ hsg)

private theorem clause_eval_wordToIncAux_cons {E : Nat} (e : Fin E) (es : List (Fin E))
    (b : Bool) (bs : List Bool) (c : Clause E) (hsub : ∀ l ∈ c, l.var ∈ es) (hnin : e ∉ es) :
    Clause.eval c (wordToIncAux (e :: es) (b :: bs)) = Clause.eval c (wordToIncAux es bs) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      have hne : l.var ≠ e := fun h => hnin (h ▸ hsub l List.mem_cons_self)
      have hl_eq : Lit.eval l (wordToIncAux (e :: es) (b :: bs)) = Lit.eval l (wordToIncAux es bs) := by
        dsimp only [Lit.eval, wordToIncAux]; rw [ite_eq_right_iff.mpr (fun hc => absurd hc hne)]
      rw [Clause.eval_cons, Clause.eval_cons, hl_eq, ih (fun z hz => hsub z (List.mem_cons_of_mem _ hz))]

private theorem parityClausesAux_unique_falsifier {E : Nat} :
    ∀ (es : List (Fin E)) (target : Bool) (c : Clause E), es.Nodup → c ∈ parityClausesAux es target →
      ((mixAllWords es.length).filter fun w => !Clause.eval c (wordToIncAux es w)).length ≤ 1
  | [], false, _, _, hc => by simp [parityClausesAux] at hc
  | [], true, c, _, hc => by
      simp only [parityClausesAux, ite_true, List.mem_singleton] at hc; subst hc; simp [mixAllWords]
  | e :: es, target, c, hnd, hc => by
      obtain ⟨he_nin, hes_nd⟩ := List.nodup_cons.mp hnd
      simp only [parityClausesAux, List.mem_append, List.mem_map] at hc
      dsimp only [List.length_cons, mixAllWords]
      rw [List.filter_append, List.length_append, List.filter_map, List.length_map, List.filter_map, List.length_map]
      rcases hc with ⟨c₀, hc₀, rfl⟩ | ⟨c₀, hc₀, rfl⟩
      · have h0 : ((fun w => !Clause.eval (⟨e, false⟩ :: c₀) (wordToIncAux (e :: es) w)) ∘
            fun x => false :: x) = (fun _ => false) := by funext x; simp [Clause.eval_cons, Lit.eval, wordToIncAux]
        have h1 : ((fun w => !Clause.eval (⟨e, false⟩ :: c₀) (wordToIncAux (e :: es) w)) ∘
            fun x => true :: x) = (fun x => !Clause.eval c₀ (wordToIncAux es x)) := by
          funext x; dsimp only [Function.comp_def]; rw [Clause.eval_cons]
          have hl : Lit.eval (⟨e, false⟩ : Lit E) (wordToIncAux (e :: es) (true :: x)) = false := by
            simp [Lit.eval, wordToIncAux]
          rw [hl, Bool.false_or, clause_eval_wordToIncAux_cons e es true x c₀
            (parityClausesAux_vars_subset es (!target) c₀ hc₀) he_nin]
        rw [h0, h1]; simpa [List.filter_eq_nil_iff] using parityClausesAux_unique_falsifier es (!target) c₀ hes_nd hc₀
      · have h0 : ((fun w => !Clause.eval (⟨e, true⟩ :: c₀) (wordToIncAux (e :: es) w)) ∘
            fun x => false :: x) = (fun x => !Clause.eval c₀ (wordToIncAux es x)) := by
          funext x; dsimp only [Function.comp_def]; rw [Clause.eval_cons]
          have hl : Lit.eval (⟨e, true⟩ : Lit E) (wordToIncAux (e :: es) (false :: x)) = false := by
            simp [Lit.eval, wordToIncAux]
          rw [hl, Bool.false_or, clause_eval_wordToIncAux_cons e es false x c₀
            (parityClausesAux_vars_subset es target c₀ hc₀) he_nin]
        have h1 : ((fun w => !Clause.eval (⟨e, true⟩ :: c₀) (wordToIncAux (e :: es) w)) ∘
            fun x => true :: x) = (fun _ => false) := by funext x; simp [Clause.eval_cons, Lit.eval, wordToIncAux]
        rw [h0, h1]; simpa [List.filter_eq_nil_iff] using parityClausesAux_unique_falsifier es target c₀ hes_nd hc₀

private def pow257Val : Nat := 2 ^ 256 * 2
private def pow286Val : Nat := 2 ^ 256 * 2 ^ 30
private theorem two_pow_add_eq (a b c : Nat) (h : a + b = c) : (2 : Nat) ^ a * 2 ^ b = 2 ^ c := by rw [← h, Nat.pow_add]
private theorem pow257Val_eq : pow257Val = 2 ^ 257 := two_pow_add_eq 256 1 257 (by decide)
private theorem pow286Val_eq : pow286Val = 2 ^ 286 := two_pow_add_eq 256 30 286 (by decide)
private theorem pow257Val_mul_29 : pow257Val * 2 ^ 29 = pow286Val := by
  dsimp only [pow257Val, pow286Val]; rw [Nat.mul_assoc, ← Nat.pow_succ']

private theorem two_pow_le_pow257Val {d : Nat} (hd : d ≤ 257) : 2 ^ d ≤ pow257Val := by
  by_cases h0 : d = 0
  · subst h0; exact Nat.le_trans (Nat.one_le_pow 256 2 (Nat.succ_pos 1)) (Nat.le_mul_of_pos_right _ (by omega))
  · have hm := Nat.mul_le_mul_right 2 (Nat.pow_le_pow_right (Nat.succ_pos 1) (by omega : d - 1 ≤ 256))
    rwa [show 2 ^ (d - 1) * 2 = 2 ^ (d - 1 + 1) from (Nat.pow_succ 2 (d - 1)).symm, show d - 1 + 1 = d by omega] at hm

private theorem phiScaled_single_clause_le_graph (G : TseitinGraph)
    (hmin : ∀ v : Fin G.numV, 30 ≤ (incEdges G v).length) (charge : Fin G.numV → Bool)
    (hdisj' : ∀ {u v : Fin G.numV}, u ≠ v → ∀ c : Clause G.numE,
      c ∈ parityClausesAux (incEdges G u) (charge u) → c ∉ parityClausesAux (incEdges G v) (charge v))
    (c : Clause G.numE) : phiScaled G charge [c] ≤ pow257Val := by
  have hv0 : ∀ v : Fin G.numV, c ∉ parityClausesAux (incEdges G v) (charge v) → badScaled G charge [c] v = 0 :=
    fun v hmem => by
      dsimp only [badScaled, badWords, vertexClauses]
      rw [show ([c].filter fun c' => decide (c' ∈ parityClausesAux (incEdges G v) (charge v))) = [] by simp [hmem],
        List.filter_eq_nil_iff.mpr fun w _ => by simp [CNF.eval]]; simp
  have hv_le : ∀ v : Fin G.numV, badScaled G charge [c] v ≤ pow257Val := fun v => by
    by_cases hmem : c ∈ parityClausesAux (incEdges G v) (charge v)
    · dsimp only [badScaled, badWords]
      have hsub : ((mixAllWords (incEdges G v).length).filter fun w => decide (xorBoolList w = !charge v) &&
            !CNF.eval (vertexClauses G charge [c] v) (wordToIncAux (incEdges G v) w)).length ≤
          ((mixAllWords (incEdges G v).length).filter fun w =>
            !Clause.eval c (wordToIncAux (incEdges G v) w)).length := by
        rw [show vertexClauses G charge [c] v = [c] by dsimp only [vertexClauses]; simp [hmem]]
        clear * -; induction mixAllWords (incEdges G v).length with
        | nil => simp
        | cons w ws ih =>
            rw [List.filter_cons, List.filter_cons, show CNF.eval [c] (wordToIncAux (incEdges G v) w) =
              Clause.eval c (wordToIncAux (incEdges G v) w) by simp [CNF.eval]]
            cases decide (xorBoolList w = !charge v) <;> cases !Clause.eval c (wordToIncAux (incEdges G v) w) <;>
              simp at ih ⊢ <;> omega
      have hbw := hsub.trans (parityClausesAux_unique_falsifier (incEdges G v) (charge v) c
        (mix_nodup_incEdges G v) hmem)
      have hdeg := hmin v; have hmul := Nat.mul_le_mul_right (2 ^ (287 - (incEdges G v).length)) hbw
      rw [Nat.one_mul] at hmul; exact hmul.trans (two_pow_le_pow257Val (by omega))
    · rw [hv0 v hmem]; exact Nat.zero_le _
  have hsum : ∀ vs : List (Fin G.numV), vs.Nodup → (vs.map (badScaled G charge [c])).sum ≤ pow257Val := by
    intro vs hnd; induction vs with
    | nil => simp
    | cons v rest ih =>
        obtain ⟨hv_nin, hrest_nd⟩ := List.nodup_cons.mp hnd; rw [List.map_cons, List.sum_cons]
        by_cases hmem : c ∈ parityClausesAux (incEdges G v) (charge v)
        · have hrest0 : ∀ u ∈ rest, badScaled G charge [c] u = 0 := fun u hu =>
            hv0 u (hdisj' (u := v) (v := u) (fun he => hv_nin (he ▸ hu)) c hmem)
          have hs0 : (rest.map (badScaled G charge [c])).sum = 0 := by
            clear * - hrest0; induction rest with
            | nil => simp
            | cons a as iha => simp [hrest0 a List.mem_cons_self, iha fun z hz => hrest0 z (List.mem_cons_of_mem _ hz)]
          rw [hs0, Nat.add_zero]; exact hv_le v
        · rw [hv0 v hmem, Nat.zero_add]; exact ih hrest_nd
  exact hsum (List.finRange G.numV) (List.nodup_finRange G.numV)

/-- Single-clause scaled progress bound: for `30 ≤ deg`, `phiScaled (simpleGraphToTseitin H) charge [c] ≤ 2 ^ 257`. -/
theorem phiScaled_single_clause_le {n : Nat} {H : SimpleGraphSpec n}
    (hmin : ∀ v : Fin n, 30 ≤ (nbrs H v).length) (charge : Fin n → Bool)
    (c : Clause (simpleGraphToTseitin H).numE) : phiScaled (simpleGraphToTseitin H) charge [c] ≤ 2 ^ 257 := by
  have hminG : ∀ v : Fin (simpleGraphToTseitin H).numV, 30 ≤ (incEdges (simpleGraphToTseitin H) v).length := fun v => by
    rw [simpleGraphToTseitin_incEdges_length']; exact hmin v
  have hdisj : ∀ {u v : Fin (simpleGraphToTseitin H).numV}, u ≠ v →
      ∀ c' ∈ parityClausesAux (incEdges (simpleGraphToTseitin H) u) (charge u),
      c' ∉ parityClausesAux (incEdges (simpleGraphToTseitin H) v) (charge v) :=
    fun hne c' hc' => simpleGraphToTseitin_parityClauses_disj
      (fun x => by have := hmin x; omega) charge hne c' hc'
  exact (phiScaled_single_clause_le_graph (simpleGraphToTseitin H) hminG charge hdisj c).trans_eq pow257Val_eq

/-- Empty clause list has zero scaled progress. -/
theorem phiScaled_nil_eq_zero (G : TseitinGraph) (charge : Fin G.numV → Bool) : phiScaled G charge [] = 0 := by
  have h0 : ∀ v : Fin G.numV, badScaled G charge [] v = 0 := fun v => by
    dsimp only [badScaled, badWords, vertexClauses]; rw [List.filter_nil]
    have hf : (mixAllWords (incEdges G v).length).filter (fun w =>
        decide (xorBoolList w = !charge v) && !CNF.eval ([] : CNF G.numE) (wordToIncAux (incEdges G v) w)) = [] :=
      List.filter_eq_nil_iff.mpr fun w _ => by simp [CNF.eval]
    rw [hf]; simp
  dsimp only [phiScaled]; induction List.finRange G.numV with
  | nil => simp | cons v _ ih => rw [List.map_cons, List.sum_cons, h0 v, ih]

/-- Agreement of `wordToIncAux es (es.map a)` with `a` on all `e ∈ es` when `es.Nodup`. -/
theorem wordToIncAux_map_eq {E : Nat} :
    ∀ (es : List (Fin E)) (a : Assignment E), es.Nodup → ∀ e ∈ es, wordToIncAux es (es.map a) e = a e
  | [], _, _, _, he => by cases he
  | x :: xs, a, hnd, e, he => by
      obtain ⟨_, hxs_nd⟩ := List.nodup_cons.mp hnd
      change (if e = x then a x else wordToIncAux xs (xs.map a) e) = a e
      by_cases hxe : e = x
      · subst hxe; simp
      · rw [ite_eq_right_iff.mpr (fun hc => absurd hc hxe)]
        exact wordToIncAux_map_eq xs a hxs_nd e ((List.mem_cons.mp he).resolve_left hxe)

private theorem xorBoolList_map {E : Nat} (a : Assignment E) :
    ∀ es : List (Fin E), xorBoolList (es.map a) = xorList a es
  | [] => rfl | e :: es => by rw [List.map_cons]; dsimp only [xorBoolList, xorList]; rw [xorBoolList_map a es]

/-- Local-word characterization: on any vertex `v`, `a` falsifies `vertexClauses G charge S v` iff
`((incEdges G v).map a) ∈ badWords G charge S v`, provided `parityAt G v a = !charge v`. -/
theorem map_mem_badWords_iff {G : TseitinGraph} (charge : Fin G.numV → Bool) (S : CNF G.numE)
    (v : Fin G.numV) (a : Assignment G.numE) (hpar : parityAt G v a = !charge v) :
    (incEdges G v).map a ∈ badWords G charge S v ↔ CNF.eval (vertexClauses G charge S v) a = false := by
  have hnd := mix_nodup_incEdges G v
  have hmem : (incEdges G v).map a ∈ mixAllWords (incEdges G v).length :=
    (mem_mixAllWords_iff _ _).mpr (List.length_map _)
  have hxor : xorBoolList ((incEdges G v).map a) = !charge v := by rw [xorBoolList_map]; exact hpar
  have hev_eq : CNF.eval (vertexClauses G charge S v) (wordToIncAux (incEdges G v) ((incEdges G v).map a)) =
      CNF.eval (vertexClauses G charge S v) a := by
    apply Bool.eq_iff_iff.mpr; simp only [CNF.eval, List.all_eq_true]
    have hcl : ∀ c ∈ vertexClauses G charge S v,
        Clause.eval c (wordToIncAux (incEdges G v) ((incEdges G v).map a)) = Clause.eval c a := fun c hc => by
      have hsub := parityClausesAux_vars_subset (incEdges G v) (charge v) c
        (decide_eq_true_eq.mp (List.mem_filter.mp hc).2)
      clear * - hsub hnd; induction c with
      | nil => rfl
      | cons l ls ih =>
          rw [Clause.eval_cons, Clause.eval_cons, ih (fun z hz => hsub z (List.mem_cons_of_mem _ hz))]
          congr 1; dsimp only [Lit.eval]
          rw [wordToIncAux_map_eq (incEdges G v) a hnd l.var (hsub l List.mem_cons_self)]
    exact ⟨fun h c hc => hcl c hc ▸ h c hc, fun h c hc => (hcl c hc).symm ▸ h c hc⟩
  dsimp only [badWords]; rw [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', hev_eq]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨hmem, hxor, h⟩⟩

private theorem xorList_single_nonzero {α : Type} [DecidableEq α] (f : α → Bool) (u : α) :
    ∀ ws : List α, ws.Nodup → u ∈ ws → (∀ x ∈ ws, x ≠ u → f x = false) → xorList f ws = f u
  | [], _, hu, _ => by cases hu
  | x :: xs, hnd, hu, hf => by
      obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd; dsimp only [xorList]
      by_cases hxu : x = u
      · subst hxu
        have hf_xs : ∀ z ∈ xs, z ≠ x → f z = false := fun z hz => hf z (List.mem_cons_of_mem x hz)
        have h0 : xorList f xs = false := by
          clear * - hx_nin hf_xs; induction xs with
          | nil => rfl
          | cons y ys ih =>
              dsimp only [xorList]; rw [hf_xs y List.mem_cons_self (fun h => hx_nin (h ▸ List.mem_cons_self)),
                Bool.false_xor, ih (fun h => hx_nin (List.mem_cons_of_mem y h))
                  (fun z hz => hf_xs z (List.mem_cons_of_mem y hz))]
        rw [h0, Bool.xor_false]
      · rw [hf x List.mem_cons_self hxu, Bool.false_xor]
        exact xorList_single_nonzero f u xs hxs_nd ((List.mem_cons.mp hu).resolve_left (Ne.symm hxu))
          (fun z hz => hf z (List.mem_cons_of_mem _ hz))

private theorem xorList_two_nonzero {α : Type} [DecidableEq α] (f : α → Bool) {u v : α} (hne : u ≠ v) :
    ∀ ws : List α, ws.Nodup → u ∈ ws → v ∈ ws → (∀ x ∈ ws, x ≠ u → x ≠ v → f x = false) → xorList f ws = xor (f u) (f v)
  | [], _, hu, _, _ => by cases hu
  | x :: xs, hnd, hu, hv, hf => by
      obtain ⟨_, hxs_nd⟩ := List.nodup_cons.mp hnd; dsimp only [xorList]
      by_cases hxu : x = u
      · subst hxu; rw [xorList_single_nonzero f v xs hxs_nd ((List.mem_cons.mp hv).resolve_left hne.symm)
          (fun z hz hzv => hf z (List.mem_cons_of_mem _ hz) (fun h => (List.nodup_cons.mp hnd).1 (h ▸ hz)) hzv)]
      · by_cases hxv : x = v
        · subst hxv; rw [xorList_single_nonzero f u xs hxs_nd ((List.mem_cons.mp hu).resolve_left hne)
            (fun z hz hzu => hf z (List.mem_cons_of_mem _ hz) hzu (fun h => (List.nodup_cons.mp hnd).1 (h ▸ hz))),
            Bool.xor_comm]
        · rw [hf x List.mem_cons_self hxu hxv, Bool.false_xor]
          exact xorList_two_nonzero f hne xs hxs_nd ((List.mem_cons.mp hu).resolve_left (Ne.symm hxu))
            ((List.mem_cons.mp hv).resolve_left (Ne.symm hxv)) (fun z hz => hf z (List.mem_cons_of_mem _ hz))

private theorem phiScaled_unsat_eq_helper_u0 {n : Nat} {G : TseitinGraph} (hnumV : G.numV = n)
    (charge : Fin n → Bool) (hodd : totalCharge G (fun v => charge (hnumV ▸ v)) = true)
    {v u₀ : Fin n} (huv₀ : u₀ ≠ v) (a_fin : Assignment G.numE)
    (ha_fin_v : parityAt G (hnumV ▸ v) a_fin = !charge v)
    (ha_fin_other : ∀ u : Fin n, u ≠ v → u ≠ u₀ → parityAt G (hnumV ▸ u) a_fin = charge u) :
    parityAt G (hnumV ▸ u₀) a_fin = charge u₀ := by
  subst hnumV; have hx0 := xor_parityAt_all_false G a_fin
  have hlin : ∀ (ws : List (Fin G.numV)), xorList (fun w => xor (parityAt G w a_fin) (charge w)) ws =
      xor (xorList (fun w => parityAt G w a_fin) ws) (xorList charge ws) := by
    intro ws; induction ws with
    | nil => rfl
    | cons x xs ih =>
        dsimp only [xorList]; rw [ih]
        cases parityAt G x a_fin <;> cases charge x <;>
          cases xorList (fun w => parityAt G w a_fin) xs <;> cases xorList charge xs <;> rfl
  have hx_tot : xorList (fun w => xor (parityAt G w a_fin) (charge w)) (List.finRange G.numV) = true := by
    rw [hlin, hx0, Bool.false_xor]; exact hodd
  have hd0 := xorList_two_nonzero (fun w => xor (parityAt G w a_fin) (charge w)) huv₀
    (List.finRange G.numV) (List.nodup_finRange _) (List.mem_finRange u₀) (List.mem_finRange v)
    (fun w _ h1 h2 => by rw [ha_fin_other w h2 h1, Bool.xor_self])
  rw [hx_tot, ha_fin_v] at hd0
  cases hpa : parityAt G u₀ a_fin <;> cases hca : charge u₀ <;> cases charge v <;> simp [hpa, hca] at hd0 ⊢

/-- Extracts a valid defect assignment matching `w` at `v₀` via walk-fixing outside `v₀`. -/
private theorem exists_defect_with_word (G : TseitinGraph) (h2 : 2 ≤ G.numV)
    (hconn1 : ∀ v u₁ u₂ : Fin G.numV, u₁ ≠ v → u₂ ≠ v → Nonempty (WalkAvoid G {v} u₁ u₂))
    (charge : Fin G.numV → Bool) (hodd : totalCharge G charge = true)
    (v : Fin G.numV) (w : List Bool) (hw_len : w.length = (incEdges G v).length)
    (hw_p : xorBoolList w = !charge v) :
    ∃ a_fin : Assignment G.numE, (∀ e ∈ incEdges G v, a_fin e = wordToIncAux (incEdges G v) w e) ∧
      parityAt G v a_fin = !charge v ∧ (∀ u : Fin G.numV, u ≠ v → parityAt G u a_fin = charge u) := by
  let a₀ : Assignment G.numE := wordToIncAux (incEdges G v) w
  have hpar_v : parityAt G v a₀ = !charge v := by
    dsimp only [parityAt, a₀]; rw [xorList_wordToIncAux (incEdges G v) w (mix_nodup_incEdges G v) hw_len, hw_p]
  let u₀ : Fin G.numV := ⟨if v.val = 0 then 1 else 0, by split_ifs <;> omega⟩
  have huv₀ : u₀ ≠ v := fun h => by have := congrArg Fin.val h; dsimp only [u₀] at this; split_ifs at this <;> omega
  let fixStep (a : Assignment G.numE) (u : Fin G.numV) : Assignment G.numE :=
    if hu : u ≠ v then
      let wk := Classical.choice (hconn1 v u u₀ hu huv₀)
      if parityAt G u a == charge u then a else fun e => xor (a e) (walkEdgesAssign wk e)
    else a
  let todo : List (Fin G.numV) := (List.finRange G.numV).filter fun u => decide (u ≠ v && u ≠ u₀)
  have hinv : ∀ (xs : List (Fin G.numV)) (a : Assignment G.numE), xs.Nodup →
      (∀ u ∈ xs, u ≠ v ∧ u ≠ u₀) → (∀ e ∈ incEdges G v, a e = a₀ e) →
      let a' := xs.foldl fixStep a
      (∀ e ∈ incEdges G v, a' e = a₀ e) ∧ (∀ u ∈ xs, parityAt G u a' = charge u) ∧
      (∀ x : Fin G.numV, x ∉ xs → x ≠ u₀ → parityAt G x a' = parityAt G x a) := by
    intro xs; induction xs with
    | nil => intro a _ _ ha0; exact ⟨ha0, (fun _ h => by cases h), (fun _ _ _ => rfl)⟩
    | cons u rest ih =>
        intro a hnd hcond ha0; obtain ⟨hu_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
        obtain ⟨hu_v, hu_u0⟩ := hcond u List.mem_cons_self; let a1 := fixStep a u
        have ha1_v : ∀ e ∈ incEdges G v, a1 e = a₀ e := fun e he => by
          dsimp only [a1, fixStep]; split_ifs
          · exact ha0 e he
          · have hw0 : walkEdgesAssign (Classical.choice (hconn1 v u u₀ hu_v huv₀)) e = false :=
              walkEdgesAssign_eq_false_of_not_mem _ fun he' =>
                (Classical.choice (hconn1 v u u₀ hu_v huv₀)).edges_avoid e he' v (Finset.mem_singleton_self v) he
            change xor (a e) (walkEdgesAssign (Classical.choice (hconn1 v u u₀ hu_v huv₀)) e) = a₀ e
            rw [hw0, Bool.xor_false, ha0 e he]
        have ha1_u : parityAt G u a1 = charge u := by
          dsimp only [a1, fixStep]; simp only [eq_true hu_v, ↓reduceDIte]
          by_cases hchk : (parityAt G u a == charge u) = true
          · simp only [eq_true hchk, ↓reduceIte]; exact beq_iff_eq.mp hchk
          · simp only [eq_false hchk, ↓reduceIte, parityAt_xor, parityAt_walkEdgesAssign,
              decide_eq_false hu_u0, Bool.xor_false]
            have hneq : parityAt G u a ≠ charge u := fun h => hchk (beq_iff_eq.mpr h)
            cases hp : parityAt G u a <;> cases hc : charge u <;> rw [hp, hc] at hneq <;>
              first | exact absurd rfl hneq | rfl
        have ha1_other : ∀ x : Fin G.numV, x ≠ u → x ≠ u₀ → parityAt G x a1 = parityAt G x a := by
          intro x hxu hxu0; dsimp only [a1, fixStep]; split_ifs
          · rfl
          · rw [parityAt_xor, parityAt_walkEdgesAssign, decide_eq_false hxu, decide_eq_false hxu0,
              Bool.false_xor, Bool.xor_false]
        obtain ⟨hfv, hf_rest, hf_out⟩ := ih a1 hrest_nd (fun z hz => hcond z (List.mem_cons_of_mem _ hz)) ha1_v
        refine ⟨hfv, fun z hz => ?_, fun x hx hxu0 => ?_⟩
        · rcases List.mem_cons.mp hz with rfl | hz_rest
          · rw [List.foldl_cons, hf_out z hu_nin hu_u0, ha1_u]
          · rw [List.foldl_cons]; exact hf_rest z hz_rest
        · rw [List.foldl_cons, hf_out x (fun h => hx (List.mem_cons_of_mem _ h)) hxu0,
            ha1_other x (fun h => hx (h ▸ List.mem_cons_self)) hxu0]
  obtain ⟨hfin_v, hfin_todo, _⟩ := hinv todo a₀ ((List.nodup_finRange G.numV).filter _)
    (fun u hu => by have h := (List.mem_filter.mp hu).2; simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact h)
    (fun _ _ => rfl)
  let a_fin := todo.foldl fixStep a₀
  have hxor_eq : ∀ es : List (Fin G.numE), (∀ e ∈ es, a_fin e = a₀ e) → xorList a_fin es = xorList a₀ es := by
    intro es; induction es with
    | nil => intro _; rfl
    | cons e es ih =>
        intro he; dsimp only [xorList]
        rw [he e List.mem_cons_self, ih (fun z hz => he z (List.mem_cons_of_mem _ hz))]
  have ha_fin_v : parityAt G v a_fin = !charge v := (hxor_eq (incEdges G v) hfin_v).trans hpar_v
  have ha_fin_other : ∀ u : Fin G.numV, u ≠ v → u ≠ u₀ → parityAt G u a_fin = charge u :=
    fun u h1 h2 => hfin_todo u (List.mem_filter.mpr ⟨List.mem_finRange u, by simp [h1, h2]⟩)
  have ha_fin_u0 : parityAt G u₀ a_fin = charge u₀ :=
    phiScaled_unsat_eq_helper_u0 rfl charge hodd huv₀ a_fin ha_fin_v ha_fin_other
  exact ⟨a_fin, hfin_v, ha_fin_v, fun u huv => if hu0 : u = u₀ then hu0 ▸ ha_fin_u0 else ha_fin_other u huv hu0⟩

private theorem phiScaled_unsat_eq_graph (G : TseitinGraph) (h2 : 2 ≤ G.numV)
    (hmin : ∀ v : Fin G.numV, 30 ≤ (incEdges G v).length) (hmax : ∀ v : Fin G.numV, (incEdges G v).length ≤ 286)
    (hconn1 : ∀ v u₁ u₂ : Fin G.numV, u₁ ≠ v → u₂ ≠ v → Nonempty (WalkAvoid G {v} u₁ u₂))
    (charge : Fin G.numV → Bool) (hodd : totalCharge G charge = true)
    (S : CNF G.numE) (hsub : ∀ c ∈ S, c ∈ tseitinCNF G charge) (hunsat : S.Unsatisfiable) :
    phiScaled G charge S = G.numV * pow286Val := by
  have hv_full : ∀ v : Fin G.numV, badScaled G charge S v = pow286Val := fun v => by
    have hbad : ∀ w ∈ (mixAllWords (incEdges G v).length).filter fun w => decide (xorBoolList w = !charge v),
        CNF.eval (vertexClauses G charge S v) (wordToIncAux (incEdges G v) w) = false := fun w hw => by
      obtain ⟨hw_len_m, hw_par⟩ := List.mem_filter.mp hw; by_contra htrue
      have hsat_v := Bool.eq_true_of_not_eq_false htrue
      obtain ⟨a_fin, hfin_v, _, ha_fin_other⟩ := exists_defect_with_word G h2 hconn1 charge hodd v w
        ((mem_mixAllWords_iff _ _).mp hw_len_m) (decide_eq_true_eq.mp hw_par)
      have hsat_S : S.eval a_fin = true := (CNF.eval_eq_true_iff S a_fin).mpr fun c hc => by
        obtain ⟨u, _, hcu⟩ := List.mem_flatMap.mp (hsub c hc)
        by_cases huv : u = v
        · subst huv; have hsub_c := parityClausesAux_vars_subset (incEdges G u) (charge u) c hcu
          have heq_c : Clause.eval c a_fin = Clause.eval c (wordToIncAux (incEdges G u) w) := by
            clear * - hfin_v hsub_c; induction c with
            | nil => rfl
            | cons l ls ih =>
                rw [Clause.eval_cons, Clause.eval_cons, ih (fun z hz => hsub_c z (List.mem_cons_of_mem _ hz))]
                congr 1; dsimp only [Lit.eval]; rw [hfin_v l.var (hsub_c l List.mem_cons_self)]
          rw [heq_c]; exact (CNF.eval_eq_true_iff _ _).mp hsat_v c (List.mem_filter.mpr ⟨hc, decide_eq_true hcu⟩)
        · have hev_u : (parityClausesAux (incEdges G u) (charge u)).eval a_fin = true := by
            rw [parityClausesAux_eval]; exact beq_iff_eq.mpr (ha_fin_other u huv)
          exact (CNF.eval_eq_true_iff _ _).mp hev_u c hcu
      have huns := hunsat a_fin; rw [huns] at hsat_S; cases hsat_S
    have hbw_eq : (badWords G charge S v).length =
        ((mixAllWords (incEdges G v).length).filter fun w => decide (xorBoolList w = !charge v)).length := by
      dsimp only [badWords]; congr 1; apply List.filter_congr; intro w hw
      by_cases hp : xorBoolList w = !charge v
      · simp [hp, hbad w (List.mem_filter.mpr ⟨hw, decide_eq_true hp⟩)]
      · simp [hp]
    have hdeg_min := hmin v; have hdeg_max := hmax v; dsimp only [badScaled]
    rw [hbw_eq, filter_xorBoolList_length (incEdges G v).length (by omega) (!charge v)]
    exact (two_pow_add_eq ((incEdges G v).length - 1) (287 - (incEdges G v).length) 286
      (by omega)).trans pow286Val_eq.symm
  have hmap : ((List.finRange G.numV).map (badScaled G charge S)) = List.replicate G.numV pow286Val :=
    List.ext_getElem (by simp) fun i hi1 _ => by
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_replicate]
      exact hv_full ⟨i, by simp at hi1; exact hi1⟩
  dsimp only [phiScaled]; rw [hmap, List.sum_replicate, smul_eq_mul]

/-- Any unsatisfiable subset `S ⊆ tseitinCNF G charge` on `explicitMixExpanderGraph n` (`n ≥ 144`)
has full scaled Tseitin progress `phiScaled G charge S = n * 2 ^ 286`. -/
theorem phiScaled_unsat_eq (n : Nat) (hn : 144 ≤ n) (charge : Fin n → Bool)
    (hodd : totalCharge (simpleGraphToTseitin (explicitMixExpanderGraph n)) charge = true)
    (S : CNF (simpleGraphToTseitin (explicitMixExpanderGraph n)).numE)
    (hsub : ∀ c ∈ S, c ∈ tseitinCNF (simpleGraphToTseitin (explicitMixExpanderGraph n)) charge)
    (hunsat : S.Unsatisfiable) :
    phiScaled (simpleGraphToTseitin (explicitMixExpanderGraph n)) charge S = n * 2 ^ 286 := by
  have hmin := explicitMixExpanderGraph_minDeg_ge_30 n hn
  have hmax := explicitMixExpanderGraph_deg_le_286 n hn
  have hconn : ∀ v u₁ u₂ : Fin (simpleGraphToTseitin (explicitMixExpanderGraph n)).numV,
      u₁ ≠ v → u₂ ≠ v → Nonempty (WalkAvoid (simpleGraphToTseitin (explicitMixExpanderGraph n)) {v} u₁ u₂) := by
    change ∀ v u₁ u₂ : Fin n, u₁ ≠ v → u₂ ≠ v →
      Nonempty (WalkAvoid (simpleGraphToTseitin (explicitMixExpanderGraph n)) ({v} : Finset (Fin n)) u₁ u₂)
    intro v u₁ u₂ hu₁ hu₂
    have hIS : TwoHopIS (explicitMixExpanderGraph n) {v} := fun x hx y hy hne => by
      simp only [Finset.mem_singleton] at hx hy; exact False.elim (hne (hx.trans hy.symm))
    exact exists_walkAvoid_of_reachIn {v} (explicitMixExpanderGraph_subgraph_connected n hn {v} hIS
      (by rw [Finset.card_singleton]; omega) u₁ u₂ (Finset.notMem_singleton.mpr hu₁) (Finset.notMem_singleton.mpr hu₂))
  exact (phiScaled_unsat_eq_graph (simpleGraphToTseitin (explicitMixExpanderGraph n)) (by change 2 ≤ n; omega)
    (fun v => by rw [simpleGraphToTseitin_incEdges_length']; exact hmin v)
    (fun v => by rw [simpleGraphToTseitin_incEdges_length']; exact hmax v)
    hconn charge hodd S hsub hunsat).trans (congrArg (n * ·) pow286Val_eq)

private theorem extract_balanced_step_graph {n m : Nat} (hn : 144 ≤ n)
    (G : TseitinGraph) (hnum : G.numV = n) (charge : Fin G.numV → Bool)
    (hmin : ∀ v : Fin G.numV, 30 ≤ (incEdges G v).length) (hmax : ∀ v : Fin G.numV, (incEdges G v).length ≤ 286)
    (h1cl : ∀ c : Clause G.numE, phiScaled G charge [c] ≤ pow257Val)
    (hfull : ∀ S, (∀ c ∈ S, c ∈ tseitinCNF G charge) → S.Unsatisfiable → phiScaled G charge S = n * pow286Val)
    {Ext : CNF (G.numE + m)} (hext : ExtensionSatisfiable G.numE m Ext)
    (P : OneNBPConjProof (liftCNFF m (tseitinCNF G charge) ++ Ext)) :
    ∃ (kStar : Nat) (_hk : kStar < P.steps.length) (v₀ : Fin G.numV),
      let S := (oneNBPExtFClauses (tseitinCNF G charge) [] P.steps).getD kStar []
      let U_good := Finset.univ.filter fun u : Fin G.numV => pow286Val ≤ 16 * badScaled G charge S u
      (∀ c ∈ S, c ∈ tseitinCNF G charge) ∧ 9 * badScaled G charge S v₀ ≤ 8 * pow286Val ∧
      4 * n * pow286Val < 9 * phiScaled G charge S ∧ 9 * phiScaled G charge S ≤ 8 * n * pow286Val ∧
      11 * n < 27 * ((U_good.erase v₀).card + 1) := by
  let Cs := oneNBPExtFClauses (tseitinCNF G charge) [] P.steps
  have ⟨_, hcl_spec, hlast_unsat⟩ := oneNBPExtFClauses_spec hext P
  have hpos : 0 < P.steps.length := List.length_pos_of_ne_nil P.nonempty
  have hlast_full : phiScaled G charge (Cs.getD (P.steps.length - 1) []) = n * pow286Val :=
    hfull _ (hcl_spec _ (Nat.sub_lt hpos Nat.one_pos)).1 hlast_unsat
  have hfirst_ex : ∃ k : Nat, k < P.steps.length ∧ 4 * n * pow286Val < 9 * phiScaled G charge (Cs.getD k []) :=
    ⟨P.steps.length - 1, Nat.sub_lt hpos Nat.one_pos, by
      rw [hlast_full]
      have hp : 0 < pow286Val := Nat.mul_pos (Nat.pow_pos (Nat.succ_pos 1)) (Nat.pow_pos (Nat.succ_pos 1))
      nlinarith⟩
  have hmin_find := Nat.find_spec hfirst_ex; let kStar := Nat.find hfirst_ex
  have hk_lt : kStar < P.steps.length := hmin_find.1
  have hk_gt : 4 * n * pow286Val < 9 * phiScaled G charge (Cs.getD kStar []) := hmin_find.2
  have hk_prev : ∀ j : Nat, j < kStar → 9 * phiScaled G charge (Cs.getD j []) ≤ 4 * n * pow286Val :=
    fun j hj => Nat.le_of_not_lt fun hlt => Nat.find_min hfirst_ex hj ⟨lt_trans hj hk_lt, hlt⟩
  have hle_8n : 9 * phiScaled G charge (Cs.getD kStar []) ≤ 8 * n * pow286Val := by
    rcases oneNBPExtFClauses_recur P kStar hk_lt with (hemp | ⟨c, hsing⟩) | ⟨i, j, hi, hj, happ⟩
    · rw [hemp, phiScaled_nil_eq_zero]; exact Nat.zero_le _
    · rw [hsing]; have h9 := Nat.mul_le_mul_left 9 (h1cl c)
      have hmul := Nat.mul_le_mul_right pow257Val (by omega : 9 ≤ 8 * n * 2 ^ 29)
      rw [show 8 * n * 2 ^ 29 * pow257Val = 8 * n * (pow257Val * 2 ^ 29) by ring, pow257Val_mul_29] at hmul
      exact h9.trans hmul
    · dsimp only [Cs] at *; rw [happ]
      calc 9 * phiScaled G charge (Cs.getD i [] ++ Cs.getD j [])
          ≤ 9 * (phiScaled G charge (Cs.getD i []) + phiScaled G charge (Cs.getD j [])) :=
            Nat.mul_le_mul_left 9 (phiScaled_append_le G charge _ _)
        _ = 9 * phiScaled G charge (Cs.getD i []) + 9 * phiScaled G charge (Cs.getD j []) := Nat.mul_add _ _ _
        _ ≤ 4 * n * pow286Val + 4 * n * pow286Val := Nat.add_le_add (hk_prev i hi) (hk_prev j hj)
        _ = 8 * n * pow286Val := by ring
  let S := Cs.getD kStar []
  have hlen_f : (List.finRange G.numV).length = n := by rw [List.length_finRange, hnum]
  have hv_ex : ∃ v₀ : Fin G.numV, 9 * badScaled G charge S v₀ ≤ 8 * pow286Val := by
    by_contra hno
    have hgt : ∀ v : Fin G.numV, 8 * pow286Val + 1 ≤ 9 * badScaled G charge S v := fun v =>
      Nat.lt_of_not_le fun h => hno ⟨v, h⟩
    have hsum_gt : ∀ ws : List (Fin G.numV), ws.length * (8 * pow286Val + 1) ≤
        (ws.map fun v => 9 * badScaled G charge S v).sum := fun ws => by
      induction ws with
      | nil => simp
      | cons w _ ih => rw [List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul]; have := hgt w; omega
    have h1 := hsum_gt (List.finRange G.numV); rw [hlen_f] at h1
    have h9 : ((List.finRange G.numV).map fun v => 9 * badScaled G charge S v).sum = 9 * phiScaled G charge S := by
      dsimp only [phiScaled]; clear * -
      induction List.finRange G.numV with | nil => simp | cons w ws ih => simp [List.map_cons, List.sum_cons, ih]; ring
    rw [h9] at h1; have h1' : 9 * phiScaled G charge S ≤ 8 * n * pow286Val := hle_8n
    rw [show n * (8 * pow286Val + 1) = 8 * n * pow286Val + n by ring] at h1; omega
  obtain ⟨v₀, hv₀⟩ := hv_ex
  let U_good := Finset.univ.filter fun u : Fin G.numV => pow286Val ≤ 16 * badScaled G charge S u
  have hU_good_bound : 11 * n < 27 * ((U_good.erase v₀).card + 1) := by
    have hv_max : ∀ v : Fin G.numV, badScaled G charge S v ≤ pow286Val := fun v =>
      (badScaled_le charge S v (by have := hmin v; omega) (hmax v)).trans_eq pow286Val_eq.symm
    have hlist_sum : ∀ ws : List (Fin G.numV), 16 * (ws.map (badScaled G charge S)).sum ≤
        (ws.filter fun u => decide (pow286Val ≤ 16 * badScaled G charge S u)).length * (15 * pow286Val) +
          ws.length * pow286Val := fun ws => by
      induction ws with
      | nil => simp
      | cons w rest ih =>
          rw [List.map_cons, List.sum_cons, List.filter_cons, List.length_cons]
          by_cases hw : pow286Val ≤ 16 * badScaled G charge S w
          · have hwm := Nat.mul_le_mul_left 16 (hv_max w)
            simp only [decide_eq_true hw, ↓reduceIte, List.length_cons]
            calc 16 * (badScaled G charge S w + (rest.map (badScaled G charge S)).sum)
                = 16 * badScaled G charge S w + 16 * (rest.map (badScaled G charge S)).sum := Nat.mul_add _ _ _
              _ ≤ 16 * pow286Val + ((rest.filter fun u =>
                    decide (pow286Val ≤ 16 * badScaled G charge S u)).length *
                    (15 * pow286Val) + rest.length * pow286Val) := Nat.add_le_add hwm ih
              _ = ((rest.filter fun u => decide (pow286Val ≤ 16 * badScaled G charge S u)).length + 1) *
                    (15 * pow286Val) + (rest.length + 1) * pow286Val := by ring
          · have hlt : 16 * badScaled G charge S w ≤ pow286Val := Nat.le_of_lt (Nat.lt_of_not_le hw)
            simp only [decide_eq_false hw, Bool.false_eq_true, ↓reduceIte]
            calc 16 * (badScaled G charge S w + (rest.map (badScaled G charge S)).sum)
                = 16 * badScaled G charge S w + 16 * (rest.map (badScaled G charge S)).sum := Nat.mul_add _ _ _
              _ ≤ pow286Val + ((rest.filter fun u =>
                    decide (pow286Val ≤ 16 * badScaled G charge S u)).length *
                    (15 * pow286Val) + rest.length * pow286Val) := Nat.add_le_add hlt ih
              _ = (rest.filter fun u => decide (pow286Val ≤ 16 * badScaled G charge S u)).length *
                    (15 * pow286Val) + (rest.length + 1) * pow286Val := by ring
    have hls := hlist_sum (List.finRange G.numV)
    have hcard_eq : ((List.finRange G.numV).filter fun u =>
        decide (pow286Val ≤ 16 * badScaled G charge S u)).length = U_good.card := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange G.numV).filter _)]; congr 1; ext u; simp [U_good]
    change 16 * phiScaled G charge S ≤ _ at hls
    rw [hcard_eq, hlen_f] at hls
    have h144 : 64 * n * pow286Val < (135 * U_good.card + 9 * n) * pow286Val := calc
      64 * n * pow286Val = 16 * (4 * n * pow286Val) := by ring
      _ < 16 * (9 * phiScaled G charge S) := Nat.mul_lt_mul_of_pos_left hk_gt (by decide)
      _ = 9 * (16 * phiScaled G charge S) := by ring
      _ ≤ 9 * (U_good.card * (15 * pow286Val) + n * pow286Val) := Nat.mul_le_mul_left 9 hls
      _ = (135 * U_good.card + 9 * n) * pow286Val := by ring
    have h64 := Nat.lt_of_mul_lt_mul_right h144
    have hU_le : U_good.card ≤ (U_good.erase v₀).card + 1 := by
      by_cases hv : v₀ ∈ U_good
      · rw [Finset.card_erase_of_mem hv]; omega
      · rw [Finset.erase_eq_of_notMem hv]; omega
    omega
  exact ⟨kStar, hk_lt, v₀, (hcl_spec kStar hk_lt).1, hv₀, hk_gt, hle_8n, hU_good_bound⟩

/-- Existence of balanced-progress step `k_*` together with clean vertex `v₀` and large active set
`U := U_good.erase v₀` (`11 * n < 27 * (U.card + 1)`). -/
theorem extract_balanced_step {n m : Nat} (hn : 144 ≤ n) (charge : Fin n → Bool)
    (hodd : totalCharge (simpleGraphToTseitin (explicitMixExpanderGraph n)) charge = true)
    {Ext : CNF ((simpleGraphToTseitin (explicitMixExpanderGraph n)).numE + m)}
    (hext : ExtensionSatisfiable (simpleGraphToTseitin (explicitMixExpanderGraph n)).numE m Ext)
    (P : OneNBPConjProof
      (liftCNFF m (tseitinCNF (simpleGraphToTseitin (explicitMixExpanderGraph n)) charge) ++ Ext)) :
    ∃ (kStar : Nat) (_hk : kStar < P.steps.length) (v₀ : Fin n),
      let G := simpleGraphToTseitin (explicitMixExpanderGraph n)
      let S := (oneNBPExtFClauses (tseitinCNF G charge) [] P.steps).getD kStar []
      let U_good := Finset.univ.filter fun u : Fin n => 2 ^ 286 ≤ 16 * badScaled G charge S u
      (∀ c ∈ S, c ∈ tseitinCNF G charge) ∧
      9 * badScaled G charge S v₀ ≤ 8 * 2 ^ 286 ∧
      4 * n * 2 ^ 286 < 9 * phiScaled G charge S ∧
      9 * phiScaled G charge S ≤ 8 * n * 2 ^ 286 ∧
      11 * n < 27 * ((U_good.erase v₀).card + 1) := by
  have hmin := explicitMixExpanderGraph_minDeg_ge_30 n hn
  have hmax := explicitMixExpanderGraph_deg_le_286 n hn
  obtain ⟨kStar, hk, v₀, h1, h2, h3, h4, h5⟩ := extract_balanced_step_graph hn
    (simpleGraphToTseitin (explicitMixExpanderGraph n)) rfl charge
    (fun v => by rw [simpleGraphToTseitin_incEdges_length']; exact hmin v)
    (fun v => by rw [simpleGraphToTseitin_incEdges_length']; exact hmax v)
    (fun c => (phiScaled_single_clause_le hmin charge c).trans_eq pow257Val_eq.symm)
    (fun S hsub huns => (phiScaled_unsat_eq n hn charge hodd S hsub huns).trans
      (congrArg (n * ·) pow286Val_eq.symm))
    hext P
  rw [pow286Val_eq] at h2 h3 h4 h5
  exact ⟨kStar, hk, v₀, h1, h2, h3, h4, h5⟩

/-! ## Section 3: Conditioned Rectangle AM-GM Bound -/

/-- All assignments `Fin G.numE → Bool` with parity `charge u` at every `u ≠ v₀` and flipped parity
`!charge v₀` at `v₀`. -/
noncomputable def tseitinDefectSet (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (v₀ : Fin G.numV) : Finset (Assignment G.numE) :=
  Finset.univ.filter fun a =>
    parityAt G v₀ a = !charge v₀ ∧ ∀ u : Fin G.numV, u ≠ v₀ → parityAt G u a = charge u

/-- Assignments in `tseitinDefectSet G charge v₀` satisfying clause subset `S`. -/
noncomputable def stepSatDefectSet (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (S : CNF G.numE) (v₀ : Fin G.numV) : Finset (Assignment G.numE) :=
  (tseitinDefectSet G charge v₀).filter fun a => S.eval a = true

private theorem map_wordToIncAux {E : Nat} :
    ∀ (es : List (Fin E)) (w : List Bool), es.Nodup → w.length = es.length →
      es.map (wordToIncAux es w) = w
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | e :: es, b :: bs, hnd, hlen => by
      obtain ⟨he, hxs⟩ := List.nodup_cons.mp hnd
      rw [List.map_cons, wordToIncAux]; simp only [↓reduceIte]; congr 1
      exact (List.map_congr_left fun x hx => ite_eq_right_iff.mpr fun hc => absurd (hc ▸ hx) he).trans
        (map_wordToIncAux es bs hxs (Nat.succ.inj hlen))

/-- If `9 * badScaled G charge S v₀ ≤ 8 * 2 ^ 286`, then `stepSatDefectSet` covers at least
one-ninth of `tseitinDefectSet`, and both sets are nonempty. -/
theorem nine_mul_stepSatDefectSet_ge (G : TseitinGraph) (h2 : 2 ≤ G.numV)
    (hmin : ∀ v : Fin G.numV, 30 ≤ (incEdges G v).length)
    (hmax : ∀ v : Fin G.numV, (incEdges G v).length ≤ 286)
    (hconn1 : ∀ v u₁ u₂ : Fin G.numV, u₁ ≠ v → u₂ ≠ v → Nonempty (WalkAvoid G {v} u₁ u₂))
    (charge : Fin G.numV → Bool) (hodd : totalCharge G charge = true)
    (v₀ : Fin G.numV) (S : CNF G.numE) (hsub : ∀ c ∈ S, c ∈ tseitinCNF G charge)
    (hv₀ : 9 * badScaled G charge S v₀ ≤ 8 * 2 ^ 286) :
    0 < (tseitinDefectSet G charge v₀).card ∧
    (tseitinDefectSet G charge v₀).card ≤ 9 * (stepSatDefectSet G charge S v₀).card := by
  have hdeg1 : 1 ≤ (incEdges G v₀).length := by have := hmin v₀; omega
  have hdeg_max : (incEdges G v₀).length ≤ 286 := hmax v₀
  rw [← pow286Val_eq] at hv₀
  let p_par : List Bool → Bool := fun w => decide (xorBoolList w = !charge v₀)
  let q_bad : List Bool → Bool := fun w =>
    !CNF.eval (vertexClauses G charge S v₀) (wordToIncAux (incEdges G v₀) w)
  let wrongWords := (mixAllWords (incEdges G v₀).length).filter p_par
  let goodWords := (mixAllWords (incEdges G v₀).length).filter fun w => p_par w && !q_bad w
  let fiber (w : List Bool) : Finset (Assignment G.numE) :=
    (tseitinDefectSet G charge v₀).filter fun a => (incEdges G v₀).map a = w
  have hfib_ne : ∀ w ∈ wrongWords, (fiber w).Nonempty := by
    intro w hw; obtain ⟨hm, hp⟩ := List.mem_filter.mp hw
    have hw_len : w.length = (incEdges G v₀).length := (mem_mixAllWords_iff _ _).mp hm
    obtain ⟨a, ha_v, ha_par, ha_oth⟩ :=
      exists_defect_with_word G h2 hconn1 charge hodd v₀ w hw_len (decide_eq_true_eq.mp hp)
    refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_par, ha_oth⟩, ?_⟩⟩
    exact (List.map_congr_left ha_v).trans
      (map_wordToIncAux (incEdges G v₀) w (mix_nodup_incEdges G v₀) hw_len)
  have hfib_eq : ∀ w₁ ∈ wrongWords, ∀ w₂ ∈ wrongWords, (fiber w₁).card = (fiber w₂).card := by
    have hle_dir : ∀ w₁ ∈ wrongWords, ∀ w₂ ∈ wrongWords, (fiber w₁).card ≤ (fiber w₂).card := by
      intro w₁ hw₁ w₂ hw₂
      obtain ⟨a₁, ha₁⟩ := hfib_ne w₁ hw₁; obtain ⟨a₂, ha₂⟩ := hfib_ne w₂ hw₂
      obtain ⟨ha₁_d, ha₁_w⟩ := Finset.mem_filter.mp ha₁
      obtain ⟨ha₂_d, ha₂_w⟩ := Finset.mem_filter.mp ha₂
      obtain ⟨ha₁_v, ha₁_o⟩ := (Finset.mem_filter.mp ha₁_d).2
      obtain ⟨ha₂_v, ha₂_o⟩ := (Finset.mem_filter.mp ha₂_d).2
      let σ : Assignment G.numE → Assignment G.numE := fun a e => xor (a e) (xor (a₁ e) (a₂ e))
      refine Finset.card_le_card_of_injOn σ (fun a ha => ?_) (fun a _ b _ hab => ?_)
      · obtain ⟨ha_d, ha_w⟩ := Finset.mem_filter.mp ha
        obtain ⟨ha_v, ha_o⟩ := (Finset.mem_filter.mp ha_d).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · rw [parityAt_xor, parityAt_xor, ha_v, ha₁_v, ha₂_v]; cases charge v₀ <;> rfl
        · intro u hu; rw [parityAt_xor, parityAt_xor, ha_o u hu, ha₁_o u hu, ha₂_o u hu]
          cases charge u <;> rfl
        · have hag := mix_list_map_eq_imp_mem_eq (incEdges G v₀) a a₁ (ha_w.trans ha₁_w.symm)
          refine (List.map_congr_left fun e he => ?_).trans ha₂_w
          dsimp only [σ]; rw [hag e he]; cases a₁ e <;> cases a₂ e <;> rfl
      · funext e; have h1 := congrFun hab e; dsimp only [σ] at h1
        cases hae : a e <;> cases hbe : b e <;> cases h1e : a₁ e <;> cases h2e : a₂ e <;> simp_all
    exact fun w₁ hw₁ w₂ hw₂ => Nat.le_antisymm (hle_dir w₁ hw₁ w₂ hw₂) (hle_dir w₂ hw₂ w₁ hw₁)
  have hwr_len : wrongWords.length = 2 ^ ((incEdges G v₀).length - 1) :=
    filter_xorBoolList_length _ hdeg1 (!charge v₀)
  have hwr_pos : 0 < wrongWords.length := by rw [hwr_len]; exact Nat.pow_pos (by decide)
  obtain ⟨w₀, hw₀_mem⟩ := List.exists_mem_of_ne_nil wrongWords (by intro h; simp [h] at hwr_pos)
  let K := (fiber w₀).card
  have hK_pos : 0 < K := Finset.card_pos.mpr (hfib_ne w₀ hw₀_mem)
  have hdisj : (wrongWords.toFinset : Set (List Bool)).PairwiseDisjoint fiber :=
    fun w₁ _ w₂ _ hne => Finset.disjoint_left.mpr fun a h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hpart_all : tseitinDefectSet G charge v₀ = wrongWords.toFinset.biUnion fiber := by
    ext a; rw [Finset.mem_biUnion]; constructor
    · intro ha
      exact ⟨(incEdges G v₀).map a, List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨(mem_mixAllWords_iff _ _).mpr (List.length_map _),
          decide_eq_true (xorBoolList_map a _ ▸ (Finset.mem_filter.mp ha).2.1)⟩),
        Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
    · rintro ⟨w, _, ha⟩; exact (Finset.mem_filter.mp ha).1
  have hpart_sat : stepSatDefectSet G charge S v₀ = goodWords.toFinset.biUnion fiber := by
    ext a; rw [Finset.mem_biUnion]; constructor
    · intro ha; obtain ⟨ha_d, hS⟩ := Finset.mem_filter.mp ha
      obtain ⟨ha_v, ha_o⟩ := (Finset.mem_filter.mp ha_d).2
      have hbad := (map_mem_badWords_iff charge S v₀ a ha_v).not.mpr fun hfl => by
        have hvc : CNF.eval (vertexClauses G charge S v₀) a = true :=
          (CNF.eval_eq_true_iff _ _).mpr fun c hc => (CNF.eval_eq_true_iff S a).mp hS c (List.mem_filter.mp hc).1
        rw [hvc] at hfl; cases hfl
      have hqb : q_bad ((incEdges G v₀).map a) = false := by
        by_contra hqt
        exact hbad (List.mem_filter.mpr ⟨(mem_mixAllWords_iff _ _).mpr (List.length_map _),
          (Bool.and_eq_true _ _).mpr
            ⟨decide_eq_true (xorBoolList_map a _ ▸ ha_v), Bool.eq_true_of_not_eq_false hqt⟩⟩)
      exact ⟨(incEdges G v₀).map a, List.mem_toFinset.mpr (List.mem_filter.mpr
        ⟨(mem_mixAllWords_iff _ _).mpr (List.length_map _),
          (Bool.and_eq_true _ _).mpr ⟨decide_eq_true (xorBoolList_map a _ ▸ ha_v), by rw [hqb]; rfl⟩⟩),
        Finset.mem_filter.mpr ⟨ha_d, rfl⟩⟩
    · rintro ⟨w, hw, ha_f⟩; obtain ⟨ha_d, rfl⟩ := Finset.mem_filter.mp ha_f
      obtain ⟨ha_v, ha_o⟩ := (Finset.mem_filter.mp ha_d).2
      have hnb : (incEdges G v₀).map a ∉ badWords G charge S v₀ := fun hb => by
        have hq : q_bad ((incEdges G v₀).map a) = true := ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hb).2).2
        have hnq := ((Bool.and_eq_true _ _).mp (List.mem_filter.mp (List.mem_toFinset.mp hw)).2).2
        rw [hq] at hnq; cases hnq
      have hvc : CNF.eval (vertexClauses G charge S v₀) a = true :=
        Bool.eq_true_of_not_eq_false fun hc => hnb ((map_mem_badWords_iff charge S v₀ a ha_v).mpr hc)
      refine Finset.mem_filter.mpr ⟨ha_d, (CNF.eval_eq_true_iff S a).mpr fun c hc => ?_⟩
      obtain ⟨u, _, hcu⟩ := List.mem_flatMap.mp (hsub c hc)
      by_cases huv : u = v₀
      · exact (CNF.eval_eq_true_iff _ _).mp hvc c (List.mem_filter.mpr ⟨hc, decide_eq_true (huv ▸ hcu)⟩)
      · exact (CNF.eval_eq_true_iff _ _).mp ((parityClausesAux_eval _ _ _).trans (beq_iff_eq.mpr (ha_o u huv))) c hcu
  have hunion_card : ∀ ws : List (List Bool), (∀ w ∈ ws, w ∈ wrongWords) → ws.Nodup →
      (ws.toFinset.biUnion fiber).card = ws.length * K := fun ws hsub_w hnd => by
    rw [Finset.card_biUnion (fun w₁ hw₁ w₂ hw₂ hne =>
      hdisj (List.mem_toFinset.mpr (hsub_w _ (List.mem_toFinset.mp hw₁)))
        (List.mem_toFinset.mpr (hsub_w _ (List.mem_toFinset.mp hw₂))) hne),
      Finset.sum_congr rfl fun w hw => hfib_eq w (hsub_w _ (List.mem_toFinset.mp hw)) w₀ hw₀_mem,
      Finset.sum_const, smul_eq_mul, List.toFinset_card_of_nodup hnd]
  have hall_card := hunion_card wrongWords (fun _ h => h) ((mixAllWords_nodup_and_length _).1.filter _)
  rw [← hpart_all] at hall_card
  have hsat_card := hunion_card goodWords (fun w hw =>
    List.mem_filter.mpr ⟨(List.mem_filter.mp hw).1, ((Bool.and_eq_true _ _).mp (List.mem_filter.mp hw).2).1⟩)
    ((mixAllWords_nodup_and_length _).1.filter _)
  rw [← hpart_sat] at hsat_card
  have hsplit := mix_filter_split_count (mixAllWords (incEdges G v₀).length) p_par q_bad
  have hpow : 2 ^ ((incEdges G v₀).length - 1) * 2 ^ (287 - (incEdges G v₀).length) = pow286Val :=
    (two_pow_add_eq _ _ 286 (by omega)).trans pow286Val_eq.symm
  have hbad_le : 9 * (badWords G charge S v₀).length ≤ 8 * 2 ^ ((incEdges G v₀).length - 1) := by
    dsimp only [badScaled] at hv₀
    have hmul : 9 * (badWords G charge S v₀).length * 2 ^ (287 - (incEdges G v₀).length) ≤
        8 * 2 ^ ((incEdges G v₀).length - 1) * 2 ^ (287 - (incEdges G v₀).length) :=
      calc 9 * (badWords G charge S v₀).length * 2 ^ (287 - (incEdges G v₀).length)
          = 9 * ((badWords G charge S v₀).length * 2 ^ (287 - (incEdges G v₀).length)) := by ring
        _ ≤ 8 * pow286Val := hv₀
        _ = 8 * 2 ^ ((incEdges G v₀).length - 1) * 2 ^ (287 - (incEdges G v₀).length) := by rw [← hpow]; ring
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by decide))
  have hgood_ge : wrongWords.length ≤ 9 * goodWords.length := by
    change goodWords.length + (badWords G charge S v₀).length = wrongWords.length at hsplit
    rw [hwr_len] at hsplit ⊢; omega
  refine ⟨by rw [hall_card]; exact Nat.mul_pos hwr_pos hK_pos, ?_⟩
  rw [hall_card, hsat_card, show 9 * (goodWords.length * K) = (9 * goodWords.length) * K by ring]
  exact Nat.mul_le_mul_right K hgood_ge

private theorem amgm_step_ineq (X Y x₀ x₁ y₀ y₁ : Nat)
    (hx₀ : x₀ ≤ X) (hx₁ : x₁ ≤ X) (hy₀ : y₀ ≤ Y) (hy₁ : y₁ ≤ Y)
    (hcross : 8 * (x₀ * y₁ + x₁ * y₀) ≤ 15 * (X * Y)) :
    512 * (x₀ * y₀ + x₁ * y₁) ≤ 481 * (2 * (X * Y)) := by
  by_cases hN : X * Y = 0
  · have hxy0 : x₀ * y₀ = 0 := by rcases Nat.mul_eq_zero.mp hN with rfl | rfl <;> simp_all
    have hxy1 : x₁ * y₁ = 0 := by rcases Nat.mul_eq_zero.mp hN with rfl | rfl <;> simp_all
    omega
  · have hNpos : 0 < X * Y := Nat.pos_of_ne_zero hN
    have hA : x₀ * y₀ ≤ X * Y := Nat.mul_le_mul hx₀ hy₀
    have hB : x₁ * y₁ ≤ X * Y := Nat.mul_le_mul hx₁ hy₁
    have hprod_le : 256 * ((x₀ * y₀) * (x₁ * y₁)) ≤ 225 * ((X * Y) * (X * Y)) := by
      have h1 : (4 * ((x₀ * y₁) * (x₁ * y₀)) : ℤ) ≤ (x₀ * y₁ + x₁ * y₀ : ℤ) ^ 2 := by
        nlinarith [sq_nonneg ((x₀ * y₁ : ℤ) - x₁ * y₀)]
      have h2N : (8 * (x₀ * y₁ + x₁ * y₀)) ^ 2 ≤ (15 * (X * Y)) ^ 2 := Nat.pow_le_pow_left hcross 2
      zify at h2N ⊢; nlinarith
    have hbox : (X * Y) * (x₀ * y₀ + x₁ * y₁) ≤ (X * Y) * (X * Y) + (x₀ * y₀) * (x₁ * y₁) := by
      zify at hA hB ⊢
      nlinarith [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hB)]
    have hmul : (X * Y) * (256 * (x₀ * y₀ + x₁ * y₁)) ≤ (X * Y) * (481 * (X * Y)) := by
      calc (X * Y) * (256 * (x₀ * y₀ + x₁ * y₁))
          = 256 * ((X * Y) * (x₀ * y₀ + x₁ * y₁)) := by ring
        _ ≤ 256 * ((X * Y) * (X * Y) + (x₀ * y₀) * (x₁ * y₁)) := Nat.mul_le_mul_left 256 hbox
        _ = 256 * ((X * Y) * (X * Y)) + 256 * ((x₀ * y₀) * (x₁ * y₁)) := Nat.mul_add _ _ _
        _ ≤ 256 * ((X * Y) * (X * Y)) + 225 * ((X * Y) * (X * Y)) := Nat.add_le_add_left hprod_le _
        _ = (X * Y) * (481 * (X * Y)) := by ring
    have h256 := Nat.le_of_mul_le_mul_left hmul hNpos
    omega

private def graphOtherEnd (G : TseitinGraph) (e : Fin G.numE) (u : Fin G.numV) : Fin G.numV :=
  if (G.endpoints e).1 == u then (G.endpoints e).2 else (G.endpoints e).1

private theorem graphOtherEnd_spec {G : TseitinGraph} {e : Fin G.numE} {u : Fin G.numV}
    (hnoSelf : (G.endpoints e).1 ≠ (G.endpoints e).2) (he : e ∈ incEdges G u) :
    graphOtherEnd G e u ≠ u ∧
    ((G.endpoints e = (u, graphOtherEnd G e u)) ∨ (G.endpoints e = (graphOtherEnd G e u, u))) := by
  have hi := mix_mem_incEdges.mp he; dsimp only [graphOtherEnd]
  cases h1b : ((G.endpoints e).1 == u) with
  | true =>
      have h1 := beq_iff_eq.mp h1b
      exact ⟨fun h => hnoSelf (h1.trans h.symm), Or.inl (Prod.ext h1 rfl)⟩
  | false =>
      have h1 : (G.endpoints e).1 ≠ u := fun h => by rw [beq_iff_eq.mpr h] at h1b; cases h1b
      have h2 := hi.resolve_left h1
      exact ⟨fun h => h1 h, Or.inr (Prod.ext rfl h2)⟩

private noncomputable def cycleGen (G : TseitinGraph) (I : Finset (Fin G.numV))
    (r₀ : Fin G.numV) (hNoInt : ∀ u ∈ I, ∀ e ∈ incEdges G u, graphOtherEnd G e u ∉ I)
    (hWalk : ∀ w : Fin G.numV, w ∉ I → Nonempty (WalkAvoid G I r₀ w))
    (u : Fin G.numV) (e : Fin G.numE) : Assignment G.numE :=
  if h : u ∈ I ∧ e ∈ incEdges G u then
    fun e' => xor (singleEdgeAssign e e')
      (walkEdgesAssign (Classical.choice (hWalk (graphOtherEnd G e u) (hNoInt u h.1 e h.2))) e')
  else fun _ => false

/-- Cycle-space lift of an even-parity assignment on `incEdges G u` (`u ∈ I`) via `WalkAvoid G I`. -/
noncomputable def cycleLift (G : TseitinGraph) (I : Finset (Fin G.numV))
    (r₀ : Fin G.numV) (hNoInt : ∀ u ∈ I, ∀ e ∈ incEdges G u, graphOtherEnd G e u ∉ I)
    (hWalk : ∀ w : Fin G.numV, w ∉ I → Nonempty (WalkAvoid G I r₀ w))
    (u : Fin G.numV) (f : Assignment G.numE) : Assignment G.numE :=
  fun e' => ((incEdges G u).map fun e => if f e then cycleGen G I r₀ hNoInt hWalk u e e' else false).foldr xor false

private theorem parityAt_foldr {G : TseitinGraph} (z : Fin G.numV) :
    ∀ gs : List (Assignment G.numE),
      parityAt G z (fun e' => (gs.map (· e')).foldr xor false) =
        (gs.map (parityAt G z)).foldr xor false
  | [] => parityAt_false_const z
  | g :: gs => by
      change parityAt G z (fun e' => xor (g e') ((gs.map (· e')).foldr xor false)) = _
      rw [parityAt_xor, parityAt_foldr z gs]; rfl

private theorem cycleLift_props (G : TseitinGraph) (I : Finset (Fin G.numV)) (r₀ : Fin G.numV)
    (hnoSelf : ∀ e : Fin G.numE, (G.endpoints e).1 ≠ (G.endpoints e).2)
    (hNoInt : ∀ u ∈ I, ∀ e ∈ incEdges G u, graphOtherEnd G e u ∉ I)
    (hDisj : ∀ u ∈ I, ∀ u' ∈ I, u ≠ u' → ∀ e ∈ incEdges G u, e ∉ incEdges G u')
    (hWalk : ∀ w : Fin G.numV, w ∉ I → Nonempty (WalkAvoid G I r₀ w))
    (u : Fin G.numV) (hu : u ∈ I) (f : Assignment G.numE) :
    (parityAt G u f = false → ∀ z : Fin G.numV,
      parityAt G z (cycleLift G I r₀ hNoInt hWalk u f) = false) ∧
    (∀ e' ∈ incEdges G u, cycleLift G I r₀ hNoInt hWalk u f e' = f e') ∧
    (∀ u' ∈ I, u' ≠ u → ∀ e' ∈ incEdges G u', cycleLift G I r₀ hNoInt hWalk u f e' = false) := by
  have hgen_off : ∀ x ∈ I, ∀ e' ∈ incEdges G x, ∀ e ∈ incEdges G u,
      cycleGen G I r₀ hNoInt hWalk u e e' = singleEdgeAssign e e' := by
    intro x hx e' he' e he
    dsimp only [cycleGen]; simp only [hu, he, and_self, ↓reduceDIte]
    let wk := Classical.choice (hWalk (graphOtherEnd G e u) (hNoInt u hu e he))
    have h0 : walkEdgesAssign wk e' = false :=
      walkEdgesAssign_eq_false_of_not_mem wk fun hm => wk.edges_avoid e' hm x hx he'
    change xor (singleEdgeAssign e e') (walkEdgesAssign wk e') = singleEdgeAssign e e'
    rw [h0, Bool.xor_false]
  refine ⟨fun hpar z => ?_, fun e' he' => ?_, fun u' hu' hne e' he' => ?_⟩
  · have hfg : ∀ e ∈ incEdges G u,
        parityAt G z (fun e' => if f e then cycleGen G I r₀ hNoInt hWalk u e e' else false) =
          if f e then xor (decide (z = u)) (decide (z = r₀)) else false := by
      intro e he; cases hfe : f e with
      | false => exact parityAt_false_const z
      | true =>
          simp only [↓reduceIte]; dsimp only [cycleGen]; simp only [hu, he, and_self, ↓reduceDIte]
          rw [parityAt_xor, parityAt_singleEdgeAssign, parityAt_walkEdgesAssign]
          rcases (graphOtherEnd_spec (hnoSelf e) he).2 with hep | hep <;>
            rw [hep] <;> simp only [@eq_comm _ u z, @eq_comm _ (graphOtherEnd G e u) z] <;>
            cases decide (z = u) <;> cases decide (z = graphOtherEnd G e u) <;> cases decide (z = r₀) <;> rfl
    have hp := parityAt_foldr z
      ((incEdges G u).map fun e e' => if f e then cycleGen G I r₀ hNoInt hWalk u e e' else false)
    have hcl_eq : cycleLift G I r₀ hNoInt hWalk u f = fun e' =>
        (((incEdges G u).map fun e e'' =>
          if f e then cycleGen G I r₀ hNoInt hWalk u e e'' else false).map (· e')).foldr xor false := by
      funext e'; dsimp only [cycleLift]; rw [List.map_map]; rfl
    rw [hcl_eq, hp]
    have hm2 : (((incEdges G u).map fun e => fun e'' =>
          if f e then cycleGen G I r₀ hNoInt hWalk u e e'' else false).map (parityAt G z)) =
        (incEdges G u).map fun e => if f e then xor (decide (z = u)) (decide (z = r₀)) else false := by
      rw [List.map_map]; exact List.map_congr_left hfg
    rw [hm2, foldr_ite_const]; change (if parityAt G u f then _ else false) = false
    rw [hpar]; rfl
  · dsimp only [cycleLift]
    have hstep : ∀ es : List (Fin G.numE), es.Nodup → (∀ e ∈ es, e ∈ incEdges G u) →
        (es.map fun e => if f e then cycleGen G I r₀ hNoInt hWalk u e e' else false).foldr xor false =
          if e' ∈ es then f e' else false := by
      intro es hnd hes; induction es with
      | nil => simp
      | cons a as ih =>
          obtain ⟨ha_nin, has_nd⟩ := List.nodup_cons.mp hnd
          have ha_in := hes a List.mem_cons_self; have hgen := hgen_off u hu e' he' a ha_in
          rw [List.map_cons, List.foldr_cons, ih has_nd (fun z hz => hes z (List.mem_cons_of_mem _ hz)),
            hgen, singleEdgeAssign]
          by_cases hea : e' = a
          · subst hea; simp [ha_nin]
          · simp [hea]
    simpa [he'] using hstep (incEdges G u) (mix_nodup_incEdges G u) (fun _ h => h)
  · have hstep : ∀ es : List (Fin G.numE), (∀ e ∈ es, e ∈ incEdges G u) →
        (es.map fun e => if f e then cycleGen G I r₀ hNoInt hWalk u e e' else false).foldr xor false =
          false := fun es hes => by
      induction es with
      | nil => rfl
      | cons a as ih =>
          have hne_e : e' ≠ a := fun h => hDisj u hu u' hu' hne.symm a (hes a List.mem_cons_self) (h ▸ he')
          rw [List.map_cons, List.foldr_cons, hgen_off u' hu' e' he' a (hes a List.mem_cons_self), singleEdgeAssign,
            decide_eq_false hne_e, ih (fun z hz => hes z (List.mem_cons_of_mem _ hz))]; cases f a <;> rfl
    exact hstep (incEdges G u) (fun _ h => h)

/-- Local assignment supported on `incEdges G u` with even parity at `u`. -/
abbrev EvenLocal (G : TseitinGraph) (u : Fin G.numV) :=
  {f : Assignment G.numE // (∀ e, e ∉ incEdges G u → f e = false) ∧ parityAt G u f = false}

/-- Product of `EvenLocal G u` over a vertex list `J`. -/
def LocalTuple (G : TseitinGraph) : List (Fin G.numV) → Type
  | [] => Unit
  | u :: rest => EvenLocal G u × LocalTuple G rest

noncomputable instance instFintypeLocalTuple (G : TseitinGraph) :
    ∀ J : List (Fin G.numV), Fintype (LocalTuple G J)
  | [] => inferInstanceAs (Fintype Unit)
  | _ :: rest => @instFintypeProd _ _ inferInstance (instFintypeLocalTuple G rest)

private def evenLocalZero (G : TseitinGraph) (u : Fin G.numV) : EvenLocal G u :=
  ⟨fun _ => false, (fun _ _ => rfl), parityAt_false_const u⟩

private def localTupleZero (G : TseitinGraph) : ∀ J : List (Fin G.numV), LocalTuple G J
  | [] => ()
  | u :: rest => (evenLocalZero G u, localTupleZero G rest)

private noncomputable def cycleTupleLift (G : TseitinGraph) (I : Finset (Fin G.numV))
    (r₀ : Fin G.numV) (hNoInt : ∀ u ∈ I, ∀ e ∈ incEdges G u, graphOtherEnd G e u ∉ I)
    (hWalk : ∀ w : Fin G.numV, w ∉ I → Nonempty (WalkAvoid G I r₀ w)) :
    ∀ J : List (Fin G.numV), LocalTuple G J → Assignment G.numE
  | [], _ => fun _ => false
  | u :: rest, (f, h') => fun e' =>
      xor (cycleLift G I r₀ hNoInt hWalk u f.1 e')
        (cycleTupleLift G I r₀ hNoInt hWalk rest h' e')

private theorem cycleTupleLift_props (G : TseitinGraph) (I : Finset (Fin G.numV)) (r₀ : Fin G.numV)
    (hnoSelf : ∀ e : Fin G.numE, (G.endpoints e).1 ≠ (G.endpoints e).2)
    (hNoInt : ∀ u ∈ I, ∀ e ∈ incEdges G u, graphOtherEnd G e u ∉ I)
    (hDisj : ∀ u ∈ I, ∀ u' ∈ I, u ≠ u' → ∀ e ∈ incEdges G u, e ∉ incEdges G u')
    (hWalk : ∀ w : Fin G.numV, w ∉ I → Nonempty (WalkAvoid G I r₀ w)) :
    ∀ (J : List (Fin G.numV)) (h : LocalTuple G J),
      (∀ u ∈ J, u ∈ I) →
      (∀ z : Fin G.numV, parityAt G z (cycleTupleLift G I r₀ hNoInt hWalk J h) = false) ∧
      (∀ u ∈ I, u ∉ J → ∀ e ∈ incEdges G u, cycleTupleLift G I r₀ hNoInt hWalk J h e = false)
  | [], (), _ => ⟨parityAt_false_const, fun _ _ _ _ _ => rfl⟩
  | u :: rest, (f, h'), hJ => by
      have hu := hJ u List.mem_cons_self
      obtain ⟨hp1, _, hoff1⟩ := cycleLift_props G I r₀ hnoSelf hNoInt hDisj hWalk u hu f.1
      obtain ⟨hp2, hoff2⟩ := cycleTupleLift_props G I r₀ hnoSelf hNoInt hDisj hWalk rest h'
        (fun x hx => hJ x (List.mem_cons_of_mem _ hx))
      refine ⟨fun z => ?_, fun w hwI hwJ e he => ?_⟩
      · dsimp only [cycleTupleLift]; rw [parityAt_xor, hp1 f.2.2 z, hp2 z]; rfl
      · dsimp only [cycleTupleLift]
        rw [hoff1 w hwI (fun h => hwJ (h ▸ List.mem_cons_self)) e he,
          hoff2 w hwI (fun h => hwJ (List.mem_cons_of_mem _ h)) e he]; rfl

private abbrev HalfWord {G : TseitinGraph} (es : List (Fin G.numE)) :=
  {g : Assignment G.numE // ∀ e, e ∉ es → g e = false}

private theorem halfWord_flip_card_eq {G : TseitinGraph} (es : List (Fin G.numE)) (hnd : es.Nodup)
    (e0 : Fin G.numE) (he0 : e0 ∈ es) (b0 : Bool) :
    (Finset.univ.filter fun g : HalfWord es => xorList g.1 es = b0).card =
      (Finset.univ.filter fun g : HalfWord es => xorList g.1 es = !b0).card := by
  let fl : HalfWord es → HalfWord es := fun g =>
    ⟨fun e => if e = e0 then !g.1 e else g.1 e, fun e he => by
      dsimp only; split_ifs with h; exact absurd (h ▸ he0) he; exact g.2 e he⟩
  have hpar : ∀ g : HalfWord es, xorList (fl g).1 es = !xorList g.1 es := fun g =>
    xorList_flip_at g.1 e0 es hnd he0
  have hdir : ∀ t₁ t₂ : Bool, t₂ = !t₁ →
      (Finset.univ.filter fun g : HalfWord es => xorList g.1 es = t₁).card ≤
        (Finset.univ.filter fun g : HalfWord es => xorList g.1 es = t₂).card := fun t₁ t₂ ht =>
    Finset.card_le_card_of_injOn fl (fun g hg => by
      have := (Finset.mem_filter.mp hg).2; simp [hpar, this, ht]) fun g₁ _ g₂ _ heq => by
      apply Subtype.ext; funext e; have h1 := congrFun (congrArg Subtype.val heq) e
      dsimp only [fl] at h1; split_ifs at h1 <;> simp_all
  exact Nat.le_antisymm (hdir b0 (!b0) rfl) (hdir (!b0) b0 (by simp))

private noncomputable def edgeSplitL (G : TseitinGraph) (L : Finset (Fin G.numE))
    (u : Fin G.numV) : List (Fin G.numE) :=
  (incEdges G u).filter fun e => decide (e ∈ L)

private noncomputable def edgeSplitR (G : TseitinGraph) (L : Finset (Fin G.numE))
    (u : Fin G.numV) : List (Fin G.numE) :=
  (incEdges G u).filter fun e => decide (e ∉ L)

private noncomputable def combineHW {G : TseitinGraph} {L : Finset (Fin G.numE)} {u : Fin G.numV}
    (gL : HalfWord (edgeSplitL G L u)) (gR : HalfWord (edgeSplitR G L u)) : Assignment G.numE :=
  fun e => if e ∈ edgeSplitL G L u then gL.1 e else gR.1 e

private noncomputable def wordToPair (G : TseitinGraph) (L : Finset (Fin G.numE)) (u : Fin G.numV)
    (w : List Bool) : HalfWord (edgeSplitL G L u) × HalfWord (edgeSplitR G L u) :=
  let g := wordToIncAux (incEdges G u) w
  (⟨fun e => if e ∈ edgeSplitL G L u then g e else false, fun _ he => ite_eq_right_iff.mpr fun hc => absurd hc he⟩,
   ⟨fun e => if e ∈ edgeSplitR G L u then g e else false, fun _ he => ite_eq_right_iff.mpr fun hc => absurd hc he⟩)

private theorem edgeSplitR_disj {G : TseitinGraph} {L : Finset (Fin G.numE)} {u : Fin G.numV} :
    ∀ e ∈ edgeSplitR G L u, e ∉ edgeSplitL G L u := fun e he hm => by
  have h1 := (List.mem_filter.mp he).2; have h2 := (List.mem_filter.mp hm).2; simp_all

private theorem edgeSplitR_eq_notL (G : TseitinGraph) (L : Finset (Fin G.numE)) (u : Fin G.numV) :
    (incEdges G u).filter (fun e => !decide (e ∈ L)) = edgeSplitR G L u := by
  dsimp only [edgeSplitR]; congr 1; funext e; simp

private theorem parityAt_combineHW {G : TseitinGraph} {L : Finset (Fin G.numE)} {u : Fin G.numV}
    (gL : HalfWord (edgeSplitL G L u)) (gR : HalfWord (edgeSplitR G L u)) :
    parityAt G u (combineHW gL gR) = xor (xorList gL.1 (edgeSplitL G L u)) (xorList gR.1 (edgeSplitR G L u)) := by
  have hsp := xorList_filter_split (combineHW gL gR) (fun e => decide (e ∈ L)) (incEdges G u)
  have hEL : xorList (combineHW gL gR) (edgeSplitL G L u) = xorList gL.1 (edgeSplitL G L u) :=
    xorList_ite_mem gL.1 gR.1 _ _ fun _ h => h
  have hER : xorList (combineHW gL gR) (edgeSplitR G L u) = xorList gR.1 (edgeSplitR G L u) := by
    suffices ∀ es : List (Fin G.numE), (∀ e ∈ es, e ∉ edgeSplitL G L u) →
        xorList (combineHW gL gR) es = xorList gR.1 es from this _ (@edgeSplitR_disj G L u)
    intro es hes; induction es with
    | nil => rfl
    | cons e es ih =>
        dsimp only [xorList, combineHW]
        rw [ite_eq_right_iff.mpr (fun hc => absurd hc (hes e List.mem_cons_self)),
          ih (fun z hz => hes z (List.mem_cons_of_mem _ hz))]
  rw [show (incEdges G u).filter (fun e => decide (e ∈ L)) = edgeSplitL G L u from rfl,
    edgeSplitR_eq_notL, hEL, hER] at hsp
  exact hsp

private theorem map_combineHW_inj {G : TseitinGraph} {L : Finset (Fin G.numE)} {u : Fin G.numV}
    (p₁ p₂ : HalfWord (edgeSplitL G L u) × HalfWord (edgeSplitR G L u))
    (hmap : (incEdges G u).map (combineHW p₁.1 p₁.2) = (incEdges G u).map (combineHW p₂.1 p₂.2)) :
    p₁ = p₂ := by
  have hag := mix_list_map_eq_imp_mem_eq (incEdges G u) _ _ hmap
  apply Prod.ext <;> apply Subtype.ext <;> funext e
  · by_cases he : e ∈ edgeSplitL G L u
    · simpa [combineHW, he] using hag e (List.mem_filter.mp he).1
    · rw [p₁.1.2 e he, p₂.1.2 e he]
  · by_cases he : e ∈ edgeSplitR G L u
    · simpa [combineHW, edgeSplitR_disj e he] using hag e (List.mem_filter.mp he).1
    · rw [p₁.2.2 e he, p₂.2.2 e he]

private theorem wordToPair_spec {G : TseitinGraph} {L : Finset (Fin G.numE)} {u : Fin G.numV}
    (charge : Fin G.numV → Bool) (S : CNF G.numE)
    (w : List Bool) (hw : w.length = (incEdges G u).length) :
    (incEdges G u).map (combineHW (wordToPair G L u w).1 (wordToPair G L u w).2) = w ∧
    xor (xorList (wordToPair G L u w).1.1 (edgeSplitL G L u))
        (xorList (wordToPair G L u w).2.1 (edgeSplitR G L u)) = xorBoolList w ∧
    CNF.eval (vertexClauses G charge S u)
        (combineHW (wordToPair G L u w).1 (wordToPair G L u w).2) =
      CNF.eval (vertexClauses G charge S u) (wordToIncAux (incEdges G u) w) := by
  have hgw := xorList_wordToIncAux (incEdges G u) w (mix_nodup_incEdges G u) hw
  have hag : ∀ e ∈ incEdges G u,
      combineHW (wordToPair G L u w).1 (wordToPair G L u w).2 e = wordToIncAux (incEdges G u) w e := fun e he => by
    dsimp only [combineHW, wordToPair]
    by_cases heL : e ∈ L
    · have hm : e ∈ edgeSplitL G L u := List.mem_filter.mpr ⟨he, decide_eq_true heL⟩; simp [hm]
    · have hmR : e ∈ edgeSplitR G L u := List.mem_filter.mpr ⟨he, decide_eq_true heL⟩
      simp [edgeSplitR_disj e hmR, hmR]
  refine ⟨(List.map_congr_left hag).trans (map_wordToIncAux (incEdges G u) w (mix_nodup_incEdges G u) hw), ?_, ?_⟩
  · have hsp := xorList_filter_split (wordToIncAux (incEdges G u) w) (fun e => decide (e ∈ L)) (incEdges G u)
    rw [edgeSplitR_eq_notL] at hsp
    have hL : xorList (wordToPair G L u w).1.1 (edgeSplitL G L u) =
        xorList (wordToIncAux (incEdges G u) w) (edgeSplitL G L u) := xorList_ite_mem _ _ _ _ fun _ h => h
    have hR : xorList (wordToPair G L u w).2.1 (edgeSplitR G L u) =
        xorList (wordToIncAux (incEdges G u) w) (edgeSplitR G L u) := xorList_ite_mem _ _ _ _ fun _ h => h
    change xorList (wordToIncAux (incEdges G u) w) (incEdges G u) =
      xor (xorList (wordToIncAux (incEdges G u) w) (edgeSplitL G L u))
        (xorList (wordToIncAux (incEdges G u) w) (edgeSplitR G L u)) at hsp
    rw [← hL, ← hR] at hsp; exact hsp.symm.trans hgw
  · apply Bool.eq_iff_iff.mpr; simp only [CNF.eval, List.all_eq_true]
    have hcl : ∀ c ∈ vertexClauses G charge S u,
        Clause.eval c (combineHW (wordToPair G L u w).1 (wordToPair G L u w).2) =
          Clause.eval c (wordToIncAux (incEdges G u) w) := fun c hc => by
      have hsub := parityClausesAux_vars_subset (incEdges G u) (charge u) c
        (decide_eq_true_eq.mp (List.mem_filter.mp hc).2)
      clear * - hsub hag; induction c with
      | nil => rfl
      | cons l ls ih =>
          rw [Clause.eval_cons, Clause.eval_cons, ih (fun z hz => hsub z (List.mem_cons_of_mem _ hz))]
          congr 1; dsimp only [Lit.eval]; rw [hag l.var (hsub l List.mem_cons_self)]
    exact ⟨fun h c hc => hcl c hc ▸ h c hc, fun h c hc => hcl c hc |>.symm ▸ h c hc⟩

private noncomputable def pairsSplit (G : TseitinGraph) (L : Finset (Fin G.numE))
    (u : Fin G.numV) (targetR : Bool) :
    Finset (HalfWord (edgeSplitL G L u) × HalfWord (edgeSplitR G L u)) :=
  (Finset.univ.filter fun g : HalfWord (edgeSplitL G L u) => xorList g.1 (edgeSplitL G L u) = false) ×ˢ
  (Finset.univ.filter fun g : HalfWord (edgeSplitR G L u) => xorList g.1 (edgeSplitR G L u) = targetR) ∪
  (Finset.univ.filter fun g : HalfWord (edgeSplitL G L u) => xorList g.1 (edgeSplitL G L u) = true) ×ˢ
  (Finset.univ.filter fun g : HalfWord (edgeSplitR G L u) => xorList g.1 (edgeSplitR G L u) = !targetR)

private theorem parityAt_pairsSplit {G : TseitinGraph} {L : Finset (Fin G.numE)} {u : Fin G.numV}
    {targetR : Bool} {p : HalfWord (edgeSplitL G L u) × HalfWord (edgeSplitR G L u)}
    (hp : p ∈ pairsSplit G L u targetR) :
    parityAt G u (combineHW p.1 p.2) = targetR := by
  rw [parityAt_combineHW]
  rcases Finset.mem_union.mp hp with h | h
  · rw [(Finset.mem_filter.mp (Finset.mem_product.mp h).1).2,
      (Finset.mem_filter.mp (Finset.mem_product.mp h).2).2]; cases targetR <;> rfl
  · rw [(Finset.mem_filter.mp (Finset.mem_product.mp h).1).2,
      (Finset.mem_filter.mp (Finset.mem_product.mp h).2).2]; cases targetR <;> rfl

private theorem wordToPair_mem_pairsSplit {G : TseitinGraph} {L : Finset (Fin G.numE)} {u : Fin G.numV}
    (charge : Fin G.numV → Bool) (S : CNF G.numE)
    (w : List Bool) (hw : w.length = (incEdges G u).length) {targetR : Bool}
    (hp : xorBoolList w = targetR) :
    wordToPair G L u w ∈ pairsSplit G L u targetR := by
  have hpar := (@wordToPair_spec G L u charge S w hw).2.1.trans hp
  by_cases hb : xorList (wordToPair G L u w).1.1 (edgeSplitL G L u) = false
  · refine Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩)
    rw [hb, Bool.false_xor] at hpar; exact hpar
  · have hbt := Bool.eq_true_of_not_eq_false hb
    refine Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbt⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩)
    rw [hbt, Bool.true_xor] at hpar
    cases targetR <;> cases hR : xorList (wordToPair G L u w).2.1 (edgeSplitR G L u) <;> simp_all

private theorem wordToPair_injOn {G : TseitinGraph} (L : Finset (Fin G.numE)) (u : Fin G.numV)
    (W : Finset (List Bool)) (hW : ∀ w ∈ W, w.length = (incEdges G u).length) :
    Set.InjOn (wordToPair G L u) W := fun w₁ hw₁ w₂ hw₂ heq => by
  have h1 := (@wordToPair_spec G L u (fun _ => false) [] w₁ (hW w₁ hw₁)).1
  have h2 := (@wordToPair_spec G L u (fun _ => false) [] w₂ (hW w₂ hw₂)).1
  rw [← h1, ← h2, heq]

private noncomputable def pairToLocal {G : TseitinGraph} (L : Finset (Fin G.numE)) (u : Fin G.numV)
    (cu : Bool) (a : Assignment G.numE) (ha : parityAt G u a = cu)
    (p : HalfWord (edgeSplitL G L u) × HalfWord (edgeSplitR G L u)) : EvenLocal G u :=
  if hp : p ∈ pairsSplit G L u cu then
    ⟨fun e => if e ∈ incEdges G u then xor (combineHW p.1 p.2 e) (a e) else false,
     fun _ he => ite_eq_right_iff.mpr fun hc => absurd hc he,
     by
       dsimp only [parityAt]
       rw [xorList_ite_mem (fun e => xor (combineHW p.1 p.2 e) (a e)) (fun _ => false)
         (incEdges G u) (incEdges G u) fun _ h => h]
       change parityAt G u (fun e => xor (combineHW p.1 p.2 e) (a e)) = false
       rw [parityAt_xor, parityAt_pairsSplit hp, ha, Bool.xor_self]⟩
  else evenLocalZero G u

private noncomputable def localToPair {G : TseitinGraph} (L : Finset (Fin G.numE)) (u : Fin G.numV)
    (a : Assignment G.numE) (f : EvenLocal G u) :
    HalfWord (edgeSplitL G L u) × HalfWord (edgeSplitR G L u) :=
  (⟨fun e => if e ∈ edgeSplitL G L u then xor (f.1 e) (a e) else false,
    fun _ he => ite_eq_right_iff.mpr fun hc => absurd hc he⟩,
   ⟨fun e => if e ∈ edgeSplitR G L u then xor (f.1 e) (a e) else false,
    fun _ he => ite_eq_right_iff.mpr fun hc => absurd hc he⟩)

private theorem pairLocal_bij_spec {G : TseitinGraph} (L : Finset (Fin G.numE)) (u : Fin G.numV)
    (cu : Bool) (a : Assignment G.numE) (ha : parityAt G u a = cu) :
    (∀ f : EvenLocal G u, localToPair L u a f ∈ pairsSplit G L u cu) ∧
    (∀ f : EvenLocal G u, pairToLocal L u cu a ha (localToPair L u a f) = f) ∧
    (∀ p ∈ pairsSplit G L u cu, localToPair L u a (pairToLocal L u cu a ha p) = p) := by
  have hl2p_m : ∀ f : EvenLocal G u, localToPair L u a f ∈ pairsSplit G L u cu := fun f => by
    have hpar_fa : parityAt G u (fun e => xor (f.1 e) (a e)) = cu := by
      rw [parityAt_xor, f.2.2, ha, Bool.false_xor]
    have hsp := xorList_filter_split (fun e => xor (f.1 e) (a e)) (fun e => decide (e ∈ L)) (incEdges G u)
    rw [edgeSplitR_eq_notL] at hsp
    have hL : xorList (localToPair L u a f).1.1 (edgeSplitL G L u) =
        xorList (fun e => xor (f.1 e) (a e)) (edgeSplitL G L u) := by
      dsimp only [localToPair]; exact xorList_ite_mem _ _ _ _ fun _ h => h
    have hR : xorList (localToPair L u a f).2.1 (edgeSplitR G L u) =
        xorList (fun e => xor (f.1 e) (a e)) (edgeSplitR G L u) := by
      dsimp only [localToPair]; exact xorList_ite_mem _ _ _ _ fun _ h => h
    rw [show (incEdges G u).filter (fun e => decide (e ∈ L)) = edgeSplitL G L u from rfl] at hsp
    change parityAt G u (fun e => xor (f.1 e) (a e)) = _ at hsp
    rw [hpar_fa, ← hL, ← hR] at hsp
    by_cases hb : xorList (localToPair L u a f).1.1 (edgeSplitL G L u) = false
    · refine Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩); rw [hb, Bool.false_xor] at hsp; exact hsp.symm
    · have hbt := Bool.eq_true_of_not_eq_false hb
      refine Finset.mem_union_right _ (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩)
      rw [hbt, Bool.true_xor] at hsp
      cases hcu : cu <;> cases hR2 : xorList (localToPair L u a f).2.1 (edgeSplitR G L u) <;>
        simp [hcu, hR2] at hsp ⊢
  refine ⟨hl2p_m, fun f => ?_, fun p hp => ?_⟩
  · dsimp only [pairToLocal]; split_ifs with hpc
    swap; exact absurd (hl2p_m f) hpc
    apply Subtype.ext; funext e; dsimp only [combineHW, localToPair]
    by_cases he : e ∈ incEdges G u
    · rw [ite_eq_left_iff.mpr (fun hc => absurd he hc)]
      by_cases heL : e ∈ L
      · have hm : e ∈ edgeSplitL G L u := List.mem_filter.mpr ⟨he, decide_eq_true heL⟩
        simp only [hm, ↓reduceIte]; cases f.1 e <;> cases a e <;> rfl
      · have hmR : e ∈ edgeSplitR G L u := List.mem_filter.mpr ⟨he, decide_eq_true heL⟩
        simp only [edgeSplitR_disj e hmR, hmR, ↓reduceIte]
        cases f.1 e <;> cases a e <;> rfl
    · rw [ite_eq_right_iff.mpr (fun hc => absurd hc he)]; exact (f.2.1 e he).symm
  · dsimp only [pairToLocal]; split_ifs
    apply Prod.ext <;> apply Subtype.ext <;> funext e
    · dsimp only [localToPair, combineHW]; by_cases he : e ∈ edgeSplitL G L u
      · simp only [he, (List.mem_filter.mp he).1, ↓reduceIte]; cases p.1.1 e <;> cases a e <;> rfl
      · rw [ite_eq_right_iff.mpr fun hc => absurd hc he]; exact (p.1.2 e he).symm
    · dsimp only [localToPair, combineHW]; by_cases he : e ∈ edgeSplitR G L u
      · simp only [he, (List.mem_filter.mp he).1, edgeSplitR_disj e he, ↓reduceIte]
        cases p.2.1 e <;> cases a e <;> rfl
      · rw [ite_eq_right_iff.mpr fun hc => absurd hc he]; exact (p.2.2 e he).symm

private theorem pairToLocal_val {G : TseitinGraph} {L : Finset (Fin G.numE)} {u : Fin G.numV}
    {cu : Bool} {a : Assignment G.numE} (ha : parityAt G u a = cu)
    {p : HalfWord (edgeSplitL G L u) × HalfWord (edgeSplitR G L u)}
    (hp : p ∈ pairsSplit G L u cu) {e : Fin G.numE} (he : e ∈ incEdges G u) :
    (pairToLocal L u cu a ha p).1 e = xor (combineHW p.1 p.2 e) (a e) := by
  dsimp only [pairToLocal]; split_ifs; simp [he]

private noncomputable def halfWordL (G : TseitinGraph) (L : Finset (Fin G.numE))
    (u : Fin G.numV) (b : Bool) : Finset (HalfWord (edgeSplitL G L u)) :=
  Finset.univ.filter fun g => xorList g.1 (edgeSplitL G L u) = b

private noncomputable def halfWordR (G : TseitinGraph) (L : Finset (Fin G.numE))
    (u : Fin G.numV) (b : Bool) : Finset (HalfWord (edgeSplitR G L u)) :=
  Finset.univ.filter fun g => xorList g.1 (edgeSplitR G L u) = b

private noncomputable def badPairsSplit (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (S : CNF G.numE) (L : Finset (Fin G.numE)) (u : Fin G.numV) :
    Finset (HalfWord (edgeSplitL G L u) × HalfWord (edgeSplitR G L u)) :=
  (pairsSplit G L u (!charge u)).filter fun p =>
    !CNF.eval (vertexClauses G charge S u) (combineHW p.1 p.2)

private theorem step_even_and_bad_bounds {G : TseitinGraph} (charge : Fin G.numV → Bool)
    (S : CNF G.numE) (L : Finset (Fin G.numE)) (u : Fin G.numV)
    (eL0 : Fin G.numE) (heL0 : eL0 ∈ edgeSplitL G L u)
    (eR0 : Fin G.numE) (heR0 : eR0 ∈ edgeSplitR G L u)
    (a : Assignment G.numE) (ha : parityAt G u a = charge u)
    (hdeg1 : 1 ≤ (incEdges G u).length) (hdeg_max : (incEdges G u).length ≤ 286)
    (hbu : pow286Val ≤ 16 * badScaled G charge S u) :
    (halfWordL G L u false).card = (halfWordL G L u true).card ∧
    (halfWordR G L u (charge u)).card = (halfWordR G L u (!charge u)).card ∧
    Fintype.card (EvenLocal G u) =
      2 * ((halfWordL G L u false).card * (halfWordR G L u (charge u)).card) ∧
    (pairsSplit G L u (!charge u)).card =
      2 * ((halfWordL G L u false).card * (halfWordR G L u (charge u)).card) ∧
    (halfWordL G L u false).card * (halfWordR G L u (charge u)).card ≤
      8 * (badPairsSplit G charge S L u).card := by
  let X0 := halfWordL G L u false
  let X1 := halfWordL G L u true
  let Y0 := halfWordR G L u (charge u)
  let Y1 := halfWordR G L u (!charge u)
  let badW := badPairsSplit G charge S L u
  have hXeq : X0.card = X1.card := halfWord_flip_card_eq _ ((mix_nodup_incEdges G u).filter _) eL0 heL0 false
  have hYeq : Y0.card = Y1.card := halfWord_flip_card_eq _ ((mix_nodup_incEdges G u).filter _) eR0 heR0 (charge u)
  have hdisj_LR : ∀ b1 b2 : Bool, Disjoint (halfWordL G L u b1 ×ˢ halfWordR G L u b2)
      (halfWordL G L u (!b1) ×ˢ halfWordR G L u (!b2)) := fun b1 b2 =>
    Finset.disjoint_left.mpr fun p h1 h2 => by
      have a1 := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
      have a2 := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
      rw [a1] at a2; cases b1 <;> simp at a2
  have hdj0 : Disjoint (X0 ×ˢ Y0) (X1 ×ˢ Y1) := by
    simpa only [X0, X1, Y0, Y1, Bool.not_false] using hdisj_LR false (charge u)
  have hY0' : halfWordR G L u (!(!charge u)) = Y0 := by ext g; simp [halfWordR, Y0]
  have hp0_card : (pairsSplit G L u (charge u)).card = 2 * (X0.card * Y0.card) := by
    change (X0 ×ˢ Y0 ∪ X1 ×ˢ Y1).card = _
    rw [Finset.card_union_of_disjoint hdj0,
      Finset.card_product, Finset.card_product, ← hXeq, ← hYeq]; ring
  have hp1_card : (pairsSplit G L u (!charge u)).card = 2 * (X0.card * Y0.card) := by
    have hdj : Disjoint (X0 ×ˢ Y1) (X1 ×ˢ Y0) := by
      simpa only [X0, X1, Y0, Y1, Bool.not_false, Bool.not_not] using hdisj_LR false (!charge u)
    change (X0 ×ˢ Y1 ∪ X1 ×ˢ halfWordR G L u (!(!charge u))).card = _
    rw [hY0', Finset.card_union_of_disjoint hdj, Finset.card_product, Finset.card_product, ← hXeq, ← hYeq]; ring
  obtain ⟨hl2p_m, hl2p_inv, hp2l_inv⟩ := pairLocal_bij_spec L u (charge u) a ha
  have hEven : Fintype.card (EvenLocal G u) = 2 * (X0.card * Y0.card) := by
    rw [← hp0_card]
    exact Nat.le_antisymm
      (Finset.card_le_card_of_injOn (localToPair L u a) (fun f _ => hl2p_m f) fun f₁ _ f₂ _ heq => by
        have := congrArg (pairToLocal L u (charge u) a ha) heq; rwa [hl2p_inv f₁, hl2p_inv f₂] at this)
      (Finset.card_le_card_of_injOn (pairToLocal L u (charge u) a ha) (fun _ _ => Finset.mem_univ _)
        fun p₁ hp₁ p₂ hp₂ heq => by
          have := congrArg (localToPair L u a) heq; rwa [hp2l_inv p₁ hp₁, hp2l_inv p₂ hp₂] at this)
  let wrongWords := (mixAllWords (incEdges G u).length).filter fun w => decide (xorBoolList w = !charge u)
  have hbij_w : ∀ (Ws : List (List Bool)) (Ps : Finset (HalfWord (edgeSplitL G L u) × HalfWord (edgeSplitR G L u))),
      Ws.Nodup → (∀ w ∈ Ws, w.length = (incEdges G u).length) → (∀ w ∈ Ws, wordToPair G L u w ∈ Ps) →
      (∀ p ∈ Ps, (incEdges G u).map (combineHW p.1 p.2) ∈ Ws) → Ws.length = Ps.card := fun Ws Ps hnd hlen hwP hpW => by
    rw [← List.toFinset_card_of_nodup hnd]
    exact Nat.le_antisymm
      (Finset.card_le_card_of_injOn (wordToPair G L u) (fun w hw => hwP w (List.mem_toFinset.mp hw))
        (wordToPair_injOn L u _ fun w hw => hlen w (List.mem_toFinset.mp hw)))
      (Finset.card_le_card_of_injOn (fun p => (incEdges G u).map (combineHW p.1 p.2))
        (fun p hp => List.mem_toFinset.mpr (hpW p hp)) fun p₁ _ p₂ _ h => map_combineHW_inj p₁ p₂ h)
  have hp1_eq_wr : (pairsSplit G L u (!charge u)).card = wrongWords.length :=
    (hbij_w wrongWords _ ((mixAllWords_nodup_and_length _).1.filter _)
      (fun w hw => (mem_mixAllWords_iff _ _).mp (List.mem_filter.mp hw).1)
      (fun w hw => have ⟨hm, hp⟩ := List.mem_filter.mp hw
        wordToPair_mem_pairsSplit charge S w ((mem_mixAllWords_iff _ _).mp hm) (decide_eq_true_eq.mp hp))
      (fun p hp => List.mem_filter.mpr ⟨(mem_mixAllWords_iff _ _).mpr (List.length_map _),
        decide_eq_true (by rw [xorBoolList_map]; exact parityAt_pairsSplit hp)⟩)).symm
  have hbad_eq : (badWords G charge S u).length = badW.card :=
    hbij_w (badWords G charge S u) badW ((mixAllWords_nodup_and_length _).1.filter _)
      (fun w hw => (mem_mixAllWords_iff _ _).mp (List.mem_filter.mp hw).1)
      (fun w hw => by
        obtain ⟨hm, hfl⟩ := List.mem_filter.mp hw; have hlen := (mem_mixAllWords_iff _ _).mp hm
        have hsp := @wordToPair_spec G L u charge S w hlen
        refine Finset.mem_filter.mpr ⟨wordToPair_mem_pairsSplit charge S w hlen
          (decide_eq_true_eq.mp ((Bool.and_eq_true _ _).mp hfl).1), ?_⟩
        rw [hsp.2.2]; exact ((Bool.and_eq_true _ _).mp hfl).2)
      (fun p hp => by
        obtain ⟨hp1, hnf⟩ := Finset.mem_filter.mp hp
        exact (map_mem_badWords_iff charge S u (combineHW p.1 p.2) (parityAt_pairsSplit hp1)).mpr
          (Bool.eq_false_iff.mpr fun ht => by rw [ht] at hnf; cases hnf))
  have hpow : 2 ^ ((incEdges G u).length - 1) * 2 ^ (287 - (incEdges G u).length) = pow286Val :=
    (two_pow_add_eq _ _ 286 (by omega)).trans pow286Val_eq.symm
  dsimp only [badScaled] at hbu; rw [← hpow, hbad_eq] at hbu
  have hbad_div : 2 ^ ((incEdges G u).length - 1) ≤ 16 * badW.card := Nat.le_of_mul_le_mul_right (by
    calc 2 ^ ((incEdges G u).length - 1) * 2 ^ (287 - (incEdges G u).length)
        ≤ 16 * (badW.card * 2 ^ (287 - (incEdges G u).length)) := hbu
      _ = (16 * badW.card) * 2 ^ (287 - (incEdges G u).length) := by ring) (Nat.pow_pos (by decide))
  have hwr := filter_xorBoolList_length (incEdges G u).length hdeg1 (!charge u)
  change wrongWords.length = 2 ^ ((incEdges G u).length - 1) at hwr
  rw [← hwr, ← hp1_eq_wr, hp1_card] at hbad_div
  dsimp only [X0, Y0, badW] at hbad_div
  exact ⟨hXeq, hYeq, hEven, hp1_card, by omega⟩

private theorem rect_step_amgm_ind (G : TseitinGraph) (charge : Fin G.numV → Bool)
    (S : CNF G.numE) (L : Finset (Fin G.numE)) (P_mid : Finset (Assignment G.numE))
    (hrect : ∀ a₁ ∈ P_mid, ∀ a₂ ∈ P_mid, S.eval (fun e => if e ∈ L then a₁ e else a₂ e) = true)
    (I : Finset (Fin G.numV)) (r₀ : Fin G.numV)
    (hnoSelf : ∀ e : Fin G.numE, (G.endpoints e).1 ≠ (G.endpoints e).2)
    (hNoInt : ∀ u ∈ I, ∀ e ∈ incEdges G u, graphOtherEnd G e u ∉ I)
    (hDisj : ∀ u ∈ I, ∀ u' ∈ I, u ≠ u' → ∀ e ∈ incEdges G u, e ∉ incEdges G u')
    (hWalk : ∀ w : Fin G.numV, w ∉ I → Nonempty (WalkAvoid G I r₀ w))
    (hLR : ∀ u ∈ I, (∃ e ∈ incEdges G u, e ∈ L) ∧ (∃ e ∈ incEdges G u, e ∉ L))
    (hU : ∀ u ∈ I, 1 ≤ (incEdges G u).length ∧ (incEdges G u).length ≤ 286 ∧
      pow286Val ≤ 16 * badScaled G charge S u) :
    ∀ (J : List (Fin G.numV)) (a : Assignment G.numE),
      J.Nodup → (∀ u ∈ J, u ∈ I) → (∀ u ∈ J, parityAt G u a = charge u) →
      512 ^ J.length * (Finset.univ.filter fun h : LocalTuple G J =>
        (fun e => xor (a e) (cycleTupleLift G I r₀ hNoInt hWalk J h e)) ∈ P_mid).card ≤
      481 ^ J.length * Fintype.card (LocalTuple G J)
  | [], _, _, _, _ => by simp only [List.length_nil, Nat.pow_zero, Nat.one_mul]; exact Finset.card_le_univ _
  | u :: rest, a, hnd, hJI, ha_par => by
      obtain ⟨hu_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
      have huI := hJI u List.mem_cons_self
      obtain ⟨⟨eL0, heL0_i, heL0_L⟩, ⟨eR0, heR0_i, heR0_R⟩⟩ := hLR u huI
      obtain ⟨hdeg1, hdeg_max, hbu⟩ := hU u huI
      have heL0 : eL0 ∈ edgeSplitL G L u := List.mem_filter.mpr ⟨heL0_i, decide_eq_true heL0_L⟩
      have heR0 : eR0 ∈ edgeSplitR G L u := List.mem_filter.mpr ⟨heR0_i, decide_eq_true heR0_R⟩
      have hha := ha_par u List.mem_cons_self
      obtain ⟨hXeq, hYeq, hEven_card, hp1_card, hbad8⟩ := step_even_and_bad_bounds charge S L u eL0 heL0 eR0 heR0
        a hha hdeg1 hdeg_max hbu
      let X0 := halfWordL G L u false; let X1 := halfWordL G L u true
      let Y0 := halfWordR G L u (charge u); let Y1 := halfWordR G L u (!charge u)
      let badW := badPairsSplit G charge S L u; let p2l := pairToLocal L u (charge u) a hha
      let l2p := localToPair L u a
      let Q : Finset (LocalTuple G (u :: rest)) := Finset.univ.filter fun h =>
        (fun e => xor (a e) (cycleTupleLift G I r₀ hNoInt hWalk (u :: rest) h e)) ∈ P_mid
      let inQ (p : HalfWord (edgeSplitL G L u) × HalfWord (edgeSplitR G L u)) : Prop :=
        ∃ h' : LocalTuple G rest, (p2l p, h') ∈ Q
      let A0 := X0.filter fun gL => ∃ gR ∈ Y0, inQ (gL, gR)
      let B0 := Y0.filter fun gR => ∃ gL ∈ X0, inQ (gL, gR)
      let A1 := X1.filter fun gL => ∃ gR ∈ Y1, inQ (gL, gR)
      let B1 := Y1.filter fun gR => ∃ gL ∈ X1, inQ (gL, gR)
      have hcross_disj : Disjoint (A0 ×ˢ B1 ∪ A1 ×ˢ B0) badW := Finset.disjoint_left.mpr fun p hp hbad_m => by
        have hmake : ∀ gL gR₁ gL₂ gR, (gL, gR₁) ∈ pairsSplit G L u (charge u) →
            (gL₂, gR) ∈ pairsSplit G L u (charge u) → inQ (gL, gR₁) → inQ (gL₂, gR) →
            CNF.eval (vertexClauses G charge S u) (combineHW gL gR) = true := by
          intro gL gR₁ gL₂ gR hp1 hp2 ⟨h₁', h₁Q⟩ ⟨h₂', h₂Q⟩
          have hS_mix := hrect _ (Finset.mem_filter.mp h₁Q).2 _ (Finset.mem_filter.mp h₂Q).2
          have hvc : CNF.eval (vertexClauses G charge S u) (fun e => if e ∈ L then
              xor (a e) (cycleTupleLift G I r₀ hNoInt hWalk (u :: rest) (p2l (gL, gR₁), h₁') e) else
              xor (a e) (cycleTupleLift G I r₀ hNoInt hWalk (u :: rest) (p2l (gL₂, gR), h₂') e)) = true :=
            (CNF.eval_eq_true_iff _ _).mpr fun c hc => (CNF.eval_eq_true_iff S _).mp hS_mix c
              (List.mem_filter.mp hc).1
          rw [← hvc]; apply Bool.eq_iff_iff.mpr; simp only [CNF.eval, List.all_eq_true]
          have hcl : ∀ c ∈ vertexClauses G charge S u,
              Clause.eval c (combineHW gL gR) = Clause.eval c (fun e => if e ∈ L then
                xor (a e) (cycleTupleLift G I r₀ hNoInt hWalk (u :: rest) (p2l (gL, gR₁), h₁') e) else
                xor (a e) (cycleTupleLift G I r₀ hNoInt hWalk (u :: rest) (p2l (gL₂, gR), h₂') e)) := by
            intro c hc; have hsub := parityClausesAux_vars_subset (incEdges G u) (charge u) c
              (decide_eq_true_eq.mp (List.mem_filter.mp hc).2)
            have hc1 := (cycleTupleLift_props G I r₀ hnoSelf hNoInt hDisj hWalk rest h₁'
              (fun x hx => hJI x (List.mem_cons_of_mem _ hx))).2 u huI hu_nin
            have hc2 := (cycleTupleLift_props G I r₀ hnoSelf hNoInt hDisj hWalk rest h₂'
              (fun x hx => hJI x (List.mem_cons_of_mem _ hx))).2 u huI hu_nin
            have hl1 := (cycleLift_props G I r₀ hnoSelf hNoInt hDisj hWalk u huI (p2l (gL, gR₁)).1).2.1
            have hl2 := (cycleLift_props G I r₀ hnoSelf hNoInt hDisj hWalk u huI (p2l (gL₂, gR)).1).2.1
            clear * - hsub hc1 hc2 hl1 hl2 hp1 hp2; induction c with
            | nil => rfl | cons l ls ih =>
                rw [Clause.eval_cons, Clause.eval_cons, ih (fun z hz => hsub z (List.mem_cons_of_mem _ hz))]
                congr 1; dsimp only [Lit.eval]; have he := hsub l List.mem_cons_self
                dsimp only [cycleTupleLift]
                by_cases heL : l.var ∈ L
                · have hm : l.var ∈ edgeSplitL G L u := List.mem_filter.mpr ⟨he, decide_eq_true heL⟩
                  rw [ite_eq_left_iff.mpr (fun hc => absurd heL hc), hc1 l.var he, hl1 l.var he, Bool.xor_false,
                    pairToLocal_val hha hp1 he]
                  simp [combineHW, hm]; cases gL.1 l.var <;> cases a l.var <;> rfl
                · have hmR : l.var ∈ edgeSplitR G L u := List.mem_filter.mpr ⟨he, decide_eq_true heL⟩
                  rw [ite_eq_right_iff.mpr (fun hc => absurd hc heL), hc2 l.var he, hl2 l.var he, Bool.xor_false,
                    pairToLocal_val hha hp2 he]
                  simp [combineHW, edgeSplitR_disj l.var hmR]; cases gR.1 l.var <;> cases a l.var <;> rfl
          exact ⟨fun h c hc => hcl c hc ▸ h c hc, fun h c hc => hcl c hc |>.symm ▸ h c hc⟩
        have hfl := (Finset.mem_filter.mp hbad_m).2
        have htr : CNF.eval (vertexClauses G charge S u) (combineHW p.1 p.2) = true := by
          rcases Finset.mem_union.mp hp with h | h <;> obtain ⟨hA, hB⟩ := Finset.mem_product.mp h <;>
            obtain ⟨_, gR₁, hgR₁, hQ1⟩ := Finset.mem_filter.mp hA <;>
            obtain ⟨_, gL₂, hgL₂, hQ2⟩ := Finset.mem_filter.mp hB
          · exact hmake p.1 gR₁ gL₂ p.2
              (Finset.mem_union_left _ (Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hA).1, hgR₁⟩))
              (Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hgL₂, (Finset.mem_filter.mp hB).1⟩)) hQ1 hQ2
          · exact hmake p.1 gR₁ gL₂ p.2
              (Finset.mem_union_right _ (Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hA).1, hgR₁⟩))
              (Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hgL₂, (Finset.mem_filter.mp hB).1⟩)) hQ1 hQ2
        rw [htr] at hfl; cases hfl
      have hX0Y1_disj : Disjoint (X0 ×ˢ Y1) (X1 ×ˢ Y0) := Finset.disjoint_left.mpr fun p h1 h2 => by
        have a1 := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
        have a2 := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2; rw [a1] at a2; cases a2
      have hsum_le : (A0 ×ˢ B1 ∪ A1 ×ˢ B0).card + badW.card ≤ (pairsSplit G L u (!charge u)).card := by
        rw [← Finset.card_union_of_disjoint hcross_disj]
        refine Finset.card_le_card fun p hp => ?_
        rcases Finset.mem_union.mp hp with hp_ab | hp_bad
        · rcases Finset.mem_union.mp hp_ab with hp1 | hp2 <;> obtain ⟨hpA, hpB⟩ := Finset.mem_product.mp (by assumption)
          · exact Finset.mem_union_left _ (Finset.mem_product.mpr
              ⟨(Finset.mem_filter.mp hpA).1, (Finset.mem_filter.mp hpB).1⟩)
          · exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hpA).1,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                ((Finset.mem_filter.mp (Finset.mem_filter.mp hpB).1).2).trans (Bool.not_not (charge u)).symm⟩⟩)
        · exact (Finset.mem_filter.mp hp_bad).1
      have hAB_disj : Disjoint (A0 ×ˢ B1) (A1 ×ˢ B0) := hX0Y1_disj.mono
        (Finset.product_subset_product (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        (Finset.product_subset_product (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      rw [Finset.card_union_of_disjoint hAB_disj, Finset.card_product, Finset.card_product, hp1_card] at hsum_le
      have hamgm := amgm_step_ineq X0.card Y0.card A0.card A1.card B0.card B1.card
        (Finset.card_le_card (Finset.filter_subset _ _))
        ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq hXeq.symm)
        (Finset.card_le_card (Finset.filter_subset _ _))
        ((Finset.card_le_card (Finset.filter_subset _ _)).trans_eq hYeq.symm)
        (by dsimp only [X0, Y0, badW] at hsum_le hbad8 ⊢; omega)
      rw [← hEven_card] at hamgm
      let pairsQ := A0 ×ˢ B0 ∪ A1 ×ˢ B1
      have hpQ_disj : Disjoint (A0 ×ˢ B0) (A1 ×ˢ B1) := (Finset.disjoint_left.mpr fun p h1 h2 => by
        have a1 := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
        have a2 := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2; rw [a1] at a2; cases a2).mono
          (Finset.product_subset_product (Finset.filter_subset _ _) (Finset.filter_subset _ _))
          (Finset.product_subset_product (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      have hpQ_card : pairsQ.card = A0.card * B0.card + A1.card * B1.card := by
        rw [Finset.card_union_of_disjoint hpQ_disj, Finset.card_product, Finset.card_product]
      let aNext (p : HalfWord (edgeSplitL G L u) × HalfWord (edgeSplitR G L u)) : Assignment G.numE :=
        fun e => xor (a e) (cycleLift G I r₀ hNoInt hWalk u (p2l p).1 e)
      let Q_sub (p : HalfWord (edgeSplitL G L u) × HalfWord (edgeSplitR G L u)) : Finset (LocalTuple G rest) :=
        Finset.univ.filter fun h' => (fun e => xor (aNext p e) (cycleTupleLift G I r₀ hNoInt hWalk rest h' e)) ∈ P_mid
      obtain ⟨hl2p_m, hl2p_inv, _⟩ := pairLocal_bij_spec L u (charge u) a hha
      have hQ_cover : Q ⊆ pairsQ.biUnion fun p => (Q_sub p).image (fun h' => (p2l p, h')) := by
        intro h hQ_m; rcases h with ⟨f, h'⟩; let p := l2p f; have hinv_p : p2l p = f := hl2p_inv f
        have hin : inQ p := ⟨h', hinv_p.symm ▸ hQ_m⟩
        have hmem_pair : ∀ {A : Finset _ × Finset _}, p ∈ A.1 ×ˢ A.2 →
            p ∈ (A.1.filter fun gL => ∃ gR ∈ A.2, inQ (gL, gR)) ×ˢ
              (A.2.filter fun gR => ∃ gL ∈ A.1, inQ (gL, gR)) := fun hm =>
          Finset.mem_product.mpr
            ⟨Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hm).1, p.2, (Finset.mem_product.mp hm).2, hin⟩,
             Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hm).2, p.1, (Finset.mem_product.mp hm).1, hin⟩⟩
        have hpQ : p ∈ pairsQ := (Finset.mem_union.mp (hl2p_m f)).elim
          (fun hm => Finset.mem_union_left _ (hmem_pair (A := (X0, Y0)) hm))
          (fun hm => Finset.mem_union_right _ (hmem_pair (A := (X1, Y1)) hm))
        refine Finset.mem_biUnion.mpr ⟨p, hpQ, Finset.mem_image.mpr ⟨h', Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, ?_⟩, by rw [hinv_p]⟩⟩
        have hxor_eq : (fun e => xor (aNext p e) (cycleTupleLift G I r₀ hNoInt hWalk rest h' e)) =
            fun e => xor (a e) (cycleTupleLift G I r₀ hNoInt hWalk (u :: rest) (f, h') e) := by
          funext e; dsimp only [aNext, cycleTupleLift]; rw [hinv_p, Bool.xor_assoc]
        rw [hxor_eq]; exact (Finset.mem_filter.mp hQ_m).2
      have hQ_le : Q.card ≤ ∑ p ∈ pairsQ, (Q_sub p).card := (Finset.card_le_card hQ_cover).trans
        (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le))
      have hIH_p : ∀ p ∈ pairsQ, 512 ^ rest.length * (Q_sub p).card ≤
          481 ^ rest.length * Fintype.card (LocalTuple G rest) := fun p _ =>
        rect_step_amgm_ind G charge S L P_mid hrect I r₀ hnoSelf hNoInt hDisj hWalk hLR hU rest (aNext p)
          hrest_nd (fun w hw => hJI w (List.mem_cons_of_mem _ hw)) fun w hw => by
            dsimp only [aNext]; rw [parityAt_xor, (cycleLift_props G I r₀ hnoSelf hNoInt hDisj hWalk u huI
              (p2l p).1).1 (p2l p).2.2 w, Bool.xor_false]; exact ha_par w (List.mem_cons_of_mem _ hw)
      have hM_mul : 512 ^ rest.length * Q.card ≤ pairsQ.card * (481 ^ rest.length * Fintype.card (LocalTuple G rest)) :=
        calc 512 ^ rest.length * Q.card
            ≤ 512 ^ rest.length * ∑ p ∈ pairsQ, (Q_sub p).card := Nat.mul_le_mul_left _ hQ_le
          _ = ∑ p ∈ pairsQ, 512 ^ rest.length * (Q_sub p).card := Finset.mul_sum _ _ _
          _ ≤ ∑ _ ∈ pairsQ, 481 ^ rest.length * Fintype.card (LocalTuple G rest) := Finset.sum_le_sum hIH_p
          _ = pairsQ.card * (481 ^ rest.length * Fintype.card (LocalTuple G rest)) := by simp
      have hcard_prod : Fintype.card (LocalTuple G (u :: rest)) =
          Fintype.card (EvenLocal G u) * Fintype.card (LocalTuple G rest) := Fintype.card_prod _ _
      rw [List.length_cons, Nat.pow_succ, Nat.pow_succ, hcard_prod]
      calc (512 ^ rest.length * 512) * Q.card = 512 * (512 ^ rest.length * Q.card) := by ring
        _ ≤ 512 * (pairsQ.card * (481 ^ rest.length * Fintype.card (LocalTuple G rest))) :=
            Nat.mul_le_mul_left 512 hM_mul
        _ = (512 * pairsQ.card) * (481 ^ rest.length * Fintype.card (LocalTuple G rest)) := by ring
        _ ≤ (481 * Fintype.card (EvenLocal G u)) * (481 ^ rest.length * Fintype.card (LocalTuple G rest)) :=
            Nat.mul_le_mul_right _ (hpQ_card ▸ hamgm)
        _ = (481 ^ rest.length * 481) * (Fintype.card (EvenLocal G u) * Fintype.card (LocalTuple G rest)) := by ring

/-- **Fubini-Averaged Rectangle AM-GM Bound (`fubini_rect_amgm_bound`):**
For any rectangle `P_mid ⊆ tseitinDefectSet G charge v₀` and any vertex-disjoint `2`-hop independent
list `J ⊆ I ⊆ V \ {v₀}` satisfying `hLR` and `hU`, `512 ^ J.length * P_mid.card ≤ 481 ^ J.length *
(tseitinDefectSet G charge v₀).card`. -/
theorem fubini_rect_amgm_bound (G : TseitinGraph) (charge : Fin G.numV → Bool) (v₀ : Fin G.numV)
    (S : CNF G.numE) (L : Finset (Fin G.numE)) (P_mid : Finset (Assignment G.numE))
    (hPsub : ∀ a ∈ P_mid, a ∈ tseitinDefectSet G charge v₀)
    (hrect : ∀ a₁ ∈ P_mid, ∀ a₂ ∈ P_mid, S.eval (fun e => if e ∈ L then a₁ e else a₂ e) = true)
    (I : Finset (Fin G.numV)) (r₀ : Fin G.numV) (hv0_nin : v₀ ∉ I)
    (hnoSelf : ∀ e : Fin G.numE, (G.endpoints e).1 ≠ (G.endpoints e).2)
    (hNoInt : ∀ u ∈ I, ∀ e ∈ incEdges G u, graphOtherEnd G e u ∉ I)
    (hDisj : ∀ u ∈ I, ∀ u' ∈ I, u ≠ u' → ∀ e ∈ incEdges G u, e ∉ incEdges G u')
    (hWalk : ∀ w : Fin G.numV, w ∉ I → Nonempty (WalkAvoid G I r₀ w))
    (hLR : ∀ u ∈ I, (∃ e ∈ incEdges G u, e ∈ L) ∧ (∃ e ∈ incEdges G u, e ∉ L))
    (hU : ∀ u ∈ I, 1 ≤ (incEdges G u).length ∧ (incEdges G u).length ≤ 286 ∧
      2 ^ 286 ≤ 16 * badScaled G charge S u)
    (J : List (Fin G.numV)) (hJ_nd : J.Nodup) (hJI : ∀ u ∈ J, u ∈ I) :
    512 ^ J.length * P_mid.card ≤ 481 ^ J.length * (tseitinDefectSet G charge v₀).card := by
  have hU' : ∀ u ∈ I, 1 ≤ (incEdges G u).length ∧ (incEdges G u).length ≤ 286 ∧
      pow286Val ≤ 16 * badScaled G charge S u := fun u hu => by
    obtain ⟨h1, h2, h3⟩ := hU u hu; exact ⟨h1, h2, pow286Val_eq ▸ h3⟩
  let D := tseitinDefectSet G charge v₀
  let T := (D ×ˢ (Finset.univ : Finset (LocalTuple G J))).filter fun p =>
    (fun e => xor (p.1 e) (cycleTupleLift G I r₀ hNoInt hWalk J p.2 e)) ∈ P_mid
  have hsum_a : T.card = ∑ a ∈ D, (Finset.univ.filter fun h : LocalTuple G J =>
      (fun e => xor (a e) (cycleTupleLift G I r₀ hNoInt hWalk J h e)) ∈ P_mid).card := by
    rw [Finset.card_filter, Finset.sum_product]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.card_filter]
  have hsum_h : T.card = Fintype.card (LocalTuple G J) * P_mid.card := by
    rw [Finset.card_filter, Finset.sum_product_right]
    have hfib : ∀ h : LocalTuple G J, (∑ a ∈ D, if (fun e => xor (a e)
        (cycleTupleLift G I r₀ hNoInt hWalk J h e)) ∈ P_mid then 1 else 0) = P_mid.card := fun h => by
      rw [← Finset.card_filter]; let sh (a : Assignment G.numE) : Assignment G.numE :=
        fun e => xor (a e) (cycleTupleLift G I r₀ hNoInt hWalk J h e)
      have hsh_inj : ∀ a₁ a₂ : Assignment G.numE, sh a₁ = sh a₂ → a₁ = a₂ := fun a₁ a₂ heq => by
        funext e; have h1 := congrFun heq e; dsimp only [sh] at h1
        cases ha1 : a₁ e <;> cases ha2 : a₂ e <;> cases hc : cycleTupleLift G I r₀ hNoInt hWalk J h e <;>
          simp only [ha1, ha2, hc, Bool.xor_false, Bool.xor_true] at h1 <;>
          first | rfl | exact absurd h1 (by decide)
      have hp0 := (cycleTupleLift_props G I r₀ hnoSelf hNoInt hDisj hWalk J h hJI).1
      exact Nat.le_antisymm
        (Finset.card_le_card_of_injOn sh (fun _ ha => (Finset.mem_filter.mp ha).2) fun a₁ _ a₂ _ => hsh_inj a₁ a₂)
        (Finset.card_le_card_of_injOn sh (fun b hb => Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            ⟨by dsimp [sh]; rw [parityAt_xor, (Finset.mem_filter.mp (hPsub b hb)).2.1, hp0 v₀, Bool.xor_false],
             fun u hu => by
               dsimp [sh]; rw [parityAt_xor, (Finset.mem_filter.mp (hPsub b hb)).2.2 u hu, hp0 u, Bool.xor_false]⟩⟩,
          by have hinv : (fun e => xor (sh b e) (cycleTupleLift G I r₀ hNoInt hWalk J h e)) = b := by
               funext e; dsimp only [sh]; cases b e <;> cases cycleTupleLift _ _ _ _ _ _ _ _ <;> rfl
             rwa [hinv]⟩) fun b₁ _ b₂ _ => hsh_inj b₁ b₂)
    rw [Finset.sum_congr rfl fun h _ => hfib h, Finset.sum_const, smul_eq_mul]; rfl
  have hsum_le : 512 ^ J.length * T.card ≤ Fintype.card (LocalTuple G J) * (481 ^ J.length * D.card) := by
    rw [hsum_a, Finset.mul_sum]
    calc ∑ a ∈ D, 512 ^ J.length * (Finset.univ.filter fun h : LocalTuple G J =>
            (fun e => xor (a e) (cycleTupleLift G I r₀ hNoInt hWalk J h e)) ∈ P_mid).card
        ≤ ∑ _ ∈ D, 481 ^ J.length * Fintype.card (LocalTuple G J) := Finset.sum_le_sum fun a ha =>
            rect_step_amgm_ind G charge S L P_mid hrect I r₀ hnoSelf hNoInt hDisj hWalk hLR hU' J a hJ_nd hJI
              fun u hu => (Finset.mem_filter.mp ha).2.2 u fun h => hv0_nin (h ▸ hJI u hu)
      _ = Fintype.card (LocalTuple G J) * (481 ^ J.length * D.card) := by simp; ring
  rw [hsum_h, show 512 ^ J.length * (Fintype.card (LocalTuple G J) * P_mid.card) =
      Fintype.card (LocalTuple G J) * (512 ^ J.length * P_mid.card) by ring] at hsum_le
  exact Nat.le_of_mul_le_mul_left hsum_le (Fintype.card_pos_iff.mpr ⟨localTupleZero G J⟩)

/-! ## Section 4: Vertex-Touch Splitting & Unconditional `2 ^ Ω(n)` Lower Bounds -/

/-- Vertices in `U` having an incident edge mapped to extended variable `w`. -/
noncomputable def edgeVerts (m : Nat) (G : TseitinGraph) (U : Finset (Fin G.numV))
    (w : Fin (G.numE + m)) : Finset (Fin G.numV) :=
  U.filter fun u => ∃ e ∈ incEdges G u, origVar G.numE m e = w

/-- Vertices in `U` whose neighborhood intersects trace `qs` under `origVar`. -/
noncomputable def touchedVerts (m : Nat) (G : TseitinGraph) (U : Finset (Fin G.numV))
    (qs : List (Fin (G.numE + m))) : Finset (Fin G.numV) :=
  U.filter fun u => ∃ e ∈ incEdges G u, origVar G.numE m e ∈ qs

private theorem edgeVerts_card_le_two (m : Nat) (G : TseitinGraph) (U : Finset (Fin G.numV))
    (w : Fin (G.numE + m)) : (edgeVerts m G U w).card ≤ 2 := by
  by_cases hw : w.val < G.numE
  · let e₀ : Fin G.numE := ⟨w.val, hw⟩
    refine (Finset.card_le_card (t := {(G.endpoints e₀).1, (G.endpoints e₀).2}) fun u hu => ?_).trans
      Finset.card_le_two
    obtain ⟨_, e, he, hwe⟩ := Finset.mem_filter.mp hu
    have hee₀ : e = e₀ := Fin.ext (by simpa [origVar, e₀] using congrArg Fin.val hwe)
    rcases mix_mem_incEdges.mp (hee₀ ▸ he) with h | h <;> simp [e₀, h]
  · have hem : edgeVerts m G U w = ∅ := Finset.filter_eq_empty_iff.mpr fun u _ ⟨e, _, hew⟩ => by
      have := congrArg Fin.val hew; dsimp [origVar] at this; exact hw (this ▸ e.isLt)
    simp [hem]

private theorem touchedVerts_cons (m : Nat) (G : TseitinGraph) (U : Finset (Fin G.numV))
    (w : Fin (G.numE + m)) (qs : List (Fin (G.numE + m))) :
    touchedVerts m G U (w :: qs) = edgeVerts m G U w ∪ touchedVerts m G U qs := by
  ext u; simp only [touchedVerts, edgeVerts, Finset.mem_union, Finset.mem_filter, List.mem_cons]
  exact ⟨by rintro ⟨hu, e, he, rfl | hm⟩; exact Or.inl ⟨hu, e, he, rfl⟩; exact Or.inr ⟨hu, e, he, hm⟩,
    by rintro (⟨hu, e, he, rfl⟩ | ⟨hu, e, he, hm⟩); exact ⟨hu, e, he, Or.inl rfl⟩; exact ⟨hu, e, he, Or.inr hm⟩⟩

private theorem touchedVerts_nil (m : Nat) (G : TseitinGraph) (U : Finset (Fin G.numV)) :
    touchedVerts m G U [] = ∅ := Finset.filter_eq_empty_iff.mpr fun _ _ ⟨_, _, h⟩ => by cases h

private theorem splitTrace_step_le (m : Nat) (G : TseitinGraph) (U seen : Finset (Fin G.numV))
    (K : Nat) (v : Fin (G.numE + m)) (hseen : seen.card < K) :
    (seen ∪ touchedVerts m G U [v]).card ≤ K + 1 := by
  have h1 : touchedVerts m G U [v] = edgeVerts m G U v := by
    rw [touchedVerts_cons, touchedVerts_nil, Finset.union_empty]
  have := (Finset.card_union_le seen (edgeVerts m G U v)).trans
    (Nat.add_le_add_left (edgeVerts_card_le_two m G U v) seen.card)
  rw [h1]; omega

private noncomputable def splitTraceByTouched {m : Nat} (G : TseitinGraph) (U : Finset (Fin G.numV))
    {N : OneNBP (G.numE + m)} :
    ∀ {u qs} (tr : OneNBPTrace N u qs) (seen : Finset (Fin G.numV)) (K : Nat),
      seen.card < K → K ≤ (seen ∪ touchedVerts m G U qs).card →
      Σ (mid : Nat) (qs₁ qs₂ : List (Fin (G.numE + m)))
        (pre : OneNBPPrefix N u mid qs₁) (suf : OneNBPTrace N mid qs₂),
        PLift (qs = qs₁ ++ qs₂ ∧ K ≤ (seen ∪ touchedVerts m G U qs₁).card ∧
          (seen ∪ touchedVerts m G U qs₁).card ≤ K + 1 ∧ mid < N.nodes.length ∧
          ∀ x, tr.accepts x = true → pre.accepts x = true ∧ suf.accepts x = true)
  | _, [], .trueLeaf _ _ _, _, _, _, hK =>
      False.elim (by rw [touchedVerts_nil, Finset.union_empty] at hK; omega)
  | u, v :: qs, .branchFalse _ hu _ lo hi hbr _ sub, seen, K, hseen, hK =>
      let seen' := seen ∪ edgeVerts m G U v
      if hk' : K ≤ seen'.card then
        have h1 : touchedVerts m G U [v] = edgeVerts m G U v := by
          rw [touchedVerts_cons, touchedVerts_nil, Finset.union_empty]
        ⟨lo, [v], qs, .branchFalse u lo hu v lo hi hbr [] (.here lo), sub, ⟨rfl, by simpa [h1] using hk',
          splitTrace_step_le m G U seen K v hseen, sub.start_lt, fun x hx => by
            simp only [OneNBPTrace.accepts, Bool.and_eq_true] at hx; simp [OneNBPPrefix.accepts, hx]⟩⟩
      else
        let ⟨mid, qs₁, qs₂, pre, suf, ⟨hsp, hlo, hhi, hm, hacc⟩⟩ := splitTraceByTouched G U sub seen' K
          (Nat.lt_of_not_le hk') (by simpa [seen', touchedVerts_cons, Finset.union_assoc] using hK)
        ⟨mid, v :: qs₁, qs₂, .branchFalse u mid hu v lo hi hbr qs₁ pre, suf, ⟨by rw [hsp]; rfl,
          by simpa [seen', touchedVerts_cons, Finset.union_assoc] using hlo,
          by simpa [seen', touchedVerts_cons, Finset.union_assoc] using hhi, hm, fun x hx => by
            simp only [OneNBPTrace.accepts, Bool.and_eq_true] at hx
            simpa [OneNBPPrefix.accepts, hx.1] using hacc x hx.2⟩⟩
  | u, v :: qs, .branchTrue _ hu _ lo hi hbr _ sub, seen, K, hseen, hK =>
      let seen' := seen ∪ edgeVerts m G U v
      if hk' : K ≤ seen'.card then
        have h1 : touchedVerts m G U [v] = edgeVerts m G U v := by
          rw [touchedVerts_cons, touchedVerts_nil, Finset.union_empty]
        ⟨hi, [v], qs, .branchTrue u hi hu v lo hi hbr [] (.here hi), sub, ⟨rfl, by simpa [h1] using hk',
          splitTrace_step_le m G U seen K v hseen, sub.start_lt, fun x hx => by
            simp only [OneNBPTrace.accepts, Bool.and_eq_true] at hx; simp [OneNBPPrefix.accepts, hx]⟩⟩
      else
        let ⟨mid, qs₁, qs₂, pre, suf, ⟨hsp, hlo, hhi, hm, hacc⟩⟩ := splitTraceByTouched G U sub seen' K
          (Nat.lt_of_not_le hk') (by simpa [seen', touchedVerts_cons, Finset.union_assoc] using hK)
        ⟨mid, v :: qs₁, qs₂, .branchTrue u mid hu v lo hi hbr qs₁ pre, suf, ⟨by rw [hsp]; rfl,
          by simpa [seen', touchedVerts_cons, Finset.union_assoc] using hlo,
          by simpa [seen', touchedVerts_cons, Finset.union_assoc] using hhi, hm, fun x hx => by
            simp only [OneNBPTrace.accepts, Bool.and_eq_true] at hx
            simpa [OneNBPPrefix.accepts, hx.1] using hacc x hx.2⟩⟩
  | u, _, .orLeft _ hu iL iR hor _ sub, seen, K, hseen, hK =>
      let ⟨mid, qs₁, qs₂, pre, suf, ⟨hsp, hlo, hhi, hm, hacc⟩⟩ := splitTraceByTouched G U sub seen K hseen hK
      ⟨mid, qs₁, qs₂, .orLeft u mid hu iL iR hor qs₁ pre, suf, ⟨hsp, hlo, hhi, hm, hacc⟩⟩
  | u, _, .orRight _ hu iL iR hor _ sub, seen, K, hseen, hK =>
      let ⟨mid, qs₁, qs₂, pre, suf, ⟨hsp, hlo, hhi, hm, hacc⟩⟩ := splitTraceByTouched G U sub seen K hseen hK
      ⟨mid, qs₁, qs₂, .orRight u mid hu iL iR hor qs₁ pre, suf, ⟨hsp, hlo, hhi, hm, hacc⟩⟩

private noncomputable def ball2 {n : Nat} (H : SimpleGraphSpec n) (u : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun w => w = u ∨ H.adj u w = true ∨ ∃ z : Fin n, H.adj u z = true ∧ H.adj z w = true

private theorem ball2_card_le {n : Nat} {H : SimpleGraphSpec n} (hmax : HasMaxDeg H 286) (u : Fin n) :
    (ball2 H u).card ≤ 82083 := by
  let N1 := (nbrs H u).toFinset; have hN1 : N1.card ≤ 286 := (List.toFinset_card_le _).trans (hmax u)
  have hsub : ball2 H u ⊆ insert u (N1 ∪ N1.biUnion fun z => (nbrs H z).toFinset) := fun w hw => by
    rcases (Finset.mem_filter.mp hw).2 with rfl | h1 | ⟨z, h1, h2⟩
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (List.mem_toFinset.mpr ((mem_nbrs_iff H u w).mpr h1)))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨z,
        List.mem_toFinset.mpr ((mem_nbrs_iff H u z).mpr h1), List.mem_toFinset.mpr ((mem_nbrs_iff H z w).mpr h2)⟩))
  have hbi : (N1.biUnion fun z => (nbrs H z).toFinset).card ≤ N1.card * 286 := calc
    _ ≤ ∑ z ∈ N1, (nbrs H z).toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ N1, 286 := Finset.sum_le_sum fun z _ => (List.toFinset_card_le _).trans (hmax z)
    _ = N1.card * 286 := by simp
  have hcb := (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) 1))
  omega

private noncomputable def greedyTwoHopIS {n : Nat} (H : SimpleGraphSpec n) :
    List (Fin n) → Finset (Fin n) → Finset (Fin n)
  | [], acc => acc
  | u :: rest, acc =>
      if ∃ w ∈ acc, w ∈ ball2 H u then greedyTwoHopIS H rest acc else greedyTwoHopIS H rest (insert u acc)

private theorem greedyTwoHopIS_spec {n : Nat} {H : SimpleGraphSpec n} (B : Finset (Fin n)) :
    ∀ (ls : List (Fin n)) (acc : Finset (Fin n)),
      (∀ u ∈ acc, u ∈ B) → (∀ u ∈ ls, u ∈ B) → TwoHopIS H acc →
      let out := greedyTwoHopIS H ls acc
      (∀ u ∈ out, u ∈ B) ∧ TwoHopIS H out ∧ acc ⊆ out ∧ ∀ u ∈ ls, u ∈ out.biUnion (ball2 H)
  | [], acc, hA, _, hIS => ⟨hA, hIS, Finset.Subset.rfl, fun _ h => by cases h⟩
  | u :: rest, acc, hA, hL, hIS => by
      dsimp only [greedyTwoHopIS]; split_ifs with hex
      · obtain ⟨w, hw, hwb⟩ := hex
        obtain ⟨h1, h2, hsub, hcov⟩ := greedyTwoHopIS_spec B rest acc hA
          (fun z hz => hL z (List.mem_cons_of_mem _ hz)) hIS
        refine ⟨h1, h2, hsub, fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hzr
        · refine Finset.mem_biUnion.mpr ⟨w, hsub hw, ?_⟩
          simp only [ball2, Finset.mem_filter, Finset.mem_univ, true_and] at hwb ⊢
          rcases hwb with rfl | ha | ⟨x, ha, hb⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (H.symm _ _ ▸ ha))
          · exact Or.inr (Or.inr ⟨x, H.symm _ _ ▸ hb, H.symm _ _ ▸ ha⟩)
        · exact hcov z hzr
      · push Not at hex
        have hIS' : TwoHopIS H (insert u acc) := fun a ha b hb hne => by
          have hpair : ∀ w ∈ acc, u ≠ w → H.adj u w = false ∧ ∀ z, ¬(H.adj u z = true ∧ H.adj w z = true) :=
            fun w hw _ => ⟨Bool.eq_false_iff.mpr fun ha => hex w hw (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Or.inr (Or.inl ha)⟩), fun z ⟨h1, h2⟩ => hex w hw (Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, Or.inr (Or.inr ⟨z, h1, H.symm w z ▸ h2⟩)⟩)⟩
          rcases Finset.mem_insert.mp ha with rfl | ha' <;> rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact absurd rfl hne
          · exact hpair b hb' hne
          · obtain ⟨ha0, h2h⟩ := hpair a ha' hne.symm
            exact ⟨H.symm a b ▸ ha0, fun z ⟨h1, h2⟩ => h2h z ⟨h2, h1⟩⟩
          · exact hIS a ha' b hb' hne
        obtain ⟨h1, h2, hsub, hcov⟩ := greedyTwoHopIS_spec B rest (insert u acc)
          (fun z hz => (Finset.mem_insert.mp hz).elim (fun e => e ▸ hL u List.mem_cons_self) (hA z))
          (fun z hz => hL z (List.mem_cons_of_mem _ hz)) hIS'
        refine ⟨h1, h2, fun z hz => hsub (Finset.mem_insert_of_mem hz), fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hzr
        · exact Finset.mem_biUnion.mpr ⟨z, hsub (Finset.mem_insert_self _ _),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩⟩
        · exact hcov z hzr

private theorem foldl_add_ge_init {α : Type} (f : α → Nat) (xs : List α) (init : Nat) :
    init ≤ xs.foldl (fun acc x => acc + f x) init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl _
  | cons x xs ih => simp only [List.foldl_cons]; exact Nat.le_trans (Nat.le_add_right _ _) (ih _)

private theorem foldl_add_mem_le {α : Type} (f : α → Nat) :
    ∀ (xs : List α) (x : α) (init : Nat), x ∈ xs → f x ≤ xs.foldl (fun acc y => acc + f y) init
  | [], _, _, hx => by cases hx
  | _ :: ys, x, init, hx => by
      simp only [List.foldl_cons]; rcases List.mem_cons.mp hx with rfl | hmem
      · exact (Nat.le_add_left _ _).trans (foldl_add_ge_init f ys (init + f x))
      · exact foldl_add_mem_le f ys x (init + _) hmem

private theorem liftClauseF_zero_eq {n : Nat} (c : Clause n) : liftClauseF 0 c = c := by
  induction c with
  | nil => rfl
  | cons l _ ih =>
      rcases l with ⟨v, s⟩
      exact congrArg₂ (· :: ·) (congrArg (fun k => ({ var := k, sign := s } : Lit n)) (Fin.ext rfl)) ih

private theorem liftCNFF_zero_eq {n : Nat} (F : CNF n) : liftCNFF 0 F ++ [] = F := by
  rw [List.append_nil]; induction F with
  | nil => rfl
  | cons c _ ih => exact congrArg₂ (· :: ·) (liftClauseF_zero_eq c) ih

private theorem oneNBP_cast_totalSize {n : Nat} {F₁ F₂ : CNF n} (h : F₁ = F₂)
    (P : OneNBPConjProof F₁) : (h ▸ P).totalSize = P.totalSize := by subst h; rfl

private theorem obddReorderConj_cast_totalSize {n : Nat} {F₁ F₂ : CNF n} (h : F₁ = F₂)
    (P : OBDDReorderConjProof F₁) : (h ▸ P).totalSize = P.totalSize := by subst h; rfl

private theorem exp_481_512_bound (t : Nat) : 9 * 2 ^ t * 481 ^ (12 * t + 48) ≤ 512 ^ (12 * t + 48) := by
  have h12 : 2 * 481 ^ 12 ≤ 512 ^ 12 := by decide
  have h12t : 2 ^ t * 481 ^ (12 * t) ≤ 512 ^ (12 * t) := by
    rw [Nat.pow_mul 481 12 t, Nat.pow_mul 512 12 t, ← Nat.mul_pow]; exact Nat.pow_le_pow_left h12 t
  have h4 : 16 * 481 ^ 48 ≤ 512 ^ 48 := by simpa only [← Nat.pow_mul, Nat.mul_pow] using Nat.pow_le_pow_left h12 4
  calc 9 * 2 ^ t * 481 ^ (12 * t + 48) = (2 ^ t * 481 ^ (12 * t)) * (9 * 481 ^ 48) := by rw [Nat.pow_add]; ring
    _ ≤ (2 ^ t * 481 ^ (12 * t)) * (16 * 481 ^ 48) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ 512 ^ (12 * t) * 512 ^ 48 := Nat.mul_le_mul h12t h4
    _ = 512 ^ (12 * t + 48) := (Nat.pow_add 512 (12 * t) 48).symm

/-- **Unconditional `2 ^ Ω(n)` Lower Bound for `1-NBP(∧)` + Arbitrary Extension Axioms
(`oneNBPConj_expander_tseitin_ext_exp_lb`):** Every `1-NBP(∧)` refutation `P` of
`tseitinCNF (simpleGraphToTseitin (explicitMixExpanderGraph n)) charge` augmented with **any**
satisfiable extension axioms `Ext` satisfies `2 ^ (n / 64000000) ≤ P.totalSize`. -/
theorem oneNBPConj_expander_tseitin_ext_exp_lb {n m : Nat} (charge : Fin n → Bool)
    (hodd : totalCharge (simpleGraphToTseitin (explicitMixExpanderGraph n)) charge = true)
    {Ext : CNF ((simpleGraphToTseitin (explicitMixExpanderGraph n)).numE + m)}
    (hext : ExtensionSatisfiable (simpleGraphToTseitin (explicitMixExpanderGraph n)).numE m Ext)
    (P : OneNBPConjProof (liftCNFF m (tseitinCNF (simpleGraphToTseitin (explicitMixExpanderGraph n)) charge) ++ Ext)) :
    2 ^ (n / 64000000) ≤ P.totalSize := by
  have hpos_sz : 1 ≤ P.totalSize := by
    have hs : 1 ≤ (P.steps.getLast P.nonempty).prog.size := by rw [P.last_false, OneNBP.size_falseConst]
    exact hs.trans (foldl_add_mem_le (fun s : OneNBPConjStep _ => s.prog.size)
      P.steps _ 0 (List.getLast_mem P.nonempty))
  by_cases hn_big : n < 64000000
  · rw [Nat.div_eq_of_lt hn_big, Nat.pow_zero]; exact hpos_sz
  · have hn64 : 64000000 ≤ n := Nat.le_of_not_lt hn_big
    have hn144 : 144 ≤ n := by omega
    let H := explicitMixExpanderGraph n; let G := simpleGraphToTseitin H
    obtain ⟨kStar, hk, v₀, hS_sub, hv₀, _, _, hU_bd⟩ := extract_balanced_step hn144 charge hodd hext P
    let S := (oneNBPExtFClauses (tseitinCNF G charge) [] P.steps).getD kStar []
    let N := (P.steps[kStar]).prog
    have hN_le : N.size ≤ P.totalSize := foldl_add_mem_le (fun s : OneNBPConjStep _ => s.prog.size)
      P.steps (P.steps[kStar]) 0 (List.getElem_mem hk)
    obtain ⟨_, hcs_k, _⟩ := oneNBPExtFClauses_spec hext P; obtain ⟨_, hwf, hsound, hcomp⟩ := hcs_k kStar hk
    let U : Finset (Fin n) := (Finset.univ.filter fun u : Fin n => 2 ^ 286 ≤ 16 * badScaled G charge S u).erase v₀
    have hU_bd' : 11 * n < 27 * (U.card + 1) := hU_bd
    have hv0_nin : v₀ ∉ U := Finset.notMem_erase v₀ _
    have hU2 : 2 ≤ U.card := by omega
    let K := U.card / 2
    have hmin_H := explicitMixExpanderGraph_minDeg_ge_30 n hn144
    have hmax_H := explicitMixExpanderGraph_deg_le_286 n hn144
    have hmin_G : ∀ v : Fin G.numV, 30 ≤ (incEdges G v).length := fun v =>
      (simpleGraphToTseitin_incEdges_length' H v).symm ▸ hmin_H v
    have hmax_G : ∀ v : Fin G.numV, (incEdges G v).length ≤ 286 := fun v =>
      (simpleGraphToTseitin_incEdges_length' H v).symm ▸ hmax_H v
    have hconn1 : ∀ v u₁ u₂ : Fin G.numV, u₁ ≠ v → u₂ ≠ v → Nonempty (WalkAvoid G {v} u₁ u₂) := by
      change ∀ v u₁ u₂ : Fin n, u₁ ≠ v → u₂ ≠ v → Nonempty (WalkAvoid G ({v} : Finset (Fin n)) u₁ u₂)
      exact fun v u₁ u₂ hu₁ hu₂ => exists_walkAvoid_of_reachIn {v} (explicitMixExpanderGraph_subgraph_connected
        n hn144 {v}
        (fun a ha b hb hne => by simp only [Finset.mem_singleton] at ha hb; exact absurd (ha.trans hb.symm) hne)
        (by rw [Finset.card_singleton]; omega) u₁ u₂ (Finset.notMem_singleton.mpr hu₁)
        (Finset.notMem_singleton.mpr hu₂))
    obtain ⟨hW0_pos, h9W⟩ := nine_mul_stepSatDefectSet_ge G (by change 2 ≤ n; omega)
      hmin_G hmax_G hconn1 charge hodd v₀ S hS_sub hv₀
    let W0 := tseitinDefectSet G charge v₀; let W := stepSatDefectSet G charge S v₀
    have hy_ex : ∀ a, a ∈ W → ∃ y : Assignment m, evalOneNBP N (appendAssign a y) = true := fun a ha =>
      hcomp a (Finset.mem_filter.mp ha).2
    let yOf (a : Assignment G.numE) : Assignment m :=
      if ha : a ∈ W then Classical.choose (hy_ex a ha) else fun _ => false
    have hacc_N : ∀ a, a ∈ W → evalOneNBP N (appendAssign a (yOf a)) = true := fun a ha => by
      dsimp only [yOf]; split_ifs; exact Classical.choose_spec (hy_ex a ha)
    let qsOf (a : Assignment G.numE) (ha : a ∈ W) : List (Fin (G.numE + m)) :=
      Classical.choose (extractAcceptingTrace hwf (appendAssign a (yOf a)) (hacc_N a ha))
    let trOf (a : Assignment G.numE) (ha : a ∈ W) : OneNBPTrace N N.root (qsOf a ha) :=
      Classical.choose (Classical.choose_spec (extractAcceptingTrace hwf (appendAssign a (yOf a)) (hacc_N a ha)))
    have htr_acc (a : Assignment G.numE) (ha : a ∈ W) : (trOf a ha).accepts (appendAssign a (yOf a)) = true :=
      Classical.choose_spec (Classical.choose_spec (extractAcceptingTrace hwf (appendAssign a (yOf a)) (hacc_N a ha)))
    have htouch_sub : ∀ a (ha : a ∈ W), U ⊆ touchedVerts m G U (qsOf a ha) := fun a ha u hu => by
      have hbu : 2 ^ 286 ≤ 16 * badScaled G charge S u := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu)).2
      have hbw_ne : badWords G charge S u ≠ [] := fun hemp => by
        dsimp only [badScaled] at hbu; rw [hemp] at hbu
        simp only [List.length_nil, Nat.zero_mul, Nat.mul_zero] at hbu; exact absurd hbu (by omega)
      obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ hbw_ne; obtain ⟨_, hw_f⟩ := List.mem_filter.mp hw
      have hvc_f : CNF.eval (vertexClauses G charge S u) (wordToIncAux (incEdges G u) w) = false :=
        Bool.eq_false_iff.mpr fun h => by rw [h] at hw_f; simp at hw_f
      let B : Finset (Fin G.numE) := Finset.univ.filter fun e => e ∈ incEdges G u
      let a' : Assignment G.numE := fun e => if e ∈ B then wordToIncAux (incEdges G u) w e else a e
      have ha'_false : S.eval a' = false := by
        have hvc' : CNF.eval (vertexClauses G charge S u) a' = false := by
          rw [← hvc_f]; apply Bool.eq_iff_iff.mpr; simp only [CNF.eval, List.all_eq_true]
          have hcl : ∀ c ∈ vertexClauses G charge S u,
              Clause.eval c a' = Clause.eval c (wordToIncAux (incEdges G u) w) := fun c hc => by
            have hsub := parityClausesAux_vars_subset (incEdges G u) (charge u) c
              (decide_eq_true_eq.mp (List.mem_filter.mp hc).2)
            clear * - hsub; induction c with
            | nil => rfl
            | cons l ls ih =>
                rw [Clause.eval_cons, Clause.eval_cons, ih fun z hz => hsub z (List.mem_cons_of_mem _ hz)]
                congr 1; dsimp only [Lit.eval, a']
                rw [ite_eq_left_iff.mpr fun hc =>
                  absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub l List.mem_cons_self⟩) hc]
          exact ⟨fun h c hc => hcl c hc ▸ h c hc, fun h c hc => (hcl c hc).symm ▸ h c hc⟩
        apply Bool.eq_false_iff.mpr; intro hS
        have hsat_v := (CNF.eval_eq_true_iff (vertexClauses G charge S u) a').mpr fun c hc =>
          (CNF.eval_eq_true_iff S a').mp hS c (List.mem_filter.mp hc).1
        rw [hsat_v] at hvc'; cases hvc'
      obtain ⟨e, heB, heq⟩ := oneNBP_extension_must_query_block (B := B) (x' := a')
        hwf hsound (trOf a ha) (htr_acc a ha)
        (fun e he => by dsimp [a']; rw [ite_eq_right_iff.mpr fun hc => absurd hc he]) ha'_false
      exact Finset.mem_filter.mpr ⟨hu, e, (Finset.mem_filter.mp heB).2, heq⟩
    have htouch : ∀ a (ha : a ∈ W), K ≤ (∅ ∪ touchedVerts m G U (qsOf a ha)).card := fun a ha => by
      rw [Finset.empty_union]; exact (Nat.div_le_self _ _).trans (Finset.card_le_card (htouch_sub a ha))
    let splitOf (a : Assignment G.numE) (ha : a ∈ W) :=
      splitTraceByTouched G U (trOf a ha) ∅ K (by simp; omega) (htouch a ha)
    let Wp (a : Assignment G.numE) : Prop := a ∈ W
    let midOf (a : Assignment G.numE) (ha : Wp a) : Nat := (splitOf a ha).1
    let qs1Of (a : Assignment G.numE) (ha : Wp a) := (splitOf a ha).2.1
    let qs2Of (a : Assignment G.numE) (ha : Wp a) := (splitOf a ha).2.2.1
    let preOf (a : Assignment G.numE) (ha : Wp a) := (splitOf a ha).2.2.2.1
    let sufOf (a : Assignment G.numE) (ha : Wp a) := (splitOf a ha).2.2.2.2.1
    have hpre_acc : ∀ a (ha : Wp a), (preOf a ha).accepts (appendAssign a (yOf a)) = true := fun a ha =>
      ((splitOf a ha).2.2.2.2.2.down.2.2.2.2 _ (htr_acc a ha)).1
    have hsuf_acc : ∀ a (ha : Wp a), (sufOf a ha).accepts (appendAssign a (yOf a)) = true := fun a ha =>
      ((splitOf a ha).2.2.2.2.2.down.2.2.2.2 _ (htr_acc a ha)).2
    have hN_pos : 0 < N.nodes.length := by dsimp only [N]; exact Nat.zero_lt_of_lt (wellFormedOneNBP_iff.mp hwf).1
    have : Nonempty (Fin N.nodes.length) := ⟨⟨0, hN_pos⟩⟩
    let bucket (mid : Fin N.nodes.length) : Finset (Assignment G.numE) :=
      W.filter fun a => ∃ ha : Wp a, midOf a ha = mid.val
    obtain ⟨midStar, _, hmax_mid⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin N.nodes.length)).Nonempty) (fun m => (bucket m).card)
    let P_mid := bucket midStar
    have hW_pig : W.card ≤ N.nodes.length * P_mid.card := by
      have hsub : W ⊆ Finset.univ.biUnion bucket := fun a ha => Finset.mem_biUnion.mpr
        ⟨⟨midOf a ha, (splitOf a ha).2.2.2.2.2.down.2.2.2.1⟩, Finset.mem_univ _, Finset.mem_filter.mpr ⟨ha, ha, rfl⟩⟩
      calc W.card ≤ ∑ m : Fin N.nodes.length, (bucket m).card := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ ≤ ∑ _ : Fin N.nodes.length, P_mid.card := Finset.sum_le_sum fun m _ =>
            (Finset.le_sup' (fun m => (bucket m).card) (Finset.mem_univ m)).trans_eq hmax_mid
        _ = N.nodes.length * P_mid.card := by simp [Finset.card_univ]
    have hP_pos : 0 < P_mid.card := by
      by_contra h0; have h0' : P_mid.card = 0 := by omega
      rw [h0', Nat.mul_zero] at hW_pig; dsimp only [W] at hW_pig; omega
    obtain ⟨a₀, ha₀_m⟩ := Finset.card_pos.mp hP_pos
    obtain ⟨L, hL1, hL2, hrect⟩ := oneNBP_extension_rectangle_cover hwf hsound yOf midOf qs1Of qs2Of preOf sufOf
      hpre_acc hsuf_acc midStar.val
    classical
    let B_U : Finset (Fin n) := U.filter fun u : Fin n => (∃ e ∈ incEdges G u, e ∈ L) ∧ (∃ e ∈ incEdges G u, e ∉ L)
    let S₁ : Finset (Fin n) := U.filter fun u : Fin n => u ∉ B_U ∧ (∃ e ∈ incEdges G u, e ∈ L)
    let S₂ : Finset (Fin n) := U.filter fun u : Fin n => u ∉ B_U ∧ (∃ e ∈ incEdges G u, e ∉ L)
    obtain ⟨ha₀_W, ha₀_p, ha₀_mid⟩ := Finset.mem_filter.mp ha₀_m
    have hS1_le : S₁.card ≤ U.card / 2 + 1 := by
      let U1 : Finset (Fin n) := touchedVerts m G U (qs1Of a₀ ha₀_p)
      have hsub1 : S₁ ⊆ U1 := fun u hu => by
        obtain ⟨huU, huB, e₁, he₁, he₁L⟩ := Finset.mem_filter.mp hu
        have hallL : ∀ e ∈ incEdges G u, e ∈ L := fun e he => by
          by_contra hnL; exact huB (Finset.mem_filter.mpr ⟨huU, ⟨e₁, he₁, he₁L⟩, ⟨e, he, hnL⟩⟩)
        obtain ⟨_, e, he, heq⟩ := Finset.mem_filter.mp (htouch_sub a₀ ha₀_W huU)
        rw [(splitOf a₀ ha₀_p).2.2.2.2.2.down.1, List.mem_append] at heq
        rcases heq with hm1 | hm2
        · exact Finset.mem_filter.mpr ⟨huU, e, he, hm1⟩
        · exact absurd (hallL e he) (hL2 a₀ ha₀_p ha₀_mid e hm2)
      exact (Finset.card_le_card hsub1).trans (by
        have := (splitOf a₀ ha₀_p).2.2.2.2.2.down.2.2.1; rw [Finset.empty_union] at this; exact this)
    have hS2_le : S₂.card ≤ U.card / 2 + 1 := by
      let U1 : Finset (Fin n) := touchedVerts m G U (qs1Of a₀ ha₀_p)
      have hsub2 : S₂ ⊆ U \ U1 := fun u hu => by
        obtain ⟨huU, huB, e₂, he₂, he₂nL⟩ := Finset.mem_filter.mp hu
        refine Finset.mem_sdiff.mpr ⟨huU, fun hu1 => ?_⟩
        obtain ⟨_, e, he, hm1⟩ := Finset.mem_filter.mp hu1
        exact huB (Finset.mem_filter.mpr ⟨huU, ⟨e, he, hL1 a₀ ha₀_p ha₀_mid e hm1⟩, ⟨e₂, he₂, he₂nL⟩⟩)
      have hU1_ge : U.card / 2 ≤ U1.card := by
        have := (splitOf a₀ ha₀_p).2.2.2.2.2.down.2.1; rw [Finset.empty_union] at this; exact this
      have hU1_sub : U1 ⊆ U := Finset.filter_subset _ _
      exact (Finset.card_le_card hsub2).trans (by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hU1_sub]; omega)
    have hU_cov : U ⊆ S₁ ∪ S₂ ∪ B_U := fun u hu => by
      by_cases hB : u ∈ B_U
      · exact Finset.mem_union_right _ hB
      · have hpos_e : 0 < (incEdges G u).length := by have := hmin_G u; omega
        obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hpos_e)
        by_cases heL : e ∈ L
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hu, hB, e, he, heL⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hu, hB, e, he, heL⟩))
    have hS_disj : ∀ u ∈ S₁.toList, u ∉ S₂.toList := fun u h1 h2 => by
      rw [Finset.mem_toList] at h1 h2
      obtain ⟨huU, huB, e₁, he₁, he₁L⟩ := Finset.mem_filter.mp h1
      obtain ⟨_, _, e₂, he₂, he₂nL⟩ := Finset.mem_filter.mp h2
      exact huB (Finset.mem_filter.mpr ⟨huU, ⟨e₁, he₁, he₁L⟩, ⟨e₂, he₂, he₂nL⟩⟩)
    have hno_edge : ¬ (n / 12 ≤ S₁.card ∧ n / 12 ≤ S₂.card) := by
      rintro ⟨h1, h2⟩
      obtain ⟨u, hu1, v, hu2, hadj⟩ := (explicitMixExpanderGraph_expansion_and_mixing n hn144).2.2
        S₁.toList S₂.toList S₁.nodup_toList S₂.nodup_toList hS_disj
        (by rw [Finset.length_toList]; exact h1) (by rw [Finset.length_toList]; exact h2)
      rw [Finset.mem_toList] at hu1 hu2
      have huB := (Finset.mem_filter.mp hu1).2.1; have hvB := (Finset.mem_filter.mp hu2).2.1
      have hne : u ≠ v := fun h => by subst h; rw [H.irrefl] at hadj; cases hadj
      obtain ⟨e, hep⟩ : ∃ e : Fin G.numE, G.endpoints e = (u, v) ∨ G.endpoints e = (v, u) := by
        rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
        · obtain ⟨i, hi, hg⟩ := List.mem_iff_getElem.mp ((mix_mem_simpleGraphEdges H (u, v)).mpr ⟨hlt, hadj⟩)
          exact ⟨⟨i, hi⟩, Or.inl hg⟩
        · obtain ⟨i, hi, hg⟩ :=
            List.mem_iff_getElem.mp ((mix_mem_simpleGraphEdges H (v, u)).mpr ⟨hgt, H.symm _ _ ▸ hadj⟩)
          exact ⟨⟨i, hi⟩, Or.inr hg⟩
      have heu : e ∈ incEdges G u :=
        mix_mem_incEdges.mpr (hep.elim (fun h => Or.inl (congrArg Prod.fst h)) (fun h => Or.inr (congrArg Prod.snd h)))
      have hev : e ∈ incEdges G v :=
        mix_mem_incEdges.mpr (hep.elim (fun h => Or.inr (congrArg Prod.snd h)) (fun h => Or.inl (congrArg Prod.fst h)))
      by_cases heL : e ∈ L
      · obtain ⟨hvU, _, e₂, he₂, he₂nL⟩ := Finset.mem_filter.mp hu2
        exact hvB (Finset.mem_filter.mpr ⟨hvU, ⟨e, hev, heL⟩, ⟨e₂, he₂, he₂nL⟩⟩)
      · obtain ⟨huU, _, e₁, he₁, he₁L⟩ := Finset.mem_filter.mp hu1
        exact huB (Finset.mem_filter.mpr ⟨huU, ⟨e₁, he₁, he₁L⟩, ⟨e, heu, heL⟩⟩)
    have hU_sum : U.card ≤ S₁.card + S₂.card + B_U.card :=
      (Finset.card_le_card hU_cov).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    let I_all := greedyTwoHopIS H B_U.toList ∅
    have hI_all_spec := greedyTwoHopIS_spec (H := H) B_U B_U.toList ∅ (fun _ h => by cases h)
      (fun _ h => Finset.mem_toList.mp h) (fun _ h => by cases h)
    have hB_le : B_U.card ≤ 82083 * I_all.card := by
      have hsubB : B_U ⊆ I_all.biUnion (ball2 H) := fun u hu => hI_all_spec.2.2.2 u (Finset.mem_toList.mpr hu)
      calc B_U.card ≤ (I_all.biUnion (ball2 H)).card := Finset.card_le_card hsubB
        _ ≤ ∑ u ∈ I_all, (ball2 H u).card := Finset.card_biUnion_le
        _ ≤ ∑ _ ∈ I_all, 82083 := Finset.sum_le_sum fun u _ => ball2_card_le hmax_H u
        _ = 82083 * I_all.card := by simp [Nat.mul_comm]
    let t := n / 64000000; let K0 := 12 * t + 48
    have hK0_le_Iall : K0 ≤ I_all.card := by
      have hBU_ge : 13 * n - 400 ≤ 108 * B_U.card := by
        have h27 : 22 * n ≤ 54 * U.card + 54 := by omega
        by_cases h1 : S₁.card < n / 12
        · have h1m : 108 * S₁.card ≤ 9 * n := by omega
          omega
        · have h2 : S₂.card < n / 12 := by by_contra hc; exact hno_edge ⟨Nat.le_of_not_lt h1, Nat.le_of_not_lt hc⟩
          have h2m : 108 * S₂.card ≤ 9 * n := by omega
          omega
      dsimp only [K0, t]; omega
    have hK0_n4 : K0 ≤ n / 4 := by dsimp only [K0, t]; omega
    let J := I_all.toList.take K0; let I := J.toFinset
    have hJ_len : J.length = K0 := by
      dsimp [J]; rw [List.length_take, Finset.length_toList]; exact Nat.min_eq_left hK0_le_Iall
    have hJ_nd : J.Nodup := (List.take_sublist _ _).nodup I_all.nodup_toList
    have hI_card : I.card = K0 := (List.toFinset_card_of_nodup hJ_nd).trans hJ_len
    have hJI_all : ∀ u ∈ J, u ∈ I_all := fun u hu => Finset.mem_toList.mp (List.mem_of_mem_take hu)
    have hI_sub : I ⊆ I_all := fun u hu => hJI_all u (List.mem_toFinset.mp hu)
    have hI_2hop : TwoHopIS H I := fun a ha b hb hne => hI_all_spec.2.1 a (hI_sub ha) b (hI_sub hb) hne
    have hI_U : ∀ u ∈ I, u ∈ U := fun u hu => (Finset.mem_filter.mp (hI_all_spec.1 u (hI_sub hu))).1
    have hv0_I : v₀ ∉ I := fun h => hv0_nin (hI_U v₀ h)
    have hLR : ∀ u ∈ I, (∃ e ∈ incEdges G u, e ∈ L) ∧ (∃ e ∈ incEdges G u, e ∉ L) := fun u hu =>
      (Finset.mem_filter.mp (hI_all_spec.1 u (hI_sub hu))).2
    have hU_cond : ∀ u ∈ I, 1 ≤ (incEdges G u).length ∧ (incEdges G u).length ≤ 286 ∧
        2 ^ 286 ≤ 16 * badScaled G charge S u := fun u hu =>
      ⟨by have := hmin_G u; omega, hmax_G u, (Finset.mem_filter.mp (Finset.mem_of_mem_erase (hI_U u hu))).2⟩
    have hNoInt : ∀ u ∈ I, ∀ e ∈ incEdges G u, graphOtherEnd G e u ∉ I := fun u hu e he hw => by
      have hns : (G.endpoints e).1 ≠ (G.endpoints e).2 := fun heq =>
        Nat.ne_of_lt (simpleGraphToTseitin_edge_adj H e).1 (congrArg Fin.val heq)
      obtain ⟨hne, hep⟩ := graphOtherEnd_spec hns he
      have he_adj := (simpleGraphToTseitin_edge_adj H e).2
      have hadj : H.adj u (graphOtherEnd G e u) = true := by
        rcases hep with h | h
        · have h1 : (simpleGraphToTseitin H).endpoints e = (u, graphOtherEnd G e u) := h; simpa only [h1] using he_adj
        · let w : Fin n := graphOtherEnd G e u
          have h1 : (simpleGraphToTseitin H).endpoints e = (w, u) := h
          exact (H.symm u w).trans (by simpa only [h1] using he_adj)
      rw [(hI_2hop u hu (graphOtherEnd G e u) hw hne.symm).1] at hadj; cases hadj
    have hDisj : ∀ u ∈ I, ∀ u' ∈ I, u ≠ u' → ∀ e ∈ incEdges G u, e ∉ incEdges G u' := fun u hu u' hu' hne e he =>
      simpleGraphToTseitin_incEdges_disj hne (hI_2hop u hu u' hu' hne).1 e he
    have hWalk : ∀ w : Fin G.numV, w ∉ I → Nonempty (WalkAvoid G I v₀ w) := fun w hw =>
      exists_walkAvoid_of_reachIn I
        (explicitMixExpanderGraph_subgraph_connected n hn144 I hI_2hop (hI_card ▸ hK0_n4) v₀ w hv0_I hw)
    have hfam := fubini_rect_amgm_bound G charge v₀ S L P_mid
      (fun a ha => (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1)
      (fun a₁ ha₁ a₂ ha₂ => by
        obtain ⟨_, ha₁p, hm₁⟩ := Finset.mem_filter.mp ha₁; obtain ⟨_, ha₂p, hm₂⟩ := Finset.mem_filter.mp ha₂
        exact hrect a₁ ha₁p a₂ ha₂p hm₁ hm₂)
      I v₀ hv0_I (fun e heq => Nat.ne_of_lt (simpleGraphToTseitin_edge_adj H e).1 (congrArg Fin.val heq))
      hNoInt hDisj hWalk hLR hU_cond J hJ_nd (fun u hu => List.mem_toFinset.mpr hu)
    have hJ_lenG : @List.length (Fin G.numV) J = K0 := hJ_len
    rw [hJ_lenG] at hfam
    let mP : Nat := P_mid.card; let nW0 : Nat := W0.card; let nW : Nat := W.card; let szP : Nat := P.totalSize
    have hprod : 2 ^ t * (512 ^ K0 * mP) ≤ 512 ^ K0 * szP * mP := calc
      _ ≤ 2 ^ t * (481 ^ K0 * nW0) := Nat.mul_le_mul_left _ hfam
      _ ≤ 2 ^ t * (481 ^ K0 * (9 * nW)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h9W)
      _ ≤ 2 ^ t * (481 ^ K0 * (9 * (N.nodes.length * mP))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 9 hW_pig))
      _ ≤ 2 ^ t * (481 ^ K0 * (9 * (szP * mP))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 9 (Nat.mul_le_mul_right _ hN_le)))
      _ = (9 * 2 ^ t * 481 ^ K0) * szP * mP := by ring
      _ ≤ 512 ^ K0 * szP * mP := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (exp_481_512_bound t))
    exact Nat.le_of_mul_le_mul_right (Nat.le_of_mul_le_mul_left (by
      calc 512 ^ K0 * (2 ^ t * mP) = 2 ^ t * (512 ^ K0 * mP) := by ring
        _ ≤ 512 ^ K0 * szP * mP := hprod
        _ = 512 ^ K0 * (szP * mP) := by ring) (Nat.pow_pos (by decide))) hP_pos

/-- **Extension-Free Corollary (`1-NBP(∧)`):** `2 ^ (n / 64000000) ≤ P.totalSize`. -/
theorem oneNBPConj_expander_tseitin_exp_lb {n : Nat} (charge : Fin n → Bool)
    (hodd : totalCharge (simpleGraphToTseitin (explicitMixExpanderGraph n)) charge = true)
    (P : OneNBPConjProof (tseitinCNF (simpleGraphToTseitin (explicitMixExpanderGraph n)) charge)) :
    2 ^ (n / 64000000) ≤ P.totalSize := by
  have heq := liftCNFF_zero_eq (tseitinCNF (simpleGraphToTseitin (explicitMixExpanderGraph n)) charge)
  exact (oneNBPConj_expander_tseitin_ext_exp_lb (m := 0) charge hodd (Ext := [])
    (fun _ => ⟨fun _ => false, rfl⟩) (heq.symm ▸ P)).trans_eq (oneNBP_cast_totalSize heq.symm P)

/-- **Deterministic `1-BP(∧)` Corollary:** `2 ^ (n / 64000000) ≤ P.totalSize`. -/
theorem oneBPConj_expander_tseitin_exp_lb {n : Nat} (charge : Fin n → Bool)
    (hodd : totalCharge (simpleGraphToTseitin (explicitMixExpanderGraph n)) charge = true)
    (P : OneBPConjProof (tseitinCNF (simpleGraphToTseitin (explicitMixExpanderGraph n)) charge)) :
    2 ^ (n / 64000000) ≤ P.totalSize := (oneNBPConj_expander_tseitin_exp_lb charge hodd P.proof).trans_eq rfl

/-- **Dynamic `OBDD(∧, reorder)` + Extension Corollary:** `2 ^ (n / 64000000) ≤ P.totalSize` for any `Ext`. -/
theorem obddReorderConj_expander_tseitin_ext_exp_lb {n m : Nat} (charge : Fin n → Bool)
    (hodd : totalCharge (simpleGraphToTseitin (explicitMixExpanderGraph n)) charge = true)
    {Ext : CNF ((simpleGraphToTseitin (explicitMixExpanderGraph n)).numE + m)}
    (hext : ExtensionSatisfiable (simpleGraphToTseitin (explicitMixExpanderGraph n)).numE m Ext)
    (P : OBDDReorderConjProof
      (liftCNFF m (tseitinCNF (simpleGraphToTseitin (explicitMixExpanderGraph n)) charge) ++ Ext)) :
    2 ^ (n / 64000000) ≤ P.totalSize :=
  (oneNBPConj_expander_tseitin_ext_exp_lb charge hodd hext
    (obddReorderConj_embeds_in_oneBPConj P).proof).trans_eq (obddReorderConj_embeds_in_oneBPConj_size P).1

/-- **Dynamic `OBDD(∧, reorder)` Corollary:** `2 ^ (n / 64000000) ≤ P.totalSize`. -/
theorem obddReorderConj_expander_tseitin_exp_lb {n : Nat} (charge : Fin n → Bool)
    (hodd : totalCharge (simpleGraphToTseitin (explicitMixExpanderGraph n)) charge = true)
    (P : OBDDReorderConjProof (tseitinCNF (simpleGraphToTseitin (explicitMixExpanderGraph n)) charge)) :
    2 ^ (n / 64000000) ≤ P.totalSize := by
  have heq := liftCNFF_zero_eq (tseitinCNF (simpleGraphToTseitin (explicitMixExpanderGraph n)) charge)
  exact (obddReorderConj_expander_tseitin_ext_exp_lb (m := 0) charge hodd (Ext := [])
    (fun _ => ⟨fun _ => false, rfl⟩) (heq.symm ▸ P)).trans_eq (obddReorderConj_cast_totalSize heq.symm P)

/-- **Fixed-Order Exact `OBDD(∧)` Corollary:** `2 ^ (n / 64000000) ≤ P.totalSize`. -/
theorem obddConjExact_expander_tseitin_exp_lb {n : Nat} (charge : Fin n → Bool)
    (hodd : totalCharge (simpleGraphToTseitin (explicitMixExpanderGraph n)) charge = true)
    (π : Equiv.Perm (Fin (simpleGraphToTseitin (explicitMixExpanderGraph n)).numE))
    (P : OBDDConjExactProof π (tseitinCNF (simpleGraphToTseitin (explicitMixExpanderGraph n)) charge)) :
    2 ^ (n / 64000000) ≤ P.totalSize :=
  (obddReorderConj_expander_tseitin_exp_lb charge hodd (obddConjExact_embeds_in_obddReorderConj P)).trans_eq
    (obddConjExact_embeds_in_obddReorderConj_size P).1

end PNP.OBDDReorderExpanderTseitinLB
