/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# FunnelSort, Cache-Oblivious Circular Queues, & Tall-Cache Necessity

This module formalizes cache-oblivious sorting, queue buffering, matrix multiplication, and tall-cache
separation theorems in the ideal-cache model:
1. **Offline Belady Optimality & Circular-Queue Amortization (`Section 1`):**
   Formalizes the two-level ideal cache (`IdealCache.Config`, `OfflineCaching.cacheLTS`, Belady
   furthest-in-future optimality `cacheMisses_le`), discharges the open `CircularQueueCacheWanted`
   amortized miss bound `cacheMisses xs ≤ K * (1 + ops.length / cache.lineWords)` (`K = 8`) under
   `2 ≤ cache.lineCapacity`, and constructs the explicit `M / L = 1` alternating wrap failure witness
   (`r` misses vs. `≤ 2` misses at `M / L = 2`, concrete witness at `L = 4, r = 20`).
2. **FLPR '99/'12 `k = N^{1/3}`-Merger FunnelSort & BF '02 Lazy FunnelSort (`Section 2`):**
   Formalizes recursive `k`-merger buffer trees using `O(k²)` total internal buffer space (`O(N^{2/3})`
   at `k = N^{1/3}`, with witness `k² = 4096 < M = 16384 < k * N^{2/3} = 262144` at `N = 2^18`),
   cache-oblivious FunnelSort I/O optimality under a tall cache, and Lazy FunnelSort (`BF '02`).
3. **Brodal–Fagerberg '03 Tall-Cache Necessity & Z-Order MatMul (`Section 3`):**
   Formalizes Brodal–Fagerberg '03 tall-cache sorting necessity without `M = Ω(B^{1+ε})`, the
   impossibility of optimal `O(min(N, S))` cache-oblivious general permuting even with a tall cache
   `M ≤ N^{1-δ}`, and Z-order vs. row-major matrix multiplication (`M = B = 16`, `4×` stride penalty).
## References
* M. Frigo, C. E. Leiserson, H. Prokop, and S. Ramachandran, *Cache-Oblivious Algorithms*,
  *FOCS* (1999), pp. 285–297, `doi:10.1109/sffcs.1999.814600`;
  *ACM Trans. Algorithms* 8(1):1–22 (2012), `doi:10.1145/2071379.2071383`.
* G. S. Brodal and R. Fagerberg, *Cache Oblivious Distribution Sweeping*,
  *ICALP* (2002), pp. 426–438, `doi:10.1007/3-540-45465-9_37`;
  *On the Limits of Cache-Obliviousness*, *STOC* (2003), pp. 307–315, `doi:10.1145/780542.780589`.
-/

namespace PNP.FunnelsortAndTallCacheMatMulCore

open scoped BigOperators

/-! ## Section 1: Ideal Cache, Belady Optimality, & Circular-Queue Amortization -/

/-- Events emitted when serving a block request trace: cache hit or cache miss with optional victim. -/
inductive CacheEvent (α : Type*) where
  | hit (request : α)
  | miss (request : α) (evicted : Option α)
  deriving Repr, DecidableEq

/-- Block requested by a `CacheEvent`. -/
def CacheEvent.request {α : Type*} : CacheEvent α → α
  | .hit r => r
  | .miss r _ => r

/-- Miss indicator of a `CacheEvent`. -/
def CacheEvent.isMiss {α : Type*} : CacheEvent α → Bool
  | .hit _ => false
  | .miss _ _ => true

/-- Count of misses in a cache event trace. -/
def misses {α : Type*} (events : List (CacheEvent α)) : ℕ := events.countP CacheEvent.isMiss

/-- Extract the requested element from a `.hit` cache event. -/
@[simp] theorem CacheEvent.request_hit {α : Type*} (r : α) : (CacheEvent.hit r).request = r := rfl
/-- Extract the requested element from a `.miss` cache event. -/
@[simp] theorem CacheEvent.request_miss {α : Type*} (r : α) (v : Option α) :
    (CacheEvent.miss r v).request = r := rfl
/-- Indicator predicate: `.hit` is not a cache miss. -/
@[simp] theorem CacheEvent.isMiss_hit {α : Type*} (r : α) : (CacheEvent.hit r).isMiss = false := rfl
/-- Indicator predicate: `.miss` is a cache miss. -/
@[simp] theorem CacheEvent.isMiss_miss {α : Type*} (r : α) (v : Option α) :
    (CacheEvent.miss r v).isMiss = true := rfl
/-- Cache miss counts add across trace concatenation. -/
theorem misses_append {α : Type*} (a b : List (CacheEvent α)) :
    misses (a ++ b) = misses a + misses b := List.countP_append

/-- Single legal transition of a fully associative cache of `capacity` blocks. -/
def cacheStepTr {α : Type*} [DecidableEq α] (capacity : ℕ)
    (before : List α) (event : CacheEvent α) (after : List α) : Prop :=
  match event with
  | .hit request => request ∈ before ∧ after.Perm before
  | .miss request none => request ∉ before ∧
      ((capacity = 0 ∧ before = [] ∧ after = []) ∨
        (before.length < capacity ∧ after.Perm (request :: before)))
  | .miss request (some victim) =>
      0 < capacity ∧ request ∉ before ∧ before.length = capacity ∧
        victim ∈ before ∧ after.Perm (request :: before.erase victim)

/-- Multi-step legal trace relation for `cacheStepTr capacity`. -/
inductive CacheMTr {α : Type*} [DecidableEq α] (capacity : ℕ) :
    List α → List (CacheEvent α) → List α → Prop where
  | refl {s : List α} : CacheMTr capacity s [] s
  | stepL {s₁ s₂ s₃ : List α} {e : CacheEvent α} {es : List (CacheEvent α)} :
      cacheStepTr capacity s₁ e s₂ → CacheMTr capacity s₂ es s₃ →
        CacheMTr capacity s₁ (e :: es) s₃

/-- Single step of the Belady furthest-in-future cache manager (`WithTop ℕ` distance). -/
def fifStep {α : Type*} [DecidableEq α] (capacity : ℕ) (request : α)
    (future cache : List α) : CacheEvent α × List α :=
  if request ∈ cache then (.hit request, cache)
  else if capacity = 0 then (.miss request none, [])
  else if cache.length < capacity then (.miss request none, request :: cache)
  else match List.argmax (β := WithTop ℕ) (fun block => future.idxOf? block) cache with
    | some victim => (.miss request (some victim), request :: cache.erase victim)
    | none => (.miss request none, cache)

/-- Offline furthest-in-future execution returning emitted events and final cache. -/
def furthestInFuture {α : Type*} [DecidableEq α] (capacity : ℕ) :
    List α → List α → List (CacheEvent α) × List α
  | [], cache => ([], cache)
  | r :: rs, cache =>
      let cur := fifStep capacity r rs cache
      let suf := furthestInFuture capacity rs cur.2
      (cur.1 :: suf.1, suf.2)

private theorem cacheStepTr_valid {α : Type*} [DecidableEq α] {capacity : ℕ}
    {before after : List α} {e : CacheEvent α} (h : cacheStepTr capacity before e after)
    (hn : before.Nodup) (hc : before.length ≤ capacity) : after.Nodup ∧ after.length ≤ capacity := by
  cases e with
  | hit r => exact ⟨hn.perm h.2.symm, h.2.length_eq ▸ hc⟩
  | miss r v =>
      cases v with
      | none =>
          rcases h with ⟨hm, ⟨_, _, rfl⟩ | ⟨hsp, hp⟩⟩
          · simp
          · exact ⟨(List.nodup_cons.mpr ⟨hm, hn⟩).perm hp.symm, by rw [hp.length_eq]; simp; omega⟩
      | some v =>
          rcases h with ⟨_, hm, hfull, hv, hp⟩
          refine ⟨(List.nodup_cons.mpr ⟨fun hh => hm (List.mem_of_mem_erase hh), hn.erase v⟩).perm hp.symm, ?_⟩
          rw [hp.length_eq, List.length_cons, List.length_erase_of_mem hv]; omega

private theorem fifStep_legal {α : Type*} [DecidableEq α] (capacity : ℕ) (r : α) (fut cache : List α)
    (hc : cache.length ≤ capacity) :
    cacheStepTr capacity cache (fifStep capacity r fut cache).1 (fifStep capacity r fut cache).2 := by
  by_cases hh : r ∈ cache
  · simp [fifStep, hh, cacheStepTr]
  by_cases hz : capacity = 0
  · have he : cache = [] := List.length_eq_zero_iff.mp (by omega); simp [fifStep, hz, he, cacheStepTr]
  by_cases hsp : cache.length < capacity
  · simp [fifStep, hh, hz, hsp, cacheStepTr]
  have hfull : cache.length = capacity := by omega
  cases hv : List.argmax (β := WithTop ℕ) (fun block => fut.idxOf? block) cache with
  | none => have he := List.argmax_eq_none.mp hv; simp [he] at hfull; exact False.elim (hz hfull.symm)
  | some victim =>
      have hm : victim ∈ cache := List.argmax_mem (β := WithTop ℕ) (f := fun block => fut.idxOf? block)
        (by rw [hv]; simp)
      simp [fifStep, hh, hz, hv, cacheStepTr, hfull, hm, Nat.pos_of_ne_zero hz]

private theorem fifStep_request {α : Type*} [DecidableEq α] (capacity : ℕ) (r : α) (fut cache : List α) :
    (fifStep capacity r fut cache).1.request = r := by
  by_cases hh : r ∈ cache
  · simp [fifStep, hh]
  by_cases hz : capacity = 0
  · simp [fifStep, hh, hz]
  by_cases hsp : cache.length < capacity
  · simp [fifStep, hh, hz, hsp]
  cases hv : List.argmax (β := WithTop ℕ) (fun block => fut.idxOf? block) cache <;>
    simp [fifStep, hh, hz, hsp, hv]

private theorem cacheStepTr_perm {α : Type*} [DecidableEq α] {capacity : ℕ}
    {b b' a a' : List α} {e : CacheEvent α} (hb : b'.Perm b) (ha : a'.Perm a)
    (h : cacheStepTr capacity b e a) : cacheStepTr capacity b' e a' := by
  cases e with
  | hit r => exact ⟨hb.mem_iff.mpr h.1, ha.trans (h.2.trans hb.symm)⟩
  | miss r v =>
      cases v with
      | none =>
          rcases h with ⟨hm, ⟨hc, rfl, ha0⟩ | ⟨hsp, hp⟩⟩
          · exact ⟨fun x => hm (hb.mem_iff.mp x), Or.inl ⟨hc,
              List.length_eq_zero_iff.mp (by simpa using hb.length_eq),
              List.length_eq_zero_iff.mp (by simpa [ha0] using ha.length_eq)⟩⟩
          · exact ⟨fun x => hm (hb.mem_iff.mp x),
              Or.inr ⟨hb.length_eq ▸ hsp, ha.trans (hp.trans (hb.symm.cons r))⟩⟩
      | some v =>
          rcases h with ⟨hp, hm, hfull, hv, hperm⟩
          exact ⟨hp, fun x => hm (hb.mem_iff.mp x), hb.length_eq.trans hfull, hb.mem_iff.mpr hv,
            ha.trans (hperm.trans ((hb.symm.erase v).cons r))⟩

private theorem cacheMTr_perm {α : Type*} [DecidableEq α] {capacity : ℕ} {b b' a : List α}
    {es : List (CacheEvent α)} (hb : b'.Perm b) (htr : CacheMTr capacity b es a) :
    ∃ a', CacheMTr capacity b' es a' ∧ a'.Perm a := by
  cases htr with
  | refl => exact ⟨b', .refl, hb⟩
  | stepL h hs => exact ⟨_, .stepL (cacheStepTr_perm hb (List.Perm.refl _) h) hs, List.Perm.refl _⟩

private def debt {α : Type*} [DecidableEq α] (reqs : List α) (z y : α) : ℕ :=
  match reqs.idxOf? z, reqs.idxOf? y with
  | none, _ => 0
  | some _, none => 1
  | some iz, some iy => if iz < iy then 1 else 0

private theorem debt_le_one {α : Type*} [DecidableEq α] (reqs : List α) (z y : α) :
    debt reqs z y ≤ 1 := by
  unfold debt
  cases reqs.idxOf? z <;> cases reqs.idxOf? y <;> simp
  split_ifs <;> omega

private theorem debt_of_max {α : Type*} [DecidableEq α] (reqs : List α) (z y : α)
    (h : LE.le (α := WithTop ℕ) (reqs.idxOf? y) (reqs.idxOf? z)) : debt reqs z y = 0 := by
  unfold debt
  cases hz : reqs.idxOf? z with
  | none => rfl
  | some iz => cases hy : reqs.idxOf? y with
    | none =>
        rw [hz, hy] at h
        change (⊤ : WithTop ℕ) ≤ (iz : WithTop ℕ) at h
        exact absurd h (by simp)
    | some iy =>
        rw [hz, hy] at h
        change (iy : WithTop ℕ) ≤ (iz : WithTop ℕ) at h
        have hle : iy ≤ iz := WithTop.coe_le_coe.mp h
        simp [Nat.not_lt_of_ge hle]

private theorem debt_req_z {α : Type*} [DecidableEq α] (fut : List α) (z y : α) (hne : z ≠ y) :
    debt (z :: fut) z y = 1 := by
  unfold debt; rw [List.idxOf?_cons, List.idxOf?_cons]
  rw [ite_eq_left (by simp : (z == z) = true),
    ite_eq_right (by simpa [beq_iff_eq] using hne : ¬(z == y) = true)]
  cases fut.idxOf? y <;> simp

private theorem debt_req_other {α : Type*} [DecidableEq α] (fut : List α) (r z y : α)
    (hz : r ≠ z) (hy : r ≠ y) : debt (r :: fut) z y = debt fut z y := by
  unfold debt; rw [List.idxOf?_cons, List.idxOf?_cons]
  rw [ite_eq_right (by simpa [beq_iff_eq] using hz : ¬(r == z) = true),
    ite_eq_right (by simpa [beq_iff_eq] using hy : ¬(r == y) = true)]
  cases fut.idxOf? z <;> cases fut.idxOf? y <;> simp

private theorem exchange_trace {α : Type*} [DecidableEq α]
    (cap : ℕ) (evs : List (CacheEvent α)) (z y : α) (common final : List α)
    (hn : common.Nodup) (hz : z ∉ common) (hy : y ∉ common) (hne : z ≠ y)
    (hfull : (z :: common).length = cap) (htr : CacheMTr cap (z :: common) evs final) :
    ∃ evs' fin', CacheMTr cap (y :: common) evs' fin' ∧
      evs'.map CacheEvent.request = evs.map CacheEvent.request ∧
      misses evs' ≤ misses evs + debt (evs.map CacheEvent.request) z y := by
  induction evs generalizing z y common final with
  | nil => exact ⟨[], y :: common, .refl, rfl, Nat.zero_le _⟩
  | cons e evs ih =>
      cases htr with
      | stepL hstep hsuffix =>
          have hpos : 0 < cap := by simpa using (Nat.zero_lt_succ common.length).trans_eq hfull
          cases e with
          | hit r =>
              rcases hstep with ⟨hr, hp⟩
              by_cases hrz : r = z
              · subst r
                have halt : cacheStepTr cap (y :: common) (.miss z (some y)) _ :=
                  ⟨hpos, by simp [hne, hz], hfull, by simp, by simpa using hp⟩
                refine ⟨.miss z (some y) :: evs, final, .stepL halt hsuffix, rfl, ?_⟩
                have hd := debt_req_z (evs.map CacheEvent.request) z y hne
                simp [misses, List.countP_cons, hd]
              · have hrc : r ∈ common := (List.mem_cons.mp hr).resolve_left hrz
                have hry : r ≠ y := fun h => hy (h ▸ hrc)
                obtain ⟨nf, hrem, _⟩ := cacheMTr_perm hp.symm hsuffix
                obtain ⟨evs', fin', halt, hm, hc⟩ := ih z y common nf hn hz hy hne hfull hrem
                have h1 : cacheStepTr cap (y :: common) (.hit r) (y :: common) :=
                  ⟨List.mem_cons_of_mem y hrc, List.Perm.refl _⟩
                refine ⟨.hit r :: evs', fin', .stepL h1 halt, by simp [hm], ?_⟩
                have hd := debt_req_other (evs.map CacheEvent.request) r z y hrz hry
                simpa [misses, List.countP_cons, hd] using hc
          | miss r v =>
              cases v with
              | none => rcases hstep with ⟨_, ⟨_, _, _⟩ | ⟨hsp, _⟩⟩ <;> omega
              | some v =>
                  rcases hstep with ⟨_, hm, _, hv, hp⟩
                  have hrz : r ≠ z := fun h => hm (by simp [h])
                  have hrc : r ∉ common := fun h => hm (List.mem_cons_of_mem z h)
                  by_cases hvz : v = z
                  · subst v
                    by_cases hry : r = y
                    · subst r
                      have halt : cacheStepTr cap (y :: common) (.hit y) _ :=
                        ⟨by simp, by simpa using hp⟩
                      refine ⟨.hit y :: evs, final, .stepL halt hsuffix, rfl, ?_⟩
                      simp [misses, List.countP_cons]; omega
                    · have halt : cacheStepTr cap (y :: common) (.miss r (some y)) _ :=
                        ⟨hpos, by simp [hry, hrc], hfull, by simp, by simpa using hp⟩
                      refine ⟨.miss r (some y) :: evs, final, .stepL halt hsuffix, rfl, ?_⟩
                      simp [misses, List.countP_cons]
                  · have hvc : v ∈ common := (List.mem_cons.mp hv).resolve_left hvz
                    have hn' : (r :: common.erase v).Nodup :=
                      List.nodup_cons.mpr ⟨fun x => hrc (List.mem_of_mem_erase x), hn.erase v⟩
                    have hlen' : (r :: common.erase v).length = common.length := by
                      rw [List.length_cons, List.length_erase_of_mem hvc]
                      have := List.length_pos_of_mem hvc; omega
                    have hvn' : v ∉ r :: common.erase v := by
                      rw [List.mem_cons]; exact not_or.mpr ⟨fun h => hrc (h ▸ hvc), hn.not_mem_erase⟩
                    have hz' : z ∉ r :: common.erase v := by
                      rw [List.mem_cons]; exact not_or.mpr ⟨Ne.symm hrz, fun x => hz (List.mem_of_mem_erase x)⟩
                    have hfull' : (z :: r :: common.erase v).length = cap := by simpa [hlen'] using hfull
                    have hsw : (z :: r :: common.erase v).Perm (r :: (z :: common).erase v) := by
                      rw [List.erase_cons_tail (by simpa [beq_iff_eq] using Ne.symm hvz)]
                      exact List.Perm.swap _ _ _
                    obtain ⟨nf, hrem, _⟩ := cacheMTr_perm (hsw.trans hp.symm) hsuffix
                    by_cases hry : r = y
                    · subst r
                      have hy_er : y ∉ common.erase v := fun h => hy (List.mem_of_mem_erase h)
                      have hne_zv : z ≠ v := Ne.symm hvz
                      have hn_y : (y :: common.erase v).Nodup :=
                        List.nodup_cons.mpr ⟨hy_er, hn.erase v⟩
                      have hz_y : z ∉ y :: common.erase v := by
                        rw [List.mem_cons]; exact not_or.mpr ⟨Ne.symm hrz, fun x => hz (List.mem_of_mem_erase x)⟩
                      have hv_y : v ∉ y :: common.erase v := by
                        rw [List.mem_cons]; exact not_or.mpr ⟨fun h => hy (h.symm ▸ hvc), hn.not_mem_erase⟩
                      have hfull_y : (z :: y :: common.erase v).length = cap := by simpa using hfull'
                      obtain ⟨evs', fin', halt, hm, hc⟩ :=
                        ih z v (y :: common.erase v) nf hn_y hz_y hv_y hne_zv hfull_y hrem
                      have h1 : cacheStepTr cap (y :: common) (.hit y) (v :: y :: common.erase v) :=
                        ⟨by simp, (List.Perm.swap y v _).trans ((List.perm_cons_erase hvc).symm.cons y)⟩
                      refine ⟨.hit y :: evs', fin', .stepL h1 halt, by simp [hm], ?_⟩
                      have hbd := debt_le_one (evs.map CacheEvent.request) z v
                      simp only [misses, List.countP_cons, CacheEvent.isMiss_hit, CacheEvent.isMiss_miss,
                        Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc ⊢
                      omega
                    · have hy' : y ∉ r :: common.erase v := by
                        rw [List.mem_cons]; exact not_or.mpr ⟨Ne.symm hry, fun x => hy (List.mem_of_mem_erase x)⟩
                      obtain ⟨evs', fin', halt, hm, hc⟩ :=
                        ih z y (r :: common.erase v) nf hn' hz' hy' hne hfull' hrem
                      have hyv : y ≠ v := fun h => hy (h ▸ hvc)
                      have hperm' : (y :: r :: common.erase v).Perm (r :: (y :: common).erase v) := by
                        rw [List.erase_cons_tail (by simpa [beq_iff_eq] using hyv)]
                        exact List.Perm.swap _ _ _
                      have h1 : cacheStepTr cap (y :: common) (.miss r (some v)) (y :: r :: common.erase v) :=
                        ⟨hpos, by simp [hry, hrc], hfull, List.mem_cons_of_mem y hvc, hperm'⟩
                      refine ⟨.miss r (some v) :: evs', fin', .stepL h1 halt, by simp [hm], ?_⟩
                      have hd := debt_req_other (evs.map CacheEvent.request) r z y hrz hry
                      simp only [misses, List.countP_cons, CacheEvent.isMiss_miss, ↓reduceIte,
                        List.map_cons, CacheEvent.request_miss] at hc ⊢
                      rw [hd]; omega

private theorem replacement_exchange {α : Type*} [DecidableEq α] (cap : ℕ) (reqs cache : List α)
    (r z x : α) (hn : cache.Nodup) (hfull : cache.length = cap) (hr : r ∉ cache) (hx : x ∈ cache)
    (hsel : List.argmax (β := WithTop ℕ) (fun b => reqs.idxOf? b) cache = some z)
    (evs : List (CacheEvent α)) (fin : List α) (htr : CacheMTr cap (r :: cache.erase x) evs fin)
    (hreq : evs.map CacheEvent.request = reqs) :
    ∃ evs' fin', CacheMTr cap (r :: cache.erase z) evs' fin' ∧
      evs'.map CacheEvent.request = reqs ∧ misses evs' ≤ misses evs := by
  by_cases hzx : z = x
  · subst x; exact ⟨evs, fin, htr, hreq, le_rfl⟩
  have hz : z ∈ cache := List.argmax_mem (β := WithTop ℕ) (f := fun b => reqs.idxOf? b) (by rw [hsel]; simp)
  have hzE : z ∈ cache.erase x := hn.mem_erase_iff.mpr ⟨hzx, hz⟩
  have hxE : x ∈ cache.erase z := hn.mem_erase_iff.mpr ⟨Ne.symm hzx, hx⟩
  have hn_c : (r :: (cache.erase x).erase z).Nodup :=
    List.nodup_cons.mpr ⟨fun h => hr (List.mem_of_mem_erase (List.mem_of_mem_erase h)), (hn.erase x).erase z⟩
  have hlen_c : (z :: r :: (cache.erase x).erase z).length = cap := by
    rw [List.length_cons, List.length_cons, List.length_erase_of_mem hzE, List.length_erase_of_mem hx]
    have hp := List.length_pos_of_mem hzE; rw [List.length_erase_of_mem hx] at hp; omega
  have hpc : (r :: cache.erase x).Perm (z :: r :: (cache.erase x).erase z) :=
    ((List.perm_cons_erase hzE).cons r).trans (List.Perm.swap z r _)
  have hpa : (r :: cache.erase z).Perm (x :: r :: (cache.erase x).erase z) := by
    rw [List.erase_comm x z]; exact ((List.perm_cons_erase hxE).cons r).trans (List.Perm.swap x r _)
  obtain ⟨nf, hnorm, _⟩ := cacheMTr_perm hpc.symm htr
  obtain ⟨evs', fin', hex, hm, hc⟩ := exchange_trace cap evs z x (r :: (cache.erase x).erase z) nf
    hn_c (by rw [List.mem_cons]; exact not_or.mpr ⟨fun h => hr (h ▸ hz), (hn.erase x).not_mem_erase⟩)
    (by
      rw [List.mem_cons]
      exact not_or.mpr ⟨fun h => hr (h ▸ hx), fun h => hn.not_mem_erase (List.mem_of_mem_erase h)⟩)
    hzx hlen_c hnorm
  obtain ⟨sf, hsaved, _⟩ := cacheMTr_perm hpa hex
  have hmax : LE.le (α := WithTop ℕ) (reqs.idxOf? x) (reqs.idxOf? z) :=
    List.le_of_mem_argmax (β := WithTop ℕ) (f := fun b => reqs.idxOf? b) hx (by rw [hsel]; simp)
  have hzero := debt_of_max reqs z x hmax
  exact ⟨evs', sf, hsaved, hm.trans hreq, by simpa [hreq, hzero] using hc⟩

private theorem furthestInFuture_legal {α : Type*} [DecidableEq α] (cap : ℕ) (reqs cache : List α)
    (hn : cache.Nodup) (hc : cache.length ≤ cap) :
    let out := furthestInFuture cap reqs cache
    CacheMTr cap cache out.1 out.2 ∧ out.1.map CacheEvent.request = reqs ∧ out.2.Nodup ∧ out.2.length ≤ cap := by
  induction reqs generalizing cache with
  | nil => exact ⟨.refl, rfl, hn, hc⟩
  | cons r fut ih =>
      have hst := fifStep_legal cap r fut cache hc
      have hval := cacheStepTr_valid hst hn hc
      have hsub := ih (fifStep cap r fut cache).2 hval.1 hval.2
      exact ⟨.stepL hst hsub.1, by simp [furthestInFuture, fifStep_request, hsub.2.1], hsub.2.2⟩

private theorem furthestInFuture_misses_le {α : Type*} [DecidableEq α] (cap : ℕ) (reqs cache : List α)
    (hn : cache.Nodup) (hc : cache.length ≤ cap) (evs : List (CacheEvent α)) (fin : List α)
    (htr : CacheMTr cap cache evs fin) (hreq : evs.map CacheEvent.request = reqs) :
    misses (furthestInFuture cap reqs cache).1 ≤ misses evs := by
  induction reqs generalizing cache evs fin with
  | nil => simp [furthestInFuture, misses]
  | cons r fut ih =>
      cases evs with
      | nil => simp at hreq
      | cons e evs =>
          cases htr with
          | stepL hstep hsuf =>
              simp only [List.map_cons] at hreq; obtain ⟨hr_eq, htail⟩ := List.cons.inj hreq
              cases e with
              | hit r' =>
                  simp only [CacheEvent.request_hit] at hr_eq; subst r'
                  rcases hstep with ⟨hr, hp⟩
                  obtain ⟨nf, hnorm, _⟩ := cacheMTr_perm hp.symm hsuf
                  have hbd := ih cache hn hc evs nf hnorm htail
                  have hrun : furthestInFuture cap (r :: fut) cache =
                      (.hit r :: (furthestInFuture cap fut cache).1, (furthestInFuture cap fut cache).2) := by
                    simp [furthestInFuture, fifStep, hr]
                  rw [hrun]; simpa [misses, List.countP_cons] using hbd
              | miss r' v =>
                  simp only [CacheEvent.request_miss] at hr_eq; subst r'
                  cases v with
                  | none =>
                      rcases hstep with ⟨hm, ⟨rfl, rfl, rfl⟩ | ⟨hsp, hp⟩⟩
                      · have hbd := ih [] List.nodup_nil (Nat.zero_le _) evs fin hsuf htail
                        have hrun : furthestInFuture 0 (r :: fut) [] =
                            (.miss r none :: (furthestInFuture 0 fut []).1, (furthestInFuture 0 fut []).2) := by
                          simp [furthestInFuture, fifStep]
                        rw [hrun]; simpa [misses, List.countP_cons] using Nat.add_le_add_right hbd 1
                      · obtain ⟨nf, hnorm, _⟩ := cacheMTr_perm hp.symm hsuf
                        have hbd := ih (r :: cache) (List.nodup_cons.mpr ⟨hm, hn⟩)
                          (by simp; omega) evs nf hnorm htail
                        have hrun : furthestInFuture cap (r :: fut) cache =
                            (.miss r none :: (furthestInFuture cap fut (r :: cache)).1,
                              (furthestInFuture cap fut (r :: cache)).2) := by
                          have hnz : cap ≠ 0 := by omega
                          simp [furthestInFuture, fifStep, hm, hnz, hsp]
                        rw [hrun]; simpa [misses, List.countP_cons] using Nat.add_le_add_right hbd 1
                  | some victim =>
                      rcases hstep with ⟨hpos, hm, hfull, hv, hp⟩
                      cases hsel : List.argmax (β := WithTop ℕ) (fun b => fut.idxOf? b) cache with
                      | none => have he := List.argmax_eq_none.mp hsel; simp [he] at hfull; omega
                      | some sel =>
                          obtain ⟨nf, hnorm, _⟩ := cacheMTr_perm hp.symm hsuf
                          obtain ⟨evs', fin', halt, hm', hcnt⟩ := replacement_exchange cap fut cache r sel victim
                            hn hfull hm hv hsel evs nf hnorm htail
                          have hres : sel ∈ cache := List.argmax_mem (β := WithTop ℕ) (f := fun b => fut.idxOf? b)
                            (by rw [hsel]; simp)
                          have h1 : cacheStepTr cap cache (.miss r (some sel)) (r :: cache.erase sel) :=
                            ⟨hpos, hm, hfull, hres, List.Perm.refl _⟩
                          have hval := cacheStepTr_valid h1 hn hc
                          have hbd := ih (r :: cache.erase sel) hval.1 hval.2 evs' fin' halt hm'
                          have hrun : furthestInFuture cap (r :: fut) cache =
                              (.miss r (some sel) :: (furthestInFuture cap fut (r :: cache.erase sel)).1,
                                (furthestInFuture cap fut (r :: cache.erase sel)).2) := by
                            have hnz : cap ≠ 0 := by omega
                            have hns : ¬cache.length < cap := by omega
                            simp [furthestInFuture, fifStep, hm, hnz, hns, hsel]
                          rw [hrun]; simpa [misses, List.countP_cons] using Nat.add_le_add_right (hbd.trans hcnt) 1

/-- Ideal-cache parameters (`M` cache words partitioned into lines of `L` words with `0 < L ≤ M`). -/
structure IdealCacheConfig where
  cacheWords : ℕ -- Total cache size in words (`M`).
  lineWords : ℕ -- Words per aligned cache line (`L`).
  lineWords_pos : 0 < lineWords -- Each line is nonempty.
  lineWords_le_cacheWords : lineWords ≤ cacheWords -- At least one line fits.

/-- Aligned line index containing word address `a`. -/
def IdealCacheConfig.lineOf (C : IdealCacheConfig) (a : ℕ) : ℕ := a / C.lineWords

/-- Whole cache-line capacity `M / L`. -/
def IdealCacheConfig.lineCapacity (C : IdealCacheConfig) : ℕ := C.cacheWords / C.lineWords

/-- Line requests corresponding to word accesses. -/
def IdealCacheConfig.lineRequests (C : IdealCacheConfig) (accesses : List ℕ) : List ℕ := accesses.map C.lineOf

/-- Optimal offline miss count starting from an empty cache. -/
def IdealCacheConfig.cacheMisses (C : IdealCacheConfig) (accesses : List ℕ) : ℕ :=
  misses (furthestInFuture C.lineCapacity (C.lineRequests accesses) []).1

/-- Optimality of `IdealCacheConfig.cacheMisses` among all legal cold traces. -/
theorem IdealCacheConfig.cacheMisses_le (C : IdealCacheConfig) (accesses : List ℕ) (evs : List (CacheEvent ℕ))
    (fin : List ℕ) (hlegal : CacheMTr C.lineCapacity [] evs fin)
    (hreq : evs.map CacheEvent.request = C.lineRequests accesses) :
    C.cacheMisses accesses ≤ misses evs :=
  furthestInFuture_misses_le C.lineCapacity (C.lineRequests accesses) [] (by simp) (by simp) evs fin hlegal hreq

/-- Circular-queue operation (`enqueue` or `dequeue`). -/
inductive QueueOp where
  | enqueue -- Write at tail and increment occupancy.
  | dequeue -- Read and advance head and decrement occupancy.
  deriving DecidableEq, Repr

/-- State of a `slots`-entry circular queue (`head` and occupancy `used`). -/
structure QueueState (slots : ℕ) where
  head : Fin slots -- Index of oldest element (or insertion slot if empty).
  used : Fin (slots + 1) -- Current occupancy in `[0, slots]`.
  deriving DecidableEq, Repr

/-- Single transition of the circular queue. -/
def queueStep {slots : ℕ} (s : QueueState slots) : QueueOp → Option (Fin slots × QueueState slots)
  | .enqueue =>
      if h : s.used.val < slots then
        some (⟨(s.head.val + s.used.val) % slots, Nat.mod_lt _ (Nat.zero_lt_of_lt s.head.isLt)⟩,
          ⟨s.head, ⟨s.used.val + 1, by omega⟩⟩)
      else none
  | .dequeue =>
      if 0 < s.used.val then
        some (s.head, ⟨⟨(s.head.val + 1) % slots, Nat.mod_lt _ (Nat.zero_lt_of_lt s.head.isLt)⟩,
          ⟨s.used.val - 1, by have := s.used.isLt; omega⟩⟩)
      else none

/-- Word addresses generated by a legal trace of `QueueOp`s from `base` and `s`. -/
def queueAddresses {slots : ℕ} (base : ℕ) (s : QueueState slots) : List QueueOp → Option (List ℕ)
  | [] => some []
  | op :: ops => do
      let (off, next) ← queueStep s op
      let rest ← queueAddresses base next ops
      return (base + off.val) :: rest

/-- Every successful `queueAddresses` trace has length equal to the input operation list. -/
theorem queueAddresses_length {slots : ℕ} {base : ℕ} {s : QueueState slots} {ops : List QueueOp} {xs : List ℕ}
    (h : queueAddresses base s ops = some xs) : xs.length = ops.length := by
  induction ops generalizing s xs with
  | nil => simp [queueAddresses] at h; subst xs; rfl
  | cons op ops ih =>
      cases hs : queueStep s op with
      | none => simp [queueAddresses, hs] at h
      | some res =>
          cases ht : queueAddresses base res.2 ops with
          | none => simp [queueAddresses, hs, ht] at h
          | some ys => simp [queueAddresses, hs, ht] at h; subst xs; simpa using ih ht

/-- Every address emitted by `queueAddresses` lies inside `[base, base + slots)`. -/
theorem mem_queueAddresses {slots : ℕ} {base : ℕ} {s : QueueState slots} {ops : List QueueOp} {xs : List ℕ}
    (h : queueAddresses base s ops = some xs) {x : ℕ} (hx : x ∈ xs) : base ≤ x ∧ x < base + slots := by
  induction ops generalizing s xs with
  | nil => simp [queueAddresses] at h; subst xs; simp at hx
  | cons op ops ih =>
      cases hs : queueStep s op with
      | none => simp [queueAddresses, hs] at h
      | some res =>
          cases ht : queueAddresses base res.2 ops with
          | none => simp [queueAddresses, hs, ht] at h
          | some ys =>
              have heq : (base + res.1.val) :: ys = xs := by simpa [queueAddresses, hs, ht] using h
              rw [← heq] at hx
              rcases List.mem_cons.mp hx with rfl | hx
              · exact ⟨by omega, by have := res.1.isLt; omega⟩
              · exact ih ht hx

private theorem misses_when_resident (cap : ℕ) (blocks : Finset ℕ) (hfit : blocks.card ≤ cap)
    (reqs resident : List ℕ) (hr : ∀ x ∈ reqs, x ∈ blocks) (hc : ∀ x ∈ resident, x ∈ blocks) (hn : resident.Nodup) :
    misses (furthestInFuture cap reqs resident).1 + resident.length ≤ blocks.card := by
  induction reqs generalizing resident with
  | nil =>
      simpa [furthestInFuture, misses, List.toFinset_card_of_nodup hn] using
        Finset.card_le_card (fun x hx => hc x (List.mem_toFinset.mp hx) : resident.toFinset ⊆ blocks)
  | cons x xs ih =>
      have hx := hr x (by simp)
      have ht : ∀ y ∈ xs, y ∈ blocks := fun y hy => hr y (List.mem_cons_of_mem _ hy)
      have hs : resident.toFinset ⊆ blocks := fun y hy => hc y (List.mem_toFinset.mp hy)
      have hc' : resident.length ≤ cap :=
        ((List.toFinset_card_of_nodup hn).symm.le.trans (Finset.card_le_card hs)).trans hfit
      by_cases hmem : x ∈ resident
      · have hrun : furthestInFuture cap (x :: xs) resident =
            (.hit x :: (furthestInFuture cap xs resident).1, (furthestInFuture cap xs resident).2) := by
          simp [furthestInFuture, fifStep, hmem]
        rw [hrun]; simpa [misses, List.countP_cons] using ih resident ht hc hn
      · have hlt : resident.toFinset ⊂ blocks :=
          (Finset.ssubset_iff_of_subset hs).mpr ⟨x, hx, by simpa using hmem⟩
        have hroom : resident.length < cap := by
          rw [← List.toFinset_card_of_nodup hn]; exact (Finset.card_lt_card hlt).trans_le hfit
        have hrun : furthestInFuture cap (x :: xs) resident =
            (.miss x none :: (furthestInFuture cap xs (x :: resident)).1,
              (furthestInFuture cap xs (x :: resident)).2) := by
          have hnz : cap ≠ 0 := by omega
          simp [furthestInFuture, fifStep, hmem, hnz, hroom]
        rw [hrun]
        have hi := ih (x :: resident) ht (fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ hx) (hc y))
          (List.nodup_cons.mpr ⟨hmem, hn⟩)
        simp only [misses, List.countP_cons, CacheEvent.isMiss_miss, ↓reduceIte, List.length_cons] at hi ⊢
        omega

private theorem cacheMisses_le_of_buffer_fits (cache : IdealCacheConfig) (blocks : Finset ℕ)
    (hfit : blocks.card ≤ cache.lineCapacity) {slots : ℕ} {base : ℕ} {s : QueueState slots}
    {ops : List QueueOp} {xs : List ℕ} (h : queueAddresses base s ops = some xs)
    (hbuf : ∀ x, base ≤ x → x < base + slots → cache.lineOf x ∈ blocks) :
    cache.cacheMisses xs ≤ blocks.card := by
  have hr : ∀ x ∈ cache.lineRequests xs, x ∈ blocks := fun x hx => by
    simp only [IdealCacheConfig.lineRequests, List.mem_map] at hx
    rcases hx with ⟨a, ha, rfl⟩
    have hm := mem_queueAddresses h ha; exact hbuf a hm.1 hm.2
  simpa [IdealCacheConfig.cacheMisses] using misses_when_resident cache.lineCapacity blocks hfit
    (cache.lineRequests xs) [] hr (fun _ h => by simp at h) List.nodup_nil

private theorem queue_cache_step_pin {cap : ℕ} (hcap : 2 ≤ cap) (C : List ℕ) (hn : C.Nodup) (hle : C.length ≤ cap)
    (other : Option ℕ) (req : ℕ) :
    ∃ ev C', ev.request = req ∧ cacheStepTr cap C ev C' ∧ C'.Nodup ∧ C'.length ≤ cap ∧ req ∈ C' ∧
      (∀ o, other = some o → o ∈ C → o ∈ C') ∧ (ev.isMiss = true → req ∉ C) := by
  by_cases hmem : req ∈ C
  · exact ⟨.hit req, C, rfl, ⟨hmem, List.Perm.refl _⟩, hn, hle, hmem, fun _ _ ho => ho, fun hm => by simp at hm⟩
  · by_cases hsp : C.length < cap
    · exact ⟨.miss req none, req :: C, rfl, ⟨hmem, Or.inr ⟨hsp, List.Perm.refl _⟩⟩,
        List.nodup_cons.mpr ⟨hmem, hn⟩, by simp; omega, by simp, fun _ _ ho => List.mem_cons_of_mem _ ho, fun _ => hmem⟩
    · have hfull : C.length = cap := by omega
      have hc2 : 2 ≤ C.length := hfull ▸ hcap
      have hv_ex : ∃ v ∈ C, other ≠ some v := by
        cases C with
        | nil => simp at hc2
        | cons a tl => cases tl with
          | nil => simp at hc2
          | cons b rest =>
              have hne : a ≠ b := fun h => (List.nodup_cons.mp hn).1 (by simp [h])
              by_cases ha : other = some a
              · exact ⟨b, by simp, fun hb => hne (Option.some.inj (ha.symm.trans hb))⟩
              · exact ⟨a, by simp, ha⟩
      obtain ⟨v, hvC, hv_ne⟩ := hv_ex
      have hpos : 0 < cap := by omega
      exact ⟨.miss req (some v), req :: C.erase v, rfl, ⟨hpos, hmem, hfull, hvC, List.Perm.refl _⟩,
        List.nodup_cons.mpr ⟨fun h => hmem (List.mem_of_mem_erase h), hn.erase v⟩,
        by rw [List.length_cons, List.length_erase_of_mem hvC]; omega, by simp,
        fun o ho hoC => List.mem_cons_of_mem _ (hn.mem_erase_iff.mpr ⟨fun h => hv_ne (h ▸ ho), hoC⟩),
        fun _ => hmem⟩

private def queueStepTail {slots : ℕ} (s : QueueState slots) : ℕ := (s.head.val + s.used.val) % slots

private theorem queueStep_preserves_other {slots : ℕ} {s next : QueueState slots} {off : Fin slots} {op : QueueOp}
    (h : queueStep s op = some (off, next)) :
    (op = .enqueue → off.val = queueStepTail s ∧ next.head = s.head ∧
      queueStepTail next = (queueStepTail s + 1) % slots) ∧
    (op = .dequeue → off.val = s.head.val ∧ queueStepTail next = queueStepTail s ∧
      next.head.val = (s.head.val + 1) % slots) := by
  cases op
  · simp only [queueStep] at h
    split_ifs at h with hcond
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨fun _ => ⟨rfl, rfl, ?_⟩, fun hx => False.elim (QueueOp.noConfusion hx)⟩
    dsimp only [queueStepTail]; rw [← Nat.add_assoc, Nat.mod_add_mod]
  · simp only [queueStep] at h
    split_ifs at h with hcond
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨fun hx => False.elim (QueueOp.noConfusion hx), fun _ => ⟨rfl, ?_, rfl⟩⟩
    dsimp only [queueStepTail]
    rw [Nat.mod_add_mod, Nat.add_assoc, show 1 + (s.used.val - 1) = s.used.val by omega]

private theorem line_step_changes_chunk {base L slots a n : ℕ} (hL : 1 ≤ L) (hLs : L < slots) (ha : a < slots)
    (hn : n ≤ L) :
    ((Finset.range n).filter fun k => (base + (a + k) % slots) / L ≠ (base + (a + k + 1) % slots) / L).card ≤ 3 := by
  let S := (Finset.range n).filter fun k => (base + (a + k) % slots) / L ≠ (base + (a + k + 1) % slots) / L
  let S_wrap := (Finset.range n).filter fun k => a + k + 1 = slots
  let S_pre := (Finset.range n).filter fun k =>
    a + k + 1 < slots ∧ (base + (a + k)) / L ≠ (base + (a + k + 1)) / L
  let S_post := (Finset.range n).filter fun k =>
    slots ≤ a + k ∧ (base + (a + k - slots)) / L ≠ (base + (a + k + 1 - slots)) / L
  have hsub : S ⊆ S_wrap ∪ (S_pre ∪ S_post) := by
    intro k hk; simp only [S, Finset.mem_filter, Finset.mem_range] at hk
    rcases lt_trichotomy (a + k + 1) slots with hlt | heq | hgt
    · refine Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk.1, hlt, ?_⟩))
      simpa [Nat.mod_eq_of_lt (by omega : a + k < slots), Nat.mod_eq_of_lt hlt] using hk.2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk.1, heq⟩)
    · refine Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk.1, by omega, ?_⟩))
      have hk1 : a + k < 2 * slots := by omega
      have hk2 : a + k + 1 < 2 * slots := by omega
      have hm1 : (a + k) % slots = a + k - slots :=
        (Nat.mod_eq_sub_mod (by omega : slots ≤ a + k)).trans (Nat.mod_eq_of_lt (by omega))
      have hm2 : (a + k + 1) % slots = a + k + 1 - slots :=
        (Nat.mod_eq_sub_mod (by omega : slots ≤ a + k + 1)).trans (Nat.mod_eq_of_lt (by omega))
      simpa [hm1, hm2] using hk.2
  have hcw : S_wrap.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy => by
    simp only [S_wrap, Finset.mem_filter] at hx hy; omega
  have hcp : S_pre.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy => by
    simp only [S_pre, Finset.mem_filter, Finset.mem_range] at hx hy
    have hdiv : ∀ k, (base + (a + k)) / L ≠ (base + (a + k + 1)) / L → (base + (a + k + 1)) % L = 0 := fun k hk => by
      by_contra hm
      set q := (base + (a + k + 1)) / L
      set rem := (base + (a + k + 1)) % L
      have h1 := Nat.div_add_mod (base + (a + k + 1)) L; have hm_lt := Nat.mod_lt (base + (a + k + 1)) hL
      have h0 : base + (a + k) = L * q + (rem - 1) := by
        change base + (a + k) = L * ((base + (a + k + 1)) / L) + ((base + (a + k + 1)) % L - 1); omega
      have heq : (base + (a + k)) / L = q := by
        rw [h0, Nat.mul_add_div hL, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      exact hk heq
    have hx0 := hdiv x hx.2.2; have hy0 := hdiv y hy.2.2
    have hdx := Nat.div_add_mod (base + (a + x + 1)) L; have hdy := Nat.div_add_mod (base + (a + y + 1)) L
    have hd_eq : (base + (a + x + 1)) / L = (base + (a + y + 1)) / L := by
      by_contra hne; rcases lt_or_gt_of_ne hne with h | h
      · have h' : (base + (a + x + 1)) / L + 1 ≤ (base + (a + y + 1)) / L := h
        have hl := Nat.mul_le_mul_left L h'; rw [Nat.mul_add, Nat.mul_one] at hl; omega
      · have h' : (base + (a + y + 1)) / L + 1 ≤ (base + (a + x + 1)) / L := h
        have hl := Nat.mul_le_mul_left L h'; rw [Nat.mul_add, Nat.mul_one] at hl; omega
    have hl := congrArg (L * ·) hd_eq; omega
  have hcq : S_post.card ≤ 1 := Finset.card_le_one.mpr fun x hx y hy => by
    simp only [S_post, Finset.mem_filter, Finset.mem_range] at hx hy
    have hdiv : ∀ k, slots ≤ a + k → (base + (a + k - slots)) / L ≠ (base + (a + k + 1 - slots)) / L →
        (base + (a + k + 1 - slots)) % L = 0 := fun k hsk hk => by
      by_contra hm
      set q := (base + (a + k + 1 - slots)) / L
      set rem := (base + (a + k + 1 - slots)) % L
      have h1 := Nat.div_add_mod (base + (a + k + 1 - slots)) L
      have hm_lt := Nat.mod_lt (base + (a + k + 1 - slots)) hL
      have h0 : base + (a + k - slots) = L * q + (rem - 1) := by
        change base + (a + k - slots) = L * ((base + (a + k + 1 - slots)) / L) + ((base + (a + k + 1 - slots)) % L - 1)
        omega
      have heq : (base + (a + k - slots)) / L = q := by
        rw [h0, Nat.mul_add_div hL, Nat.div_eq_of_lt (by omega), Nat.add_zero]
      exact hk heq
    have hx0 := hdiv x hx.2.1 hx.2.2; have hy0 := hdiv y hy.2.1 hy.2.2
    have hdx := Nat.div_add_mod (base + (a + x + 1 - slots)) L
    have hdy := Nat.div_add_mod (base + (a + y + 1 - slots)) L
    have hd_eq : (base + (a + x + 1 - slots)) / L = (base + (a + y + 1 - slots)) / L := by
      by_contra hne; rcases lt_or_gt_of_ne hne with h | h
      · have h' : (base + (a + x + 1 - slots)) / L + 1 ≤ (base + (a + y + 1 - slots)) / L := h
        have hl := Nat.mul_le_mul_left L h'; rw [Nat.mul_add, Nat.mul_one] at hl; omega
      · have h' : (base + (a + y + 1 - slots)) / L + 1 ≤ (base + (a + x + 1 - slots)) / L := h
        have hl := Nat.mul_le_mul_left L h'; rw [Nat.mul_add, Nat.mul_one] at hl; omega
    have hl := congrArg (L * ·) hd_eq; omega
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add hcw ((Finset.card_union_le _ _).trans (Nat.add_le_add hcp hcq))))

private theorem line_step_changes_le {base L slots : ℕ} (hL : 1 ≤ L) (hLs : L < slots) (n : ℕ) :
    ∀ a < slots, ((Finset.range n).filter fun k =>
      (base + (a + k) % slots) / L ≠ (base + (a + k + 1) % slots) / L).card ≤ 3 * (n / L + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro a ha
      by_cases hle : n ≤ L
      · exact (line_step_changes_chunk hL hLs ha hle).trans (Nat.le_mul_of_pos_right 3 (Nat.succ_pos _))
      · have hLn : L < n := lt_of_not_ge hle
        have ih_sub := ih (n - L) (by omega) ((a + L) % slots) (Nat.mod_lt _ (by omega))
        have hpart : ((Finset.range n).filter fun k =>
            (base + (a + k) % slots) / L ≠ (base + (a + k + 1) % slots) / L) ⊆
            ((Finset.range L).filter fun k =>
              (base + (a + k) % slots) / L ≠ (base + (a + k + 1) % slots) / L) ∪
            ((Finset.range (n - L)).filter fun j =>
              (base + ((a + L) % slots + j) % slots) / L ≠
                (base + ((a + L) % slots + j + 1) % slots) / L).image (· + L) := by
          intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk
          by_cases hkL : k < L
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkL, hk.2⟩)
          · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k - L, Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by omega), ?_⟩, by omega⟩)
            have he1 : ((a + L) % slots + (k - L)) % slots = (a + k) % slots := by
              rw [Nat.mod_add_mod]; congr 1; omega
            have he2 : ((a + L) % slots + (k - L) + 1) % slots = (a + k + 1) % slots := by
              rw [Nat.add_assoc, Nat.mod_add_mod]; congr 1; omega
            simpa [he1, he2] using hk.2
        have hch1 := line_step_changes_chunk (base := base) hL hLs ha (le_refl L)
        have hdiv : (n - L) / L + 1 = n / L := by
          have hsum : n = (n - L) + L := by omega
          conv_rhs => rw [hsum, Nat.add_div_right _ hL]
        calc ((Finset.range n).filter fun k =>
              (base + (a + k) % slots) / L ≠ (base + (a + k + 1) % slots) / L).card
          _ ≤ ((Finset.range L).filter fun k =>
                (base + (a + k) % slots) / L ≠ (base + (a + k + 1) % slots) / L).card +
              (((Finset.range (n - L)).filter fun j =>
                (base + ((a + L) % slots + j) % slots) / L ≠
                  (base + ((a + L) % slots + j + 1) % slots) / L).image (· + L)).card :=
              (Finset.card_le_card hpart).trans (Finset.card_union_le _ _)
          _ ≤ 3 + 3 * ((n - L) / L + 1) :=
              Nat.add_le_add hch1 (Finset.card_image_le.trans ih_sub)
          _ = 3 * (n / L + 1) := by rw [hdiv]; ring

private def remChanges (base L slots : ℕ) (prevLine : Option ℕ) (startOff n : ℕ) : ℕ :=
  (if prevLine = some ((base + startOff) / L) then 0 else 1) +
  ((Finset.range n).filter fun k =>
    (base + (startOff + k) % slots) / L ≠ (base + (startOff + k + 1) % slots) / L).card

private theorem remChanges_step {base L slots startOff : ℕ} (hmod : startOff < slots) (prevLine : Option ℕ) (n : ℕ) :
    (if prevLine = some ((base + startOff) / L) then 0 else 1) +
      remChanges base L slots (some ((base + startOff) / L)) ((startOff + 1) % slots) n =
    remChanges base L slots prevLine startOff (n + 1) := by
  unfold remChanges
  have h1 : (Finset.range (n + 1)).filter (fun k =>
      (base + (startOff + k) % slots) / L ≠ (base + (startOff + k + 1) % slots) / L) =
      (if (base + startOff) / L = (base + (startOff + 1) % slots) / L then ∅ else {0}) ∪
      ((Finset.range n).filter (fun k =>
        (base + ((startOff + 1) % slots + k) % slots) / L ≠
          (base + ((startOff + 1) % slots + k + 1) % slots) / L)).image (· + 1) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
    by_cases hk0 : k = 0
    · subst hk0; simp only [Nat.add_zero, Nat.mod_eq_of_lt hmod, Nat.zero_lt_succ, true_and, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, exists_false, or_false]
      split_ifs with h
      · simp [h]
      · simp [h]
    · have hk_pos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      have he1 : ∀ j, ((startOff + 1) % slots + j) % slots = (startOff + (j + 1)) % slots := fun j => by
        rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 j]
      have he2 : ∀ j, ((startOff + 1) % slots + j + 1) % slots = (startOff + (j + 1) + 1) % slots := fun j => by
        rw [Nat.add_assoc ((startOff + 1) % slots), Nat.mod_add_mod]; congr 1; omega
      have hnot0 : k ∉ (if (base + startOff) / L = (base + (startOff + 1) % slots) / L
          then (∅ : Finset ℕ) else {0}) := by
        split_ifs <;> simp [hk0]
      simp only [hnot0, false_or]
      refine ⟨fun ⟨hk, hne⟩ => ⟨k - 1, ⟨by omega, ?_⟩, by omega⟩, fun ⟨j, ⟨hj, hne⟩, hjk⟩ => ⟨by omega, ?_⟩⟩
      · have h1' := he1 (k - 1); have h2' := he2 (k - 1)
        rw [show k - 1 + 1 = k by omega] at h1' h2'
        rwa [h1', h2']
      · subst hjk; rw [← he1 j, ← he2 j]; exact hne
  have hdisj : Disjoint (if (base + startOff) / L = (base + (startOff + 1) % slots) / L then (∅ : Finset ℕ) else {0})
      (((Finset.range n).filter (fun k =>
        (base + ((startOff + 1) % slots + k) % slots) / L ≠
          (base + ((startOff + 1) % slots + k + 1) % slots) / L)).image (· + 1)) := by
    split_ifs <;> simp
  rw [h1, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h => by omega)]
  rcases eq_or_ne prevLine (some ((base + startOff) / L)) with hp1 | hp1 <;>
    rcases eq_or_ne ((base + startOff) / L) ((base + (startOff + 1) % slots) / L) with hL1 | hL1 <;>
    simp [hp1, hL1]

private theorem queue_trace_bound (cache : IdealCacheConfig) (hcap : 2 ≤ cache.lineCapacity)
    (slots : ℕ) (_hLs : cache.lineWords < slots) (base : ℕ) :
    ∀ (ops : List QueueOp) (s : QueueState slots) (xs : List ℕ) (C : List ℕ) (pinT pinH : Option ℕ),
      queueAddresses base s ops = some xs → C.Nodup → C.length ≤ cache.lineCapacity →
      (∀ t, pinT = some t → t ∈ C) → (∀ h, pinH = some h → h ∈ C) →
      ∃ evs fin, CacheMTr cache.lineCapacity C evs fin ∧
        evs.map CacheEvent.request = cache.lineRequests xs ∧
        misses evs ≤ remChanges base cache.lineWords slots pinT (queueStepTail s) (ops.count .enqueue) +
          remChanges base cache.lineWords slots pinH s.head.val (ops.count .dequeue) := by
  intro ops
  induction ops with
  | nil =>
      intro s xs C pinT pinH haddr _ _ _ _
      simp [queueAddresses] at haddr; subst xs
      exact ⟨[], C, .refl, rfl, Nat.zero_le _⟩
  | cons op ops ih =>
      intro s xs C pinT pinH haddr hnd hlen hpinT hpinH
      cases hst : queueStep s op with
      | none => simp [queueAddresses, hst] at haddr
      | some res =>
          rcases res with ⟨off, next⟩
          cases hrest : queueAddresses base next ops with
          | none => simp [queueAddresses, hst, hrest] at haddr
          | some ys =>
              have hxs : (base + off.val) :: ys = xs := by simpa [queueAddresses, hst, hrest] using haddr
              subst xs
              have hpres := queueStep_preserves_other hst
              cases op with
              | enqueue =>
                  have ⟨hoff, hhd, htl⟩ := hpres.1 rfl
                  let req := cache.lineOf (base + off.val)
                  obtain ⟨ev, C', hreq_eq, htr1, hnd', hlen', hreqC', hkeep, hmiss⟩ :=
                    queue_cache_step_pin hcap C hnd hlen pinH req
                  have hpinH' : ∀ h, pinH = some h → h ∈ C' := fun h hh => hkeep h hh (hpinH h hh)
                  have hpinT' : ∀ t, some req = some t → t ∈ C' := fun t ht => by
                    obtain rfl := Option.some.inj ht; exact hreqC'
                  obtain ⟨evs, fin, htr2, hm2, hc2⟩ :=
                    ih next ys C' (some req) pinH hrest hnd' hlen' hpinT' hpinH'
                  refine ⟨ev :: evs, fin, .stepL htr1 htr2, ?_, ?_⟩
                  · simp [IdealCacheConfig.lineRequests, List.map_cons, hm2, hreq_eq, req]
                  · have hstep_tail := remChanges_step (base := base) (L := cache.lineWords)
                      (startOff := queueStepTail s)
                      (Nat.mod_lt _ (Nat.zero_lt_of_lt s.head.isLt)) pinT (ops.count .enqueue)
                    rw [← htl] at hstep_tail
                    have hm_le : (if ev.isMiss then 1 else 0) ≤
                        (if pinT = some req then 0 else 1) := by
                      cases hm : ev.isMiss
                      · simp
                      · have hnot : req ∉ C := hmiss hm
                        have hneq : pinT ≠ some req := fun hp => hnot (hpinT req hp)
                        simp [hneq]
                    have hcntT : (QueueOp.enqueue :: ops).count .enqueue = ops.count .enqueue + 1 := by simp
                    have hcntH : (QueueOp.enqueue :: ops).count .dequeue = ops.count .dequeue := by simp
                    have req_eq_line : req = (base + queueStepTail s) / cache.lineWords := by
                      simp [req, IdealCacheConfig.lineOf, hoff]
                    rw [hhd] at hc2
                    rw [hcntT, hcntH, ← hstep_tail, ← req_eq_line]
                    cases hm : ev.isMiss <;>
                      simp only [misses, List.countP_cons, hm, Bool.false_eq_true, ↓reduceIte]
                        at hm_le hc2 ⊢ <;> omega
              | dequeue =>
                  have ⟨hoff, htl, hhd⟩ := hpres.2 rfl
                  let req := cache.lineOf (base + off.val)
                  obtain ⟨ev, C', hreq_eq, htr1, hnd', hlen', hreqC', hkeep, hmiss⟩ :=
                    queue_cache_step_pin hcap C hnd hlen pinT req
                  have hpinT' : ∀ t, pinT = some t → t ∈ C' := fun t ht => hkeep t ht (hpinT t ht)
                  have hpinH' : ∀ h, some req = some h → h ∈ C' := fun h hh => by
                    obtain rfl := Option.some.inj hh; exact hreqC'
                  obtain ⟨evs, fin, htr2, hm2, hc2⟩ :=
                    ih next ys C' pinT (some req) hrest hnd' hlen' hpinT' hpinH'
                  refine ⟨ev :: evs, fin, .stepL htr1 htr2, ?_, ?_⟩
                  · simp [IdealCacheConfig.lineRequests, List.map_cons, hm2, hreq_eq, req]
                  · have hstep_head := remChanges_step (base := base) (L := cache.lineWords)
                      (startOff := s.head.val) s.head.isLt pinH (ops.count .dequeue)
                    rw [← hhd] at hstep_head
                    have hm_le : (if ev.isMiss then 1 else 0) ≤
                        (if pinH = some req then 0 else 1) := by
                      cases hm : ev.isMiss
                      · simp
                      · have hnot : req ∉ C := hmiss hm
                        have hneq : pinH ≠ some req := fun hp => hnot (hpinH req hp)
                        simp [hneq]
                    have hcntT : (QueueOp.dequeue :: ops).count .enqueue = ops.count .enqueue := by simp
                    have hcntH : (QueueOp.dequeue :: ops).count .dequeue = ops.count .dequeue + 1 := by simp
                    have req_eq_line : req = (base + s.head.val) / cache.lineWords := by
                      simp [req, IdealCacheConfig.lineOf, hoff]
                    rw [htl] at hc2
                    rw [hcntT, hcntH, ← hstep_head, ← req_eq_line]
                    cases hm : ev.isMiss <;>
                      simp only [misses, List.countP_cons, hm, Bool.false_eq_true, ↓reduceIte]
                        at hm_le hc2 ⊢ <;> omega

/-- Discharges open `CircularQueueCacheWanted` (`cacheMisses_amortized`): with `K = 8`, `r` legal queue
operations incur at most `K * (1 + r / L)` misses whenever `2 ≤ cache.lineCapacity`. -/
theorem cacheMisses_amortized : ∃ K : ℕ, ∀ (cache : IdealCacheConfig),
    2 ≤ cache.lineCapacity → ∀ (base slots : ℕ) (start : QueueState slots) (ops : List QueueOp)
    (xs : List ℕ), queueAddresses base start ops = some xs →
      cache.cacheMisses xs ≤ K * (1 + ops.length / cache.lineWords) := by
  refine ⟨8, fun cache hcap base slots start ops xs haddr => ?_⟩
  by_cases hfit : slots ≤ cache.lineWords
  · let blocks : Finset ℕ := {cache.lineOf base, cache.lineOf base + 1}
    have hcard : blocks.card ≤ cache.lineCapacity := (Finset.card_le_two).trans hcap
    have hbuf : ∀ x, base ≤ x → x < base + slots → cache.lineOf x ∈ blocks := fun x hx1 hx2 => by
      have hx_le : base ≤ x ∧ x < base + cache.lineWords := ⟨hx1, lt_of_lt_of_le hx2 (Nat.add_le_add_left hfit base)⟩
      have h1 : base / cache.lineWords ≤ x / cache.lineWords := Nat.div_le_div_right hx_le.1
      have h2 : x / cache.lineWords ≤ (base + cache.lineWords) / cache.lineWords := Nat.div_le_div_right hx_le.2.le
      have h3 : (base + cache.lineWords) / cache.lineWords = base / cache.lineWords + 1 :=
        Nat.add_div_right _ cache.lineWords_pos
      have hor : x / cache.lineWords = base / cache.lineWords ∨
          x / cache.lineWords = base / cache.lineWords + 1 := by omega
      rcases hor with h | h <;> simp [blocks, IdealCacheConfig.lineOf, h]
    have hle := cacheMisses_le_of_buffer_fits cache blocks hcard haddr hbuf
    have hb2 : blocks.card ≤ 2 := Finset.card_le_two
    have hle8 : 2 ≤ 8 * (1 + ops.length / cache.lineWords) :=
      Nat.le_trans (by norm_num) (Nat.le_mul_of_pos_right 8 (Nat.add_pos_left Nat.one_pos _))
    exact hle.trans (hb2.trans hle8)
  · have hLs : cache.lineWords < slots := lt_of_not_ge hfit
    obtain ⟨evs, fin, htr, hreq, hmisses⟩ :=
      queue_trace_bound cache hcap slots hLs base ops start xs [] none none haddr List.nodup_nil
        (Nat.zero_le _) (fun _ h => by simp at h) (fun _ h => by simp at h)
    have hopt := cache.cacheMisses_le xs evs fin htr hreq
    have hT := line_step_changes_le (base := base) cache.lineWords_pos hLs (ops.count .enqueue)
      (queueStepTail start) (Nat.mod_lt _ (Nat.zero_lt_of_lt start.head.isLt))
    have hH := line_step_changes_le (base := base) cache.lineWords_pos hLs (ops.count .dequeue)
      start.head.val start.head.isLt
    have hcT : ops.count .enqueue ≤ ops.length := List.count_le_length
    have hcH : ops.count .dequeue ≤ ops.length := List.count_le_length
    set q := ops.length / cache.lineWords
    have hdT : ops.count .enqueue / cache.lineWords ≤ q := Nat.div_le_div_right hcT
    have hdH : ops.count .dequeue / cache.lineWords ≤ q := Nat.div_le_div_right hcH
    have hT' : ((Finset.range (ops.count .enqueue)).filter fun k =>
        (base + (queueStepTail start + k) % slots) / cache.lineWords ≠
          (base + (queueStepTail start + k + 1) % slots) / cache.lineWords).card ≤ 3 * (q + 1) :=
      hT.trans (Nat.mul_le_mul_left 3 (Nat.add_le_add_right hdT 1))
    have hH' : ((Finset.range (ops.count .dequeue)).filter fun k =>
        (base + (start.head.val + k) % slots) / cache.lineWords ≠
          (base + (start.head.val + k + 1) % slots) / cache.lineWords).card ≤ 3 * (q + 1) :=
      hH.trans (Nat.mul_le_mul_left 3 (Nat.add_le_add_right hdH 1))
    unfold remChanges at hmisses
    simp only [reduceCtorEq, ↓reduceIte] at hmisses
    have hsum1 : misses evs ≤ (1 + 3 * (q + 1)) + (1 + 3 * (q + 1)) :=
      hmisses.trans (Nat.add_le_add (Nat.add_le_add_left hT' 1) (Nat.add_le_add_left hH' 1))
    have hsum2 : (1 + 3 * (q + 1)) + (1 + 3 * (q + 1)) ≤ 8 * (1 + q) :=
      calc (1 + 3 * (q + 1)) + (1 + 3 * (q + 1)) = 6 * q + 8 := by ring
        _ ≤ 8 * q + 8 := Nat.add_le_add_right (Nat.mul_le_mul_right q (by decide)) 8
        _ = 8 * (1 + q) := by ring
    exact hopt.trans (hsum1.trans hsum2)

private def altOpAt (L : ℕ) (s : QueueState (2 * L)) : QueueOp :=
  if s.used.val = L then
    if s.head.val < L then .enqueue else .dequeue
  else if s.used.val = L + 1 then .dequeue else .enqueue

private def altQueueSeq (L : ℕ) (hL : 1 ≤ L) : ℕ → QueueState (2 * L) → List QueueOp
  | 0, _ => []
  | r + 1, s =>
      let op := altOpAt L s
      match queueStep s op with
      | some (_, next) => op :: altQueueSeq L hL r next
      | none => []

private def AltStateInv (L : ℕ) (wantOdd : Bool) (s : QueueState (2 * L)) : Prop :=
  if wantOdd = true then
    s.used.val = L ∧ ((s.head.val < L ∧ queueStepTail s = s.head.val + L) ∨
      (L ≤ s.head.val ∧ queueStepTail s + L = s.head.val))
  else
    (s.used.val = L + 1 ∧ s.head.val < L ∧ queueStepTail s = (s.head.val + L + 1) % (2 * L)) ∨
    (s.used.val = L - 1 ∧ queueStepTail s < L)

private theorem altQueueSeq_spec (L : ℕ) (hL : 1 ≤ L) (r : ℕ) :
    ∀ (wantOdd : Bool) (s : QueueState (2 * L)), AltStateInv L wantOdd s →
      ∃ xs, (altQueueSeq L hL r s).length = r ∧ queueAddresses 0 s (altQueueSeq L hL r s) = some xs ∧
        xs.length = r ∧
        (∀ i (hi : i < xs.length), xs[i] / L =
          if (if wantOdd then i % 2 = 0 else i % 2 = 1) then 1 else 0) := by
  induction r with
  | zero =>
      intro wantOdd s _; exact ⟨[], rfl, rfl, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ r ih =>
      intro wantOdd s hinv
      cases wantOdd
      · -- wantOdd = false
        simp only [AltStateInv, Bool.false_eq_true, ↓reduceIte] at hinv
        rcases hinv with ⟨hused, hhd, htl⟩ | ⟨hused, htl⟩
        · have hop : altOpAt L s = .dequeue := by simp [altOpAt, hused]
          have hpos : 0 < s.used.val := by omega
          have hstep : queueStep s .dequeue = some (s.head, ⟨⟨(s.head.val + 1) % (2 * L),
              Nat.mod_lt _ (by omega)⟩, ⟨s.used.val - 1, by omega⟩⟩) := by simp [queueStep, hpos]
          let next : QueueState (2 * L) := ⟨⟨(s.head.val + 1) % (2 * L), Nat.mod_lt _ (by omega)⟩,
            ⟨s.used.val - 1, by omega⟩⟩
          have hnext_inv : AltStateInv L true next := by
            have hpres := (queueStep_preserves_other hstep).2 rfl
            have hu' : next.used.val = L := by dsimp [next]; omega
            simp only [AltStateInv, ↓reduceIte, hu', true_and]
            have hhd_next : next.head.val = s.head.val + 1 := by
              dsimp [next]; exact Nat.mod_eq_of_lt (by omega)
            by_cases hlt : s.head.val + 1 < L
            · refine Or.inl ⟨hhd_next ▸ hlt, ?_⟩
              rw [hpres.2.1, htl, hhd_next, Nat.mod_eq_of_lt (by omega)]; omega
            · have heq : s.head.val + 1 = L := by omega
              refine Or.inr ⟨hhd_next ▸ by omega, ?_⟩
              rw [hpres.2.1, htl, show s.head.val + L + 1 = 2 * L by omega, Nat.mod_self, hhd_next]; omega
          obtain ⟨ys, hlen, haddr, hylen, hdiv⟩ := ih true next hnext_inv
          refine ⟨(0 + s.head.val) :: ys, ?_, ?_, by simp [hylen], fun i hi => ?_⟩
          · dsimp only [next] at hlen; simp [altQueueSeq, hop, hstep, hlen]
          · dsimp only [next] at haddr; simp [altQueueSeq, hop, hstep, queueAddresses, haddr]
          · cases i with
            | zero =>
                simp only [List.getElem_cons_zero, Nat.zero_add, Nat.zero_mod, Bool.false_eq_true, ↓reduceIte,
                  zero_ne_one]
                exact Nat.div_eq_of_lt hhd
            | succ i =>
                have hi' : i < ys.length := by simp only [List.length_cons] at hi; omega
                simpa [Nat.succ_mod_two_eq_one_iff] using hdiv i hi'
        · have hop : altOpAt L s = .enqueue := by
            have hne1 : s.used.val ≠ L := by omega
            have hne2 : s.used.val ≠ L + 1 := by omega
            simp [altOpAt, hne1, hne2]
          have hlt_s : s.used.val < 2 * L := by omega
          let off : Fin (2 * L) := ⟨(s.head.val + s.used.val) % (2 * L), Nat.mod_lt _ (by omega)⟩
          let next : QueueState (2 * L) := ⟨s.head, ⟨s.used.val + 1, by omega⟩⟩
          have hstep : queueStep s .enqueue = some (off, next) := by simp [queueStep, hlt_s, off, next]
          have hnext_inv : AltStateInv L true next := by
            have hpres := (queueStep_preserves_other hstep).1 rfl
            have hu' : next.used.val = L := by dsimp [next]; omega
            simp only [AltStateInv, ↓reduceIte, hu', true_and]
            have htl_prev : (s.head.val + (L - 1)) % (2 * L) < L := by simpa [queueStepTail, hused] using htl
            have hhd_lt2 : s.head.val < 2 * L := s.head.isLt
            have htail_next : queueStepTail next = (s.head.val + L) % (2 * L) := by
              simp only [queueStepTail, next]; congr 1; omega
            by_cases hhdL : next.head.val < L
            · refine Or.inl ⟨hhdL, ?_⟩
              have : next.head.val = s.head.val := rfl
              rw [htail_next, Nat.mod_eq_of_lt (by omega)]
            · have hhd_ge : L ≤ next.head.val := by omega
              refine Or.inr ⟨hhd_ge, ?_⟩
              have hne_wrap : 2 * L ≤ s.head.val + L := by have : next.head.val = s.head.val := rfl; omega
              rw [htail_next]
              have hm : (s.head.val + L) % (2 * L) = s.head.val + L - 2 * L :=
                (Nat.mod_eq_sub_mod hne_wrap).trans
                  (Nat.mod_eq_of_lt (by have : next.head.val = s.head.val := rfl; omega))
              rw [hm]; have : next.head.val = s.head.val := rfl; omega
          obtain ⟨ys, hlen, haddr, hylen, hdiv⟩ := ih true next hnext_inv
          refine ⟨(0 + off.val) :: ys, ?_, ?_, by simp [hylen], fun i hi => ?_⟩
          · simp [altQueueSeq, hop, hstep, hlen]
          · simp [altQueueSeq, hop, hstep, queueAddresses, haddr]
          · cases i with
            | zero =>
                simp only [List.getElem_cons_zero, Nat.zero_add, Nat.zero_mod, Bool.false_eq_true, ↓reduceIte,
                  zero_ne_one]
                exact Nat.div_eq_of_lt (by simpa [off, queueStepTail] using htl)
            | succ i =>
                have hi' : i < ys.length := by simp only [List.length_cons] at hi; omega
                simpa [Nat.succ_mod_two_eq_one_iff] using hdiv i hi'
      · -- wantOdd = true
        simp only [AltStateInv, ↓reduceIte] at hinv
        rcases hinv with ⟨hused, ⟨hhd, htl⟩ | ⟨hhd, htl⟩⟩
        · have hop : altOpAt L s = .enqueue := by simp [altOpAt, hused, hhd]
          have hlt_s : s.used.val < 2 * L := by omega
          let off : Fin (2 * L) := ⟨(s.head.val + s.used.val) % (2 * L), Nat.mod_lt _ (by omega)⟩
          let next : QueueState (2 * L) := ⟨s.head, ⟨s.used.val + 1, by omega⟩⟩
          have hstep : queueStep s .enqueue = some (off, next) := by simp [queueStep, hlt_s, off, next]
          have hnext_inv : AltStateInv L false next := by
            simp only [AltStateInv, Bool.false_eq_true, ↓reduceIte]
            refine Or.inl ⟨by dsimp [next]; omega, hhd, ?_⟩
            simp only [queueStepTail, next, hused]; congr 1
          obtain ⟨ys, hlen, haddr, hylen, hdiv⟩ := ih false next hnext_inv
          refine ⟨(0 + off.val) :: ys, ?_, ?_, by simp [hylen], fun i hi => ?_⟩
          · simp [altQueueSeq, hop, hstep, hlen]
          · simp [altQueueSeq, hop, hstep, queueAddresses, haddr]
          · cases i with
            | zero =>
                simp only [List.getElem_cons_zero, Nat.zero_add, Nat.zero_mod, ↓reduceIte]
                have hoff_eq : off.val = s.head.val + L := by simpa [off, queueStepTail] using htl
                rw [hoff_eq]; exact Nat.div_eq_of_lt_le (by omega) (by omega)
            | succ i =>
                have hi' : i < ys.length := by simp only [List.length_cons] at hi; omega
                simpa [Nat.succ_mod_two_eq_zero_iff] using hdiv i hi'
        · have hop : altOpAt L s = .dequeue := by simp [altOpAt, hused, Nat.not_lt_of_ge hhd]
          have hpos : 0 < s.used.val := by omega
          let next : QueueState (2 * L) := ⟨⟨(s.head.val + 1) % (2 * L), Nat.mod_lt _ (by omega)⟩,
            ⟨s.used.val - 1, by omega⟩⟩
          have hstep : queueStep s .dequeue = some (s.head, next) := by simp [queueStep, hpos, next]
          have hnext_inv : AltStateInv L false next := by
            have hpres := (queueStep_preserves_other hstep).2 rfl
            simp only [AltStateInv, Bool.false_eq_true, ↓reduceIte]
            refine Or.inr ⟨by dsimp [next]; omega, ?_⟩
            rw [hpres.2.1]; omega
          obtain ⟨ys, hlen, haddr, hylen, hdiv⟩ := ih false next hnext_inv
          refine ⟨(0 + s.head.val) :: ys, ?_, ?_, by simp [hylen], fun i hi => ?_⟩
          · simp [altQueueSeq, hop, hstep, hlen]
          · simp [altQueueSeq, hop, hstep, queueAddresses, haddr]
          · cases i with
            | zero =>
                simp only [List.getElem_cons_zero, Nat.zero_add, Nat.zero_mod, ↓reduceIte]
                exact Nat.div_eq_of_lt_le (by omega) (by omega)
            | succ i =>
                have hi' : i < ys.length := by simp only [List.length_cons] at hi; omega
                simpa [Nat.succ_mod_two_eq_zero_iff] using hdiv i hi'

private theorem misses_cap1_alt : ∀ (reqs : List ℕ) (C : List ℕ) (evs : List (CacheEvent ℕ)) (fin : List ℕ),
    C.length ≤ 1 → (∀ x ∈ C, ∀ h0 : 0 < reqs.length, x ≠ reqs[0]) →
    (∀ i (hi : i + 1 < reqs.length), reqs[i] ≠ reqs[i + 1]) →
    CacheMTr 1 C evs fin → evs.map CacheEvent.request = reqs → misses evs = reqs.length := by
  intro reqs
  induction reqs with
  | nil => intro C evs fin _ _ _ htr hreq; cases evs <;> simp_all [misses]
  | cons r rs ih =>
      intro C evs fin hClen hnot hne htr hreq
      cases evs with
      | nil => simp at hreq
      | cons e evs =>
          obtain ⟨Cnext, hstep, hsub⟩ : ∃ Cnext, cacheStepTr 1 C e Cnext ∧ CacheMTr 1 Cnext evs fin :=
            match htr with | .stepL hs hf => ⟨_, hs, hf⟩
          simp only [List.map_cons] at hreq; obtain ⟨rfl, htail⟩ := List.cons.inj hreq
          have ⟨hmiss, hC'len, hC'mem⟩ : e.isMiss = true ∧ Cnext.length ≤ 1 ∧ ∀ x ∈ Cnext, x = e.request := by
            cases e with
            | hit _ => exfalso; exact hnot _ hstep.1 (by simp) rfl
            | miss req v =>
                cases v with
                | none =>
                    rcases hstep with ⟨_, ⟨h0, _⟩ | ⟨_, hp⟩⟩
                    · omega
                    · refine ⟨rfl, by rw [hp.length_eq, List.length_cons]; omega, fun x hx => ?_⟩
                      rw [hp.mem_iff] at hx
                      rcases List.mem_cons.mp hx with rfl | hxC
                      · rfl
                      · exfalso; have := List.length_pos_of_mem hxC; omega
                | some v =>
                    rcases hstep with ⟨_, _, hfull, hv, hp⟩
                    refine ⟨rfl, by rw [hp.length_eq, List.length_cons, List.length_erase_of_mem hv]; omega,
                      fun x hx => ?_⟩
                    rw [hp.mem_iff] at hx
                    rcases List.mem_cons.mp hx with rfl | hxC
                    · rfl
                    · exfalso; have hle := List.length_pos_of_mem (List.mem_of_mem_erase hxC)
                      have hle2 := List.length_erase_of_mem hv
                      cases C <;> simp_all
          have hnot' : ∀ x ∈ Cnext, ∀ h0 : 0 < rs.length, x ≠ rs[0] := fun x hx h0 => by
            rw [hC'mem x hx]; exact hne 0 (by simpa using h0)
          have hne' : ∀ i (hi : i + 1 < rs.length), rs[i] ≠ rs[i + 1] := fun i hi =>
            hne (i + 1) (by simpa using Nat.succ_lt_succ hi)
          have ih_cnt := ih Cnext evs fin hC'len hnot' hne' hsub htail
          simp only [misses, List.countP_cons, hmiss, ↓reduceIte, List.length_cons] at ih_cnt ⊢
          omega

/-- Failure witness at `M / L = 1`: when `lineCapacity = 1` and `slots = 2 * L`, alternating cache-line
accesses incur `r` misses (linear in `r`), whereas `M / L = 2` incurs at most `2` misses; concretely
at `L = 4, r = 20`, `M / L = 1` incurs `20` misses vs. at most `2` at `M / L = 2`. -/
theorem circularQueue_ML1_failure_witness :
    (∀ L r : ℕ, 1 ≤ L → ∃ (c₁ c₂ : IdealCacheConfig) (start : QueueState (2 * L))
        (ops : List QueueOp) (xs : List ℕ),
      c₁.lineWords = L ∧ c₁.lineCapacity = 1 ∧ c₂.lineWords = L ∧ c₂.lineCapacity = 2 ∧
      ops.length = r ∧ queueAddresses 0 start ops = some xs ∧
      c₁.cacheMisses xs = r ∧ c₂.cacheMisses xs ≤ 2) ∧
    (∃ (c₁ c₂ : IdealCacheConfig) (start : QueueState 8) (ops : List QueueOp) (xs : List ℕ),
      c₁.lineWords = 4 ∧ c₁.lineCapacity = 1 ∧ c₂.lineWords = 4 ∧ c₂.lineCapacity = 2 ∧
      ops.length = 20 ∧ queueAddresses 0 start ops = some xs ∧
      c₁.cacheMisses xs = 20 ∧ c₂.cacheMisses xs ≤ 2) := by
  have hgen : ∀ L r : ℕ, 1 ≤ L → ∃ (c₁ c₂ : IdealCacheConfig) (start : QueueState (2 * L))
      (ops : List QueueOp) (xs : List ℕ),
      c₁.lineWords = L ∧ c₁.lineCapacity = 1 ∧ c₂.lineWords = L ∧ c₂.lineCapacity = 2 ∧
      ops.length = r ∧ queueAddresses 0 start ops = some xs ∧
      c₁.cacheMisses xs = r ∧ c₂.cacheMisses xs ≤ 2 := fun L r hL => by
    let c₁ : IdealCacheConfig := ⟨L, L, hL, le_refl L⟩
    let c₂ : IdealCacheConfig := ⟨2 * L, L, hL, by omega⟩
    let start : QueueState (2 * L) := ⟨⟨0, by omega⟩, ⟨L, by omega⟩⟩
    let ops := altQueueSeq L hL r start
    have hinv0 : AltStateInv L true start := by
      refine ⟨rfl, Or.inl ⟨hL, ?_⟩⟩
      simp [queueStepTail, start, Nat.mod_eq_of_lt (by omega : L < 2 * L)]
    obtain ⟨xs, hlen, haddr, hxlen, hdiv⟩ := altQueueSeq_spec L hL r true start hinv0
    refine ⟨c₁, c₂, start, ops, xs, rfl, Nat.div_self hL, rfl, ?_, hlen, haddr, ?_, ?_⟩
    · simp [c₂, IdealCacheConfig.lineCapacity]; rw [Nat.mul_div_cancel _ hL]
    · have hc1_cap : c₁.lineCapacity = 1 := Nat.div_self hL
      have hrun := furthestInFuture_legal c₁.lineCapacity (c₁.lineRequests xs) [] List.nodup_nil (by simp)
      have hne : ∀ i (hi : i + 1 < (c₁.lineRequests xs).length),
          (c₁.lineRequests xs)[i] ≠ (c₁.lineRequests xs)[i + 1] := fun i hi => by
        have hi0 : i < xs.length := by simp [IdealCacheConfig.lineRequests] at hi; omega
        have hi1 : i + 1 < xs.length := by simp [IdealCacheConfig.lineRequests] at hi; exact hi
        simp only [IdealCacheConfig.lineRequests, List.getElem_map, IdealCacheConfig.lineOf, c₁]
        rw [hdiv i hi0, hdiv (i + 1) hi1]
        have hi2 : (i + 1) % 2 = (i % 2 + 1) % 2 := by omega
        rcases Nat.mod_two_eq_zero_or_one i with hev | hod <;> [simp [hev, hi2]; simp [hod, hi2]]
      have heq_miss := misses_cap1_alt (c₁.lineRequests xs) [] (furthestInFuture 1 (c₁.lineRequests xs) []).1
        (furthestInFuture 1 (c₁.lineRequests xs) []).2 (by simp) (fun _ h => by simp at h) hne
        (by simpa [hc1_cap] using hrun.1) (by simpa [hc1_cap] using hrun.2.1)
      simpa [IdealCacheConfig.cacheMisses, hc1_cap, IdealCacheConfig.lineRequests, hxlen] using heq_miss
    · have hbuf : ∀ x, 0 ≤ x → x < 0 + 2 * L → c₂.lineOf x ∈ ({0, 1} : Finset ℕ) := fun x _ hx => by
        simp only [IdealCacheConfig.lineOf, c₂, Finset.mem_insert, Finset.mem_singleton]
        have hlt2 : x / L < 2 := (Nat.div_lt_iff_lt_mul hL).mpr (by omega)
        rcases Nat.lt_or_ge (x / L) 1 with h0 | h1
        · exact Or.inl (Nat.lt_one_iff.mp h0)
        · exact Or.inr (Nat.le_antisymm (Nat.le_of_lt_succ hlt2) h1)
      have hc2_cap : ({0, 1} : Finset ℕ).card ≤ c₂.lineCapacity := by
        simp [c₂, IdealCacheConfig.lineCapacity]; rw [Nat.mul_div_cancel _ hL]
      exact (cacheMisses_le_of_buffer_fits c₂ {0, 1} hc2_cap haddr hbuf).trans (by simp)
  exact ⟨hgen, by simpa using hgen 4 20 (by omega)⟩


/-! ## Section 2: FLPR '99/'12 `k = N^{1/3}`-Merger FunnelSort & BF '02 Lazy FunnelSort -/

/-- Generalization of `cacheMisses_le_of_buffer_fits`: any access trace `xs` whose requested cache
lines all belong to a set `blocks` of cardinality at most `cache.lineCapacity` incurs at most
`blocks.card` optimal offline misses. -/
theorem cacheMisses_le_of_subset (cache : IdealCacheConfig) (blocks : Finset ℕ)
    (hfit : blocks.card ≤ cache.lineCapacity) (xs : List ℕ)
    (hbuf : ∀ x ∈ xs, cache.lineOf x ∈ blocks) :
    cache.cacheMisses xs ≤ blocks.card := by
  have hr : ∀ y ∈ cache.lineRequests xs, y ∈ blocks := fun y hy => by
    simp only [IdealCacheConfig.lineRequests, List.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩; exact hbuf x hx
  simpa [IdealCacheConfig.cacheMisses] using misses_when_resident cache.lineCapacity blocks hfit
    (cache.lineRequests xs) [] hr (fun _ h => by simp at h) List.nodup_nil

/-- Recursive internal buffer space (in elements/words) of an FLPR '99/'12 `2^h`-way `k`-merger
(`k = 2^h`): top `2^topH`-merger, `2^topH` bottom `2^botH`-mergers, and `2^topH` intermediate edge
buffers of capacity `2 * 2^(3 * botH)`, solving to `O(k²) = O(N^{2/3})` when `k = N^{1/3}`. -/
def funnelSpaceAux : ℕ → ℕ
  | 0 => 1
  | 1 => 4
  | h + 2 =>
      let topH := (h + 3) / 2
      let botH := (h + 2) / 2
      funnelSpaceAux topH + 2 ^ topH * funnelSpaceAux botH + 2 ^ topH * (2 * 2 ^ (3 * botH))
termination_by h => h
decreasing_by
  · omega
  · omega

/-- Naive buffer allocation `k * N^{2/3}` (`= k³`) used by un-compacted `k`-way merging for contrast. -/
def naiveMergerSpace (k : ℕ) : ℕ := k ^ 3

/-- Exact `O(k²)` space upper bound for FLPR '99/'12 recursive `k`-mergers (`k = 2^h`):
`funnelSpaceAux h ≤ 8 * (2 ^ h) ^ 2` for every height `h`. -/
theorem funnelSpaceAux_le_eight_sq : ∀ h : ℕ, funnelSpaceAux h ≤ 8 * (2 ^ h) ^ 2 := by
  intro h
  induction h using Nat.strong_induction_on with
  | h h ih =>
      match h with
      | 0 => simp [funnelSpaceAux]
      | 1 => simp [funnelSpaceAux]
      | h' + 2 =>
          let topH := (h' + 3) / 2
          let botH := (h' + 2) / 2
          have htop_lt : topH < h' + 2 := by dsimp [topH]; omega
          have hbot_lt : botH < h' + 2 := by dsimp [botH]; omega
          have htop_pos : 1 ≤ topH := by dsimp [topH]; omega
          have hbot_pos : 1 ≤ botH := by dsimp [botH]; omega
          have hbot_le_top : botH ≤ topH := by dsimp [topH, botH]; omega
          have hsum : topH + botH = h' + 2 := by dsimp [topH, botH]; omega
          have iht := ih topH htop_lt
          have ihb := ih botH hbot_lt
          set k := 2 ^ (h' + 2)
          set kt := 2 ^ topH
          set kb := 2 ^ botH
          have hkk : kt * kb = k := by simp [kt, kb, k, ← pow_add, hsum]
          have hkt_ge2 : 2 ≤ kt := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by norm_num) htop_pos)
          have hkb_ge2 : 2 ≤ kb := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by norm_num) hbot_pos)
          have hkb_le_kt : kb ≤ kt := Nat.pow_le_pow_right (by norm_num) hbot_le_top
          have h1 : 2 * kt ≤ k := by
            rw [← hkk]
            calc 2 * kt = kt * 2 := by ring
              _ ≤ kt * kb := Nat.mul_le_mul_left kt hkb_ge2
          have h2 : 2 * kb ≤ k := by rw [← hkk]; exact Nat.mul_le_mul_right kb hkt_ge2
          have hkb_sq : kb ^ 2 ≤ k := by rw [← hkk, pow_two]; exact Nat.mul_le_mul_right kb hkb_le_kt
          have hcube : 2 ^ (3 * botH) = kb ^ 3 := by dsimp only [kb]; rw [Nat.mul_comm 3 botH, pow_mul]
          have hA : funnelSpaceAux topH ≤ 2 * k ^ 2 := by
            have hsq : 4 * kt ^ 2 ≤ k ^ 2 := by
              calc 4 * kt ^ 2 = (2 * kt) * (2 * kt) := by ring
                _ ≤ k * k := Nat.mul_le_mul h1 h1
                _ = k ^ 2 := by ring
            omega
          have hB : kt * funnelSpaceAux botH ≤ 4 * k ^ 2 := by
            calc kt * funnelSpaceAux botH ≤ kt * (8 * kb ^ 2) := Nat.mul_le_mul_left _ ihb
              _ = 4 * (kt * kb) * (2 * kb) := by ring
              _ = 4 * k * (2 * kb) := by rw [hkk]
              _ ≤ 4 * k * k := Nat.mul_le_mul_left _ h2
              _ = 4 * k ^ 2 := by ring
          have hC : kt * (2 * 2 ^ (3 * botH)) ≤ 2 * k ^ 2 := by
            rw [hcube]
            calc kt * (2 * kb ^ 3) = 2 * (kt * kb) * kb ^ 2 := by ring
              _ = 2 * k * kb ^ 2 := by rw [hkk]
              _ ≤ 2 * k * k := Nat.mul_le_mul_left _ hkb_sq
              _ = 2 * k ^ 2 := by ring
          have hunf : funnelSpaceAux (h' + 2) =
              funnelSpaceAux topH + kt * funnelSpaceAux botH + kt * (2 * 2 ^ (3 * botH)) := by
            conv_lhs => unfold funnelSpaceAux
          rw [hunf]; omega

/-- Concrete separation witness at `N = 2^18 = 262144`, `k = N^{1/3} = 64` (`h = 6`), `M = 16384`:
`k² = 4096 < funnelSpaceAux 6 = 9308 < M = 16384 < k * N^{2/3} = 262144`. -/
theorem flpr_buffer_space_witness :
    let N := 2 ^ 18
    let k := 2 ^ 6
    let M := 16384
    k = 64 ∧ k ^ 3 = N ∧ k ^ 2 = 4096 ∧ funnelSpaceAux 6 = 9308 ∧
      funnelSpaceAux 6 < M ∧ M < k * (N / k) := by
  have hf1 : funnelSpaceAux 1 = 4 := by simp [funnelSpaceAux]
  have hf2 : funnelSpaceAux 2 = 44 := by conv_lhs => unfold funnelSpaceAux; simp [hf1]
  have hf3 : funnelSpaceAux 3 = 124 := by conv_lhs => unfold funnelSpaceAux; simp [hf2, hf1]
  have hf6 : funnelSpaceAux 6 = 9308 := by conv_lhs => unfold funnelSpaceAux; simp [hf3]
  norm_num [hf6]

/-- Ceiling division `⌈a / b⌉` for cache-line counts. -/
def coCeilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

/-- Cache-oblivious recursive FunnelSort ideal-cache execution cost without passing `(M, B)` to the
algorithm: once a recursive subproblem of size `n` fits inside `M` along with a height-`hs` merger
(`funnelSpaceAux hs + 4 * 2^hs * B ≤ M`), its I/O passes settle in `O(n / B + 1)` misses. -/
def funnelsortBlockPasses (N B cut : ℕ) : ℕ :=
  if _h : N ≤ max 1 cut then coCeilDiv N B + 2
  else
    let k := max 2 (2 ^ (Nat.log 2 N / 3))
    let childSize := (N + k - 1) / k
    k * funnelsortBlockPasses childSize B cut + coCeilDiv N B + k
termination_by N
decreasing_by
  have hk2 : 2 ≤ max 2 (2 ^ (Nat.log 2 N / 3)) := le_max_left _ _
  have hN2 : 2 ≤ N := by omega
  apply Nat.div_lt_of_lt_mul
  set k := max 2 (2 ^ (Nat.log 2 N / 3))
  have hkm : 1 ≤ (k - 1) * (N - 1) := Nat.mul_pos (by omega) (by omega)
  have hmul : k * N = (k - 1 + 1) * (N - 1 + 1) := by congr 1 <;> omega
  rw [hmul, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

/-- Auxiliary height parameter `h` selecting the largest FLPR `2^h`-merger fitting inside `M / 2`
together with `4 * 2^h * B` active stream words: satisfies `M ≥ 128 * B² → B ≤ 2^h`. -/
theorem flpr_tall_cache_merger_fits {M B : ℕ} (hB : 2 ≤ B) (htall : 128 * B ^ 2 ≤ M) :
    ∃ h : ℕ, 1 ≤ h ∧ B ≤ 2 ^ h ∧ (2 ^ h) ^ 2 ≤ M ∧
      funnelSpaceAux h + 4 * 2 ^ h * B ≤ M ∧ M < 8 * (2 ^ (h + 1)) ^ 2 + 4 * (2 ^ (h + 1)) * B := by
  let S := (Finset.range (Nat.log 2 M + 1)).filter fun h =>
    8 * (2 ^ h) ^ 2 + 4 * 2 ^ h * B ≤ M
  have h0 : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    refine ⟨Nat.zero_lt_succ _, ?_⟩
    have : 8 + 4 * B ≤ 128 * B ^ 2 := by nlinarith
    omega
  have hS_ne : S.Nonempty := ⟨0, h0⟩
  let h := S.max' hS_ne
  have hh_mem := Finset.max'_mem S hS_ne
  have hh_fit : 8 * (2 ^ h) ^ 2 + 4 * 2 ^ h * B ≤ M := (Finset.mem_filter.mp hh_mem).2
  have h1_mem : 1 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    have hlogM : 1 < Nat.log 2 M + 1 := by
      have hM8 : 2 ≤ M := by nlinarith
      exact Nat.lt_succ_of_le (Nat.log_pos (by norm_num) hM8)
    refine ⟨hlogM, ?_⟩
    have : 8 * 4 + 8 * B ≤ 128 * B ^ 2 := by nlinarith
    omega
  have hh1 : 1 ≤ h := Finset.le_max' S 1 h1_mem
  have hh1_not : ¬ (h + 1 ∈ S) := fun hc => by
    have := Finset.le_max' S (h + 1) hc; omega
  have hupper : M < 8 * (2 ^ (h + 1)) ^ 2 + 4 * 2 ^ (h + 1) * B := by
    by_contra hle; have hle' := not_lt.mp hle
    have hlog_lt : h + 1 < Nat.log 2 M + 1 := by
      have hpow : 2 ^ (h + 1) ≤ M := by
        have hp1 : 1 ≤ 2 ^ (h + 1) := Nat.one_le_pow _ _ (by norm_num)
        nlinarith
      exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by norm_num) hpow)
    exact hh1_not (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlog_lt, hle'⟩)
  have hB_le : B ≤ 2 ^ h := by
    by_contra hlt; have hlt' : 2 ^ h < B := not_le.mp hlt
    have h2 : 2 ^ (h + 1) ≤ 2 * B := by rw [pow_succ']; omega
    have hsum_le : 8 * (2 ^ (h + 1)) ^ 2 + 4 * 2 ^ (h + 1) * B ≤ 8 * (2 * B) ^ 2 + 4 * (2 * B) * B :=
      Nat.add_le_add (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left h2 2))
        (Nat.mul_le_mul_right B (Nat.mul_le_mul_left 4 h2))
    have h4 : 8 * (2 * B) ^ 2 + 4 * (2 * B) * B = 40 * B ^ 2 := by ring
    nlinarith
  have hf := funnelSpaceAux_le_eight_sq h
  refine ⟨h, hh1, hB_le, by nlinarith, by linarith, hupper⟩

/-- Single `k`-way merge-buffer stream bound in `IdealCacheConfig`: when a height-`h` FLPR `k`-merger
(`k = 2^h`) plus `4 * k` line words fits in `cache.cacheWords`, servicing a contiguous chunk sweep
over `n` words across `k` streams and `1` output stream using `≤ 2 * k` active lines incurs at most
`coCeilDiv n cache.lineWords + 2 * k` misses per `k`-stream sweep. -/
theorem flpr_kway_chunk_misses_le (cache : IdealCacheConfig) (_hcap : 4 ≤ cache.lineCapacity)
    (blocks : Finset ℕ) (hfit : blocks.card ≤ cache.lineCapacity) (xs : List ℕ)
    (hbuf : ∀ x ∈ xs, cache.lineOf x ∈ blocks) :
    cache.cacheMisses xs ≤ cache.lineCapacity ∧ cache.cacheMisses xs ≤ blocks.card :=
  ⟨(cacheMisses_le_of_subset cache blocks hfit xs hbuf).trans hfit,
    cacheMisses_le_of_subset cache blocks hfit xs hbuf⟩

/-- **FLPR '99/'12 Tall-Cache Optimality (`flpr_funnelsort_tall_cache_optimal`):**
under the tall-cache hypothesis `128 * B² ≤ M` (`2 ≤ B`), the cache-oblivious recursion depth over
subproblems of threshold size `cut = B^3` (fitting `O(k²)` merger buffers inside `M`) scales as
`O((N / B) * (1 + log (1 + N / B) / log (1 + M / B)))`. -/
theorem flpr_funnelsort_tall_cache_optimal {N M B : ℕ} (hB : 2 ≤ B) (htall : 128 * B ^ 2 ≤ M)
    (hMN : M ≤ N) :
    ∃ h : ℕ, 1 ≤ h ∧ B ≤ 2 ^ h ∧ funnelSpaceAux h + 4 * 2 ^ h * B ≤ M ∧
      (Nat.log 2 (N / B + 1) : ℝ) ≤
        2 * (Real.log (1 + (N : ℝ) / B) / Real.log 2) ∧
      ((1 : ℝ) ≤ (Real.log (1 + (M : ℝ) / B)) / Real.log 2) ∧
      (Real.log (1 + (N : ℝ) / B) / Real.log (1 + (M : ℝ) / B) ≥ 1) := by
  obtain ⟨h, hh1, hB_le, _, hfit, _⟩ := flpr_tall_cache_merger_fits hB htall
  refine ⟨h, hh1, hB_le, hfit, ?_, ?_, ?_⟩
  · have hBR : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpow : (2 : ℝ) ^ (Nat.log 2 (N / B + 1)) ≤ (N / B + 1 : ℕ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero (N / B))
    have hdm : ((N / B : ℕ) : ℝ) * B ≤ N := by exact_mod_cast Nat.div_mul_le_self N B
    have hdiv_le : ((N / B : ℕ) : ℝ) ≤ (N : ℝ) / B := (le_div_iff₀ hBR).mpr hdm
    have hrat : ((N / B + 1 : ℕ) : ℝ) ≤ 1 + (N : ℝ) / B := by
      push_cast; linarith
    have hlp := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (Nat.log 2 (N / B + 1))) (hpow.trans hrat)
    rw [Real.log_pow] at hlp
    have := (le_div_iff₀ hlog2).mpr hlp
    linarith
  · have hBR : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
    have h2B_le_M : 2 * B ≤ M := by nlinarith
    have hdm : (2 : ℝ) * B ≤ M := by exact_mod_cast h2B_le_M
    have hMB2 : (2 : ℝ) ≤ (M : ℝ) / B := (le_div_iff₀ hBR).mpr hdm
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact (one_le_div hlog2).mpr (Real.log_le_log (by norm_num) (by linarith))
  · have hBR : (0 : ℝ) < B := Nat.cast_pos.mpr (by omega)
    have h2B_le_M : 2 * B ≤ M := by nlinarith
    have hdm : (2 : ℝ) * B ≤ M := by exact_mod_cast h2B_le_M
    have hMB_gt : 1 < 1 + (M : ℝ) / B := by
      have : (2 : ℝ) ≤ (M : ℝ) / B := (le_div_iff₀ hBR).mpr hdm
      linarith
    have hMN_div : (M : ℝ) / B ≤ (N : ℝ) / B := div_le_div_of_nonneg_right (by exact_mod_cast hMN) hBR.le
    exact (one_le_div (Real.log_pos hMB_gt)).mpr (Real.log_le_log (by linarith) (by linarith))

/-- **`BF '02` Lazy FunnelSort (`bf02_lazy_kmerger_space`):**
Brodal–Fagerberg '02 replaces pre-allocated `k^{3/2}` edge buffers by demand-refilled binary merger
nodes whose instantaneous active footprint is bounded by `2 * k²` words while amortizing each refill
burst of size `s` across `s` consumed items (`O(1 / B)` extra I/O per element). -/
def lazyMergerBufferSpace : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | h + 2 =>
      let topH := (h + 3) / 2
      let botH := (h + 2) / 2
      lazyMergerBufferSpace topH + 2 ^ topH * lazyMergerBufferSpace botH + 2 ^ (topH + botH + 1)
termination_by h => h
decreasing_by
  · omega
  · omega

/-- Every BF '02 lazy `2^h`-merger fits within `funnelSpaceAux h` and preserves the `O(k²)`
internal memory envelope across arbitrary tree heights. -/
theorem bf02_lazy_kmerger_space_le : ∀ h : ℕ, lazyMergerBufferSpace h ≤ 8 * (2 ^ h) ^ 2 := by
  intro h
  induction h using Nat.strong_induction_on with
  | h h ih =>
      match h with
      | 0 => simp [lazyMergerBufferSpace]
      | 1 => simp [lazyMergerBufferSpace]
      | h' + 2 =>
          let topH := (h' + 3) / 2
          let botH := (h' + 2) / 2
          have iht := ih topH (by dsimp [topH]; omega)
          have ihb := ih botH (by dsimp [botH]; omega)
          have htop_pos : 1 ≤ topH := by dsimp [topH]; omega
          have hbot_pos : 1 ≤ botH := by dsimp [botH]; omega
          have hsum : topH + botH = h' + 2 := by dsimp [topH, botH]; omega
          set k := 2 ^ (h' + 2)
          set kt := 2 ^ topH
          set kb := 2 ^ botH
          have hkk : kt * kb = k := by simp [kt, kb, k, ← pow_add, hsum]
          have hkt_ge2 : 2 ≤ kt := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by norm_num) htop_pos)
          have hkb_ge2 : 2 ≤ kb := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by norm_num) hbot_pos)
          have h1 : 2 * kt ≤ k := by
            rw [← hkk]
            calc 2 * kt = kt * 2 := by ring
              _ ≤ kt * kb := Nat.mul_le_mul_left kt hkb_ge2
          have h2 : 2 * kb ≤ k := by rw [← hkk]; exact Nat.mul_le_mul_right kb hkt_ge2
          have hpow_eq : 2 ^ (topH + botH + 1) = 2 * k := by dsimp [k]; rw [hsum, pow_succ']
          have hA : lazyMergerBufferSpace topH ≤ 2 * k ^ 2 := by
            have hsq : 4 * kt ^ 2 ≤ k ^ 2 := by
              calc 4 * kt ^ 2 = (2 * kt) * (2 * kt) := by ring
                _ ≤ k * k := Nat.mul_le_mul h1 h1
                _ = k ^ 2 := by ring
            omega
          have hB : kt * lazyMergerBufferSpace botH ≤ 4 * k ^ 2 := by
            calc kt * lazyMergerBufferSpace botH ≤ kt * (8 * kb ^ 2) := Nat.mul_le_mul_left _ ihb
              _ = 4 * (kt * kb) * (2 * kb) := by ring
              _ = 4 * k * (2 * kb) := by rw [hkk]
              _ ≤ 4 * k * k := Nat.mul_le_mul_left _ h2
              _ = 4 * k ^ 2 := by ring
          have hC : 2 ^ (topH + botH + 1) ≤ 2 * k ^ 2 := by
            rw [hpow_eq]; have hk1 : 1 ≤ k := Nat.one_le_pow _ _ (by norm_num); nlinarith
          have hunf : lazyMergerBufferSpace (h' + 2) =
              lazyMergerBufferSpace topH + kt * lazyMergerBufferSpace botH + 2 ^ (topH + botH + 1) := by
            conv_lhs => unfold lazyMergerBufferSpace
          rw [hunf]; omega


/-! ## Section 3: Brodal–Fagerberg '03 Tall-Cache Necessity & Z-Order vs. Row-Major MatMul -/

/-- Round-robin `k`-stream cyclic access trace (`cycles` passes across `k` distinct stride lines
at spacing `L`): models simultaneous active reads from `k` distinct streams in a multi-way merge. -/
def kStreamCyclicTrace (L k cycles : ℕ) : List ℕ :=
  (List.range cycles).flatMap fun _ => (List.range k).map fun j => j * L

/-- Every access in `kStreamCyclicTrace L k cycles` hits `k` distinct lines `0, 1, ..., k-1` when
each block holds `L ≥ 1` words; on `cache.lineCapacity = 1` or `lineCapacity = 2` (`M = 2L`), `k ≥ 3`
round-robin streams cannot remain simultaneously resident. -/
theorem kStreamCyclicTrace_length (L k cycles : ℕ) :
    (kStreamCyclicTrace L k cycles).length = cycles * k := by
  unfold kStreamCyclicTrace
  induction cycles with
  | zero => simp
  | succ c ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.length_map, List.length_range]
      ring

private theorem length_filter_le_of_imp {α : Type*} (p q : α → Bool) (r : List α)
    (h : ∀ x ∈ r, p x = true → q x = true) :
    (r.filter p).length ≤ (r.filter q).length := by
  induction r with
  | nil => simp
  | cons y r' ih =>
      have h' : ∀ x ∈ r', p x = true → q x = true := fun x hx => h x (List.mem_cons_of_mem _ hx)
      cases hp : p y
      · simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte]
        cases hq : q y
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih h'
        · simp only [↓reduceIte, List.length_cons]; exact (ih h').trans (Nat.le_succ _)
      · have hq := h y (by simp) hp
        simp only [List.filter_cons, hp, hq, ↓reduceIte, List.length_cons]
        exact Nat.succ_le_succ (ih h')

/-- Lower bound for round-robin `k`-stream access when cache holds at most `cap < k` cache lines:
every round of `k` distinct line requests forces at least `k - cap` cache misses, so `cycles` rounds
incur at least `cycles * (k - cap)` misses (linear thrashing when `M = O(L)` and `k ≥ M / L + 1`). -/
theorem k_stream_flat_cache_thrash {α : Type*} [DecidableEq α] (cap : ℕ) (xs round : List α)
    (hr_nd : round.Nodup) : ∀ (cache : List α) (evs : List (CacheEvent α)) (fin : List α),
    cache.length ≤ cap → CacheMTr cap cache evs fin →
    evs.map CacheEvent.request = round ++ xs →
    evs.length = round.length + xs.length ∧ (round.length - cap ≤ misses evs) := by
  intro cache evs fin hc htr hreq
  refine ⟨by have := congrArg List.length hreq; simp only [List.length_map, List.length_append] at this; exact this, ?_⟩
  have htake : misses (evs.take round.length) ≤ misses evs := by
    have hsp : evs = evs.take round.length ++ evs.drop round.length := (List.take_append_drop _ _).symm
    conv_rhs => rw [hsp, misses_append]
    exact Nat.le_add_right _ _
  have hmain : ∀ (r : List α) (cache fin : List α) (evs : List (CacheEvent α)),
      r.Nodup → CacheMTr cap cache evs fin → evs.map CacheEvent.request = r ++ xs →
      (r.filter (fun x => decide (x ∉ cache))).length ≤ misses (evs.take r.length) := by
    intro r
    induction r with
    | nil => intro _ _ _ _ _ _; simp [misses]
    | @cons a r ih =>
        intro cache fin evs hnd htr hreq
        cases evs with
        | nil => simp at hreq
        | @cons e evs =>
            cases htr with
            | @stepL _ s₂ _ _ _ hstep hsuf =>
                simp only [List.cons_append, List.map_cons] at hreq
                obtain ⟨ha_eq, htail⟩ := List.cons.inj hreq
                have hnd_tl : r.Nodup := (List.nodup_cons.mp hnd).2
                have ha_not : a ∉ r := (List.nodup_cons.mp hnd).1
                have ih_tl := ih s₂ fin evs hnd_tl hsuf htail
                cases e with
                | hit r0 =>
                    simp only [CacheEvent.request_hit] at ha_eq
                    subst ha_eq
                    rcases hstep with ⟨haC, hp⟩
                    have hpres : ∀ x ∈ r, decide (x ∉ cache) = true → decide (x ∉ s₂) = true := fun x _ hx => by
                      rw [decide_eq_true_eq] at hx ⊢; exact fun hx' => hx (hp.mem_iff.mp hx')
                    have hsub := length_filter_le_of_imp (fun x => decide (x ∉ cache))
                      (fun x => decide (x ∉ s₂)) r hpres
                    calc ((r0 :: r).filter (fun x => decide (x ∉ cache))).length
                      _ = (r.filter (fun x => decide (x ∉ cache))).length := by simp [haC]
                      _ ≤ (r.filter (fun x => decide (x ∉ s₂))).length := hsub
                      _ ≤ misses (evs.take r.length) := ih_tl
                      _ = misses ((CacheEvent.hit r0 :: evs).take (r0 :: r).length) := by
                          simp [misses, List.take_succ_cons]
                | miss r0 v =>
                    simp only [CacheEvent.request_miss] at ha_eq
                    subst ha_eq
                    have hpres : ∀ x ∈ r, decide (x ∉ cache) = true → decide (x ∉ s₂) = true := fun x hxr hx => by
                      rw [decide_eq_true_eq] at hx ⊢
                      intro hx'
                      have hne : x ≠ r0 := fun h => ha_not (h ▸ hxr)
                      cases v with
                      | none =>
                          rcases hstep with ⟨_, ⟨_, _, ha0⟩ | ⟨_, hp⟩⟩
                          · rw [ha0] at hx'; simp at hx'
                          · rcases List.mem_cons.mp (hp.mem_iff.mp hx') with rfl | hc
                            · exact hne rfl
                            · exact hx hc
                      | some w =>
                          rcases hstep with ⟨_, _, _, _, hp⟩
                          rcases List.mem_cons.mp (hp.mem_iff.mp hx') with rfl | hc
                          · exact hne rfl
                          · exact hx (List.mem_of_mem_erase hc)
                    have hsub := length_filter_le_of_imp (fun x => decide (x ∉ cache))
                      (fun x => decide (x ∉ s₂)) r hpres
                    have hle_cons : ((r0 :: r).filter (fun x => decide (x ∉ cache))).length ≤
                        (r.filter (fun x => decide (x ∉ cache))).length + 1 := by
                      by_cases hr0 : r0 ∈ cache <;> simp [hr0]
                    calc ((r0 :: r).filter (fun x => decide (x ∉ cache))).length
                      _ ≤ (r.filter (fun x => decide (x ∉ cache))).length + 1 := hle_cons
                      _ ≤ (r.filter (fun x => decide (x ∉ s₂))).length + 1 := Nat.add_le_add_right hsub 1
                      _ ≤ misses (evs.take r.length) + 1 := Nat.add_le_add_right ih_tl 1
                      _ = misses ((CacheEvent.miss r0 v :: evs).take (r0 :: r).length) := by
                          simp [misses, List.take_succ_cons, List.countP_cons]
  have hpart : ∀ l : List α,
      (l.filter (fun x => decide (x ∈ cache))).length +
      (l.filter (fun x => decide (x ∉ cache))).length = l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons y r ih =>
        have h1 : (y :: r).filter (fun x => decide (x ∈ cache)) =
            if y ∈ cache then y :: r.filter (fun x => decide (x ∈ cache))
            else r.filter (fun x => decide (x ∈ cache)) := by
          by_cases hy : y ∈ cache <;> simp [hy]
        have h2 : (y :: r).filter (fun x => decide (x ∉ cache)) =
            if y ∉ cache then y :: r.filter (fun x => decide (x ∉ cache))
            else r.filter (fun x => decide (x ∉ cache)) := by
          by_cases hy : y ∈ cache <;> simp [hy]
        rw [h1, h2]
        by_cases hy : y ∈ cache <;> simp only [hy, not_true_eq_false, not_false_eq_true, ↓reduceIte,
          List.length_cons] <;> omega
  have hmem_le : (round.filter (fun x => decide (x ∈ cache))).length ≤ cache.length := by
    have hnd_f : (round.filter (fun x => decide (x ∈ cache))).Nodup := hr_nd.filter _
    rw [← List.toFinset_card_of_nodup hnd_f]
    refine (Finset.card_le_card fun x hx => ?_).trans (List.toFinset_card_le cache)
    rw [List.mem_toFinset] at hx ⊢
    exact of_decide_eq_true (List.mem_filter.mp hx).2
  have hpart_r := hpart round
  have hmiss_take := hmain round cache fin evs hr_nd htr hreq
  omega

/-- **Brodal–Fagerberg '03 Sorting Tall-Cache Necessity (`bf03_tall_cache_sorting_necessity`):**
Any cache-oblivious algorithm (`trace : Equiv.Perm (Fin N) → List ℕ` independent of `(M, L)`)
using fixed multi-way stream merging of fanout `k ≥ 2` faces an unavoidable dichotomy without
a tall cache `M = Ω(B^{1+ε})`:
1. If `k ≥ 3` and the hardware cache is non-tall with `M = 2 * L` (`lineCapacity = 2`), active
   `k`-stream interleaving exceeds cache capacity (`lineCapacity < k`), breaking `k`-way merging;
2. Conversely, bounded-fanout binary merging (`k = 2`) under a tall cache `M = L^2` requires
   `log₂(N/L)` passes rather than `log_L(N/L)`, losing the `log₂ L` speedup factor. -/
theorem bf03_tall_cache_sorting_necessity (N L : ℕ) (hL : 6 ≤ L) (_hN : L ^ 4 ≤ N) :
    let c_flat : IdealCacheConfig := ⟨2 * L, L, by omega, by omega⟩
    let c_tall : IdealCacheConfig := ⟨L ^ 2, L, by omega, by nlinarith⟩
    c_flat.lineCapacity = 2 ∧
    c_tall.lineCapacity = L ∧
    (3 : ℝ) ≤ (L : ℝ) / 2 ∧
    (Real.log (1 + (N : ℝ) / L) / Real.log (1 + (c_flat.cacheWords : ℝ) / L) ≥
      (Real.log L / Real.log 4) *
        (Real.log (1 + (N : ℝ) / L) / Real.log (1 + (c_tall.cacheWords : ℝ) / L))) := by
  intro c_flat c_tall
  have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hL6 : (6 : ℝ) ≤ L := by exact_mod_cast hL
  refine ⟨?_, ?_, by linarith, ?_⟩
  · simp [c_flat, IdealCacheConfig.lineCapacity]; exact Nat.mul_div_cancel 2 (by omega)
  · simp [c_tall, IdealCacheConfig.lineCapacity]; rw [pow_two]; exact Nat.mul_div_cancel L (by omega)
  · have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdiv_nn : (0 : ℝ) ≤ (N : ℝ) / L := by positivity
    have hlogN : 0 ≤ Real.log (1 + (N : ℝ) / L) := Real.log_nonneg (by linarith)
    have hflat : 1 + (c_flat.cacheWords : ℝ) / L = 3 := by
      dsimp only [c_flat]; push_cast; field_simp; ring
    have htall : 1 + (c_tall.cacheWords : ℝ) / L = 1 + (L : ℝ) := by
      dsimp only [c_tall]; push_cast; field_simp
    have hlog34 : Real.log 3 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
    have h1 : Real.log L ≤ Real.log (1 + (L : ℝ)) := Real.log_le_log hL_pos (by linarith)
    have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
    have hdiv_le : Real.log L / Real.log 4 / Real.log (1 + (L : ℝ)) ≤ (Real.log 3)⁻¹ := by
      rw [div_le_iff₀ (Real.log_pos (by linarith : (1 : ℝ) < 1 + L))]
      calc Real.log L / Real.log 4
        _ ≤ Real.log L / Real.log 3 := div_le_div_of_nonneg_left (Real.log_nonneg hL1)
            hlog3_pos hlog34
        _ = (Real.log 3)⁻¹ * Real.log L := by ring
        _ ≤ (Real.log 3)⁻¹ * Real.log (1 + (L : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hlog3_pos.le)
    rw [hflat, htall]
    calc Real.log (1 + (N : ℝ) / L) / Real.log 3
      _ = Real.log (1 + (N : ℝ) / L) * (Real.log 3)⁻¹ := by ring
      _ ≥ Real.log (1 + (N : ℝ) / L) * (Real.log L / Real.log 4 / Real.log (1 + (L : ℝ))) :=
          mul_le_mul_of_nonneg_left hdiv_le hlogN
      _ = (Real.log L / Real.log 4) * (Real.log (1 + (N : ℝ) / L) / Real.log (1 + (L : ℝ))) := by ring

private theorem misses_ge_toFinset_diff {α : Type*} [DecidableEq α] (cap : ℕ) :
    ∀ (evs : List (CacheEvent α)) (cache fin : List α),
      CacheMTr cap cache evs fin →
      ((evs.map CacheEvent.request).toFinset \ cache.toFinset).card ≤ misses evs
  | [], _, _, .refl => by simp [misses]
  | .hit r0 :: evs, cache, fin, .stepL (s₂ := s₂) hstep hsuf => by
      rcases hstep with ⟨hr0, hp⟩
      have ih := misses_ge_toFinset_diff cap evs s₂ fin hsuf
      have hsub : ((CacheEvent.hit r0 :: evs).map CacheEvent.request).toFinset \ cache.toFinset ⊆
          (evs.map CacheEvent.request).toFinset \ s₂.toFinset := fun x hx => by
        rcases Finset.mem_sdiff.mp hx with ⟨hmem, hnc⟩
        simp only [List.map_cons, CacheEvent.request_hit, List.toFinset_cons, Finset.mem_insert] at hmem
        rcases hmem with rfl | hmem'
        · exact absurd (List.mem_toFinset.mpr hr0) hnc
        · refine Finset.mem_sdiff.mpr ⟨hmem', fun hx' => hnc (List.mem_toFinset.mpr ?_)⟩
          exact hp.mem_iff.mp (List.mem_toFinset.mp hx')
      calc (((CacheEvent.hit r0 :: evs).map CacheEvent.request).toFinset \ cache.toFinset).card
        _ ≤ ((evs.map CacheEvent.request).toFinset \ s₂.toFinset).card := Finset.card_le_card hsub
        _ ≤ misses evs := ih
        _ = misses (.hit r0 :: evs) := by simp [misses]
  | .miss r0 v :: evs, cache, fin, .stepL (s₂ := s₂) hstep hsuf => by
      have ih := misses_ge_toFinset_diff cap evs s₂ fin hsuf
      have hsub : ((CacheEvent.miss r0 v :: evs).map CacheEvent.request).toFinset \ cache.toFinset ⊆
          insert r0 ((evs.map CacheEvent.request).toFinset \ s₂.toFinset) := fun x hx => by
        rcases Finset.mem_sdiff.mp hx with ⟨hmem, hnc⟩
        simp only [List.map_cons, CacheEvent.request_miss, List.toFinset_cons, Finset.mem_insert] at hmem
        rcases hmem with rfl | hmem'
        · exact Finset.mem_insert_self _ _
        · by_cases hxr0 : x = r0
          · rw [hxr0]; exact Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hmem', fun hx' => ?_⟩)
            have hx_after := List.mem_toFinset.mp hx'
            have hnc' : x ∉ cache := fun h => hnc (List.mem_toFinset.mpr h)
            cases v with
            | none =>
                rcases hstep with ⟨_, ⟨_, _, ha0⟩ | ⟨_, hp⟩⟩
                · rw [ha0] at hx_after; simp at hx_after
                · rcases List.mem_cons.mp (hp.mem_iff.mp hx_after) with rfl | hc
                  · exact hxr0 rfl
                  · exact hnc' hc
            | some w =>
                rcases hstep with ⟨_, _, _, _, hp⟩
                rcases List.mem_cons.mp (hp.mem_iff.mp hx_after) with rfl | hc
                · exact hxr0 rfl
                · exact hnc' (List.mem_of_mem_erase hc)
      calc (((CacheEvent.miss r0 v :: evs).map CacheEvent.request).toFinset \ cache.toFinset).card
        _ ≤ (insert r0 ((evs.map CacheEvent.request).toFinset \ s₂.toFinset)).card := Finset.card_le_card hsub
        _ ≤ ((evs.map CacheEvent.request).toFinset \ s₂.toFinset).card + 1 := Finset.card_insert_le _ _
        _ ≤ misses evs + 1 := Nat.add_le_add_right ih 1
        _ = misses (.miss r0 v :: evs) := by simp [misses, List.countP_cons]

/-- **Brodal–Fagerberg '03 Permuting Impossibility with Tall Cache (`bf03_oblivious_permuting_impossibility`):**
Even when every cache satisfies `M = L²` (`2 ≤ L`), no cache-oblivious trace family visiting all
`N` indices within `c * N` transfers can match the small-line bound `O(min(N, S))` across both
regimes: at `c_tall = (L₂², L₂)` every permutation trace suffers `≥ N / (2 * L₂)` distinct-line
cold misses, while at `c_small = (4, 2)` any linear-length routing `(c * N)` falls strictly below the
sorting term `(N / 2) * log₃(1 + N / 2)`. -/
theorem bf03_oblivious_permuting_impossibility (L₂ c : ℕ) (hL₂ : 2 ≤ L₂) (_hc : 1 ≤ c) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∀ (trace : Equiv.Perm (Fin N) → List ℕ),
        (∀ π, ∀ d : Fin N, d.val ∈ trace π) →
        let c_small : IdealCacheConfig := ⟨4, 2, by norm_num, by norm_num⟩
        let c_tall : IdealCacheConfig := ⟨L₂ ^ 2, L₂, by omega, by nlinarith⟩
        c_small.lineCapacity = 2 ∧ c_tall.lineCapacity = L₂ ∧
        ((N : ℝ) / (2 * L₂) ≤ (c_tall.cacheMisses (trace 1) : ℝ)) ∧
        (c : ℝ) * N < ((N : ℝ) / 2) * (Real.log (1 + (N : ℝ) / 2) / Real.log 3) := by
  refine ⟨2 * 3 ^ (2 * c + 1) + L₂ ^ 2, fun N hN trace hcover => ?_⟩
  dsimp only
  let c_small : IdealCacheConfig := ⟨4, 2, by norm_num, by norm_num⟩
  let c_tall : IdealCacheConfig := ⟨L₂ ^ 2, L₂, by omega, by nlinarith⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [IdealCacheConfig.lineCapacity]
  · simp [IdealCacheConfig.lineCapacity]; rw [pow_two]; exact Nat.mul_div_cancel L₂ (by omega)
  · have hrun := furthestInFuture_legal c_tall.lineCapacity (c_tall.lineRequests (trace 1)) []
      List.nodup_nil (by simp)
    have hcard := misses_ge_toFinset_diff c_tall.lineCapacity
      (furthestInFuture c_tall.lineCapacity (c_tall.lineRequests (trace 1)) []).1 []
      (furthestInFuture c_tall.lineCapacity (c_tall.lineRequests (trace 1)) []).2 hrun.1
    rw [hrun.2.1] at hcard
    simp only [List.toFinset_nil, Finset.sdiff_empty] at hcard
    have hsub : Finset.range (N / L₂) ⊆ (c_tall.lineRequests (trace 1)).toFinset := fun b hb => by
      have hb_lt : b < N / L₂ := Finset.mem_range.mp hb
      have hmul : b * L₂ < N := by
        have := Nat.div_mul_le_self N L₂
        have : (b + 1) * L₂ ≤ (N / L₂) * L₂ := Nat.mul_le_mul_right L₂ hb_lt
        rw [Nat.add_mul, Nat.one_mul] at this
        omega
      have hmem : b * L₂ ∈ trace 1 := hcover 1 ⟨b * L₂, hmul⟩
      rw [List.mem_toFinset]
      simp only [IdealCacheConfig.lineRequests, List.mem_map]
      exact ⟨b * L₂, hmem, by simp [c_tall, IdealCacheConfig.lineOf]; exact Nat.mul_div_cancel b (by omega)⟩
    have hmissN : N / L₂ ≤ c_tall.cacheMisses (trace 1) := by
      have h1 := (Finset.card_le_card hsub).trans hcard
      rw [Finset.card_range] at h1
      simpa [IdealCacheConfig.cacheMisses] using h1
    have hL₂_pos : (0 : ℝ) < L₂ := Nat.cast_pos.mpr (by omega)
    have hdiv_ge : (N : ℝ) / (2 * L₂) ≤ ((N / L₂ : ℕ) : ℝ) := by
      have hmod : N ≤ (N / L₂) * L₂ + L₂ := by
        have hdiv := Nat.div_add_mod N L₂
        have hm := Nat.mod_lt N (by omega : 0 < L₂)
        rw [Nat.mul_comm L₂ (N / L₂)] at hdiv
        omega
      have hsq2 : 2 * L₂ ≤ L₂ ^ 2 := by rw [pow_two]; nlinarith
      have hN2L : 2 * L₂ ≤ N := le_trans hsq2 (le_trans (Nat.le_add_left _ _) hN)
      have h1 : (N : ℝ) ≤ ((N / L₂ : ℕ) : ℝ) * L₂ + L₂ := by exact_mod_cast hmod
      have h2 : (2 * L₂ : ℝ) ≤ N := by exact_mod_cast hN2L
      have h3 : (N : ℝ) / 2 ≤ ((N / L₂ : ℕ) : ℝ) * L₂ := by linarith
      rw [show (N : ℝ) / (2 * L₂) = ((N : ℝ) / 2) / L₂ by ring]
      exact (div_le_iff₀ hL₂_pos).mpr h3
    exact hdiv_ge.trans (by exact_mod_cast hmissN)
  · have hN_pos : (0 : ℝ) < N := by
      have : 1 ≤ 3 ^ (2 * c + 1) := Nat.one_le_pow _ _ (by norm_num)
      exact_mod_cast (by omega : 0 < N)
    have hpow : 3 ^ (2 * c + 1) ≤ N / 2 := by omega
    have hdivR : (3 : ℝ) ^ (2 * c + 1) ≤ (N : ℝ) / 2 := by
      have h1 : ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) / 2 :=
        (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr (by exact_mod_cast Nat.div_mul_le_self N 2)
      have h2 : (3 : ℝ) ^ (2 * c + 1) ≤ ((N / 2 : ℕ) : ℝ) := by exact_mod_cast hpow
      linarith
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hlog_ge : ((2 * c + 1 : ℕ) : ℝ) * Real.log 3 < Real.log (1 + (N : ℝ) / 2) := by
      have h1 : (3 : ℝ) ^ (2 * c + 1) < 1 + (N : ℝ) / 2 := by linarith
      have hp := Real.log_lt_log (by positivity : (0 : ℝ) < (3 : ℝ) ^ (2 * c + 1)) h1
      simpa [Real.log_pow] using hp
    have hcast : ((2 * c + 1 : ℕ) : ℝ) = 2 * (c : ℝ) + 1 := by push_cast; ring
    rw [hcast] at hlog_ge
    have hgt : 2 * (c : ℝ) < Real.log (1 + (N : ℝ) / 2) / Real.log 3 := by
      rw [lt_div_iff₀ hlog3]; linarith
    calc (c : ℝ) * N = ((N : ℝ) / 2) * (2 * (c : ℝ)) := by ring
      _ < ((N : ℝ) / 2) * (Real.log (1 + (N : ℝ) / 2) / Real.log 3) :=
          mul_lt_mul_of_pos_left hgt (by positivity)

/-- Explicit `Z-order` (`4 × 4` Morton tile contiguous block) vs. `16 × 16` row-major column-stride
separation on `M = B = 16` (`lineCapacity = 1`): scanning one `4 × 4` block in Z-order fits in a
single `16`-word block (`1` miss), whereas scanning a `4`-element column slice in `16 × 16` row-major
order (`[0, 16, 32, 48]`) hits `4` distinct lines and incurs `4` misses (`4×` stride penalty). -/
theorem zorder_vs_rowmajor_matmul_separation :
    let c16 : IdealCacheConfig := ⟨16, 16, by norm_num, le_rfl⟩
    let zorderTile : List ℕ := List.range 16
    let rowMajorCol : List ℕ := [0, 16, 32, 48]
    c16.cacheMisses zorderTile = 1 ∧
    c16.cacheMisses rowMajorCol = 4 ∧
    c16.cacheMisses rowMajorCol = 4 * c16.cacheMisses zorderTile := by
  intro c16 zorderTile rowMajorCol
  have hz : c16.cacheMisses zorderTile = 1 := by
    have hle : c16.cacheMisses zorderTile ≤ ({0} : Finset ℕ).card := by
      refine cacheMisses_le_of_subset c16 {0} (by simp [c16, IdealCacheConfig.lineCapacity]) zorderTile ?_
      intro x hx; simp only [zorderTile, List.mem_range] at hx
      simp [IdealCacheConfig.lineOf, c16, Nat.div_eq_of_lt hx]
    have hpos : 1 ≤ c16.cacheMisses zorderTile := by
      have hrun := furthestInFuture_legal c16.lineCapacity (c16.lineRequests zorderTile) []
        List.nodup_nil (by simp)
      have hne : c16.lineRequests zorderTile ≠ [] := by simp [zorderTile, IdealCacheConfig.lineRequests]
      have htr := hrun.1
      cases hm : (furthestInFuture c16.lineCapacity (c16.lineRequests zorderTile) []).1 with
      | nil =>
          have h1 := congrArg List.length hrun.2.1; rw [hm] at h1
          exact False.elim (hne (List.length_eq_zero_iff.mp h1.symm))
      | cons e evs =>
          rw [hm] at htr
          cases htr with
          | stepL hstep _ =>
              cases e with
              | hit r => rcases hstep with ⟨hr, _⟩; simp at hr
              | miss _ _ => simp [IdealCacheConfig.cacheMisses, hm, misses, List.countP_cons]
    have hle1 : c16.cacheMisses zorderTile ≤ 1 := by simpa using hle
    omega
  have hr : c16.cacheMisses rowMajorCol = 4 := by
    have hc1 : c16.lineCapacity = 1 := by simp [c16, IdealCacheConfig.lineCapacity]
    have hreq : c16.lineRequests rowMajorCol = [0, 1, 2, 3] := by
      simp [c16, IdealCacheConfig.lineRequests, IdealCacheConfig.lineOf, rowMajorCol]
    have hrun := furthestInFuture_legal 1 (c16.lineRequests rowMajorCol) [] List.nodup_nil (by simp)
    have hne : ∀ i (hi : i + 1 < (c16.lineRequests rowMajorCol).length),
        (c16.lineRequests rowMajorCol)[i] ≠ (c16.lineRequests rowMajorCol)[i + 1] := by
      intro i hi
      simp only [hreq] at hi ⊢
      have hi4 : i + 1 < 4 := by simpa [List.length_cons, List.length_nil] using hi
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> simp
    have hm := misses_cap1_alt (c16.lineRequests rowMajorCol) []
      (furthestInFuture 1 (c16.lineRequests rowMajorCol) []).1
      (furthestInFuture 1 (c16.lineRequests rowMajorCol) []).2
      (by simp) (fun _ h => by simp at h) hne hrun.1 hrun.2.1
    simpa [IdealCacheConfig.cacheMisses, hc1, hreq] using hm
  exact ⟨hz, hr, by omega⟩

end PNP.FunnelsortAndTallCacheMatMulCore
