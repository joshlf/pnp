/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LT82BlackPebbleTradeoffCore

/-!
# Bit-Reversal Quadratic and Stacked-Superconcentrator Exponential Time–Space Trade-Offs

This module proves the two central unconditional time–space trade-off theorems of Thomas Lengauer
and Robert E. Tarjan (*Asymptotically tight bounds on time-space trade-offs in a pebble game*,
*J. ACM* 29(4):1087–1130, 1982, `doi:10.1145/322344.322354`), together with matching constructive
pebbling upper bounds:

1. **Bit-Reversal Spread Lemma and Tight `T · S = Θ(n²)` Trade-Off (`Sections 1–2`):**
   - `bitRev_window_block_hit` and `bitRev_window_spread`: for every `r ≤ m`, every contiguous
     output window `[a, a + 2^r)` hits each of the `2^r` dyadic input blocks
     `[b · 2^(m - r), (b + 1) · 2^(m - r))` at a unique output index, so any contiguous input
     interval of length `< 2^(m - r)` misses at least `2^r - 2` of the bit-reversed endpoints.
   - `lt82_bitrev_quadratic_lb`: for every `m : Nat` and every valid black-pebble strategy on
     `bitRevGraph m` (even when only the single sink `bitRevSink m` is required),
     `(2 ^ m) ^ 2 ≤ 32 * pebTime strat * pebSpace strat`.
   - `lt82_bitrev_quadratic_ub`: for every `m : Nat` and every space budget `S ≥ 3`, an explicit
     checkpoint-based strategy pebbles all `2^m` outputs of `bitRevGraph m` in space `≤ S` and
     time `≤ 2^m * (2^m / (S - 2) + 4)` (hence `pebTime * S ≤ 3 * (2^m)^2 + 4 * 2^m * S`, and
     `pebTime * S ≤ 7 * (2^m)^2` for `3 ≤ S ≤ 2^m`).
2. **Stacked Superconcentrator Exponential Blowup `T = 2^{Ω(n / S)}` and Sharp Threshold
   (`Sections 3–4`):**
   - `superconc_layer_doubling`: inductive layer-by-layer time-doubling recurrence on
     `stackedSuperconc H r` for any `IODAG m` satisfying `IsSuperconcentratorCut H`.
   - `lt82_superconc_exponential_lb_general` and `lt82_superconc_exponential_lb`: every strategy
     pebbling the `m` outputs of `stackedSuperconc H r` with space `s = pebSpace strat < m` obeys
     `(m - s) * ((m - s) / (s + 1)) ^ (r - 1) ≤ pebTime strat`; whenever `4 ≤ m` and `8 * s ≤ m`,
     this yields `(m / 2) * 2 ^ (r - 1) ≤ pebTime strat`.
   - Matching constructive upper bounds:
     * `stackedSuperconc_linear_time_ub`: for any `H : IODAG m` (`1 ≤ H.size, 1 ≤ r`), space
       `≤ H.size + 1` suffices for exact linear time `r * H.size` (`≤ 512 * r * m` for
       `valiantSC m`).
     * `stackedCompleteBip_linear_time_ub`: on `completeBipStackedSuperconc r m`, space
       `≤ 2 * m + 2` suffices for exact linear time `r * (m + m * m)`.
     * `stackedCompleteBip_small_space_ub`: on `completeBipStackedSuperconc r m`, space
       `≤ r + 2` (entering the `8 * S ≤ m` regime when `m ≥ 8 * r + 16`) suffices in time
       `≤ m * (2 * m + 2) * (m + 1) ^ (r - 1)`.
     * `lt82_general_depth_recursive_ub`: any `LTDAG n` with `indegreeBound ≤ 2` and depth bound
       `dep` pebbles any target `w` in space `≤ dep w + 2` and time `≤ 2 ^ (dep w + 1)`.

## References

- Thomas Lengauer and Robert Endre Tarjan (1982), *Asymptotically tight bounds on time-space
  trade-offs in a pebble game*, Journal of the ACM 29(4), 1087–1130
  (`doi:10.1145/322344.322354`).
- Wolfgang J. Paul and Robert Endre Tarjan (1978), *Time-space trade-offs in a pebble game*,
  Acta Informatica 10(2), 111–115 (`doi:10.1007/bf00289150`).
-/

namespace PNP

namespace LT82BitReversalAndSuperconcLBCore

open PNP.SuperconcentratorGraphCore
open PNP.LT82BlackPebbleTradeoffCore

/-! ## Section 1: Bit-Reversal Spread Lemma and Quadratic Time–Space Lower Bound -/

/-- **Dyadic Block-Hit Lemma (`bitRev_window_block_hit`):**
For any `r ≤ m`, any contiguous output window `[a, a + 2^r)` inside `[0, 2^m)`, and any dyadic
input block index `b < 2^r`, there exists a unique `j` in `[a, a + 2^r)` whose bit-reversal
`bitRev m j` falls in `[b * 2^(m - r), (b + 1) * 2^(m - r))`. -/
theorem bitRev_window_block_hit {r m a b : Nat} (hrm : r ≤ m)
    (_ha : a + 2 ^ r ≤ 2 ^ m) (hb : b < 2 ^ r) :
    ∃! j : Nat, a ≤ j ∧ j < a + 2 ^ r ∧
      b * 2 ^ (m - r) ≤ bitRev m j ∧ bitRev m j < (b + 1) * 2 ^ (m - r) := by
  have hKpos : 0 < 2 ^ r := Nat.two_pow_pos r
  have hLpos : 0 < 2 ^ (m - r) := Nat.two_pow_pos (m - r)
  let rem := bitRev r b
  have hrem : rem < 2 ^ r := bitRev_lt r b
  let δ := (rem + 2 ^ r - a % 2 ^ r) % 2 ^ r
  have hδ : δ < 2 ^ r := Nat.mod_lt _ hKpos
  let j₀ := a + δ
  have hj₀_mod : j₀ % 2 ^ r = rem := by
    have hmod_a : a % 2 ^ r < 2 ^ r := Nat.mod_lt a hKpos
    have hsum : (a + δ) % 2 ^ r = (a % 2 ^ r + (rem + 2 ^ r - a % 2 ^ r)) % 2 ^ r := by
      dsimp only [δ]
      simp only [Nat.add_mod, Nat.mod_mod]
    have hcancel : a % 2 ^ r + (rem + 2 ^ r - a % 2 ^ r) = rem + 2 ^ r := by omega
    rw [hsum, hcancel, Nat.add_mod_right, Nat.mod_eq_of_lt hrem]
  have hsplit := bitRev_split r m j₀ hrm
  have hbr_j₀ : bitRev m j₀ = b * 2 ^ (m - r) + bitRev (m - r) (j₀ / 2 ^ r) := by
    rw [hsplit, hj₀_mod, bitRev_involutive r b hb]
  have hlo : bitRev (m - r) (j₀ / 2 ^ r) < 2 ^ (m - r) := bitRev_lt (m - r) _
  have hsucc : (b + 1) * 2 ^ (m - r) = b * 2 ^ (m - r) + 2 ^ (m - r) := Nat.succ_mul b _
  refine ⟨j₀, ⟨Nat.le_add_right a δ, by omega, by omega, by omega⟩, ?_⟩
  intro j ⟨hj1, hj2, hbj1, hbj2⟩
  have hsp := bitRev_split r m j hrm
  have htail : bitRev (m - r) (j / 2 ^ r) < 2 ^ (m - r) := bitRev_lt (m - r) _
  have hdiv : bitRev m j / 2 ^ (m - r) = bitRev r (j % 2 ^ r) := by
    rw [hsp, Nat.add_comm, Nat.add_mul_div_right _ _ hLpos, Nat.div_eq_of_lt htail, Nat.zero_add]
  have hdiv_b : bitRev m j / 2 ^ (m - r) = b := by
    have h1 : b ≤ bitRev m j / 2 ^ (m - r) := by
      have := Nat.div_le_div_right (c := 2 ^ (m - r)) hbj1
      rwa [Nat.mul_div_cancel _ hLpos] at this
    have h2 : bitRev m j / 2 ^ (m - r) < b + 1 := by
      rw [Nat.div_lt_iff_lt_mul hLpos]
      exact hbj2
    omega
  have hbr_eq : bitRev r (j % 2 ^ r) = bitRev r (j₀ % 2 ^ r) := by
    rw [← hdiv, hdiv_b, hj₀_mod, bitRev_involutive r b hb]
  have hmod_eq : j % 2 ^ r = j₀ % 2 ^ r :=
    bitRev_inj (Nat.mod_lt j hKpos) (Nat.mod_lt j₀ hKpos) hbr_eq
  have hd_eq : (j - a) % 2 ^ r = (j₀ - a) % 2 ^ r := by
    have hja : j = a + (j - a) := by omega
    have hj0a : j₀ = a + (j₀ - a) := by omega
    have h1 : (a % 2 ^ r + (j - a) % 2 ^ r) % 2 ^ r = (a % 2 ^ r + (j₀ - a) % 2 ^ r) % 2 ^ r := by
      rw [← Nat.add_mod, ← hja, ← Nat.add_mod, ← hj0a, hmod_eq]
    set K := 2 ^ r
    set ma := a % K
    set m1 := (j - a) % K
    set m2 := (j₀ - a) % K
    have hma : ma < K := Nat.mod_lt a hKpos
    have hm1 : m1 < K := Nat.mod_lt _ hKpos
    have hm2 : m2 < K := Nat.mod_lt _ hKpos
    by_cases hc1 : ma + m1 < K <;> by_cases hc2 : ma + m2 < K
    · rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at h1; omega
    · rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hc2] at h1
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h1
      omega
  have hlt1 : j - a < 2 ^ r := by omega
  have hlt2 : j₀ - a < 2 ^ r := by omega
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hd_eq
  omega

/-- **Bit-Reversal Spread Lemma (`bitRev_window_spread`):**
For any `r ≤ m` and any contiguous output window `[a, a + 2^r)` (`a + 2^r ≤ 2^m`):
1. Every dyadic input block `[b * 2^(m - r), (b + 1) * 2^(m - r))` (`b < 2^r`) contains the
   bit-reversal of a unique output `j ∈ [a, a + 2^r)`.
2. Consequently, any contiguous input interval `[lo, lo + len)` of length `len < 2^(m - r)` misses
   at least `2^r - 2` of the `2^r` bit-reversed endpoints `{bitRev m j | j ∈ [a, a + 2^r)}`. -/
theorem bitRev_window_spread {r m a : Nat} (hrm : r ≤ m) (ha : a + 2 ^ r ≤ 2 ^ m) :
    (∀ b < 2 ^ r, ∃! j : Nat, a ≤ j ∧ j < a + 2 ^ r ∧
      b * 2 ^ (m - r) ≤ bitRev m j ∧ bitRev m j < (b + 1) * 2 ^ (m - r)) ∧
    (∀ lo len : Nat, len < 2 ^ (m - r) →
      2 ^ r - 2 ≤
        ((Finset.Ico a (a + 2 ^ r)).filter (fun j => bitRev m j ∉ Finset.Ico lo (lo + len))).card) := by
  refine ⟨fun b hb => bitRev_window_block_hit hrm ha hb, ?_⟩
  intro lo len hlen
  let L := 2 ^ (m - r)
  have hLpos : 0 < L := Nat.two_pow_pos (m - r)
  let B_miss := (Finset.range (2 ^ r)).filter (fun b => b ≠ lo / L ∧ b ≠ lo / L + 1)
  have hB_card : 2 ^ r - 2 ≤ B_miss.card := by
    have hsub : Finset.range (2 ^ r) \ ({lo / L, lo / L + 1} : Finset Nat) ⊆ B_miss := by
      intro b hb
      obtain ⟨hb1, hb2⟩ := Finset.mem_sdiff.mp hb
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb2
      exact Finset.mem_filter.mpr ⟨hb1, hb2⟩
    have hcard_pair : ({lo / L, lo / L + 1} : Finset Nat).card ≤ 2 := by
      calc ({lo / L, lo / L + 1} : Finset Nat).card
          ≤ ({lo / L + 1} : Finset Nat).card + 1 := Finset.card_insert_le _ _
        _ = 2 := by simp
    have h1 : (Finset.range (2 ^ r)).card - ({lo / L, lo / L + 1} : Finset Nat).card ≤
        (Finset.range (2 ^ r) \ ({lo / L, lo / L + 1} : Finset Nat)).card :=
      Finset.le_card_sdiff _ _
    have h2 := Finset.card_le_card hsub
    simp only [Finset.card_range] at h1
    omega
  have hex : ∀ b : Nat, b ∈ B_miss →
      ∃ j : Nat, a ≤ j ∧ j < a + 2 ^ r ∧ b * L ≤ bitRev m j ∧ bitRev m j < (b + 1) * L := by
    intro b hb
    obtain ⟨j, hj, _⟩ := bitRev_window_block_hit hrm ha (Finset.mem_range.mp (Finset.mem_filter.mp hb).1)
    exact ⟨j, hj⟩
  let g : Nat → Nat := fun b => if hb : b ∈ B_miss then Classical.choose (hex b hb) else 0
  refine le_trans hB_card (Finset.card_le_card_of_injOn g ?_ ?_)
  · intro b hb
    have hb' : b ∈ B_miss := Finset.mem_coe.mp hb
    have hgb : g b = Classical.choose (hex b hb') := by simp only [g, hb', ↓reduceDIte]
    obtain ⟨hj1, hj2, hlo1, hhi1⟩ := Classical.choose_spec (hex b hb')
    obtain ⟨_, hne1, hne2⟩ := Finset.mem_filter.mp hb'
    rw [hgb]
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, hj2⟩, ?_⟩
    intro hmem
    obtain ⟨hm1, hm2⟩ := Finset.mem_Ico.mp hmem
    have hdiv_lo : (lo / L) * L ≤ lo := by
      have := Nat.div_add_mod lo L
      rw [Nat.mul_comm] at this
      omega
    have hdiv_hi : lo + len < (lo / L + 2) * L := by
      have hdiv := Nat.div_add_mod lo L
      have hmod := Nat.mod_lt lo hLpos
      have h2 : (lo / L + 2) * L = (lo / L) * L + L + L := by ring
      rw [Nat.mul_comm] at hdiv
      omega
    have hlt_or_gt : b < lo / L ∨ lo / L + 2 ≤ b := by omega
    rcases hlt_or_gt with hlt | hgt
    · have : (b + 1) * L ≤ (lo / L) * L := Nat.mul_le_mul_right L hlt
      omega
    · have : (lo / L + 2) * L ≤ b * L := Nat.mul_le_mul_right L hgt
      omega
  · intro b₁ hb₁ b₂ hb₂ heq
    have hb₁' : b₁ ∈ B_miss := Finset.mem_coe.mp hb₁
    have hb₂' : b₂ ∈ B_miss := Finset.mem_coe.mp hb₂
    have h1 : g b₁ = Classical.choose (hex b₁ hb₁') := by simp only [g, hb₁', ↓reduceDIte]
    have h2 : g b₂ = Classical.choose (hex b₂ hb₂') := by simp only [g, hb₂', ↓reduceDIte]
    obtain ⟨_, _, hlo1, hhi1⟩ := Classical.choose_spec (hex b₁ hb₁')
    obtain ⟨_, _, hlo2, hhi2⟩ := Classical.choose_spec (hex b₂ hb₂')
    have hjeq : Classical.choose (hex b₁ hb₁') = Classical.choose (hex b₂ hb₂') := by
      rw [← h1, ← h2, heq]
    rw [hjeq] at hlo1 hhi1
    have hsucc1 : (b₁ + 1) * L = b₁ * L + L := Nat.succ_mul b₁ L
    have hsucc2 : (b₂ + 1) * L = b₂ * L + L := Nat.succ_mul b₂ L
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (b₁ + 1) * L ≤ b₂ * L := Nat.mul_le_mul_right L hlt
      omega
    · have : (b₂ + 1) * L ≤ b₁ * L := Nat.mul_le_mul_right L hgt
      omega

/-- Any strategy pebbling `bitRevSink m` must pebble EVERY output `bitRevOut m j` (`j < 2^m`). -/
theorem bitRev_all_outputs_pebbled {m : Nat}
    (strat : PebStrategy (bitRevGraph m) {bitRevSink m}) :
    ∀ j : Fin (2 ^ m), ∃ t ≤ strat.len, bitRevOut m j ∈ strat.cfg t := by
  have hpos_m : 0 < 2 ^ m := Nat.two_pow_pos m
  have hdown : ∀ d : Nat, d < 2 ^ m →
      ∃ t ≤ strat.len, bitRevOut m ⟨2 ^ m - 1 - d, by omega⟩ ∈ strat.cfg t := by
    intro d
    induction d with
    | zero =>
        intro _
        simpa [bitRevSink] using strat.targets_pebbled (bitRevSink m) (Finset.mem_singleton_self _)
    | succ d ih =>
        intro hd
        obtain ⟨t, ht, hmem⟩ := ih (by omega)
        have hreach : ReachAvoiding (bitRevGraph m).toIdxDAG ((strat.cfg 0).image Fin.val)
            (bitRevOut m ⟨2 ^ m - 1 - (d + 1), by omega⟩).val
            (bitRevOut m ⟨2 ^ m - 1 - d, by omega⟩).val := by
          rw [strat.init_empty, Finset.image_empty]
          have hstep : bitRevOut m ⟨2 ^ m - 1 - (d + 1), by omega⟩ ∈
              (bitRevGraph m).preds (bitRevOut m ⟨2 ^ m - 1 - d, by omega⟩) := by
            have heq : (⟨2 ^ m - 1 - d, by omega⟩ : Fin (2 ^ m)) =
                ⟨2 ^ m - 1 - (d + 1) + 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [heq]
            exact bitRevOut_pred_mem_preds_out m (j := 2 ^ m - 1 - (d + 1)) (by omega)
          refine ReachAvoiding.step (ReachAvoiding.refl (bitRevOut m _).isLt (by simp))
            (bitRevOut m _).isLt ?_ (by simp)
          rw [(bitRevGraph m).mem_toIdxDAG_preds]
          exact ⟨_, hstep, rfl⟩
        have hpeb : PebbledIn strat.toPebSeq 0 strat.len
            (bitRevOut m ⟨2 ^ m - 1 - d, by omega⟩).val :=
          ⟨t, Nat.zero_le _, ht, (strat.mem_toPebSeq_iff t _).mpr hmem⟩
        obtain ⟨t', _, ht'lt, _, ht'mem⟩ :=
          newlyPlacedIn_of_reachAvoiding (P := strat.toPebSeq) (le_refl strat.len) hreach hpeb
        exact ⟨t' + 1, by omega, (strat.mem_toPebSeq_iff (t' + 1) _).mp ht'mem⟩
  intro j
  have h := hdown (2 ^ m - 1 - j.val) (by omega)
  have heq : (⟨2 ^ m - 1 - (2 ^ m - 1 - j.val), by omega⟩ : Fin (2 ^ m)) = j := by
    ext; dsimp only; omega
  rwa [heq] at h

/-- First time step at which output `j` of `bitRevGraph m` carries a pebble. -/
noncomputable def firstOutTime {m : Nat}
    (strat : PebStrategy (bitRevGraph m) {bitRevSink m}) (j : Fin (2 ^ m)) : Nat :=
  by
    classical
    exact Nat.find (bitRev_all_outputs_pebbled strat j)

/-- Properties of `firstOutTime`: positive, `≤ strat.len`, output pebbled at `firstOutTime`,
absent at `firstOutTime - 1`, and its bit-reversed input pebbled at `firstOutTime - 1`. -/
theorem firstOutTime_spec {m : Nat}
    (strat : PebStrategy (bitRevGraph m) {bitRevSink m}) (j : Fin (2 ^ m)) :
    0 < firstOutTime strat j ∧
    firstOutTime strat j ≤ strat.len ∧
    bitRevOut m j ∈ strat.cfg (firstOutTime strat j) ∧
    bitRevOut m j ∉ strat.cfg (firstOutTime strat j - 1) ∧
    bitRevIn m ⟨bitRev m j.val, bitRev_lt m j.val⟩ ∈ strat.cfg (firstOutTime strat j - 1) := by
  classical
  have hspec := Nat.find_spec (bitRev_all_outputs_pebbled strat j)
  change firstOutTime strat j ≤ strat.len ∧ bitRevOut m j ∈ strat.cfg (firstOutTime strat j) at hspec
  have hpos : 0 < firstOutTime strat j := by
    by_contra h0
    have heq : firstOutTime strat j = 0 := by omega
    have hmem := hspec.2
    rw [heq, strat.init_empty] at hmem
    exact Finset.notMem_empty _ hmem
  have hnot : bitRevOut m j ∉ strat.cfg (firstOutTime strat j - 1) := by
    intro hmem
    have hle1 : firstOutTime strat j ≤ strat.len := hspec.1
    have hlt_find : firstOutTime strat j - 1 < Nat.find (bitRev_all_outputs_pebbled strat j) := by
      change firstOutTime strat j - 1 < firstOutTime strat j
      omega
    exact Nat.find_min (bitRev_all_outputs_pebbled strat j) hlt_find ⟨by omega, hmem⟩
  have hstep : firstOutTime strat j - 1 < strat.len := by omega
  have hmem1 : bitRevOut m j ∈ strat.cfg ((firstOutTime strat j - 1) + 1) := by
    simpa [Nat.sub_add_cancel hpos] using hspec.2
  have hpreds := (move_eq_place_of_newly_placed strat hstep hnot hmem1).2
  exact ⟨hpos, hspec.1, hspec.2, hnot, hpreds _ (bitRevIn_mem_preds_out m j)⟩

/-- `firstOutTime` is strictly increasing along the output chain `0 < 1 < ⋯ < 2^m - 1`. -/
theorem firstOutTime_strictMono {m : Nat}
    (strat : PebStrategy (bitRevGraph m) {bitRevSink m}) {j₁ j₂ : Fin (2 ^ m)}
    (hlt : j₁.val < j₂.val) :
    firstOutTime strat j₁ < firstOutTime strat j₂ := by
  have hsucc : ∀ j : Nat, (hj : j + 1 < 2 ^ m) →
      firstOutTime strat ⟨j, by omega⟩ < firstOutTime strat ⟨j + 1, hj⟩ := by
    intro j hj
    classical
    obtain ⟨hpos, hle, hmem, hnot, _⟩ := firstOutTime_spec strat ⟨j + 1, hj⟩
    have hstep : firstOutTime strat ⟨j + 1, hj⟩ - 1 < strat.len := by omega
    have hmem1 : bitRevOut m ⟨j + 1, hj⟩ ∈ strat.cfg ((firstOutTime strat ⟨j + 1, hj⟩ - 1) + 1) := by
      simpa [Nat.sub_add_cancel hpos] using hmem
    have hprev : bitRevOut m ⟨j, by omega⟩ ∈ strat.cfg (firstOutTime strat ⟨j + 1, hj⟩ - 1) :=
      (move_eq_place_of_newly_placed strat hstep hnot hmem1).2 _
        (bitRevOut_pred_mem_preds_out m hj)
    have hle_find : firstOutTime strat ⟨j, by omega⟩ ≤ firstOutTime strat ⟨j + 1, hj⟩ - 1 :=
      Nat.find_min' (bitRev_all_outputs_pebbled strat ⟨j, by omega⟩) ⟨by omega, hprev⟩
    omega
  have hind : ∀ d : Nat, (hd : j₁.val + d + 1 < 2 ^ m) →
      firstOutTime strat j₁ < firstOutTime strat ⟨j₁.val + d + 1, hd⟩ := by
    intro d
    induction d with
    | zero =>
        intro hd
        exact hsucc j₁.val hd
    | succ d ih =>
        intro hd
        exact lt_trans (ih (by omega)) (hsucc (j₁.val + d + 1) hd)
  have h := hind (j₂.val - j₁.val - 1) (by omega)
  have heq : (⟨j₁.val + (j₂.val - j₁.val - 1) + 1, by omega⟩ : Fin (2 ^ m)) = j₂ := by
    ext; dsimp only; omega
  rwa [heq] at h

/-- Input-chain reachability: if `u ≤ v < 2^m` and no input vertex in `[u, v]` lies in `C`,
then `bitRevIn m v` is reachable from `bitRevIn m u` in `(bitRevGraph m).toIdxDAG` avoiding
`C.image Fin.val`. -/
theorem bitRev_input_reachAvoiding {m : Nat} (C : PebCfg (2 * 2 ^ m)) {u v : Nat}
    (huv : u ≤ v) (hv : v < 2 ^ m)
    (hclear : ∀ w : Nat, u ≤ w → w ≤ v → (hw : w < 2 ^ m) → bitRevIn m ⟨w, hw⟩ ∉ C) :
    ReachAvoiding (bitRevGraph m).toIdxDAG (C.image Fin.val)
      (bitRevIn m ⟨u, by omega⟩).val (bitRevIn m ⟨v, hv⟩).val := by
  have hnot_img : ∀ w : Nat, u ≤ w → w ≤ v → (hw : w < 2 ^ m) →
      (bitRevIn m ⟨w, hw⟩).val ∉ C.image Fin.val := by
    intro w hw1 hw2 hw hmem
    obtain ⟨x, hxC, hxEq⟩ := Finset.mem_image.mp hmem
    have : x = bitRevIn m ⟨w, hw⟩ := Fin.ext hxEq
    rw [this] at hxC
    exact hclear w hw1 hw2 hw hxC
  have hind : ∀ d : Nat, (hd : u + d ≤ v) →
      ReachAvoiding (bitRevGraph m).toIdxDAG (C.image Fin.val)
        (bitRevIn m ⟨u, by omega⟩).val (bitRevIn m ⟨u + d, by omega⟩).val := by
    intro d
    induction d with
    | zero =>
        intro _
        exact ReachAvoiding.refl (bitRevIn m _).isLt (hnot_img u (le_refl u) huv (by omega))
    | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        refine ReachAvoiding.step hprev (bitRevIn m ⟨u + (d + 1), by omega⟩).isLt ?_
          (hnot_img (u + (d + 1)) (by omega) hd (by omega))
        rw [(bitRevGraph m).mem_toIdxDAG_preds]
        refine ⟨bitRevIn m ⟨u + d, by omega⟩, ?_, rfl⟩
        rw [bitRevGraph_preds_in]
        simp only [show 0 < u + (d + 1) by omega, ↓reduceDIte, List.mem_singleton]
        ext; dsimp only [bitRevIn]; omega
  have h := hind (v - u) (by omega)
  have heq : u + (v - u) = v := by omega
  simpa [heq] using h

/-- **Per-Block Placement Lower Bound on `bitRevGraph m`:**
For any `r ≤ m` (`K = 2^r`, `L = 2^(m - r)`) and any output block index `q < L`, during the
time interval `[firstOutTime (q * K) - 1, firstOutTime ((q + 1) * K - 1))`, at least
`(K - 1 - 2 * pebSpace strat) * L` placements occur. -/
theorem bitRev_block_placements_lb {m r q : Nat} (hrm : r ≤ m) (hq : q < 2 ^ (m - r))
    (strat : PebStrategy (bitRevGraph m) {bitRevSink m}) :
    let K := 2 ^ r
    let L := 2 ^ (m - r)
    let t₁ := firstOutTime strat ⟨q * K, by
      have hKL : K * L = 2 ^ m := by rw [← Nat.pow_add]; congr 1; omega
      have h1 : (q + 1) * K ≤ L * K := Nat.mul_le_mul_right K hq
      rw [Nat.mul_comm L K, hKL, Nat.succ_mul] at h1
      have hKpos := Nat.two_pow_pos r
      omega⟩ - 1
    let t₂ := firstOutTime strat ⟨(q + 1) * K - 1, by
      have hKL : K * L = 2 ^ m := by rw [← Nat.pow_add]; congr 1; omega
      have h1 : (q + 1) * K ≤ L * K := Nat.mul_le_mul_right K hq
      rw [Nat.mul_comm L K, hKL] at h1
      have hKpos := Nat.two_pow_pos r
      have hq1K : 1 ≤ (q + 1) * K := Nat.mul_pos (Nat.succ_pos q) hKpos
      omega⟩
    (K - 1 - 2 * pebSpace strat) * L ≤ intervalPlacements strat t₁ t₂ := by
  classical
  intro K L t₁ t₂
  have hKpos : 0 < K := Nat.two_pow_pos r
  have hLpos : 0 < L := Nat.two_pow_pos (m - r)
  have hKL : K * L = 2 ^ m := by rw [← Nat.pow_add]; congr 1; omega
  have hqK_end : q * K + K ≤ 2 ^ m := by
    have h1 : (q + 1) * K ≤ L * K := Nat.mul_le_mul_right K hq
    rw [Nat.mul_comm L K, hKL, Nat.succ_mul] at h1
    exact h1
  have hq1K_pos : 1 ≤ (q + 1) * K := Nat.mul_pos (Nat.succ_pos q) hKpos
  have hq1K_le : (q + 1) * K ≤ 2 ^ m := by rw [Nat.succ_mul]; exact hqK_end
  have ht₁_le : t₁ ≤ strat.len := by
    have := (firstOutTime_spec strat ⟨q * K, by omega⟩).2.1
    omega
  have ht₂_le : t₂ ≤ strat.len :=
    (firstOutTime_spec strat ⟨(q + 1) * K - 1, by omega⟩).2.1
  have hC_card : (strat.cfg t₁).card ≤ pebSpace strat := card_cfg_le_pebSpace strat ht₁_le
  -- Define dirty dyadic input blocks (blocks intersecting `strat.cfg t₁`).
  let dirty : Finset Nat :=
    (Finset.range K).filter (fun c => ∃ v ∈ strat.cfg t₁, v.val < 2 ^ m ∧ v.val / L = c)
  have hdirty_le : dirty.card ≤ (strat.cfg t₁).card := by
    let hitIn : Finset (Fin (2 * 2 ^ m)) := (strat.cfg t₁).filter (fun v => v.val < 2 ^ m)
    have hsub : dirty ⊆ hitIn.image (fun v => v.val / L) := by
      intro c hc
      obtain ⟨_, v, hvC, hvlt, hvdiv⟩ := Finset.mem_filter.mp hc
      exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨hvC, hvlt⟩, hvdiv⟩
    calc dirty.card
        ≤ (hitIn.image (fun v => v.val / L)).card := Finset.card_le_card hsub
      _ ≤ hitIn.card := Finset.card_image_le
      _ ≤ (strat.cfg t₁).card := Finset.card_filter_le _ _
  -- Clean adjacent block indices `b ∈ [1, K)` where neither `b - 1` nor `b` is dirty.
  let clean : Finset Nat :=
    (Finset.Ico 1 K).filter (fun b => b - 1 ∉ dirty ∧ b ∉ dirty)
  have hclean_card : K - 1 - 2 * pebSpace strat ≤ clean.card := by
    let bad := dirty ∪ dirty.image (· + 1)
    have hsub : Finset.Ico 1 K \ bad ⊆ clean := by
      intro b hb
      obtain ⟨hbIco, hbNot⟩ := Finset.mem_sdiff.mp hb
      obtain ⟨hb1, _⟩ := Finset.mem_Ico.mp hbIco
      simp only [bad, Finset.mem_union, Finset.mem_image, not_or] at hbNot
      refine Finset.mem_filter.mpr ⟨hbIco, ?_, hbNot.1⟩
      intro hd
      exact hbNot.2 ⟨b - 1, hd, by omega⟩
    have hbad_le : bad.card ≤ 2 * dirty.card := by
      calc bad.card
          ≤ dirty.card + (dirty.image (· + 1)).card := Finset.card_union_le _ _
        _ ≤ dirty.card + dirty.card := Nat.add_le_add_left Finset.card_image_le _
        _ = 2 * dirty.card := by ring
    have hdiff := Finset.le_card_sdiff bad (Finset.Ico 1 K)
    rw [Nat.card_Ico] at hdiff
    have hle := Finset.card_le_card hsub
    omega
  -- Collect all vertices in `B_{b - 1}` for every `b ∈ clean`.
  let blockVerts : Nat → Finset (Fin (2 * 2 ^ m)) := fun b =>
    if hb : b < K ∧ 1 ≤ b then
      (Finset.range L).attach.image (fun t =>
        bitRevIn m ⟨(b - 1) * L + t.val, by
          have ht := Finset.mem_range.mp t.property
          have h1 : b * L ≤ K * L := Nat.mul_le_mul_right L (by omega)
          have h2 : (b - 1) * L + L = b * L := by
            rw [Nat.sub_mul, Nat.one_mul]
            have hle : L ≤ b * L := Nat.le_mul_of_pos_left L hb.2
            omega
          omega⟩)
    else ∅
  let A_new : Finset (Fin (2 * 2 ^ m)) := clean.biUnion blockVerts
  have hbv_eq : ∀ b (hb1 : 1 ≤ b) (hbK : b < K),
      blockVerts b = (Finset.range L).attach.image (fun t =>
        bitRevIn m ⟨(b - 1) * L + t.val, by
          have ht := Finset.mem_range.mp t.property
          have ha : b * L ≤ K * L := Nat.mul_le_mul_right L (by omega)
          have hbb : (b - 1) * L + L = b * L := by
            rw [Nat.sub_mul, Nat.one_mul]
            have hle : L ≤ b * L := Nat.le_mul_of_pos_left L hb1
            omega
          omega⟩) := by
    intro b hb1 hbK
    dsimp only [blockVerts]
    split_ifs with h
    · rfl
    · exact absurd ⟨hbK, hb1⟩ h
  have hdisj_bv : ∀ b₁ ∈ clean, ∀ b₂ ∈ clean, b₁ ≠ b₂ →
      Disjoint (blockVerts b₁) (blockVerts b₂) := by
    intro b₁ hb₁ b₂ hb₂ hne
    have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hb₁).1
    have h2 := Finset.mem_Ico.mp (Finset.mem_filter.mp hb₂).1
    rw [hbv_eq b₁ h1.1 h1.2, hbv_eq b₂ h2.1 h2.2, Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨t₁', _, rfl⟩ := Finset.mem_image.mp hv₁
    obtain ⟨t₂', _, hEq⟩ := Finset.mem_image.mp hv₂
    have ht₁' := Finset.mem_range.mp t₁'.property
    have ht₂' := Finset.mem_range.mp t₂'.property
    have hval := congrArg Fin.val hEq
    dsimp only [bitRevIn] at hval
    have hdiv₁ : ((b₁ - 1) * L + t₁'.val) / L = b₁ - 1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hLpos, Nat.div_eq_of_lt ht₁', Nat.zero_add]
    have hdiv₂ : ((b₂ - 1) * L + t₂'.val) / L = b₂ - 1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hLpos, Nat.div_eq_of_lt ht₂', Nat.zero_add]
    rw [hval] at hdiv₂
    omega
  have hcard_bv : ∀ b ∈ clean, (blockVerts b).card = L := by
    intro b hb
    have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1
    rw [hbv_eq b h1.1 h1.2, Finset.card_image_of_injective]
    · simp
    · intro x y hEq
      have hval := congrArg Fin.val hEq
      dsimp only [bitRevIn] at hval
      exact Subtype.ext (by omega)
  have hA_card : clean.card * L ≤ A_new.card := by
    dsimp only [A_new]
    rw [Finset.card_biUnion hdisj_bv]
    have : ∑ b ∈ clean, (blockVerts b).card = ∑ _b ∈ clean, L :=
      Finset.sum_congr rfl fun b hb => hcard_bv b hb
    rw [this, Finset.sum_const, smul_eq_mul]
  -- Every vertex in `A_new` is newly placed during `[t₁, t₂)`.
  have hA_new : ∀ v ∈ A_new, StratNewlyPlacedIn strat t₁ t₂ v := by
    intro v hv
    obtain ⟨b, hb, hvB⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨hbIco, hclean1, hclean2⟩ := Finset.mem_filter.mp hb
    obtain ⟨hb1, hbK⟩ := Finset.mem_Ico.mp hbIco
    rw [hbv_eq b hb1 hbK] at hvB
    obtain ⟨t', _, rfl⟩ := Finset.mem_image.mp hvB
    have ht' := Finset.mem_range.mp t'.property
    -- Find the output `j ∈ [q * K, (q + 1) * K)` whose bit-reversal lands in block `b`.
    obtain ⟨j, ⟨hj1, hj2, hbr1, hbr2⟩, _⟩ := bitRev_window_block_hit hrm hqK_end hbK
    have hj_lt : j < 2 ^ m := by omega
    have hx_lt : bitRev m j < 2 ^ m := bitRev_lt m j
    have hqK_succ : (q + 1) * K = q * K + K := Nat.succ_mul q K
    -- Output `j` forces input `bitRev m j` to be pebbled at `firstOutTime j - 1 ∈ [t₁, t₂]`.
    obtain ⟨hpos_j, hle_j, _, _, hxin⟩ := firstOutTime_spec strat ⟨j, hj_lt⟩
    have ht1_le_j : t₁ ≤ firstOutTime strat ⟨j, hj_lt⟩ - 1 := by
      by_cases hEq : j = q * K
      · have hfin : (⟨j, hj_lt⟩ : Fin (2 ^ m)) = ⟨q * K, by omega⟩ := Fin.ext hEq
        rw [hfin]
      · have hlt := firstOutTime_strictMono strat
          (j₁ := ⟨q * K, by omega⟩) (j₂ := ⟨j, hj_lt⟩) (by dsimp only; omega)
        omega
    have hj_le_t2 : firstOutTime strat ⟨j, hj_lt⟩ - 1 ≤ t₂ := by
      by_cases hEq : j = (q + 1) * K - 1
      · have hfin : (⟨j, hj_lt⟩ : Fin (2 ^ m)) = ⟨(q + 1) * K - 1, by omega⟩ := Fin.ext hEq
        rw [hfin]; omega
      · have hlt := firstOutTime_strictMono strat
          (j₁ := ⟨j, hj_lt⟩) (j₂ := ⟨(q + 1) * K - 1, by omega⟩) (by dsimp only; omega)
        omega
    have hpeb_x : PebbledIn strat.toPebSeq t₁ t₂ (bitRevIn m ⟨bitRev m j, hx_lt⟩).val :=
      ⟨firstOutTime strat ⟨j, hj_lt⟩ - 1, ht1_le_j, hj_le_t2,
        (strat.mem_toPebSeq_iff _ _).mpr hxin⟩
    -- Path from `(b - 1) * L + t'` to `bitRev m j` stays inside blocks `b - 1` and `b`,
    -- both disjoint from `strat.cfg t₁`.
    have hbr1' : b * L ≤ bitRev m j := hbr1
    have hbr2' : bitRev m j < (b + 1) * L := hbr2
    have hu_le_x : (b - 1) * L + t'.val ≤ bitRev m j := by
      have hstep : (b - 1) * L + L = b * L := by
        rw [Nat.sub_mul, Nat.one_mul]
        have hle : L ≤ b * L := Nat.le_mul_of_pos_left L hb1
        omega
      omega
    have hclear : ∀ w : Nat, (b - 1) * L + t'.val ≤ w → w ≤ bitRev m j → (hw : w < 2 ^ m) →
        bitRevIn m ⟨w, hw⟩ ∉ strat.cfg t₁ := by
      intro w hw1 hw2 hw hmem
      have hdiv_ge : b - 1 ≤ w / L := by
        have := Nat.div_le_div_right (c := L) (show (b - 1) * L ≤ w by omega)
        rwa [Nat.mul_div_cancel _ hLpos] at this
      have hdiv_lt : w / L < b + 1 := by
        rw [Nat.div_lt_iff_lt_mul hLpos]
        omega
      have hcases : w / L = b - 1 ∨ w / L = b := by omega
      rcases hcases with hd1 | hd2
      · apply hclean1
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          bitRevIn m ⟨w, hw⟩, hmem, hw, hd1⟩
      · apply hclean2
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hbK,
          bitRevIn m ⟨w, hw⟩, hmem, hw, hd2⟩
    have hreach := bitRev_input_reachAvoiding (strat.cfg t₁) hu_le_x hx_lt hclear
    obtain ⟨t, ht1, ht2, hnot, hmem⟩ :=
      newlyPlacedIn_of_reachAvoiding (P := strat.toPebSeq) ht₂_le hreach hpeb_x
    exact ⟨t, ht1, ht2, fun h => hnot ((strat.mem_toPebSeq_iff t _).mpr h),
      (strat.mem_toPebSeq_iff (t + 1) _).mp hmem⟩
  have hplace := card_newlyPlaced_le_intervalPlacements strat ht₂_le A_new hA_new
  exact le_trans (Nat.mul_le_mul_right L hclean_card) (le_trans hA_card hplace)

/-- **Lengauer–Tarjan (1982) Theorem 1 — Bit-Reversal Quadratic Time–Space Lower Bound
(`lt82_bitrev_quadratic_lb`):**
For every `m : Nat` (`n = 2^m`) and every valid black-pebble strategy on `bitRevGraph m` pebbling
the sink `bitRevSink m`,
`(2 ^ m) ^ 2 ≤ 32 * pebTime strat * pebSpace strat`. -/
theorem lt82_bitrev_quadratic_lb (m : Nat)
    (strat : PebStrategy (bitRevGraph m) {bitRevSink m}) :
    (2 ^ m) ^ 2 ≤ 32 * pebTime strat * pebSpace strat := by
  let n := 2 ^ m
  let S := pebSpace strat
  have hn_pos : 0 < n := Nat.two_pow_pos m
  -- Every strategy pebbling `bitRevSink m` uses at least 1 pebble and at least `n` placements.
  have hS_pos : 1 ≤ S := by
    obtain ⟨t, ht, hmem⟩ := strat.targets_pebbled (bitRevSink m) (Finset.mem_singleton_self _)
    have h1 : 1 ≤ (strat.cfg t).card := Finset.card_pos.mpr ⟨_, hmem⟩
    exact le_trans h1 (card_cfg_le_pebSpace strat ht)
  have hT_ge_n : n ≤ pebTime strat := by
    rw [← intervalPlacements_full strat]
    have hA : ∀ v ∈ bitRevOutputs m, StratNewlyPlacedIn strat 0 strat.len v := by
      intro v hv
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨hpos, hle, hmem, hnot, _⟩ := firstOutTime_spec strat j
      exact ⟨firstOutTime strat j - 1, Nat.zero_le _, by omega, hnot,
        by simpa [Nat.sub_add_cancel hpos] using hmem⟩
    have hcard : (bitRevOutputs m).card = n := by
      unfold bitRevOutputs
      rw [Finset.card_image_of_injective]
      · simp [n]
      · intro j₁ j₂ heq
        have hval := congrArg Fin.val heq
        dsimp only [bitRevOut] at hval
        exact Fin.ext (by omega)
    rw [← hcard]
    exact card_newlyPlaced_le_intervalPlacements strat (le_refl strat.len) (bitRevOutputs m) hA
  by_cases hbig : n ≤ 8 * S
  · -- Large-space regime (`8 * S ≥ n`): trivial from `pebTime ≥ n`.
    calc n ^ 2 = n * n := pow_two n
      _ ≤ n * (8 * S) := Nat.mul_le_mul_left n hbig
      _ ≤ pebTime strat * (8 * S) := Nat.mul_le_mul_right (8 * S) hT_ge_n
      _ ≤ 32 * pebTime strat * S := by
          have : pebTime strat * (8 * S) = 8 * (pebTime strat * S) := by ring
          have : 32 * pebTime strat * S = 32 * (pebTime strat * S) := by ring
          omega
  · -- Trade-off regime (`8 * S < n`): choose `r = Nat.log 2 (4 * S) + 1`, so `4 * S < 2^r ≤ 8 * S < n`.
    let r := Nat.log 2 (4 * S) + 1
    have hK_gt : 4 * S < 2 ^ r := Nat.lt_pow_succ_log_self (by omega) (4 * S)
    have hK_le : 2 ^ r ≤ 8 * S := by
      have hlog : 2 ^ Nat.log 2 (4 * S) ≤ 4 * S := Nat.pow_log_le_self 2 (by omega)
      have hpow : 2 ^ r = 2 ^ Nat.log 2 (4 * S) * 2 := Nat.pow_succ _ _
      omega
    have hrm : r ≤ m := by
      by_contra hgt
      have hmr : m < r := by omega
      have hpow : 2 ^ m < 2 ^ r := Nat.pow_lt_pow_right (by omega) hmr
      omega
    let K := 2 ^ r
    let L := 2 ^ (m - r)
    have hKpos : 0 < K := Nat.two_pow_pos r
    have hKL : K * L = n := by rw [← Nat.pow_add]; congr 1; omega
    -- Build the `L` pairwise disjoint output-block intervals `[a q, b q)`.
    let a : Nat → Nat := fun q =>
      if hq : q < L then
        firstOutTime strat ⟨q * K, by
          have h1 : (q + 1) * K ≤ L * K := Nat.mul_le_mul_right K hq
          rw [Nat.mul_comm L K, hKL, Nat.succ_mul] at h1
          omega⟩ - 1
      else 0
    let b : Nat → Nat := fun q =>
      if hq : q < L then
        firstOutTime strat ⟨(q + 1) * K - 1, by
          have h1 : (q + 1) * K ≤ L * K := Nat.mul_le_mul_right K hq
          rw [Nat.mul_comm L K, hKL] at h1
          have hq1K : 1 ≤ (q + 1) * K := Nat.mul_pos (Nat.succ_pos q) hKpos
          omega⟩
      else 0
    have hbounds : ∀ q < L, 0 ≤ a q ∧ a q ≤ b q ∧ b q ≤ strat.len := by
      intro q hq
      have h1 : (q + 1) * K ≤ n := by
        have := Nat.mul_le_mul_right K hq
        rw [Nat.mul_comm L K, hKL] at this
        exact this
      have hqK_succ : q * K + K = (q + 1) * K := (Nat.succ_mul q K).symm
      have hq1K : 1 ≤ (q + 1) * K := Nat.mul_pos (Nat.succ_pos q) hKpos
      simp only [a, b, hq, ↓reduceDIte]
      have hle2 := (firstOutTime_spec strat ⟨(q + 1) * K - 1, by omega⟩).2.1
      have hle_ab : firstOutTime strat ⟨q * K, by omega⟩ - 1 ≤
          firstOutTime strat ⟨(q + 1) * K - 1, by omega⟩ := by
        by_cases hEq : q * K = (q + 1) * K - 1
        · have hfin : (⟨q * K, by omega⟩ : Fin n) = ⟨(q + 1) * K - 1, by omega⟩ := Fin.ext hEq
          rw [hfin]; omega
        · have hlt := firstOutTime_strictMono strat
            (j₁ := ⟨q * K, by omega⟩) (j₂ := ⟨(q + 1) * K - 1, by omega⟩) (by
              dsimp only; omega)
          omega
      exact ⟨Nat.zero_le _, hle_ab, hle2⟩
    have hchain : ∀ q, q + 1 < L → b q ≤ a (q + 1) := by
      intro q hq1
      have hq : q < L := by omega
      have h1 : (q + 1) * K ≤ n := by
        have := Nat.mul_le_mul_right K hq
        rw [Nat.mul_comm L K, hKL] at this
        exact this
      have h2 : (q + 2) * K ≤ n := by
        have := Nat.mul_le_mul_right K hq1
        rw [Nat.mul_comm L K, hKL] at this
        exact this
      have h2s : (q + 2) * K = (q + 1) * K + K := Nat.succ_mul (q + 1) K
      have hq1K : 1 ≤ (q + 1) * K := Nat.mul_pos (Nat.succ_pos q) hKpos
      simp only [a, b, hq, hq1, ↓reduceDIte]
      have hlt := firstOutTime_strictMono strat
        (j₁ := ⟨(q + 1) * K - 1, by omega⟩) (j₂ := ⟨(q + 1) * K, by omega⟩) (by
          dsimp only; omega)
      omega
    have hsum := sum_chain_intervalPlacements_le strat a b hbounds hchain
    rw [intervalPlacements_full strat] at hsum
    have hper : ∀ q ∈ Finset.range L, 2 * S * L ≤ intervalPlacements strat (a q) (b q) := by
      intro q hq_mem
      have hq : q < L := Finset.mem_range.mp hq_mem
      have hlb := bitRev_block_placements_lb hrm hq strat
      simp only [a, b, hq, ↓reduceDIte]
      have h2S : 2 * S ≤ K - 1 - 2 * S := by omega
      exact le_trans (Nat.mul_le_mul_right L h2S) hlb
    have hsum_lb : L * (2 * S * L) ≤ pebTime strat := by
      calc L * (2 * S * L)
          = ∑ _q ∈ Finset.range L, 2 * S * L := by simp
        _ ≤ ∑ q ∈ Finset.range L, intervalPlacements strat (a q) (b q) := Finset.sum_le_sum hper
        _ ≤ pebTime strat := hsum
    have h4T : L * n ≤ 4 * pebTime strat := by
      have h1 : n ≤ 8 * S * L := by
        rw [← hKL]
        exact Nat.mul_le_mul_right L hK_le
      calc L * n
          ≤ L * (8 * S * L) := Nat.mul_le_mul_left L h1
        _ = 4 * (L * (2 * S * L)) := by ring
        _ ≤ 4 * pebTime strat := Nat.mul_le_mul_left 4 hsum_lb
    calc n ^ 2 = n * n := pow_two n
      _ ≤ (8 * S * L) * n := by
          apply Nat.mul_le_mul_right n
          rw [← hKL]
          exact Nat.mul_le_mul_right L hK_le
      _ = 8 * S * (L * n) := by ring
      _ ≤ 8 * S * (4 * pebTime strat) := Nat.mul_le_mul_left (8 * S) h4T
      _ = 32 * pebTime strat * S := by ring

/-- Corollary of `lt82_bitrev_quadratic_lb` for strategies pebbling all `2^m` outputs
`bitRevOutputs m`. -/
theorem lt82_bitrev_outputs_quadratic_lb (m : Nat)
    (strat : PebStrategy (bitRevGraph m) (bitRevOutputs m)) :
    (2 ^ m) ^ 2 ≤ 32 * pebTime strat * pebSpace strat := by
  let strat' : PebStrategy (bitRevGraph m) {bitRevSink m} :=
    { len := strat.len
      moves := strat.moves
      cfg := strat.cfg
      init_empty := strat.init_empty
      step_valid := strat.step_valid
      targets_pebbled := fun w hw => by
        rw [Finset.mem_singleton.mp hw]
        exact strat.targets_pebbled (bitRevSink m)
          (Finset.mem_image.mpr ⟨⟨2 ^ m - 1, Nat.sub_lt (Nat.two_pow_pos m) (by omega)⟩,
            Finset.mem_univ _, rfl⟩) }
  exact lt82_bitrev_quadratic_lb m strat'

/-! ## Section 2: Constructive Matching Upper Bound on Bit-Reversal Graphs -/

/-- Walk along the input chain of `bitRevGraph m` from `start` to `start + d` (assuming
`start + d < 2^m`), preserving every vertex in `K` and removing intermediate vertices outside `K`. -/
def bitRevWalkMoves (m : Nat) (K : PebCfg (2 * 2 ^ m)) :
    (start d : Nat) → start + d < 2 ^ m → List (PebMoveKind (2 * 2 ^ m))
  | _, 0, _ => []
  | start, d + 1, hlt =>
      let u : Fin (2 * 2 ^ m) := bitRevIn m ⟨start, by omega⟩
      let u' : Fin (2 * 2 ^ m) := bitRevIn m ⟨start + 1, by omega⟩
      let step : List (PebMoveKind (2 * 2 ^ m)) :=
        if u ∈ K then [.place u'] else [.place u', .remove u]
      step ++ bitRevWalkMoves m K (start + 1) d (by omega)

/-- Exact correctness, peak-space, and placement-count invariant for `bitRevWalkMoves`. -/
theorem bitRevWalkMoves_spec (m : Nat) (K : PebCfg (2 * 2 ^ m)) :
    ∀ (start d : Nat) (hlt : start + d < 2 ^ m),
      let u0 := bitRevIn m ⟨start, by omega⟩
      let uend := bitRevIn m ⟨start + d, hlt⟩
      let ms := bitRevWalkMoves m K start d hlt
      ValidMoves (bitRevGraph m) (K ∪ {u0}) ms ∧
      execMoves (K ∪ {u0}) ms = K ∪ {uend} ∧
      maxCard (K ∪ {u0}) ms ≤ K.card + 2 ∧
      countPlaces ms = d := by
  intro start d
  induction d generalizing start with
  | zero =>
      intro hlt
      refine ⟨trivial, rfl, ?_, rfl⟩
      simp only [bitRevWalkMoves, maxCard]
      calc (K ∪ {bitRevIn m ⟨start, hlt⟩}).card
          ≤ K.card + ({bitRevIn m ⟨start, hlt⟩} : Finset _).card := Finset.card_union_le _ _
        _ = K.card + 1 := by simp
        _ ≤ K.card + 2 := by omega
  | succ d ih =>
      intro hlt
      let u := bitRevIn m ⟨start, by omega⟩
      let u' := bitRevIn m ⟨start + 1, by omega⟩
      let step : List (PebMoveKind (2 * 2 ^ m)) :=
        if u ∈ K then [.place u'] else [.place u', .remove u]
      have hpred : ∀ p ∈ (bitRevGraph m).preds u', p ∈ K ∪ {u} := by
        intro p hp
        rw [bitRevGraph_preds_in] at hp
        simp only [Nat.zero_lt_succ, ↓reduceDIte, List.mem_singleton] at hp
        have hEq : p = u := by subst hp; ext; simp [u, bitRevIn]
        rw [hEq]
        exact Finset.mem_union_right K (Finset.mem_singleton_self u)
      have hne_uu' : u ≠ u' := by
        intro h; have := congrArg Fin.val h; dsimp only [u, u', bitRevIn] at this; omega
      have hstep_spec :
          ValidMoves (bitRevGraph m) (K ∪ {u}) step ∧
          execMoves (K ∪ {u}) step = K ∪ {u'} ∧
          maxCard (K ∪ {u}) step ≤ K.card + 2 ∧
          countPlaces step = 1 := by
        dsimp only [step]
        by_cases huK : u ∈ K
        · simp only [huK, ↓reduceIte]
          have hEq : insert u' (K ∪ {u}) = K ∪ {u'} := by
            ext x
            simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
            constructor
            · rintro (rfl | hxK | rfl)
              · exact Or.inr rfl
              · exact Or.inl hxK
              · exact Or.inl huK
            · rintro (hxK | rfl)
              · exact Or.inr (Or.inl hxK)
              · exact Or.inl rfl
          refine ⟨⟨hpred, trivial⟩, hEq, ?_, rfl⟩
          simp only [maxCard, applyMove, hEq]
          have h1 : (K ∪ {u}).card ≤ K.card + 1 :=
            le_trans (Finset.card_union_le _ _) (by simp)
          have h2 : (K ∪ {u'}).card ≤ K.card + 1 :=
            le_trans (Finset.card_union_le _ _) (by simp)
          omega
        · simp only [huK, ↓reduceIte]
          have hEq : (insert u' (K ∪ {u})).erase u = K ∪ {u'} := by
            ext x
            simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
            constructor
            · rintro ⟨hne, rfl | hxK | rfl⟩
              · exact Or.inr rfl
              · exact Or.inl hxK
              · exact absurd rfl hne
            · rintro (hxK | rfl)
              · exact ⟨fun h => huK (h ▸ hxK), Or.inr (Or.inl hxK)⟩
              · exact ⟨hne_uu'.symm, Or.inl rfl⟩
          refine ⟨⟨hpred, trivial, trivial⟩, hEq, ?_, rfl⟩
          simp only [maxCard, applyMove, hEq]
          have h1 : (K ∪ {u}).card ≤ K.card + 1 :=
            le_trans (Finset.card_union_le _ _) (by simp)
          have h2 : (insert u' (K ∪ {u})).card ≤ K.card + 2 :=
            le_trans (Finset.card_insert_le _ _) (by omega)
          have h3 : (K ∪ {u'}).card ≤ K.card + 1 :=
            le_trans (Finset.card_union_le _ _) (by simp)
          omega
      obtain ⟨hval_tl, hexec_tl, hmax_tl, hcnt_tl⟩ := ih (start + 1) (by omega)
      have hcast : bitRevIn m ⟨start + 1 + d, by omega⟩ = bitRevIn m ⟨start + (d + 1), hlt⟩ := by
        ext; dsimp only [bitRevIn]; omega
      rw [hcast] at hexec_tl
      unfold bitRevWalkMoves
      refine ⟨hstep_spec.1.append (by rw [hstep_spec.2.1]; exact hval_tl), ?_, ?_, ?_⟩
      · rw [execMoves_append, hstep_spec.2.1, hexec_tl]
      · rw [maxCard_append, hstep_spec.2.1]
        exact max_le hstep_spec.2.2.1 hmax_tl
      · rw [countPlaces_append, hstep_spec.2.2.2, hcnt_tl]
        omega

/-- Phase 1 move sequence for `bitRevGraph m`: walks `0 → 1 → ⋯ → 2^m - 1`, keeping every vertex
in checkpoint set `CK` and discarding all other vertices. -/
def bitRevSetupMoves (m : Nat) (CK : PebCfg (2 * 2 ^ m)) : List (PebMoveKind (2 * 2 ^ m)) :=
  let n := 2 ^ m
  have hn : 0 < n := Nat.two_pow_pos m
  let u0 : Fin (2 * 2 ^ m) := bitRevIn m ⟨0, hn⟩
  let ulast : Fin (2 * 2 ^ m) := bitRevIn m ⟨n - 1, Nat.sub_lt hn (by omega)⟩
  let walk := bitRevWalkMoves m CK 0 (n - 1) (by omega)
  let finish : List (PebMoveKind (2 * 2 ^ m)) := if ulast ∈ CK then [] else [.remove ulast]
  (.place u0) :: (walk ++ finish)

/-- Phase 1 invariant: starting from `∅`, `bitRevSetupMoves m CK` (where `CK` consists of input
vertices) is valid, ends with exact configuration `CK`, uses at most `CK.card + 2` pebbles, and
performs `2 ^ m` placements. -/
theorem bitRevSetupMoves_spec (m : Nat) (CK : PebCfg (2 * 2 ^ m))
    (hCK_in : ∀ v ∈ CK, v.val < 2 ^ m) :
    let ms := bitRevSetupMoves m CK
    ValidMoves (bitRevGraph m) ∅ ms ∧
    execMoves ∅ ms = CK ∧
    maxCard ∅ ms ≤ CK.card + 2 ∧
    countPlaces ms = 2 ^ m := by
  let n := 2 ^ m
  have hn : 0 < n := Nat.two_pow_pos m
  let u0 : Fin (2 * 2 ^ m) := bitRevIn m ⟨0, hn⟩
  -- Build by prefix induction along `0, 1, ..., d` for `d < n`.
  have hprefix : ∀ (d : Nat) (hd : d < n),
      let C_d : PebCfg (2 * 2 ^ m) := CK.filter (fun v => v.val < d)
      let ms_d := bitRevWalkMoves m CK 0 d (by omega)
      ValidMoves (bitRevGraph m) {u0} ms_d ∧
      execMoves {u0} ms_d = C_d ∪ {bitRevIn m ⟨d, hd⟩} ∧
      maxCard {u0} ms_d ≤ CK.card + 2 ∧
      countPlaces ms_d = d := by
    intro d
    induction d with
    | zero =>
        intro _
        have hfilt : CK.filter (fun v => v.val < 0) = ∅ := by
          ext v; simp
        refine ⟨trivial, ?_, ?_, rfl⟩
        · change execMoves {u0} [] = CK.filter (fun v => v.val < 0) ∪ {u0}
          rw [execMoves, hfilt, Finset.empty_union]
        · simp only [bitRevWalkMoves, maxCard, Finset.card_singleton]; omega
    | succ d ih =>
        intro hd
        obtain ⟨hval_d, hexec_d, hmax_d, hcnt_d⟩ := ih (by omega)
        -- Express `bitRevWalkMoves m CK 0 (d + 1)` as `bitRevWalkMoves m CK 0 d ++ singleStep`.
        have hwalk_eq : ∀ (a k : Nat) (hak : a + (k + 1) < n),
            bitRevWalkMoves m CK a (k + 1) hak =
            bitRevWalkMoves m CK a k (by omega) ++
              (let u := bitRevIn m ⟨a + k, by omega⟩
               let u' := bitRevIn m ⟨a + k + 1, by omega⟩
               if u ∈ CK then [.place u'] else [.place u', .remove u]) := by
          intro a k
          induction k generalizing a with
          | zero =>
              intro hak
              simp [bitRevWalkMoves]
          | succ k ihk =>
              intro hak
              unfold bitRevWalkMoves
              rw [ihk (a + 1) (by omega), List.append_assoc]
              have hEq1 : a + 1 + k = a + (k + 1) := by omega
              simp [hEq1]
        have hstep_eq := hwalk_eq 0 d (by omega)
        simp only [Nat.zero_add] at hstep_eq
        let u := bitRevIn m ⟨d, by omega⟩
        let u' := bitRevIn m ⟨d + 1, hd⟩
        let C_d : PebCfg (2 * 2 ^ m) := CK.filter (fun v => v.val < d)
        let C_d1 : PebCfg (2 * 2 ^ m) := CK.filter (fun v => v.val < d + 1)
        let step : List (PebMoveKind (2 * 2 ^ m)) :=
          if u ∈ CK then [.place u'] else [.place u', .remove u]
        have hCd_card : C_d.card ≤ CK.card := Finset.card_filter_le _ _
        have hpred : ∀ p ∈ (bitRevGraph m).preds u', p ∈ C_d ∪ {u} := by
          intro p hp
          rw [bitRevGraph_preds_in] at hp
          simp only [Nat.zero_lt_succ, ↓reduceDIte, List.mem_singleton] at hp
          have hEq : p = u := by subst hp; ext; simp [u, bitRevIn]
          rw [hEq]
          exact Finset.mem_union_right _ (Finset.mem_singleton_self u)
        have hu_not_Cd : u ∉ C_d := by
          intro hm; have := (Finset.mem_filter.mp hm).2; dsimp only [u, bitRevIn] at this; omega
        have hne_uu' : u ≠ u' := by
          intro h; have := congrArg Fin.val h; dsimp only [u, u', bitRevIn] at this; omega
        have hstep_spec :
            ValidMoves (bitRevGraph m) (C_d ∪ {u}) step ∧
            execMoves (C_d ∪ {u}) step = C_d1 ∪ {u'} ∧
            maxCard (C_d ∪ {u}) step ≤ CK.card + 2 ∧
            countPlaces step = 1 := by
          dsimp only [step]
          by_cases huCK : u ∈ CK
          · simp only [huCK, ↓reduceIte]
            have hEq : insert u' (C_d ∪ {u}) = C_d1 ∪ {u'} := by
              ext x
              simp only [C_d, C_d1, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
                Finset.mem_singleton]
              constructor
              · rintro (rfl | ⟨hxCK, hxlt⟩ | rfl)
                · exact Or.inr rfl
                · exact Or.inl ⟨hxCK, by omega⟩
                · exact Or.inl ⟨huCK, by dsimp only [u, bitRevIn]; omega⟩
              · rintro (⟨hxCK, hxlt⟩ | rfl)
                · by_cases hxd : x.val = d
                  · have hxu : x = u := Fin.ext hxd
                    exact Or.inr (Or.inr hxu)
                  · exact Or.inr (Or.inl ⟨hxCK, by omega⟩)
                · exact Or.inl rfl
            refine ⟨⟨hpred, trivial⟩, hEq, ?_, rfl⟩
            simp only [maxCard, applyMove, hEq]
            have h1 : (C_d ∪ {u}).card ≤ CK.card + 1 :=
              le_trans (Finset.card_union_le _ _) (by simp; omega)
            have h2 : (C_d1 ∪ {u'}).card ≤ CK.card + 1 :=
              le_trans (Finset.card_union_le _ _) (by
                have : C_d1.card ≤ CK.card := Finset.card_filter_le _ _
                simp; omega)
            omega
          · simp only [huCK, ↓reduceIte]
            have hEq : (insert u' (C_d ∪ {u})).erase u = C_d1 ∪ {u'} := by
              ext x
              simp only [C_d, C_d1, Finset.mem_erase, Finset.mem_insert, Finset.mem_union,
                Finset.mem_filter, Finset.mem_singleton]
              constructor
              · rintro ⟨hne, rfl | ⟨hxCK, hxlt⟩ | rfl⟩
                · exact Or.inr rfl
                · exact Or.inl ⟨hxCK, by omega⟩
                · exact absurd rfl hne
              · rintro (⟨hxCK, hxlt⟩ | rfl)
                · have hne : x ≠ u := fun h => huCK (h ▸ hxCK)
                  have hne_val : x.val ≠ d := fun h => hne (Fin.ext h)
                  exact ⟨hne, Or.inr (Or.inl ⟨hxCK, by omega⟩)⟩
                · exact ⟨hne_uu'.symm, Or.inl rfl⟩
            refine ⟨⟨hpred, trivial, trivial⟩, hEq, ?_, rfl⟩
            simp only [maxCard, applyMove, hEq]
            have h1 : (C_d ∪ {u}).card ≤ CK.card + 1 :=
              le_trans (Finset.card_union_le _ _) (by simp; omega)
            have h2 : (insert u' (C_d ∪ {u})).card ≤ CK.card + 2 :=
              le_trans (Finset.card_insert_le _ _) (by omega)
            have h3 : (C_d1 ∪ {u'}).card ≤ CK.card + 1 :=
              le_trans (Finset.card_union_le _ _) (by
                have : C_d1.card ≤ CK.card := Finset.card_filter_le _ _
                simp; omega)
            omega
        rw [hstep_eq]
        refine ⟨hval_d.append (by rw [hexec_d]; exact hstep_spec.1), ?_, ?_, ?_⟩
        · rw [execMoves_append, hexec_d, hstep_spec.2.1]
        · rw [maxCard_append, hexec_d]
          exact max_le hmax_d hstep_spec.2.2.1
        · rw [countPlaces_append, hcnt_d, hstep_spec.2.2.2]
  obtain ⟨hval_w, hexec_w, hmax_w, hcnt_w⟩ := hprefix (n - 1) (Nat.sub_lt hn (by omega))
  let ulast : Fin (2 * 2 ^ m) := bitRevIn m ⟨n - 1, Nat.sub_lt hn (by omega)⟩
  let C_pre : PebCfg (2 * 2 ^ m) := CK.filter (fun v => v.val < n - 1)
  let finish : List (PebMoveKind (2 * 2 ^ m)) := if ulast ∈ CK then [] else [.remove ulast]
  have hfin_spec :
      ValidMoves (bitRevGraph m) (C_pre ∪ {ulast}) finish ∧
      execMoves (C_pre ∪ {ulast}) finish = CK ∧
      maxCard (C_pre ∪ {ulast}) finish ≤ CK.card + 2 ∧
      countPlaces finish = 0 := by
    dsimp only [finish]
    by_cases hu : ulast ∈ CK
    · simp only [hu, ↓reduceIte]
      have hEq : C_pre ∪ {ulast} = CK := by
        ext x
        simp only [C_pre, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro (⟨hx, _⟩ | rfl); exact hx; exact hu
        · intro hx
          have hlt := hCK_in x hx
          by_cases heq : x.val = n - 1
          · exact Or.inr (Fin.ext heq)
          · exact Or.inl ⟨hx, by omega⟩
      refine ⟨trivial, hEq, ?_, rfl⟩
      simp only [maxCard, hEq]; omega
    · simp only [hu, ↓reduceIte]
      have hEq : (C_pre ∪ {ulast}).erase ulast = CK := by
        ext x
        simp only [C_pre, Finset.mem_erase, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, ⟨hx, _⟩ | rfl⟩; exact hx; exact absurd rfl hne
        · intro hx
          have hlt := hCK_in x hx
          have hne : x ≠ ulast := fun h => hu (h ▸ hx)
          have hne_val : x.val ≠ n - 1 := fun h => hne (Fin.ext h)
          exact ⟨hne, Or.inl ⟨hx, by omega⟩⟩
      refine ⟨⟨trivial, trivial⟩, hEq, ?_, rfl⟩
      simp only [maxCard, applyMove, hEq]
      have h1 : (C_pre ∪ {ulast}).card ≤ CK.card + 1 :=
        le_trans (Finset.card_union_le _ _) (by
          have : C_pre.card ≤ CK.card := Finset.card_filter_le _ _
          simp; omega)
      omega
  have hu0_pred : validMove (bitRevGraph m) ∅ (.place u0) := by
    intro p hp
    rw [bitRevGraph_preds_in] at hp
    simp at hp
  have happly0 : applyMove (∅ : PebCfg (2 * 2 ^ m)) (.place u0) = {u0} := by
    simp [applyMove]
  dsimp only [bitRevSetupMoves]
  refine ⟨⟨hu0_pred, ?_⟩, ?_, ?_, ?_⟩
  · rw [happly0]
    exact hval_w.append (by rw [hexec_w]; exact hfin_spec.1)
  · rw [execMoves, happly0, execMoves_append, hexec_w, hfin_spec.2.1]
  · rw [maxCard, Finset.card_empty, happly0, maxCard_append, hexec_w]
    exact max_le (Nat.zero_le _) (max_le hmax_w hfin_spec.2.2.1)
  · change countPlaces ((.place u0) :: (bitRevWalkMoves m CK 0 (n - 1) (by omega) ++ finish)) = n
    have hcons : countPlaces ((.place u0) :: (bitRevWalkMoves m CK 0 (n - 1) (by omega) ++ finish)) =
        countPlaces (bitRevWalkMoves m CK 0 (n - 1) (by omega) ++ finish) + 1 := rfl
    rw [hcons, countPlaces_append, hcnt_w, hfin_spec.2.2.2]
    omega

/-- Phase 2 single-output step: from `CK ∪ prevOut`, walks from the nearest checkpoint at or before
`x = bitRev m j` to `x`, places `bitRevOut m j`, and removes `prevOut` and `x` (if `x ∉ CK`). -/
def bitRevSingleOutMoves (m step : Nat) (_hstep : 0 < step) (CK : PebCfg (2 * 2 ^ m))
    (j : Fin (2 ^ m)) : List (PebMoveKind (2 * 2 ^ m)) :=
  let x := bitRev m j.val
  have hx : x < 2 ^ m := bitRev_lt m j.val
  let c := x / step
  let start := c * step
  have hstart_le : start ≤ x := Nat.div_mul_le_self x step
  let K : PebCfg (2 * 2 ^ m) :=
    if _hj : j.val = 0 then CK else CK ∪ {bitRevOut m ⟨j.val - 1, by omega⟩}
  let ustart : Fin (2 * 2 ^ m) := bitRevIn m ⟨start, by omega⟩
  let ux : Fin (2 * 2 ^ m) := bitRevIn m ⟨x, hx⟩
  let uout : Fin (2 * 2 ^ m) := bitRevOut m j
  let initMove : List (PebMoveKind (2 * 2 ^ m)) :=
    if start = 0 ∧ ustart ∉ CK then [.place ustart] else []
  let walk := bitRevWalkMoves m K start (x - start) (by omega)
  let cleanPrev : List (PebMoveKind (2 * 2 ^ m)) :=
    if _hj : j.val = 0 then [] else [.remove (bitRevOut m ⟨j.val - 1, by omega⟩)]
  let cleanX : List (PebMoveKind (2 * 2 ^ m)) :=
    if ux ∈ CK then [] else [.remove ux]
  initMove ++ walk ++ [.place uout] ++ cleanPrev ++ cleanX

/-- Exact correctness, space, placement, and visited invariant for `bitRevSingleOutMoves`. -/
theorem bitRevSingleOutMoves_spec (m step k : Nat) (hstep : 0 < step)
    (hcover : 2 ^ m < (k + 1) * step) (CK : PebCfg (2 * 2 ^ m))
    (hCK_card : CK.card ≤ k) (hCK_in : ∀ v ∈ CK, v.val < 2 ^ m)
    (hCK_has : ∀ c : Nat, 1 ≤ c → c ≤ k → (hlt : c * step < 2 ^ m) →
      bitRevIn m ⟨c * step, hlt⟩ ∈ CK)
    (j : Fin (2 ^ m)) :
    let K : PebCfg (2 * 2 ^ m) :=
      if _hj : j.val = 0 then CK else CK ∪ {bitRevOut m ⟨j.val - 1, by omega⟩}
    let ms := bitRevSingleOutMoves m step hstep CK j
    ValidMoves (bitRevGraph m) K ms ∧
    execMoves K ms = CK ∪ {bitRevOut m j} ∧
    maxCard K ms ≤ k + 3 ∧
    countPlaces ms ≤ step + 1 ∧
    visited K ms (bitRevOut m j) := by
  intro K ms
  let x := bitRev m j.val
  have hx : x < 2 ^ m := bitRev_lt m j.val
  let c := x / step
  let start := c * step
  have hstart_le : start ≤ x := Nat.div_mul_le_self x step
  have hx_sub : x - start < step := by
    dsimp only [start, c]
    have hdiv := Nat.div_add_mod x step
    have hmod := Nat.mod_lt x hstep
    rw [Nat.mul_comm] at hdiv
    omega
  have hc_le : c ≤ k := by
    by_contra hgt
    have h1 : k + 1 ≤ c := by omega
    have h2 : (k + 1) * step ≤ c * step := Nat.mul_le_mul_right step h1
    omega
  let ustart : Fin (2 * 2 ^ m) := bitRevIn m ⟨start, by omega⟩
  let ux : Fin (2 * 2 ^ m) := bitRevIn m ⟨x, hx⟩
  let uout : Fin (2 * 2 ^ m) := bitRevOut m j
  have hK_card : K.card ≤ k + 1 := by
    dsimp only [K]
    split
    · omega
    · calc (CK ∪ {_}).card ≤ CK.card + 1 := le_trans (Finset.card_union_le _ _) (by simp)
        _ ≤ k + 1 := by omega
  have hCK_sub_K : CK ⊆ K := by
    dsimp only [K]
    split
    · exact Finset.Subset.refl _
    · exact Finset.subset_union_left
  let initMove : List (PebMoveKind (2 * 2 ^ m)) :=
    if start = 0 ∧ ustart ∉ CK then [.place ustart] else []
  have hinit_spec :
      ValidMoves (bitRevGraph m) K initMove ∧
      execMoves K initMove = K ∪ {ustart} ∧
      maxCard K initMove ≤ k + 2 ∧
      countPlaces initMove ≤ 1 := by
    dsimp only [initMove]
    split_ifs with h0
    · have hpred0 : validMove (bitRevGraph m) K (.place ustart) := by
        intro p hp
        dsimp only [ustart] at hp
        rw [bitRevGraph_preds_in] at hp
        simp only [h0.1, Nat.lt_irrefl, ↓reduceDIte] at hp
        cases hp
      have hEq : insert ustart K = K ∪ {ustart} := by
        ext z; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
        tauto
      refine ⟨⟨hpred0, trivial⟩, ?_, ?_, ?_⟩
      · simp only [execMoves, applyMove, hEq]
      · simp only [maxCard, applyMove, hEq]
        have h1 : (K ∪ {ustart}).card ≤ k + 2 :=
          le_trans (Finset.card_union_le _ _) (by simp; omega)
        omega
      · exact le_refl 1
    · have hustart_mem : ustart ∈ K := by
        by_cases hc0 : c = 0
        · have hs0 : start = 0 := by simp [start, hc0]
          have hmem : ustart ∈ CK := by
            by_contra hnot; exact h0 ⟨hs0, hnot⟩
          exact hCK_sub_K hmem
        · have hc1 : 1 ≤ c := Nat.pos_of_ne_zero hc0
          have hcs_lt : c * step < 2 ^ m := lt_of_le_of_lt hstart_le hx
          exact hCK_sub_K (hCK_has c hc1 hc_le hcs_lt)
      have hEq : K = K ∪ {ustart} := by
        ext z; simp only [Finset.mem_union, Finset.mem_singleton]
        exact ⟨Or.inl, fun h => h.elim id (fun hz => hz ▸ hustart_mem)⟩
      refine ⟨trivial, hEq, ?_, by simp [countPlaces]⟩
      simp only [maxCard]; omega
  let walk := bitRevWalkMoves m K start (x - start) (by omega)
  obtain ⟨hval_w, hexec_w, hmax_w, hcnt_w⟩ := bitRevWalkMoves_spec m K start (x - start) (by omega)
  have hcast : bitRevIn m ⟨start + (x - start), by omega⟩ = ux := by
    ext; dsimp only [ux, bitRevIn]; omega
  rw [hcast] at hexec_w
  -- Place `uout`, then clean `prevOut` and `ux` (if not in `CK`).
  have huout_pred : validMove (bitRevGraph m) (K ∪ {ux}) (.place uout) := by
    intro p hp
    rw [bitRevGraph_preds_out] at hp
    split at hp
    · rename_i hj0
      simp only [List.mem_singleton] at hp
      have hEq : p = ux := by subst hp; ext; simp [ux, x, bitRevIn]
      rw [hEq]; exact Finset.mem_union_right K (Finset.mem_singleton_self ux)
    · rename_i hj0
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · apply Finset.mem_union_left
        dsimp only [K]
        simp only [hj0, ↓reduceDIte]
        apply Finset.mem_union_right
        simp only [Finset.mem_singleton]
        ext; dsimp only [bitRevOut]; omega
      · have hEq : (⟨bitRev m j.val, by have := bitRev_lt m j.val; omega⟩ : Fin (2 * 2 ^ m)) = ux := by
          ext; simp [ux, x, bitRevIn]
        rw [hEq]; exact Finset.mem_union_right K (Finset.mem_singleton_self ux)
  let cleanPrev : List (PebMoveKind (2 * 2 ^ m)) :=
    if hj : j.val = 0 then [] else [.remove (bitRevOut m ⟨j.val - 1, by omega⟩)]
  let cleanX : List (PebMoveKind (2 * 2 ^ m)) :=
    if ux ∈ CK then [] else [.remove ux]
  let tail := [.place uout] ++ cleanPrev ++ cleanX
  have htail_spec :
      ValidMoves (bitRevGraph m) (K ∪ {ux}) tail ∧
      execMoves (K ∪ {ux}) tail = CK ∪ {uout} ∧
      maxCard (K ∪ {ux}) tail ≤ k + 3 ∧
      countPlaces tail = 1 ∧
      visited (K ∪ {ux}) tail uout := by
    have hKux_card : (K ∪ {ux}).card ≤ k + 2 :=
      le_trans (Finset.card_union_le _ _) (by simp; omega)
    have hins_card : (insert uout (K ∪ {ux})).card ≤ k + 3 :=
      le_trans (Finset.card_insert_le _ _) (by omega)
    have hprev_eq : execMoves (insert uout (K ∪ {ux})) cleanPrev = insert uout (CK ∪ {ux}) := by
      dsimp only [cleanPrev, K]
      by_cases hj0 : j.val = 0
      · simp only [hj0, ↓reduceDIte, execMoves]
      · simp only [hj0, ↓reduceDIte, execMoves, applyMove]
        let prev := bitRevOut m ⟨j.val - 1, by omega⟩
        have hprev_not_CK : prev ∉ CK := fun h => by
          have := hCK_in prev h; dsimp only [prev, bitRevOut] at this; omega
        have hprev_ne_ux : prev ≠ ux := fun h => by
          have := congrArg Fin.val h; dsimp only [prev, ux, bitRevOut, bitRevIn] at this; omega
        have hprev_ne_out : prev ≠ uout := fun h => by
          have := congrArg Fin.val h; dsimp only [prev, uout, bitRevOut] at this; omega
        ext z
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, rfl | (hzCK | rfl) | rfl⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl hzCK)
          · exact absurd rfl hne
          · exact Or.inr (Or.inr rfl)
        · rintro (rfl | hzCK | rfl)
          · exact ⟨hprev_ne_out.symm, Or.inl rfl⟩
          · exact ⟨fun h => hprev_not_CK (by have hpz : prev = z := h.symm; rwa [hpz]),
              Or.inr (Or.inl (Or.inl hzCK))⟩
          · exact ⟨hprev_ne_ux.symm, Or.inr (Or.inr rfl)⟩
    have hfin_eq : execMoves (insert uout (CK ∪ {ux})) cleanX = CK ∪ {uout} := by
      dsimp only [cleanX]
      by_cases huxCK : ux ∈ CK
      · simp only [huxCK, ↓reduceIte, execMoves]
        ext z
        simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro (rfl | hzCK | rfl)
          · exact Or.inr rfl
          · exact Or.inl hzCK
          · exact Or.inl huxCK
        · rintro (hzCK | rfl)
          · exact Or.inr (Or.inl hzCK)
          · exact Or.inl rfl
      · simp only [huxCK, ↓reduceIte, execMoves, applyMove]
        have hux_ne_out : ux ≠ uout := fun h => by
          have := congrArg Fin.val h; dsimp only [ux, uout, bitRevIn, bitRevOut] at this; omega
        ext z
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, rfl | hzCK | rfl⟩
          · exact Or.inr rfl
          · exact Or.inl hzCK
          · exact absurd rfl hne
        · rintro (hzCK | rfl)
          · exact ⟨fun h => huxCK (h ▸ hzCK), Or.inr (Or.inl hzCK)⟩
          · exact ⟨hux_ne_out.symm, Or.inl rfl⟩
    have hval_cleanP : ValidMoves (bitRevGraph m) (insert uout (K ∪ {ux})) cleanPrev := by
      dsimp only [cleanPrev]; split <;> simp [ValidMoves, validMove]
    have hval_cleanX : ValidMoves (bitRevGraph m) (insert uout (CK ∪ {ux})) cleanX := by
      dsimp only [cleanX]; split <;> simp [ValidMoves, validMove]
    have hmax_cleanP : maxCard (insert uout (K ∪ {ux})) cleanPrev ≤ k + 3 := by
      dsimp only [cleanPrev]
      split
      · simp only [maxCard]; omega
      · rename_i hj0
        simp only [maxCard, applyMove]
        have herase : ((insert uout (K ∪ {ux})).erase (bitRevOut m ⟨j.val - 1, by omega⟩)).card ≤
            (insert uout (K ∪ {ux})).card := Finset.card_erase_le
        omega
    have hmax_cleanX : maxCard (insert uout (CK ∪ {ux})) cleanX ≤ k + 3 := by
      have hc : (insert uout (CK ∪ {ux})).card ≤ k + 2 := by
        calc (insert uout (CK ∪ {ux})).card
            ≤ (CK ∪ {ux}).card + 1 := Finset.card_insert_le _ _
          _ ≤ CK.card + 1 + 1 := Nat.add_le_add_right (le_trans (Finset.card_union_le _ _) (by simp)) 1
          _ ≤ k + 2 := by omega
      dsimp only [cleanX]
      split
      · simp only [maxCard]; omega
      · simp only [maxCard, applyMove]
        have herase : ((insert uout (CK ∪ {ux})).erase ux).card ≤ (insert uout (CK ∪ {ux})).card :=
          Finset.card_erase_le
        omega
    have hcnt_cleanP : countPlaces cleanPrev = 0 := by
      dsimp only [cleanPrev]; split <;> simp [countPlaces, PebMoveKind.isPlace]
    have hcnt_cleanX : countPlaces cleanX = 0 := by
      dsimp only [cleanX]; split <;> simp [countPlaces, PebMoveKind.isPlace]
    have hplace_one : ValidMoves (bitRevGraph m) (K ∪ {ux}) [.place uout] := ⟨huout_pred, trivial⟩
    have hval_tail : ValidMoves (bitRevGraph m) (K ∪ {ux}) tail := by
      dsimp only [tail]
      refine (hplace_one.append ?_).append ?_
      · rw [execMoves, execMoves, applyMove]; exact hval_cleanP
      · rw [execMoves_append, execMoves, execMoves, applyMove, hprev_eq]; exact hval_cleanX
    have hexec_tail : execMoves (K ∪ {ux}) tail = CK ∪ {uout} := by
      dsimp only [tail]
      rw [execMoves_append, execMoves_append, execMoves, execMoves, applyMove, hprev_eq]
      exact hfin_eq
    have hmax_tail : maxCard (K ∪ {ux}) tail ≤ k + 3 := by
      dsimp only [tail]
      rw [maxCard_append, maxCard_append, execMoves_append]
      simp only [maxCard, execMoves, applyMove, hprev_eq]
      omega
    have hcnt_tail : countPlaces tail = 1 := by
      dsimp only [tail]
      rw [countPlaces_append, countPlaces_append, hcnt_cleanP, hcnt_cleanX]
      rfl
    have hvis_tail : visited (K ∪ {ux}) tail uout := by
      dsimp only [tail]
      rw [visited_append, visited_append]
      left; left
      exact visited_of_mem_end (by simp [execMoves, applyMove])
    exact ⟨hval_tail, hexec_tail, hmax_tail, hcnt_tail, hvis_tail⟩
  -- Assemble `initMove ++ walk ++ tail`.
  have hms_eq : ms = (initMove ++ walk) ++ tail := by
    change (((initMove ++ walk) ++ [.place uout]) ++ cleanPrev) ++ cleanX =
      (initMove ++ walk) ++ (([.place uout] ++ cleanPrev) ++ cleanX)
    simp only [List.append_assoc]
  rw [hms_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (hinit_spec.1.append ?_).append ?_
    · rw [hinit_spec.2.1]; exact hval_w
    · rw [execMoves_append, hinit_spec.2.1, hexec_w]; exact htail_spec.1
  · rw [execMoves_append (ms₁ := initMove ++ walk) (ms₂ := tail),
      execMoves_append (ms₁ := initMove) (ms₂ := walk), hinit_spec.2.1, hexec_w, htail_spec.2.1]
  · rw [maxCard_append, execMoves_append, hinit_spec.2.1, hexec_w, maxCard_append, hinit_spec.2.1]
    have h1 := hinit_spec.2.2.1
    have h2 : maxCard (K ∪ {ustart}) walk ≤ K.card + 2 := hmax_w
    have h3 := htail_spec.2.2.1
    exact max_le (max_le (by omega) (by omega)) h3
  · rw [countPlaces_append, countPlaces_append, hcnt_w, htail_spec.2.2.2.1]
    have h1 := hinit_spec.2.2.2
    by_cases h0 : start = 0 ∧ ustart ∉ CK
    · omega
    · have hinit0 : countPlaces initMove = 0 := by simp [initMove, h0, countPlaces]
      omega
  · rw [visited_append]
    right
    rw [execMoves_append, hinit_spec.2.1, hexec_w]
    exact htail_spec.2.2.2.2

/-- Phase 2 loop: pebbles outputs `0, 1, …, d - 1` of `bitRevGraph m` sequentially from `CK`. -/
def bitRevAllOutMoves (m step : Nat) (hstep : 0 < step) (CK : PebCfg (2 * 2 ^ m)) :
    (d : Nat) → d ≤ 2 ^ m → List (PebMoveKind (2 * 2 ^ m))
  | 0, _ => []
  | d + 1, hd =>
      bitRevAllOutMoves m step hstep CK d (by omega) ++
        bitRevSingleOutMoves m step hstep CK ⟨d, hd⟩

/-- Inductive invariant for `bitRevAllOutMoves`. -/
theorem bitRevAllOutMoves_spec (m step k : Nat) (hstep : 0 < step)
    (hcover : 2 ^ m < (k + 1) * step) (CK : PebCfg (2 * 2 ^ m))
    (hCK_card : CK.card ≤ k) (hCK_in : ∀ v ∈ CK, v.val < 2 ^ m)
    (hCK_has : ∀ c : Nat, 1 ≤ c → c ≤ k → (hlt : c * step < 2 ^ m) →
      bitRevIn m ⟨c * step, hlt⟩ ∈ CK) :
    ∀ (d : Nat) (hd : d ≤ 2 ^ m),
      let ms := bitRevAllOutMoves m step hstep CK d hd
      ValidMoves (bitRevGraph m) CK ms ∧
      execMoves CK ms = (if h0 : d = 0 then CK else CK ∪ {bitRevOut m ⟨d - 1, by omega⟩}) ∧
      maxCard CK ms ≤ k + 3 ∧
      countPlaces ms ≤ d * (step + 1) ∧
      ∀ j : Fin (2 ^ m), j.val < d → visited CK ms (bitRevOut m j) := by
  intro d
  induction d with
  | zero =>
      intro _
      refine ⟨trivial, by simp [bitRevAllOutMoves, execMoves], ?_,
        by simp [bitRevAllOutMoves, countPlaces], fun j hj => by omega⟩
      simp only [bitRevAllOutMoves, maxCard]; omega
  | succ d ih =>
      intro hd
      obtain ⟨hval_d, hexec_d, hmax_d, hcnt_d, hvis_d⟩ := ih (by omega)
      obtain ⟨hval_s, hexec_s, hmax_s, hcnt_s, hvis_s⟩ :=
        bitRevSingleOutMoves_spec m step k hstep hcover CK hCK_card hCK_in hCK_has ⟨d, hd⟩
      have hcast_exec : execMoves CK (bitRevAllOutMoves m step hstep CK d (by omega)) =
          (if hj : (⟨d, hd⟩ : Fin (2 ^ m)).val = 0 then CK
           else CK ∪ {bitRevOut m ⟨d - 1, by omega⟩}) := hexec_d
      unfold bitRevAllOutMoves
      refine ⟨hval_d.append (by rw [hcast_exec]; exact hval_s), ?_, ?_, ?_, ?_⟩
      · rw [execMoves_append, hcast_exec, hexec_s]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel]
      · rw [maxCard_append, hcast_exec]
        exact max_le hmax_d hmax_s
      · rw [countPlaces_append]
        have hmul : (d + 1) * (step + 1) = d * (step + 1) + (step + 1) := Nat.succ_mul d _
        omega
      · intro j hj
        rw [visited_append]
        by_cases hjd : j.val < d
        · exact Or.inl (hvis_d j hjd)
        · have hEq : j = ⟨d, hd⟩ := Fin.ext (by dsimp only; omega)
          subst hEq
          right
          rw [hcast_exec]
          exact hvis_s

/-- **Lengauer–Tarjan (1982) Theorem 1 — Constructive Bit-Reversal Upper Bound
(`lt82_bitrev_quadratic_ub`):**
For every `m : Nat` (`n = 2^m`) and every space budget `S ≥ 3`, there exists a valid black-pebble
strategy on `bitRevGraph m` pebbling all `2^m` outputs with:
1. `pebSpace strat ≤ S`,
2. `pebTime strat ≤ 2 ^ m * (2 ^ m / (S - 2) + 4)`, and
3. `pebTime strat * S ≤ 3 * (2 ^ m) ^ 2 + 4 * 2 ^ m * S`. -/
theorem lt82_bitrev_quadratic_ub (m S : Nat) (hS : 3 ≤ S) :
    ∃ strat : PebStrategy (bitRevGraph m) (bitRevOutputs m),
      pebSpace strat ≤ S ∧
      pebTime strat ≤ 2 ^ m * (2 ^ m / (S - 2) + 4) ∧
      pebTime strat * S ≤ 3 * (2 ^ m) ^ 2 + 4 * 2 ^ m * S := by
  let n := 2 ^ m
  let k := S - 3
  let step := n / (k + 1) + 1
  have hstep : 0 < step := Nat.succ_pos _
  have hcover : n < (k + 1) * step := by
    have hdiv : (k + 1) * (n / (k + 1)) + n % (k + 1) = n := Nat.div_add_mod n (k + 1)
    have hmod : n % (k + 1) < k + 1 := Nat.mod_lt n (Nat.succ_pos k)
    have hmul : (k + 1) * step = (k + 1) * (n / (k + 1)) + (k + 1) := by
      dsimp only [step]; rw [Nat.mul_add, Nat.mul_one]
    omega
  let CK : PebCfg (2 * 2 ^ m) :=
    ((Finset.Icc 1 k).filter (fun c => c * step < n)).attach.image (fun c =>
      bitRevIn m ⟨c.val * step, by exact (Finset.mem_filter.mp c.property).2⟩)
  have hCK_card : CK.card ≤ k := by
    calc CK.card
        ≤ ((Finset.Icc 1 k).filter (fun c => c * step < n)).attach.card := Finset.card_image_le
      _ = ((Finset.Icc 1 k).filter (fun c => c * step < n)).card := Finset.card_attach
      _ ≤ (Finset.Icc 1 k).card := Finset.card_filter_le _ _
      _ = k := by simp
  have hCK_in : ∀ v ∈ CK, v.val < n := by
    intro v hv
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hv
    exact (Finset.mem_filter.mp c.property).2
  have hCK_has : ∀ c : Nat, 1 ≤ c → c ≤ k → (hlt : c * step < n) →
      bitRevIn m ⟨c * step, hlt⟩ ∈ CK := by
    intro c hc1 hck hlt
    have hmem : c ∈ (Finset.Icc 1 k).filter (fun c => c * step < n) :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc1, hck⟩, hlt⟩
    exact Finset.mem_image.mpr ⟨⟨c, hmem⟩, Finset.mem_attach _ _, rfl⟩
  obtain ⟨hval1, hexec1, hmax1, hcnt1⟩ := bitRevSetupMoves_spec m CK hCK_in
  obtain ⟨hval2, _, hmax2, hcnt2, hvis2⟩ :=
    bitRevAllOutMoves_spec m step k hstep hcover CK hCK_card hCK_in hCK_has n (le_refl n)
  let ms := bitRevSetupMoves m CK ++ bitRevAllOutMoves m step hstep CK n (le_refl n)
  have hval : ValidMoves (bitRevGraph m) ∅ ms := hval1.append (by rw [hexec1]; exact hval2)
  have htarg : ∀ w ∈ bitRevOutputs m, visited ∅ ms w := by
    intro w hw
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
    rw [visited_append]
    right
    rw [hexec1]
    exact hvis2 j j.isLt
  let strat := validMoves_toPebStrategy ms hval htarg
  refine ⟨strat, ?_, ?_, ?_⟩
  · calc pebSpace strat
        ≤ maxCard ∅ ms := validMoves_toPebStrategy_space_le ms hval htarg
      _ = max (maxCard ∅ (bitRevSetupMoves m CK))
              (maxCard CK (bitRevAllOutMoves m step hstep CK n (le_refl n))) := by
          rw [maxCard_append, hexec1]
      _ ≤ S := max_le (by omega) (by omega)
  · rw [validMoves_toPebStrategy_time_eq, countPlaces_append, hcnt1]
    have hkp1 : k + 1 = S - 2 := by omega
    have hstep_eq : step = n / (S - 2) + 1 := by simp [step, hkp1]
    calc n + countPlaces (bitRevAllOutMoves m step hstep CK n (le_refl n))
        ≤ n + n * (step + 1) := Nat.add_le_add_left hcnt2 n
      _ = n * (n / (S - 2) + 3) := by rw [hstep_eq]; ring
      _ ≤ n * (n / (S - 2) + 4) := Nat.mul_le_mul_left n (by omega)
  · rw [validMoves_toPebStrategy_time_eq, countPlaces_append, hcnt1]
    have hkp1 : k + 1 = S - 2 := by omega
    have hstep_eq : step = n / (S - 2) + 1 := by simp [step, hkp1]
    have hT : n + countPlaces (bitRevAllOutMoves m step hstep CK n (le_refl n)) ≤
        n * (n / (S - 2)) + 3 * n := by
      calc n + countPlaces (bitRevAllOutMoves m step hstep CK n (le_refl n))
          ≤ n + n * (step + 1) := Nat.add_le_add_left hcnt2 n
        _ = n * (n / (S - 2)) + 3 * n := by rw [hstep_eq]; ring
    have hS3 : S ≤ 3 * (S - 2) := by omega
    have hdiv_le : (n / (S - 2)) * (S - 2) ≤ n := Nat.div_mul_le_self n (S - 2)
    have hmul_div : (n / (S - 2)) * S ≤ 3 * n := by
      calc (n / (S - 2)) * S
          ≤ (n / (S - 2)) * (3 * (S - 2)) := Nat.mul_le_mul_left _ hS3
        _ = 3 * ((n / (S - 2)) * (S - 2)) := by ring
        _ ≤ 3 * n := Nat.mul_le_mul_left 3 hdiv_le
    calc (n + countPlaces (bitRevAllOutMoves m step hstep CK n (le_refl n))) * S
        ≤ (n * (n / (S - 2)) + 3 * n) * S := Nat.mul_le_mul_right S hT
      _ = n * ((n / (S - 2)) * S) + 3 * n * S := by ring
      _ ≤ n * (3 * n) + 3 * n * S := Nat.add_le_add_right (Nat.mul_le_mul_left n hmul_div) _
      _ = 3 * n ^ 2 + 3 * n * S := by ring
      _ ≤ 3 * n ^ 2 + 4 * n * S := by
          have : 3 * n * S ≤ 4 * n * S := Nat.mul_le_mul_right S (Nat.mul_le_mul_right n (by omega))
          omega

/-! ## Section 3: Stacked Superconcentrator Exponential Time–Space Lower Bound -/

/-- **Inductive Layer-by-Layer Time-Doubling Recurrence (`superconc_layer_doubling`):**
Let `H : IODAG m` be an `m`-superconcentrator (`IsSuperconcentratorCut H`), and let `strat` be any
valid black-pebble strategy on `stackedSuperconc H r` with space `s = pebSpace strat < m`.
For every layer `ℓ < r` and every interval `[t₁, t₂]` (`t₁ ≤ t₂ ≤ strat.len`), if at least `s + 1`
distinct outputs of layer `ℓ` are pebbled during `[t₁, t₂]`, then
`(m - s) * ((m - s) / (s + 1)) ^ ℓ ≤ intervalPlacements strat t₁ t₂`. -/
theorem superconc_layer_doubling {m r : Nat} {H : IODAG m} (hSC : IsSuperconcentratorCut H)
    {targets : Finset (Fin (r * H.size))}
    (strat : PebStrategy (stackedSuperconc H r) targets) :
    let s := pebSpace strat
    ∀ (ℓ : Nat) (hℓ : ℓ < r) (t₁ t₂ : Nat), t₁ ≤ t₂ → t₂ ≤ strat.len →
      ∀ (B : Finset (Fin m)), s + 1 ≤ B.card →
        (∀ j ∈ B, StratPebbledIn strat t₁ t₂ (layerOut H ℓ hℓ j)) →
        (m - s) * ((m - s) / (s + 1)) ^ ℓ ≤ intervalPlacements strat t₁ t₂ := by
  classical
  intro s ℓ
  induction ℓ with
  | zero =>
      intro hℓ t₁ t₂ ht12 ht2 B hBcard hB
      simp only [Nat.pow_zero, Nat.mul_one]
      let φ := layerSubDAG H 0 hℓ
      have hB' : ∀ j ∈ B, PebbledIn strat.toPebSeq t₁ t₂ (φ.map (H.out j)) := by
        intro j hj
        obtain ⟨t, ht1, ht2', hmem⟩ := hB j hj
        exact ⟨t, ht1, ht2', (strat.mem_toPebSeq_iff t (layerOut H 0 hℓ j)).mpr hmem⟩
      have hcard_lt : (strat.toPebSeq.cfg t₁ ∩ φ.verts).card < B.card := by
        calc (strat.toPebSeq.cfg t₁ ∩ φ.verts).card
            ≤ (strat.toPebSeq.cfg t₁).card := Finset.card_le_card Finset.inter_subset_left
          _ = (strat.cfg t₁).card := strat.toPebSeq_card t₁
          _ ≤ s := card_cfg_le_pebSpace strat (le_trans ht12 ht2)
          _ < B.card := by omega
      obtain ⟨A_new, hA_new, hA_lb⟩ :=
        superconcentrator_pebbling_bottleneck hSC φ strat.toPebSeq ht2 B hB' hcard_lt
      have hcard_inter_le : (strat.toPebSeq.cfg t₁ ∩ φ.verts).card ≤ s := by
        calc (strat.toPebSeq.cfg t₁ ∩ φ.verts).card
            ≤ (strat.toPebSeq.cfg t₁).card := Finset.card_le_card Finset.inter_subset_left
          _ = (strat.cfg t₁).card := strat.toPebSeq_card t₁
          _ ≤ s := card_cfg_le_pebSpace strat (le_trans ht12 ht2)
      let A_fin : Finset (Fin (r * H.size)) := A_new.image (layerInp H 0 hℓ)
      have hAfin_card : A_fin.card = A_new.card :=
        Finset.card_image_of_injective A_new (layerInp_inj H 0 hℓ)
      have hAfin_new : ∀ v ∈ A_fin, StratNewlyPlacedIn strat t₁ t₂ v := by
        intro v hv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
        obtain ⟨t, ht1, ht2', hnot, hmem⟩ := hA_new i hi
        exact ⟨t, ht1, ht2', fun h => hnot ((strat.mem_toPebSeq_iff t _).mpr h),
          (strat.mem_toPebSeq_iff (t + 1) _).mp hmem⟩
      have hplace := card_newlyPlaced_le_intervalPlacements strat ht2 A_fin hAfin_new
      omega
  | succ ℓ ih =>
      intro hℓ1 t₁ t₂ ht12 ht2 B hBcard hB
      have hℓ : ℓ < r := by omega
      let φ := layerSubDAG H (ℓ + 1) hℓ1
      have hB' : ∀ j ∈ B, PebbledIn strat.toPebSeq t₁ t₂ (φ.map (H.out j)) := by
        intro j hj
        obtain ⟨t, ht1, ht2', hmem⟩ := hB j hj
        exact ⟨t, ht1, ht2', (strat.mem_toPebSeq_iff t (layerOut H (ℓ + 1) hℓ1 j)).mpr hmem⟩
      have hcard_inter_le : (strat.toPebSeq.cfg t₁ ∩ φ.verts).card ≤ s := by
        calc (strat.toPebSeq.cfg t₁ ∩ φ.verts).card
            ≤ (strat.toPebSeq.cfg t₁).card := Finset.card_le_card Finset.inter_subset_left
          _ = (strat.cfg t₁).card := strat.toPebSeq_card t₁
          _ ≤ s := card_cfg_le_pebSpace strat (le_trans ht12 ht2)
      have hcard_lt : (strat.toPebSeq.cfg t₁ ∩ φ.verts).card < B.card := by omega
      obtain ⟨A_new, hA_new, hA_lb⟩ :=
        superconcentrator_pebbling_bottleneck hSC φ strat.toPebSeq ht2 B hB' hcard_lt
      -- Every `i ∈ A_new` has a unique placement time `τ i ∈ [t₁, t₂)` at which `layerInp (ℓ + 1) i`
      -- is newly placed (hence `layerOut ℓ i ∈ strat.cfg (τ i)`).
      have hex : ∀ i : Fin m, i ∈ A_new →
          ∃ t, t₁ ≤ t ∧ t < t₂ ∧
            layerInp H (ℓ + 1) hℓ1 i ∉ strat.cfg t ∧
            layerInp H (ℓ + 1) hℓ1 i ∈ strat.cfg (t + 1) := by
        intro i hi
        obtain ⟨t, ht1, ht2', hnot, hmem⟩ := hA_new i hi
        exact ⟨t, ht1, ht2', fun h => hnot ((strat.mem_toPebSeq_iff t _).mpr h),
          (strat.mem_toPebSeq_iff (t + 1) _).mp hmem⟩
      let τ : Fin m → Nat := fun i => if hi : i ∈ A_new then Classical.choose (hex i hi) else 0
      have hτ_inj : Set.InjOn τ (A_new : Set (Fin m)) := by
        intro i₁ hi₁ i₂ hi₂ heq
        have hi₁' : i₁ ∈ A_new := Finset.mem_coe.mp hi₁
        have hi₂' : i₂ ∈ A_new := Finset.mem_coe.mp hi₂
        have h1 : τ i₁ = Classical.choose (hex i₁ hi₁') := by simp only [τ, hi₁', ↓reduceDIte]
        have h2 : τ i₂ = Classical.choose (hex i₂ hi₂') := by simp only [τ, hi₂', ↓reduceDIte]
        obtain ⟨_, ht2₁, hnot₁, hmem₁⟩ := Classical.choose_spec (hex i₁ hi₁')
        obtain ⟨_, _, hnot₂, hmem₂⟩ := Classical.choose_spec (hex i₂ hi₂')
        set t := Classical.choose (hex i₁ hi₁')
        have htEq : Classical.choose (hex i₂ hi₂') = t := by rw [← h1, ← h2, heq]
        have hlt : t < strat.len := by omega
        have hmv₁ := (move_eq_place_of_newly_placed strat hlt hnot₁ hmem₁).1
        have hmv₂ := (move_eq_place_of_newly_placed strat hlt (htEq ▸ hnot₂) (htEq ▸ hmem₂)).1
        rw [hmv₁] at hmv₂
        exact layerInp_inj H (ℓ + 1) hℓ1 (PebMoveKind.place.inj hmv₂)
      -- Collect the set of distinct placement times `T_set = A_new.image τ`, sorted strictly by `orderEmbOfFin`.
      let T_set : Finset Nat := A_new.image τ
      have hT_card : T_set.card = A_new.card := Finset.card_image_of_injOn hτ_inj
      let emb : Fin T_set.card ↪o Nat := T_set.orderEmbOfFin rfl
      -- Recover the unique `i ∈ A_new` corresponding to each sorted time `emb idx`.
      have hinv_ex : ∀ idx : Fin T_set.card, ∃ i ∈ A_new, τ i = emb idx := by
        intro idx
        have hmem : emb idx ∈ T_set := T_set.orderEmbOfFin_mem rfl idx
        exact Finset.mem_image.mp hmem
      let invIdx : Fin T_set.card → Fin m := fun idx => Classical.choose (hinv_ex idx)
      have hinv_spec : ∀ idx : Fin T_set.card, invIdx idx ∈ A_new ∧ τ (invIdx idx) = emb idx :=
        fun idx => Classical.choose_spec (hinv_ex idx)
      have hinv_inj : Function.Injective invIdx := by
        intro idx₁ idx₂ heq
        have h1 := (hinv_spec idx₁).2
        have h2 := (hinv_spec idx₂).2
        rw [heq] at h1
        exact emb.injective (h1.symm.trans h2)
      -- Partition `T_set.card` into `d = (m - s) / (s + 1)` disjoint waves of `q = s + 1` outputs of layer `ℓ`.
      let q := s + 1
      let d := (m - s) / q
      have hdq_le : d * q ≤ T_set.card := by
        have h1 : d * q ≤ m - s := Nat.div_mul_le_self (m - s) q
        omega
      let a : Nat → Nat := fun b =>
        if hb : b < d then emb ⟨b * q, by
          have h1 : (b + 1) * q ≤ d * q := Nat.mul_le_mul_right q hb
          rw [Nat.succ_mul] at h1
          omega⟩
        else t₁
      let e : Nat → Nat := fun b =>
        if hb : b < d then emb ⟨(b + 1) * q - 1, by
          have h1 : (b + 1) * q ≤ d * q := Nat.mul_le_mul_right q hb
          have hpos : 1 ≤ (b + 1) * q := Nat.mul_pos (Nat.succ_pos b) (Nat.succ_pos s)
          omega⟩ + 1
        else t₁
      have hemb_bounds : ∀ idx : Fin T_set.card, t₁ ≤ emb idx ∧ emb idx < t₂ := by
        intro idx
        obtain ⟨hiA, hτeq⟩ := hinv_spec idx
        have hτdef : τ (invIdx idx) = Classical.choose (hex (invIdx idx) hiA) := by
          simp only [τ, hiA, ↓reduceDIte]
        obtain ⟨h1, h2, _, _⟩ := Classical.choose_spec (hex (invIdx idx) hiA)
        omega
      have hbounds : ∀ b < d, t₁ ≤ a b ∧ a b ≤ e b ∧ e b ≤ t₂ := by
        intro b hb
        simp only [a, e, hb, ↓reduceDIte]
        have h1 : (b + 1) * q ≤ d * q := Nat.mul_le_mul_right q hb
        have hpos : 1 ≤ (b + 1) * q := Nat.mul_pos (Nat.succ_pos b) (Nat.succ_pos s)
        have hbq_le : b * q ≤ (b + 1) * q - 1 := by rw [Nat.succ_mul]; omega
        have hmono : emb ⟨b * q, by rw [Nat.succ_mul] at h1; omega⟩ ≤
            emb ⟨(b + 1) * q - 1, by omega⟩ := emb.monotone hbq_le
        have hb1 := hemb_bounds ⟨b * q, by rw [Nat.succ_mul] at h1; omega⟩
        have hb2 := hemb_bounds ⟨(b + 1) * q - 1, by omega⟩
        omega
      have hchain : ∀ b, b + 1 < d → e b ≤ a (b + 1) := by
        intro b hb1
        have hb : b < d := by omega
        simp only [a, e, hb, hb1, ↓reduceDIte]
        have h1 : (b + 1) * q ≤ d * q := Nat.mul_le_mul_right q hb
        have h2 : (b + 2) * q ≤ d * q := Nat.mul_le_mul_right q hb1
        have hpos : 1 ≤ (b + 1) * q := Nat.mul_pos (Nat.succ_pos b) (Nat.succ_pos s)
        have hlt_idx : (⟨(b + 1) * q - 1, by omega⟩ : Fin T_set.card) <
            ⟨(b + 1) * q, by rw [Nat.succ_mul] at h2; omega⟩ := by
          change (b + 1) * q - 1 < (b + 1) * q
          omega
        have hlt_emb := emb.strictMono hlt_idx
        omega
      -- On each wave `b < d`, apply the induction hypothesis at layer `ℓ`!
      have hwave : ∀ b ∈ Finset.range d,
          (m - s) * ((m - s) / (s + 1)) ^ ℓ ≤ intervalPlacements strat (a b) (e b) := by
        intro b hb_mem
        have hb : b < d := Finset.mem_range.mp hb_mem
        have h1 : (b + 1) * q ≤ d * q := Nat.mul_le_mul_right q hb
        let B_b : Finset (Fin m) :=
          (Finset.range q).attach.image (fun offset =>
            invIdx ⟨b * q + offset.val, by
              have ho := Finset.mem_range.mp offset.property
              rw [Nat.succ_mul] at h1
              omega⟩)
        have hBb_card : B_b.card = q := by
          dsimp only [B_b]
          rw [Finset.card_image_of_injective]
          · simp
          · intro o₁ o₂ heq
            have hidx := hinv_inj heq
            have hval := congrArg Fin.val hidx
            dsimp only at hval
            exact Subtype.ext (by omega)
        have hBb_peb : ∀ j ∈ B_b, StratPebbledIn strat (a b) (e b) (layerOut H ℓ hℓ j) := by
          intro j hj
          obtain ⟨offset, _, rfl⟩ := Finset.mem_image.mp hj
          have ho := Finset.mem_range.mp offset.property
          let idx : Fin T_set.card := ⟨b * q + offset.val, by rw [Nat.succ_mul] at h1; omega⟩
          obtain ⟨hiA, hτeq⟩ := hinv_spec idx
          have hτdef : τ (invIdx idx) = Classical.choose (hex (invIdx idx) hiA) := by
            simp only [τ, hiA, ↓reduceDIte]
          obtain ⟨_, ht2', hnot, hmem⟩ := Classical.choose_spec (hex (invIdx idx) hiA)
          have hlt_len : emb idx < strat.len := by omega
          have hnot' : layerInp H (ℓ + 1) hℓ1 (invIdx idx) ∉ strat.cfg (emb idx) := by
            rwa [← hτeq, hτdef]
          have hmem' : layerInp H (ℓ + 1) hℓ1 (invIdx idx) ∈ strat.cfg (emb idx + 1) := by
            rwa [← hτeq, hτdef]
          have hpred_mem : layerOut H ℓ hℓ (invIdx idx) ∈ strat.cfg (emb idx) := by
            have hpreds := (move_eq_place_of_newly_placed strat hlt_len hnot' hmem').2
            apply hpreds
            rw [stackedSuperconc_preds_layerInp_succ]
            exact List.mem_singleton_self _
          refine ⟨emb idx, ?_, ?_, hpred_mem⟩
          · simp only [a, hb, ↓reduceDIte]
            exact emb.monotone (show b * q ≤ b * q + offset.val by omega)
          · simp only [e, hb, ↓reduceDIte]
            have hpos : 1 ≤ (b + 1) * q := Nat.mul_pos (Nat.succ_pos b) (Nat.succ_pos s)
            have hle_emb : emb idx ≤ emb ⟨(b + 1) * q - 1, by omega⟩ :=
              emb.monotone (show b * q + offset.val ≤ (b + 1) * q - 1 by
                rw [Nat.succ_mul]; omega)
            omega
        obtain ⟨_, hab, heb⟩ := hbounds b hb
        exact ih hℓ (a b) (e b) hab (le_trans heb ht2) B_b (by omega) hBb_peb
      have hsum := sum_chain_intervalPlacements_le strat a e hbounds hchain
      calc (m - s) * ((m - s) / (s + 1)) ^ (ℓ + 1)
          = d * ((m - s) * ((m - s) / (s + 1)) ^ ℓ) := by
              rw [Nat.pow_succ]; ring
        _ = ∑ _b ∈ Finset.range d, (m - s) * ((m - s) / (s + 1)) ^ ℓ := by simp
        _ ≤ ∑ b ∈ Finset.range d, intervalPlacements strat (a b) (e b) :=
            Finset.sum_le_sum hwave
        _ ≤ intervalPlacements strat t₁ t₂ := hsum

/-- **Lengauer–Tarjan (1982) Theorem 2 (Exact Form) — Stacked Superconcentrator Lower Bound:**
For any `m`-superconcentrator `H : IODAG m`, `r ≥ 1`, and any strategy `strat` pebbling all `m`
top-layer outputs of `stackedSuperconc H r` with `s = pebSpace strat < m`,
`(m - s) * ((m - s) / (s + 1)) ^ (r - 1) ≤ pebTime strat`. -/
theorem lt82_superconc_exponential_lb_general {m r : Nat} {H : IODAG m}
    (hSC : IsSuperconcentratorCut H) (hr : 1 ≤ r)
    (strat : PebStrategy (stackedSuperconc H r) (stackedSuperconcOutputs H hr))
    (hs : pebSpace strat < m) :
    (m - pebSpace strat) * ((m - pebSpace strat) / (pebSpace strat + 1)) ^ (r - 1) ≤
      pebTime strat := by
  rw [← intervalPlacements_full strat]
  apply superconc_layer_doubling hSC strat (r - 1) (by omega) 0 strat.len (Nat.zero_le _)
    (le_refl _) (Finset.univ : Finset (Fin m))
  · simp only [Finset.card_univ, Fintype.card_fin]; omega
  · intro j _
    obtain ⟨t, ht, hmem⟩ := strat.targets_pebbled (layerOut H (r - 1) (by omega) j)
      (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
    exact ⟨t, Nat.zero_le _, ht, hmem⟩

/-- **Lengauer–Tarjan (1982) Theorem 2 — Exponential `2^{Ω(r)}` Blowup on Stacked
Superconcentrators (`lt82_superconc_exponential_lb`):**
For any `m ≥ 4`, `r ≥ 1`, any `m`-superconcentrator `H : IODAG m`, and any strategy `strat`
pebbling all `m` top-layer outputs of `stackedSuperconc H r` with `8 * pebSpace strat ≤ m`,
`(m / 2) * 2 ^ (r - 1) ≤ pebTime strat`. -/
theorem lt82_superconc_exponential_lb {m r : Nat} {H : IODAG m}
    (hSC : IsSuperconcentratorCut H) (hm : 4 ≤ m) (hr : 1 ≤ r)
    (strat : PebStrategy (stackedSuperconc H r) (stackedSuperconcOutputs H hr))
    (hs : 8 * pebSpace strat ≤ m) :
    (m / 2) * 2 ^ (r - 1) ≤ pebTime strat := by
  let s := pebSpace strat
  have hslt : s < m := by omega
  have hgen := lt82_superconc_exponential_lb_general hSC hr strat hslt
  have hbase : 2 ≤ (m - s) / (s + 1) := by
    rw [Nat.le_div_iff_mul_le (Nat.succ_pos s)]
    by_cases hs0 : s = 0
    · simp [hs0]; omega
    · omega
  have hpow : 2 ^ (r - 1) ≤ ((m - s) / (s + 1)) ^ (r - 1) := Nat.pow_le_pow_left hbase (r - 1)
  have hm2 : m / 2 ≤ m - s := by omega
  exact le_trans (Nat.mul_le_mul hm2 hpow) hgen

/-! ## Section 4: Constructive Matching Upper Bounds -/

/-- Layer-`ℓ` topological placement sweep: places every vertex `v ∈ [0, d)` of layer `ℓ` that is
not already in the layer's inputs (for `ℓ > 0`) or all vertices (for `ℓ = 0`). -/
def layerSweepMoves {m r : Nat} (H : IODAG m) (ℓ : Nat) (hℓ : ℓ < r) (skipInps : Bool) :
    (d : Nat) → d ≤ H.size → List (PebMoveKind (r * H.size))
  | 0, _ => []
  | d + 1, hd =>
      let prev := layerSweepMoves H ℓ hℓ skipInps d (by omega)
      if skipInps ∧ (findIODAGInp H d).isSome then prev
      else prev ++ [.place (layerVert H ℓ hℓ d hd)]

/-- Helper: remove all vertices in `[0, d)` of layer `ℓ` that are not outputs of layer `ℓ`. -/
def layerCleanNonOutMoves {m r : Nat} (H : IODAG m) (ℓ : Nat) (hℓ : ℓ < r) :
    (d : Nat) → d ≤ H.size → List (PebMoveKind (r * H.size))
  | 0, _ => []
  | d + 1, hd =>
      let prev := layerCleanNonOutMoves H ℓ hℓ d (by omega)
      if ∃ j : Fin m, H.out j = d then prev
      else prev ++ [.remove (layerVert H ℓ hℓ d hd)]

/-- Helper: transfer pebbles 1-by-1 from outputs of layer `ℓ` to inputs of layer `ℓ + 1` for
indices `0, …, d - 1`. -/
def layerTransferMoves {m r : Nat} (H : IODAG m) (ℓ : Nat) (hℓ1 : ℓ + 1 < r) :
    (d : Nat) → d ≤ m → List (PebMoveKind (r * H.size))
  | 0, _ => []
  | d + 1, hd =>
      layerTransferMoves H ℓ hℓ1 d (by omega) ++
        [.place (layerInp H (ℓ + 1) hℓ1 ⟨d, hd⟩), .remove (layerOut H ℓ (by omega) ⟨d, hd⟩)]

/-- Set of all vertices of layer `ℓ` in `stackedSuperconc H r`. -/
def layerAllVerts {m r : Nat} (H : IODAG m) (ℓ : Nat) (hℓ : ℓ < r) : Finset (Fin (r * H.size)) :=
  (Finset.range H.size).attach.image (fun v => layerVert H ℓ hℓ v.val (Finset.mem_range.mp v.property))

/-- Set of all inputs of layer `ℓ` in `stackedSuperconc H r`. -/
def layerInpSet {m r : Nat} (H : IODAG m) (ℓ : Nat) (hℓ : ℓ < r) : Finset (Fin (r * H.size)) :=
  Finset.univ.image (layerInp H ℓ hℓ)

/-- Set of all outputs of layer `ℓ` in `stackedSuperconc H r`. -/
def layerOutSet {m r : Nat} (H : IODAG m) (ℓ : Nat) (hℓ : ℓ < r) : Finset (Fin (r * H.size)) :=
  Finset.univ.image (layerOut H ℓ hℓ)

/-- Cardinality of `layerAllVerts H ℓ hℓ` equals `H.size`. -/
theorem layerAllVerts_card {m r : Nat} (H : IODAG m) (ℓ : Nat) (hℓ : ℓ < r) :
    (layerAllVerts H ℓ hℓ).card = H.size := by
  unfold layerAllVerts
  rw [Finset.card_image_of_injective]
  · simp
  · intro x y heq
    have hval := congrArg Fin.val heq
    dsimp only [layerVert] at hval
    exact Subtype.ext (by omega)

/-- Cardinality of `layerInpSet H ℓ hℓ` equals `m`. -/
theorem layerInpSet_card {m r : Nat} (H : IODAG m) (ℓ : Nat) (hℓ : ℓ < r) :
    (layerInpSet H ℓ hℓ).card = m := by
  unfold layerInpSet
  rw [Finset.card_image_of_injective _ (layerInp_inj H ℓ hℓ)]
  simp

/-- Cardinality of `layerOutSet H ℓ hℓ` equals `m`. -/
theorem layerOutSet_card {m r : Nat} (H : IODAG m) (ℓ : Nat) (hℓ : ℓ < r) :
    (layerOutSet H ℓ hℓ).card = m := by
  unfold layerOutSet
  rw [Finset.card_image_of_injective _ (layerOut_inj H ℓ hℓ)]
  simp

/-- `m ≤ H.size` for any `H : IODAG m` (since `H.inp : Fin m → Fin H.size` is injective). -/
theorem iodag_m_le_size {m : Nat} (H : IODAG m) : m ≤ H.size := by
  have hinj : Function.Injective (fun i : Fin m => (⟨H.inp i, H.inp_lt i⟩ : Fin H.size)) := by
    intro i₁ i₂ h
    exact H.inp_inj (congrArg Fin.val h)
  have := Fintype.card_le_of_injective _ hinj
  simpa using this

/-- Correctness of `layerSweepMoves` for layer `0` (`skipInps = false`) starting from `∅`. -/
theorem layerSweepMoves_zero_spec {m r : Nat} (H : IODAG m) (h0 : 0 < r) :
    ∀ (d : Nat) (hd : d ≤ H.size),
      let ms := layerSweepMoves H 0 h0 false d hd
      let targetC : PebCfg (r * H.size) :=
        (Finset.range d).attach.image (fun v =>
          layerVert H 0 h0 v.val (lt_of_lt_of_le (Finset.mem_range.mp v.property) hd))
      ValidMoves (stackedSuperconc H r) ∅ ms ∧
      execMoves ∅ ms = targetC ∧
      maxCard ∅ ms ≤ d ∧
      countPlaces ms = d := by
  intro d
  induction d with
  | zero =>
      intro _
      refine ⟨trivial, by simp [layerSweepMoves, execMoves], by simp [layerSweepMoves, maxCard], rfl⟩
  | succ d ih =>
      intro hd
      obtain ⟨hval_d, hexec_d, hmax_d, hcnt_d⟩ := ih (by omega)
      unfold layerSweepMoves
      simp only [Bool.false_eq_true, false_and, ↓reduceIte]
      let vd := layerVert H 0 h0 d hd
      have hpred : validMove (stackedSuperconc H r)
          ((Finset.range d).attach.image (fun v =>
            layerVert H 0 h0 v.val (lt_of_lt_of_le (Finset.mem_range.mp v.property) (by omega))))
          (.place vd) := by
        intro u hu
        have hlt := (stackedSuperconc H r).acyclic vd u hu
        dsimp only [vd, layerVert] at hlt
        simp only [Nat.zero_mul, Nat.zero_add] at hlt
        exact Finset.mem_image.mpr ⟨⟨u.val, Finset.mem_range.mpr hlt⟩, Finset.mem_attach _ _,
          Fin.ext (by simp [layerVert])⟩
      have hexec_eq : insert vd
          ((Finset.range d).attach.image (fun v =>
            layerVert H 0 h0 v.val (lt_of_lt_of_le (Finset.mem_range.mp v.property) (by omega)))) =
          (Finset.range (d + 1)).attach.image (fun v =>
            layerVert H 0 h0 v.val (lt_of_lt_of_le (Finset.mem_range.mp v.property) hd)) := by
        ext x
        simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
          Finset.mem_range]
        constructor
        · rintro (rfl | ⟨v, hv, rfl⟩)
          · exact ⟨d, Nat.lt_succ_self d, rfl⟩
          · exact ⟨v, by omega, rfl⟩
        · rintro ⟨v, hv, rfl⟩
          by_cases hvd : v = d
          · subst hvd; exact Or.inl rfl
          · exact Or.inr ⟨v, by omega, rfl⟩
      have hcard_le :
          ((Finset.range (d + 1)).attach.image (fun v =>
            layerVert H 0 h0 v.val (lt_of_lt_of_le (Finset.mem_range.mp v.property) hd))).card ≤
          d + 1 := by
        calc _ ≤ (Finset.range (d + 1)).attach.card := Finset.card_image_le
          _ = d + 1 := by simp
      refine ⟨hval_d.append (by rw [hexec_d]; exact ⟨hpred, trivial⟩), ?_, ?_, ?_⟩
      · rw [execMoves_append, hexec_d]; exact hexec_eq
      · rw [maxCard_append, hexec_d]
        have hprev_card :
            ((Finset.range d).attach.image (fun v =>
              layerVert H 0 h0 v.val
                (lt_of_lt_of_le (Finset.mem_range.mp v.property) (by omega)))).card ≤ d := by
          calc _ ≤ (Finset.range d).attach.card := Finset.card_image_le
            _ = d := by simp
        have hms : maxCard
            ((Finset.range d).attach.image (fun v =>
              layerVert H 0 h0 v.val
                (lt_of_lt_of_le (Finset.mem_range.mp v.property) (by omega))))
            [.place vd] ≤ d + 1 := by
          simp only [maxCard, applyMove, hexec_eq]
          omega
        exact max_le (by omega) hms
      · rw [countPlaces_append, hcnt_d]; rfl

/-- Correctness of `layerSweepMoves` for layer `ℓ > 0` (`skipInps = true`) starting from
`layerInpSet H ℓ hℓ`. -/
theorem layerSweepMoves_succ_spec {m r : Nat} (H : IODAG m) (ℓ : Nat) (hℓ : ℓ < r) :
    ∀ (d : Nat) (hd : d ≤ H.size),
      let ms := layerSweepMoves H ℓ hℓ true d hd
      let C_d : PebCfg (r * H.size) :=
        layerInpSet H ℓ hℓ ∪
        (Finset.range d).attach.image (fun v =>
          layerVert H ℓ hℓ v.val (lt_of_lt_of_le (Finset.mem_range.mp v.property) hd))
      ValidMoves (stackedSuperconc H r) (layerInpSet H ℓ hℓ) ms ∧
      execMoves (layerInpSet H ℓ hℓ) ms = C_d ∧
      maxCard (layerInpSet H ℓ hℓ) ms ≤ H.size ∧
      countPlaces ms = ((Finset.range d).filter (fun v => !(findIODAGInp H v).isSome)).card := by
  intro d
  induction d with
  | zero =>
      intro _
      refine ⟨trivial, by simp [layerSweepMoves, execMoves], ?_,
        by simp [layerSweepMoves, countPlaces]⟩
      simp only [layerSweepMoves, maxCard, layerInpSet_card]
      exact iodag_m_le_size H
  | succ d ih =>
      intro hd
      obtain ⟨hval_d, hexec_d, hmax_d, hcnt_d⟩ := ih (by omega)
      let C_d : PebCfg (r * H.size) :=
        layerInpSet H ℓ hℓ ∪
        (Finset.range d).attach.image (fun v =>
          layerVert H ℓ hℓ v.val (lt_of_lt_of_le (Finset.mem_range.mp v.property) (by omega)))
      let C_d1 : PebCfg (r * H.size) :=
        layerInpSet H ℓ hℓ ∪
        (Finset.range (d + 1)).attach.image (fun v =>
          layerVert H ℓ hℓ v.val (lt_of_lt_of_le (Finset.mem_range.mp v.property) hd))
      have hCd1_sub : C_d1 ⊆ layerAllVerts H ℓ hℓ := by
        intro x hx
        rcases Finset.mem_union.mp hx with hinp | hrg
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hinp
          exact Finset.mem_image.mpr ⟨⟨H.inp i, Finset.mem_range.mpr (H.inp_lt i)⟩,
            Finset.mem_attach _ _, rfl⟩
        · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hrg
          have hv := Finset.mem_range.mp v.property
          exact Finset.mem_image.mpr ⟨⟨v.val, Finset.mem_range.mpr (by omega)⟩,
            Finset.mem_attach _ _, rfl⟩
      have hCd1_card : C_d1.card ≤ H.size :=
        le_trans (Finset.card_le_card hCd1_sub) (le_of_eq (layerAllVerts_card H ℓ hℓ))
      unfold layerSweepMoves
      split_ifs with hcond
      · have hsome : (findIODAGInp H d).isSome = true := hcond.2
        obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hsome
        have hdi : H.inp i = d := (findIODAGInp_eq_some_iff H d i).mp hi
        have hEq : C_d = C_d1 := by
          ext x
          simp only [C_d, C_d1, Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and,
            Subtype.exists, Finset.mem_range]
          constructor
          · rintro (hinp | ⟨v, hv, rfl⟩)
            · exact Or.inl hinp
            · exact Or.inr ⟨v, by omega, rfl⟩
          · rintro (hinp | ⟨v, hv, rfl⟩)
            · exact Or.inl hinp
            · by_cases hvd : v = d
              · subst hvd
                left
                exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, by
                  ext; simp [layerInp, layerVert, hdi]⟩
              · exact Or.inr ⟨v, by omega, rfl⟩
        have hfilt : ((Finset.range (d + 1)).filter (fun v => !(findIODAGInp H v).isSome)).card =
            ((Finset.range d).filter (fun v => !(findIODAGInp H v).isSome)).card := by
          rw [Finset.range_add_one, Finset.filter_insert]
          simp only [hsome, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ⟨hval_d, hexec_d.trans hEq, hmax_d, hcnt_d.trans hfilt.symm⟩
      · have hsome : ¬ ((findIODAGInp H d).isSome = true) := fun h => hcond ⟨rfl, h⟩
        have hnone : findIODAGInp H d = none := by
          cases hf : findIODAGInp H d with
          | none => rfl
          | some i => simp [hf] at hsome
        let vd := layerVert H ℓ hℓ d hd
        have hpred : validMove (stackedSuperconc H r) C_d (.place vd) := by
          intro u hu
          have hHpos : 0 < H.size := by omega
          have hdiv : (ℓ * H.size + d) / H.size = ℓ := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hHpos, Nat.div_eq_of_lt hd, Nat.zero_add]
          have hmod : (ℓ * H.size + d) % H.size = d := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]
          change u ∈ stackedPreds H r vd at hu
          unfold stackedPreds at hu
          simp only [vd, layerVert, hdiv, hmod] at hu
          have hex_a : ∃ a ∈ H.preds d, ℓ * H.size + a = u.val := by
            split at hu
            · rw [hnone] at hu
              obtain ⟨a, ha, hEq⟩ := List.mem_pmap.mp hu
              exact ⟨a, ha, congrArg Fin.val hEq⟩
            · obtain ⟨a, ha, hEq⟩ := List.mem_pmap.mp hu
              exact ⟨a, ha, congrArg Fin.val hEq⟩
          obtain ⟨a, ha, haEq⟩ := hex_a
          have halt : a < d := H.pred_lt d hd a ha
          apply Finset.mem_union_right
          exact Finset.mem_image.mpr ⟨⟨a, Finset.mem_range.mpr halt⟩, Finset.mem_attach _ _,
            Fin.ext haEq⟩
        have hins_eq : insert vd C_d = C_d1 := by
          ext x
          simp only [C_d, C_d1, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
            Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
          constructor
          · rintro (rfl | hinp | ⟨v, hv, rfl⟩)
            · exact Or.inr ⟨d, Nat.lt_succ_self d, rfl⟩
            · exact Or.inl hinp
            · exact Or.inr ⟨v, by omega, rfl⟩
          · rintro (hinp | ⟨v, hv, rfl⟩)
            · exact Or.inr (Or.inl hinp)
            · by_cases hvd : v = d
              · subst hvd; exact Or.inl rfl
              · exact Or.inr (Or.inr ⟨v, by omega, rfl⟩)
        have hCd_card : C_d.card ≤ H.size := by
          have : C_d ⊆ C_d1 := by rw [← hins_eq]; exact Finset.subset_insert _ _
          exact le_trans (Finset.card_le_card this) hCd1_card
        have hfilt : ((Finset.range (d + 1)).filter (fun v => !(findIODAGInp H v).isSome)).card =
            ((Finset.range d).filter (fun v => !(findIODAGInp H v).isSome)).card + 1 := by
          rw [Finset.range_add_one, Finset.filter_insert]
          have hnot_some : (!(findIODAGInp H d).isSome) = true := by simp [hnone]
          simp only [hnot_some, ↓reduceIte]
          rw [Finset.card_insert_of_notMem]
          intro hmem
          have := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1
          omega
        refine ⟨hval_d.append (by rw [hexec_d]; exact ⟨hpred, trivial⟩), ?_, ?_, ?_⟩
        · rw [execMoves_append, hexec_d]; exact hins_eq
        · rw [maxCard_append, hexec_d]
          have hms : maxCard C_d [.place vd] ≤ H.size := by
            simp only [maxCard, applyMove, hins_eq]; omega
          exact max_le hmax_d hms
        · rw [countPlaces_append, hcnt_d, hfilt]
          rfl

/-- Number of non-input vertices in `H : IODAG m` is `H.size - m`. -/
theorem card_non_inp_eq {m : Nat} (H : IODAG m) :
    ((Finset.range H.size).filter (fun v => !(findIODAGInp H v).isSome)).card = H.size - m := by
  let S_inp := (Finset.range H.size).filter (fun v => (findIODAGInp H v).isSome)
  let S_non := (Finset.range H.size).filter (fun v => !(findIODAGInp H v).isSome)
  have hdisj : Disjoint S_inp S_non := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    have a := (Finset.mem_filter.mp h1).2
    have b := (Finset.mem_filter.mp h2).2
    simp [a] at b
  have hunion : S_inp ∪ S_non = Finset.range H.size := by
    ext x
    simp only [S_inp, S_non, Finset.mem_union, Finset.mem_filter]
    cases (findIODAGInp H x).isSome <;> simp
  have hsum : S_inp.card + S_non.card = H.size := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  have hSinp : S_inp.card = m := by
    have hEq : S_inp = Finset.univ.image H.inp := by
      ext v
      simp only [S_inp, Finset.mem_filter, Finset.mem_range, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨_, hsome⟩
        obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hsome
        exact ⟨i, (findIODAGInp_eq_some_iff H v i).mp hi⟩
      · rintro ⟨i, rfl⟩
        exact ⟨H.inp_lt i, by rw [(findIODAGInp_eq_some_iff H (H.inp i) i).mpr rfl]; rfl⟩
    rw [hEq, Finset.card_image_of_injective _ H.inp_inj]
    simp
  change S_non.card = H.size - m
  omega

/-- Correctness of `layerCleanNonOutMoves`: reduces `layerAllVerts H ℓ hℓ` to `layerOutSet H ℓ hℓ`
with zero placements and peak `≤ H.size`. -/
theorem layerCleanNonOutMoves_spec {m r : Nat} (H : IODAG m) (ℓ : Nat) (hℓ : ℓ < r) :
    ∀ (d : Nat) (hd : d ≤ H.size),
      let ms := layerCleanNonOutMoves H ℓ hℓ d hd
      let rem : PebCfg (r * H.size) :=
        layerOutSet H ℓ hℓ ∪
        ((Finset.Ico d H.size).attach.image (fun v =>
          layerVert H ℓ hℓ v.val (Finset.mem_Ico.mp v.property).2))
      ValidMoves (stackedSuperconc H r) (layerAllVerts H ℓ hℓ) ms ∧
      execMoves (layerAllVerts H ℓ hℓ) ms = rem ∧
      maxCard (layerAllVerts H ℓ hℓ) ms ≤ H.size ∧
      countPlaces ms = 0 := by
  intro d
  induction d with
  | zero =>
      intro _
      have hEq : layerAllVerts H ℓ hℓ =
          layerOutSet H ℓ hℓ ∪
          ((Finset.Ico 0 H.size).attach.image (fun v =>
            layerVert H ℓ hℓ v.val (Finset.mem_Ico.mp v.property).2)) := by
        ext x
        simp only [layerAllVerts, layerOutSet, Finset.mem_union, Finset.mem_image,
          Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range, Finset.mem_Ico,
          Nat.zero_le, Finset.mem_univ]
        constructor
        · rintro ⟨v, hv, rfl⟩; exact Or.inr ⟨v, hv, rfl⟩
        · rintro (⟨j, rfl⟩ | ⟨v, hv, rfl⟩)
          · exact ⟨H.out j, H.out_lt j, rfl⟩
          · exact ⟨v, hv, rfl⟩
      refine ⟨trivial, hEq, ?_, rfl⟩
      simp only [layerCleanNonOutMoves, maxCard, layerAllVerts_card]; exact le_refl _
  | succ d ih =>
      intro hd
      obtain ⟨hval_d, hexec_d, hmax_d, hcnt_d⟩ := ih (by omega)
      let rem_d : PebCfg (r * H.size) :=
        layerOutSet H ℓ hℓ ∪
        ((Finset.Ico d H.size).attach.image (fun v =>
          layerVert H ℓ hℓ v.val (Finset.mem_Ico.mp v.property).2))
      let rem_d1 : PebCfg (r * H.size) :=
        layerOutSet H ℓ hℓ ∪
        ((Finset.Ico (d + 1) H.size).attach.image (fun v =>
          layerVert H ℓ hℓ v.val (Finset.mem_Ico.mp v.property).2))
      have hrem_card : rem_d.card ≤ H.size := by
        have hsub : rem_d ⊆ layerAllVerts H ℓ hℓ := by
          intro x hx
          rcases Finset.mem_union.mp hx with ho | hr'
          · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ho
            exact Finset.mem_image.mpr ⟨⟨H.out j, Finset.mem_range.mpr (H.out_lt j)⟩,
              Finset.mem_attach _ _, rfl⟩
          · obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hr'
            exact Finset.mem_image.mpr ⟨⟨v.val, Finset.mem_range.mpr (Finset.mem_Ico.mp v.property).2⟩,
              Finset.mem_attach _ _, rfl⟩
        exact le_trans (Finset.card_le_card hsub) (le_of_eq (layerAllVerts_card H ℓ hℓ))
      unfold layerCleanNonOutMoves
      by_cases hout : ∃ j : Fin m, H.out j = d
      · simp only [hout, ↓reduceIte]
        have hEq : rem_d = rem_d1 := by
          ext x
          simp only [rem_d, rem_d1, layerOutSet, Finset.mem_union, Finset.mem_image,
            Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ico, Finset.mem_univ]
          constructor
          · rintro (⟨j, rfl⟩ | ⟨v, ⟨h1, h2⟩, rfl⟩)
            · exact Or.inl ⟨j, rfl⟩
            · by_cases hvd : v = d
              · subst hvd; obtain ⟨j, hj⟩ := hout
                left; exact ⟨j, by ext; simp [layerOut, layerVert, hj]⟩
              · exact Or.inr ⟨v, ⟨by omega, h2⟩, rfl⟩
          · rintro (⟨j, rfl⟩ | ⟨v, ⟨h1, h2⟩, rfl⟩)
            · exact Or.inl ⟨j, rfl⟩
            · exact Or.inr ⟨v, ⟨by omega, h2⟩, rfl⟩
        exact ⟨hval_d, hexec_d.trans hEq, hmax_d, hcnt_d⟩
      · simp only [hout, ↓reduceIte]
        let vd := layerVert H ℓ hℓ d hd
        have herase : rem_d.erase vd = rem_d1 := by
          ext x
          simp only [rem_d, rem_d1, layerOutSet, Finset.mem_erase, Finset.mem_union,
            Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_Ico,
            Finset.mem_univ]
          constructor
          · rintro ⟨hne, ⟨j, rfl⟩ | ⟨v, ⟨h1, h2⟩, rfl⟩⟩
            · exact Or.inl ⟨j, rfl⟩
            · have hne_v : v ≠ d := fun h => hne (by subst h; rfl)
              exact Or.inr ⟨v, ⟨by omega, h2⟩, rfl⟩
          · rintro (⟨j, rfl⟩ | ⟨v, ⟨h1, h2⟩, rfl⟩)
            · refine ⟨fun h => hout ⟨j, ?_⟩, Or.inl ⟨j, rfl⟩⟩
              have hv := congrArg Fin.val h; dsimp only [vd, layerOut, layerVert] at hv; omega
            · refine ⟨fun h => ?_, Or.inr ⟨v, ⟨by omega, h2⟩, rfl⟩⟩
              have hv := congrArg Fin.val h; dsimp only [vd, layerVert] at hv; omega
        refine ⟨hval_d.append (by rw [hexec_d]; exact ⟨trivial, trivial⟩), ?_, ?_, ?_⟩
        · rw [execMoves_append, hexec_d]; exact herase
        · rw [maxCard_append, hexec_d]
          have h1 : rem_d1.card ≤ rem_d.card := by
            rw [← herase]; exact Finset.card_erase_le
          have hms : maxCard rem_d [.remove vd] ≤ H.size := by
            simp only [maxCard, applyMove, herase]; omega
          exact max_le hmax_d hms
        · rw [countPlaces_append, hcnt_d]; rfl

/-- Correctness of `layerTransferMoves`: transfers pebbles 1-by-1 from `layerOutSet H ℓ` to
`layerInpSet H (ℓ + 1)` with peak `≤ m + 1` and exact `m` placements. -/
theorem layerTransferMoves_spec {m r : Nat} (H : IODAG m) (ℓ : Nat) (hℓ1 : ℓ + 1 < r) :
    ∀ (d : Nat) (hd : d ≤ m),
      let ms := layerTransferMoves H ℓ hℓ1 d hd
      let cur : PebCfg (r * H.size) :=
        ((Finset.univ.filter (fun i : Fin m => i.val < d)).image (layerInp H (ℓ + 1) hℓ1)) ∪
        ((Finset.univ.filter (fun j : Fin m => d ≤ j.val)).image (layerOut H ℓ (by omega)))
      ValidMoves (stackedSuperconc H r) (layerOutSet H ℓ (by omega)) ms ∧
      execMoves (layerOutSet H ℓ (by omega)) ms = cur ∧
      maxCard (layerOutSet H ℓ (by omega)) ms ≤ m + 1 ∧
      countPlaces ms = d := by
  intro d
  induction d with
  | zero =>
      intro _
      have hEq : layerOutSet H ℓ (by omega) =
          ((Finset.univ.filter (fun i : Fin m => i.val < 0)).image (layerInp H (ℓ + 1) hℓ1)) ∪
          ((Finset.univ.filter (fun j : Fin m => 0 ≤ j.val)).image (layerOut H ℓ (by omega))) := by
        ext x; simp [layerOutSet]
      refine ⟨trivial, hEq, ?_, rfl⟩
      simp only [layerTransferMoves, maxCard, layerOutSet_card]; omega
  | succ d ih =>
      intro hd
      obtain ⟨hval_d, hexec_d, hmax_d, hcnt_d⟩ := ih (by omega)
      have hℓ : ℓ < r := by omega
      let cur_d : PebCfg (r * H.size) :=
        ((Finset.univ.filter (fun i : Fin m => i.val < d)).image (layerInp H (ℓ + 1) hℓ1)) ∪
        ((Finset.univ.filter (fun j : Fin m => d ≤ j.val)).image (layerOut H ℓ hℓ))
      let cur_d1 : PebCfg (r * H.size) :=
        ((Finset.univ.filter (fun i : Fin m => i.val < d + 1)).image (layerInp H (ℓ + 1) hℓ1)) ∪
        ((Finset.univ.filter (fun j : Fin m => d + 1 ≤ j.val)).image (layerOut H ℓ hℓ))
      let ud_in := layerInp H (ℓ + 1) hℓ1 ⟨d, hd⟩
      let ud_out := layerOut H ℓ hℓ ⟨d, hd⟩
      have hcur_d_card : cur_d.card ≤ m := by
        calc cur_d.card
            ≤ ((Finset.univ.filter (fun i : Fin m => i.val < d)).image
                (layerInp H (ℓ + 1) hℓ1)).card +
              ((Finset.univ.filter (fun j : Fin m => d ≤ j.val)).image
                (layerOut H ℓ hℓ)).card := Finset.card_union_le _ _
          _ ≤ (Finset.univ.filter (fun i : Fin m => i.val < d)).card +
              (Finset.univ.filter (fun j : Fin m => d ≤ j.val)).card :=
              Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ = m := by
              have hdisj : Disjoint (Finset.univ.filter (fun i : Fin m => i.val < d))
                  (Finset.univ.filter (fun j : Fin m => d ≤ j.val)) := by
                rw [Finset.disjoint_left]; intro x h1 h2
                have a := (Finset.mem_filter.mp h1).2
                have b := (Finset.mem_filter.mp h2).2; omega
              have hunion : Finset.univ.filter (fun i : Fin m => i.val < d) ∪
                  Finset.univ.filter (fun j : Fin m => d ≤ j.val) = Finset.univ := by
                ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨fun _ => trivial, fun _ => lt_or_ge x.val d⟩
              rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      have hpred : validMove (stackedSuperconc H r) cur_d (.place ud_in) := by
        intro u hu
        rw [stackedSuperconc_preds_layerInp_succ] at hu
        simp only [List.mem_singleton] at hu
        subst hu
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨⟨d, hd⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl d⟩, rfl⟩
      have herase : (insert ud_in cur_d).erase ud_out = cur_d1 := by
        have hne_layer : ∀ i : Fin m, layerInp H (ℓ + 1) hℓ1 i ≠ ud_out := by
          intro i h
          have hv := congrArg Fin.val h
          dsimp only [ud_out, layerInp, layerOut, layerVert] at hv
          have hout := H.out_lt ⟨d, hd⟩
          have h1 : (ℓ + 1) * H.size = ℓ * H.size + H.size := Nat.succ_mul ℓ H.size
          omega
        ext x
        simp only [cur_d, cur_d1, Finset.mem_erase, Finset.mem_insert, Finset.mem_union,
          Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hne, rfl | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩⟩
          · exact Or.inl ⟨⟨d, hd⟩, Nat.lt_succ_self d, rfl⟩
          · exact Or.inl ⟨i, by omega, rfl⟩
          · have hne_j : j.val ≠ d := fun h => hne (by congr 1; exact Fin.ext h)
            exact Or.inr ⟨j, by omega, rfl⟩
        · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
          · refine ⟨hne_layer i, ?_⟩
            by_cases hid : i.val = d
            · left; congr 1; exact Fin.ext hid
            · right; left; exact ⟨i, by omega, rfl⟩
          · refine ⟨fun h => ?_, Or.inr (Or.inr ⟨j, by omega, rfl⟩)⟩
            have := layerOut_inj H ℓ hℓ h
            have hval := congrArg Fin.val this
            dsimp only at hval; omega
      unfold layerTransferMoves
      refine ⟨hval_d.append (by rw [hexec_d]; exact ⟨hpred, trivial, trivial⟩), ?_, ?_, ?_⟩
      · rw [execMoves_append, hexec_d]; exact herase
      · rw [maxCard_append, hexec_d]
        have hins_card : (insert ud_in cur_d).card ≤ m + 1 :=
          le_trans (Finset.card_insert_le _ _) (by omega)
        have hcur1_card : cur_d1.card ≤ m + 1 := by
          rw [← herase]; exact le_trans Finset.card_erase_le hins_card
        have hms : maxCard cur_d [.place ud_in, .remove ud_out] ≤ m + 1 := by
          simp only [maxCard, applyMove, herase]; omega
        exact max_le hmax_d hms
      · rw [countPlaces_append, hcnt_d]; rfl

/-- **Linear-Time Upper Bound on Any Stacked Superconcentrator (`stackedSuperconc_linear_time_ub`):**
For any `H : IODAG m` and `r ≥ 1`, `stackedSuperconc H r` can be pebbled in space `≤ H.size + 1`
and EXACT linear time `r * H.size` (every vertex placed once). -/
theorem stackedSuperconc_linear_time_ub {m r : Nat} (H : IODAG m) (hr : 1 ≤ r) :
    ∃ strat : PebStrategy (stackedSuperconc H r) (stackedSuperconcOutputs H hr),
      pebSpace strat ≤ H.size + 1 ∧
      pebTime strat = r * H.size := by
  have hmle : m ≤ H.size := iodag_m_le_size H
  -- Build layers `0, 1, ..., k` inductively, ending at `layerOutSet H k`.
  have hbuild : ∀ (k : Nat) (hk : k < r),
      ∃ ms : List (PebMoveKind (r * H.size)),
        ValidMoves (stackedSuperconc H r) ∅ ms ∧
        execMoves ∅ ms = layerOutSet H k hk ∧
        maxCard ∅ ms ≤ H.size + 1 ∧
        countPlaces ms = (k + 1) * H.size := by
    intro k
    induction k with
    | zero =>
        intro h0
        obtain ⟨hval1, hexec1, hmax1, hcnt1⟩ := layerSweepMoves_zero_spec H h0 H.size (le_refl _)
        obtain ⟨hval2, hexec2, hmax2, hcnt2⟩ := layerCleanNonOutMoves_spec H 0 h0 H.size (le_refl _)
        have hEq_all : ((Finset.range H.size).attach.image (fun v =>
            layerVert H 0 h0 v.val (lt_of_lt_of_le (Finset.mem_range.mp v.property) (le_refl _)))) =
            layerAllVerts H 0 h0 := rfl
        have hEq_out : layerOutSet H 0 h0 ∪
            ((Finset.Ico H.size H.size).attach.image (fun v =>
              layerVert H 0 h0 v.val (Finset.mem_Ico.mp v.property).2)) =
            layerOutSet H 0 h0 := by
          ext x
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and,
            Subtype.exists, Finset.mem_Ico]
          exact ⟨fun h => h.elim id (fun ⟨_, h1, _⟩ => by omega), Or.inl⟩
        rw [hEq_all] at hexec1
        rw [hEq_out] at hexec2
        refine ⟨layerSweepMoves H 0 h0 false H.size (le_refl _) ++
          layerCleanNonOutMoves H 0 h0 H.size (le_refl _),
          hval1.append (by rw [hexec1]; exact hval2), ?_, ?_, ?_⟩
        · rw [execMoves_append, hexec1, hexec2]
        · rw [maxCard_append, hexec1]; exact max_le (by omega) (by omega)
        · rw [countPlaces_append, hcnt1, hcnt2]; ring
    | succ k ih =>
        intro hk1
        obtain ⟨ms_prev, hval_p, hexec_p, hmax_p, hcnt_p⟩ := ih (by omega)
        obtain ⟨hval_tr, hexec_tr, hmax_tr, hcnt_tr⟩ := layerTransferMoves_spec H k hk1 m (le_refl m)
        obtain ⟨hval_sw, hexec_sw, hmax_sw, hcnt_sw⟩ := layerSweepMoves_succ_spec H (k + 1) hk1 H.size (le_refl _)
        obtain ⟨hval_cl, hexec_cl, hmax_cl, hcnt_cl⟩ := layerCleanNonOutMoves_spec H (k + 1) hk1 H.size (le_refl _)
        have htr_eq : ((Finset.univ.filter (fun i : Fin m => i.val < m)).image
              (layerInp H (k + 1) hk1)) ∪
            ((Finset.univ.filter (fun j : Fin m => m ≤ j.val)).image
              (layerOut H k (by omega))) = layerInpSet H (k + 1) hk1 := by
          ext x
          simp only [layerInpSet, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · rintro (⟨i, _, rfl⟩ | ⟨j, hj, rfl⟩)
            · exact ⟨i, rfl⟩
            · omega
          · rintro ⟨i, rfl⟩
            exact Or.inl ⟨i, i.isLt, rfl⟩
        have hsw_eq : layerInpSet H (k + 1) hk1 ∪
            (Finset.range H.size).attach.image (fun v =>
              layerVert H (k + 1) hk1 v.val
                (lt_of_lt_of_le (Finset.mem_range.mp v.property) (le_refl _))) =
            layerAllVerts H (k + 1) hk1 := by
          ext x
          simp only [layerInpSet, layerAllVerts, Finset.mem_union, Finset.mem_image,
            Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range, Finset.mem_univ]
          constructor
          · rintro (⟨i, rfl⟩ | ⟨v, hv, rfl⟩)
            · exact ⟨H.inp i, H.inp_lt i, rfl⟩
            · exact ⟨v, hv, rfl⟩
          · rintro ⟨v, hv, rfl⟩
            exact Or.inr ⟨v, hv, rfl⟩
        have hcl_eq : layerOutSet H (k + 1) hk1 ∪
            ((Finset.Ico H.size H.size).attach.image (fun v =>
              layerVert H (k + 1) hk1 v.val (Finset.mem_Ico.mp v.property).2)) =
            layerOutSet H (k + 1) hk1 := by
          ext x
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_attach, true_and,
            Subtype.exists, Finset.mem_Ico]
          exact ⟨fun h => h.elim id (fun ⟨_, h1, _⟩ => by omega), Or.inl⟩
        rw [htr_eq] at hexec_tr
        rw [hsw_eq] at hexec_sw
        rw [hcl_eq] at hexec_cl
        rw [card_non_inp_eq H] at hcnt_sw
        let ms := ((ms_prev ++ layerTransferMoves H k hk1 m (le_refl m)) ++
          layerSweepMoves H (k + 1) hk1 true H.size (le_refl _)) ++
          layerCleanNonOutMoves H (k + 1) hk1 H.size (le_refl _)
        refine ⟨ms, ?_, ?_, ?_, ?_⟩
        · refine ((hval_p.append (by rw [hexec_p]; exact hval_tr)).append ?_).append ?_
          · rw [execMoves_append, hexec_p, hexec_tr]; exact hval_sw
          · rw [execMoves_append, execMoves_append, hexec_p, hexec_tr, hexec_sw]; exact hval_cl
        · dsimp only [ms]
          rw [execMoves_append, execMoves_append, execMoves_append, hexec_p, hexec_tr, hexec_sw,
            hexec_cl]
        · dsimp only [ms]
          rw [maxCard_append, execMoves_append, execMoves_append, hexec_p, hexec_tr, hexec_sw,
            maxCard_append, execMoves_append, hexec_p, hexec_tr, maxCard_append, hexec_p]
          exact max_le (max_le (max_le hmax_p (by omega)) (by omega)) (by omega)
        · dsimp only [ms]
          rw [countPlaces_append, countPlaces_append, countPlaces_append, hcnt_p, hcnt_tr, hcnt_sw,
            hcnt_cl]
          have : m + (H.size - m) = H.size := by omega
          have hmul : (k + 1 + 1) * H.size = (k + 1) * H.size + H.size := Nat.succ_mul (k + 1) H.size
          omega
  obtain ⟨ms, hval, hexec, hmax, hcnt⟩ := hbuild (r - 1) (by omega)
  have htarg : ∀ w ∈ stackedSuperconcOutputs H hr, visited ∅ ms w := by
    intro w hw
    apply visited_of_mem_end
    rw [hexec]
    exact hw
  let strat := validMoves_toPebStrategy ms hval htarg
  refine ⟨strat, le_trans (validMoves_toPebStrategy_space_le ms hval htarg) hmax, ?_⟩
  rw [validMoves_toPebStrategy_time_eq, hcnt, Nat.sub_add_cancel hr]

/-- Local comb vertex `(j, t)` inside layer `ℓ` of `completeBipStackedSuperconc r m`. -/
def cbCombVert {m r : Nat} (ℓ : Nat) (hℓ : ℓ < r) (j : Fin m) (t : Nat) (ht : t < m) :
    Fin (r * (completeBipIODAG m).size) :=
  layerVert (completeBipIODAG m) ℓ hℓ (m + j.val * m + t) (by
    change m + j.val * m + t < m + m * m
    have h1 : (j.val + 1) * m ≤ m * m := Nat.mul_le_mul_right m j.isLt
    rw [Nat.succ_mul] at h1
    omega)

/-- Predecessor list of `cbCombVert ℓ hℓ j t ht` in `completeBipStackedSuperconc r m`. -/
theorem cbCombVert_preds {m r : Nat} (ℓ : Nat) (hℓ : ℓ < r) (j : Fin m) (t : Nat) (ht : t < m) :
    (completeBipStackedSuperconc r m).preds (cbCombVert ℓ hℓ j t ht) =
      if ht0 : t = 0 then
        [layerInp (completeBipIODAG m) ℓ hℓ ⟨0, by omega⟩]
      else
        [cbCombVert ℓ hℓ j (t - 1) (by omega),
         layerInp (completeBipIODAG m) ℓ hℓ ⟨t, ht⟩] := by
  let H := completeBipIODAG m
  have hHpos : 0 < H.size := by change 0 < m + m * m; have := j.isLt; omega
  have hloc_lt : m + j.val * m + t < H.size := by
    change m + j.val * m + t < m + m * m
    have h1 : (j.val + 1) * m ≤ m * m := Nat.mul_le_mul_right m j.isLt
    rw [Nat.succ_mul] at h1; omega
  have hdiv : (ℓ * H.size + (m + j.val * m + t)) / H.size = ℓ := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hHpos, Nat.div_eq_of_lt hloc_lt, Nat.zero_add]
  have hmod : (ℓ * H.size + (m + j.val * m + t)) % H.size = m + j.val * m + t := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hloc_lt]
  have hnone : findIODAGInp H (m + j.val * m + t) = none :=
    findIODAGInp_eq_none_of_ne H _ (fun i hi => by
      change i.val = m + j.val * m + t at hi; have := i.isLt; omega)
  have hmpos : 0 < m := by omega
  have hsub : m + j.val * m + t - m = j.val * m + t := by omega
  have hdiv_j : (j.val * m + t) / m = j.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hmpos, Nat.div_eq_of_lt ht, Nat.zero_add]
  have hmod_t : (j.val * m + t) % m = t := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
  have hHpreds : H.preds (m + j.val * m + t) =
      if t = 0 then [0] else [m + j.val * m + t - 1, t] := by
    change (if m + j.val * m + t < m then []
      else if m + j.val * m + t < m + m * m then
        combPreds (m + ((m + j.val * m + t - m) / m) * m) (List.range m)
          ((m + j.val * m + t - m) % m)
      else []) = _
    have h1 : ¬ (m + j.val * m + t < m) := by omega
    have h2 : m + j.val * m + t < m + m * m := hloc_lt
    simp only [h1, h2, ↓reduceIte, hsub, hdiv_j, hmod_t, combPreds, List.length_range, ht,
      ↓reduceDIte, List.getElem_range]
  dsimp only [H] at hdiv hmod hnone hHpreds
  change stackedPreds (completeBipIODAG m) r (cbCombVert ℓ hℓ j t ht) = _
  unfold stackedPreds
  simp only [cbCombVert, layerVert, hdiv, hmod]
  by_cases hℓpos : 0 < ℓ
  · simp only [hℓpos, ↓reduceDIte, hnone, hHpreds]
    by_cases ht0 : t = 0
    · simp only [ht0, ↓reduceIte, ↓reduceDIte, List.pmap]
      congr 1
    · simp only [ht0, ↓reduceIte, ↓reduceDIte, List.pmap]
      congr 1
      ext; dsimp only [layerVert]; omega
  · simp only [hℓpos, ↓reduceDIte, hHpreds]
    by_cases ht0 : t = 0
    · simp only [ht0, ↓reduceIte, ↓reduceDIte, List.pmap]
      congr 1
    · simp only [ht0, ↓reduceIte, ↓reduceDIte, List.pmap]
      congr 1
      ext; dsimp only [layerVert]; omega

/-- Walk comb `j` of layer `ℓ` in `completeBipStackedSuperconc r m` assuming all `m` inputs of
layer `ℓ` are pebbled in `K`, leaving `K ∪ {layerOut H ℓ hℓ j}` with only `2` extra pebbles and
exact `m` placements. -/
def cbWalkCombMoves {m r : Nat} (ℓ : Nat) (hℓ : ℓ < r) (j : Fin m) :
    (d : Nat) → d ≤ m → List (PebMoveKind (r * (completeBipIODAG m).size))
  | 0, _ => []
  | d + 1, hd =>
      let cur := cbCombVert ℓ hℓ j d hd
      if h0 : d = 0 then [.place cur]
      else cbWalkCombMoves ℓ hℓ j d (by omega) ++
        [.place cur, .remove (cbCombVert ℓ hℓ j (d - 1) (by omega))]

/-- Invariant for `cbWalkCombMoves` with an arbitrary preserved frame `K` containing all `m` inputs
of layer `ℓ` and disjoint from comb `j`. -/
theorem cbWalkCombMoves_spec {m r : Nat} (ℓ : Nat) (hℓ : ℓ < r) (j : Fin m)
    (K : PebCfg (r * (completeBipIODAG m).size))
    (hKinp : layerInpSet (completeBipIODAG m) ℓ hℓ ⊆ K)
    (hKdisj : ∀ t (ht : t < m), cbCombVert ℓ hℓ j t ht ∉ K) :
    ∀ (d : Nat) (hd : d ≤ m) (h1 : 1 ≤ d),
      let ms := cbWalkCombMoves ℓ hℓ j d hd
      ValidMoves (completeBipStackedSuperconc r m) K ms ∧
      execMoves K ms = K ∪ {cbCombVert ℓ hℓ j (d - 1) (by omega)} ∧
      maxCard K ms ≤ K.card + 2 ∧
      countPlaces ms = d := by
  intro d
  induction d with
  | zero => intro _ h1; omega
  | succ d ih =>
      intro hd _
      unfold cbWalkCombMoves
      by_cases h0 : d = 0
      · subst h0
        simp only [↓reduceDIte]
        let v0 := cbCombVert ℓ hℓ j 0 hd
        have hpred : validMove (completeBipStackedSuperconc r m) K (.place v0) := by
          intro u hu
          rw [cbCombVert_preds] at hu
          simp only [↓reduceDIte, List.mem_singleton] at hu
          subst hu
          exact hKinp (Finset.mem_image.mpr ⟨⟨0, hd⟩, Finset.mem_univ _, rfl⟩)
        have hEq : insert v0 K = K ∪ {v0} := by
          ext x; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]; tauto
        refine ⟨⟨hpred, trivial⟩, by rw [execMoves, execMoves, applyMove, hEq], ?_, rfl⟩
        rw [maxCard, applyMove, hEq, maxCard]
        have h1 : (K ∪ {v0}).card ≤ K.card + 1 := le_trans (Finset.card_union_le _ _) (by simp)
        omega
      · simp only [h0, ↓reduceDIte]
        obtain ⟨hval_d, hexec_d, hmax_d, hcnt_d⟩ := ih (by omega) (by omega)
        let prev := cbCombVert ℓ hℓ j (d - 1) (by omega)
        let cur := cbCombVert ℓ hℓ j d hd
        have hpred : validMove (completeBipStackedSuperconc r m) (K ∪ {prev}) (.place cur) := by
          intro u hu
          rw [cbCombVert_preds] at hu
          simp only [h0, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact Finset.mem_union_right K (Finset.mem_singleton_self prev)
          · exact Finset.mem_union_left _ (hKinp (Finset.mem_image.mpr ⟨⟨d, hd⟩, Finset.mem_univ _, rfl⟩))
        have hne : prev ≠ cur := by
          intro h; have hv := congrArg Fin.val h; dsimp only [prev, cur, cbCombVert, layerVert] at hv
          omega
        have herase : (insert cur (K ∪ {prev})).erase prev = K ∪ {cur} := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
          constructor
          · rintro ⟨hne', rfl | hxK | rfl⟩
            · exact Or.inr rfl
            · exact Or.inl hxK
            · exact absurd rfl hne'
          · rintro (hxK | rfl)
            · exact ⟨fun h => hKdisj (d - 1) (by omega) (h ▸ hxK), Or.inr (Or.inl hxK)⟩
            · exact ⟨hne.symm, Or.inl rfl⟩
        refine ⟨hval_d.append (by rw [hexec_d]; exact ⟨hpred, trivial, trivial⟩), ?_, ?_, ?_⟩
        · rw [execMoves_append, hexec_d]; exact herase
        · rw [maxCard_append, hexec_d]
          have h1 : (K ∪ {prev}).card ≤ K.card + 1 := le_trans (Finset.card_union_le _ _) (by simp)
          have h2 : (insert cur (K ∪ {prev})).card ≤ K.card + 2 :=
            le_trans (Finset.card_insert_le _ _) (by omega)
          have h3 : (K ∪ {cur}).card ≤ K.card + 1 := le_trans (Finset.card_union_le _ _) (by simp)
          have hms : maxCard (K ∪ {prev}) [.place cur, .remove prev] ≤ K.card + 2 := by
            simp only [maxCard, applyMove, herase]; omega
          exact max_le hmax_d hms
        · rw [countPlaces_append, hcnt_d]; rfl

/-- **Sharp Linear-Time Upper Bound on `completeBipStackedSuperconc r m`
(`stackedCompleteBip_linear_time_ub`):**
For all `m ≥ 1` and `r ≥ 1`, `completeBipStackedSuperconc r m` can be pebbled in space `≤ 2 * m + 2`
(linear in `m`, independent of `r` and `m^2`) and exact linear time `r * (m + m * m)`. -/
theorem stackedCompleteBip_linear_time_ub (m r : Nat) (hm : 1 ≤ m) (hr : 1 ≤ r) :
    ∃ strat : PebStrategy (completeBipStackedSuperconc r m)
        (stackedSuperconcOutputs (completeBipIODAG m) hr),
      pebSpace strat ≤ 2 * m + 2 ∧
      pebTime strat = r * (m + m * m) := by
  let H := completeBipIODAG m
  -- Build a single layer's `m` outputs from `layerInpSet H ℓ hℓ`, ending at `layerOutSet H ℓ hℓ`.
  have hlayer : ∀ (ℓ : Nat) (hℓ : ℓ < r),
      ∃ ms : List (PebMoveKind (r * H.size)),
        ValidMoves (completeBipStackedSuperconc r m) (layerInpSet H ℓ hℓ) ms ∧
        execMoves (layerInpSet H ℓ hℓ) ms = layerOutSet H ℓ hℓ ∧
        maxCard (layerInpSet H ℓ hℓ) ms ≤ 2 * m + 2 ∧
        countPlaces ms = m * m := by
    intro ℓ hℓ
    -- Step A: pebble outputs `0, …, d - 1` one by one while keeping `layerInpSet H ℓ hℓ`.
    have houts : ∀ (d : Nat) (hd : d ≤ m),
        ∃ ms : List (PebMoveKind (r * H.size)),
          let C_d := layerInpSet H ℓ hℓ ∪
            (Finset.univ.filter (fun j : Fin m => j.val < d)).image (layerOut H ℓ hℓ)
          ValidMoves (completeBipStackedSuperconc r m) (layerInpSet H ℓ hℓ) ms ∧
          execMoves (layerInpSet H ℓ hℓ) ms = C_d ∧
          maxCard (layerInpSet H ℓ hℓ) ms ≤ 2 * m + 2 ∧
          countPlaces ms = d * m := by
      intro d
      induction d with
      | zero =>
          intro _
          refine ⟨[], trivial, ?_, ?_, by simp [countPlaces]⟩
          · simp [execMoves]
          · simp only [maxCard, layerInpSet_card]; omega
      | succ d ih =>
          intro hd
          obtain ⟨ms_d, hval_d, hexec_d, hmax_d, hcnt_d⟩ := ih (by omega)
          let K := layerInpSet H ℓ hℓ ∪
            (Finset.univ.filter (fun j : Fin m => j.val < d)).image (layerOut H ℓ hℓ)
          have hK_card : K.card ≤ m + d := by
            calc K.card
                ≤ (layerInpSet H ℓ hℓ).card +
                  ((Finset.univ.filter (fun j : Fin m => j.val < d)).image (layerOut H ℓ hℓ)).card :=
                  Finset.card_union_le _ _
              _ ≤ m + (Finset.univ.filter (fun j : Fin m => j.val < d)).card := by
                  rw [layerInpSet_card]; exact Nat.add_le_add_left Finset.card_image_le m
              _ ≤ m + d := by
                  have hsub : (Finset.univ.filter (fun j : Fin m => j.val < d)).image Fin.val ⊆
                      Finset.range d := by
                    intro x hx
                    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
                    exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
                  have hc : (Finset.univ.filter (fun j : Fin m => j.val < d)).card ≤ d := by
                    rw [← Finset.card_image_of_injective _ Fin.val_injective]
                    exact le_trans (Finset.card_le_card hsub) (by simp)
                  omega
          have hKdisj : ∀ t (ht : t < m), cbCombVert ℓ hℓ ⟨d, hd⟩ t ht ∉ K := by
            intro t ht hmem
            rcases Finset.mem_union.mp hmem with hin | hout
            · obtain ⟨i, _, hiEq⟩ := Finset.mem_image.mp hin
              have hv := congrArg Fin.val hiEq
              dsimp only [cbCombVert, layerInp, layerVert, H, completeBipIODAG] at hv
              have := i.isLt; omega
            · obtain ⟨j, hj, hjEq⟩ := Finset.mem_image.mp hout
              have hjd : j.val < d := (Finset.mem_filter.mp hj).2
              have hv := congrArg Fin.val hjEq
              dsimp only [cbCombVert, layerOut, layerVert, H, completeBipIODAG] at hv
              have hle : (j.val + 1) * m ≤ d * m := Nat.mul_le_mul_right m hjd
              rw [Nat.succ_mul] at hle
              omega
          obtain ⟨hval_c, hexec_c, hmax_c, hcnt_c⟩ :=
            cbWalkCombMoves_spec ℓ hℓ ⟨d, hd⟩ K Finset.subset_union_left hKdisj m (le_refl m) hm
          have hcast : cbCombVert ℓ hℓ ⟨d, hd⟩ (m - 1) (by omega) = layerOut H ℓ hℓ ⟨d, hd⟩ := rfl
          rw [hcast] at hexec_c
          have hK1_eq : K ∪ {layerOut H ℓ hℓ ⟨d, hd⟩} =
              layerInpSet H ℓ hℓ ∪
              (Finset.univ.filter (fun j : Fin m => j.val < d + 1)).image (layerOut H ℓ hℓ) := by
            ext x
            simp only [K, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
              Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ((hin | ⟨j, hj, rfl⟩) | rfl)
              · exact Or.inl hin
              · exact Or.inr ⟨j, by omega, rfl⟩
              · exact Or.inr ⟨⟨d, hd⟩, Nat.lt_succ_self d, rfl⟩
            · rintro (hin | ⟨j, hj, rfl⟩)
              · exact Or.inl (Or.inl hin)
              · by_cases hjd : j.val = d
                · right; congr 1; exact Fin.ext hjd
                · left; right; exact ⟨j, by omega, rfl⟩
          refine ⟨ms_d ++ cbWalkCombMoves ℓ hℓ ⟨d, hd⟩ m (le_refl m),
            hval_d.append (by rw [hexec_d]; exact hval_c), ?_, ?_, ?_⟩
          · rw [execMoves_append, hexec_d, hexec_c, hK1_eq]
          · rw [maxCard_append, hexec_d]
            have hmc : maxCard K (cbWalkCombMoves ℓ hℓ ⟨d, hd⟩ m (le_refl m)) ≤ K.card + 2 := hmax_c
            exact max_le hmax_d (show maxCard K _ ≤ 2 * m + 2 by omega)
          · rw [countPlaces_append, hcnt_d, hcnt_c, Nat.succ_mul]
    obtain ⟨ms_out, hval_o, hexec_o, hmax_o, hcnt_o⟩ := houts m (le_refl m)
    have hEq_both : layerInpSet H ℓ hℓ ∪
        (Finset.univ.filter (fun j : Fin m => j.val < m)).image (layerOut H ℓ hℓ) =
        layerInpSet H ℓ hℓ ∪ layerOutSet H ℓ hℓ := by
      ext x; simp [layerOutSet]
    rw [hEq_both] at hexec_o
    -- Step B: remove the `m` inputs of layer `ℓ`.
    let remInps : List (PebMoveKind (r * H.size)) :=
      (List.finRange m).map (fun i => .remove (layerInp H ℓ hℓ i))
    have hrem : ∀ (ls : List (Fin m)) (C : PebCfg (r * H.size)),
        ValidMoves (completeBipStackedSuperconc r m) C (ls.map (fun i => .remove (layerInp H ℓ hℓ i))) ∧
        execMoves C (ls.map (fun i => .remove (layerInp H ℓ hℓ i))) =
          C.filter (fun v => ∀ i ∈ ls, v ≠ layerInp H ℓ hℓ i) ∧
        maxCard C (ls.map (fun i => .remove (layerInp H ℓ hℓ i))) ≤ C.card ∧
        countPlaces (ls.map (fun i => .remove (layerInp H ℓ hℓ i))) = 0 := by
      intro ls
      induction ls with
      | nil => intro C; refine ⟨trivial, by simp [execMoves], by simp [maxCard], rfl⟩
      | cons i ls ih =>
          intro C
          obtain ⟨hval_t, hexec_t, hmax_t, hcnt_t⟩ := ih (C.erase (layerInp H ℓ hℓ i))
          refine ⟨⟨trivial, hval_t⟩, ?_, ?_, ?_⟩
          · simp only [List.map_cons, execMoves, applyMove, hexec_t]
            ext x
            simp only [Finset.mem_filter, Finset.mem_erase, List.mem_cons, forall_eq_or_imp]
            tauto
          · simp only [List.map_cons, maxCard, applyMove]
            have h1 : (C.erase (layerInp H ℓ hℓ i)).card ≤ C.card := Finset.card_erase_le
            omega
          · simp [countPlaces, PebMoveKind.isPlace]
    obtain ⟨hval_r, hexec_r, hmax_r, hcnt_r⟩ := hrem (List.finRange m) (layerInpSet H ℓ hℓ ∪ layerOutSet H ℓ hℓ)
    have hclean_eq : (layerInpSet H ℓ hℓ ∪ layerOutSet H ℓ hℓ).filter
        (fun v => ∀ i ∈ List.finRange m, v ≠ layerInp H ℓ hℓ i) = layerOutSet H ℓ hℓ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_union, layerInpSet, layerOutSet, Finset.mem_image,
        Finset.mem_univ, true_and, List.mem_finRange, forall_true_left]
      constructor
      · rintro ⟨⟨i, rfl⟩ | ⟨j, rfl⟩, hne⟩
        · exact absurd rfl (hne i)
        · exact ⟨j, rfl⟩
      · rintro ⟨j, rfl⟩
        refine ⟨Or.inr ⟨j, rfl⟩, fun i h => ?_⟩
        have hv := congrArg Fin.val h
        dsimp only [layerOut, layerInp, layerVert, H, completeBipIODAG] at hv
        have := i.isLt; have := j.isLt; omega
    have hboth_card : (layerInpSet H ℓ hℓ ∪ layerOutSet H ℓ hℓ).card ≤ 2 * m := by
      calc (layerInpSet H ℓ hℓ ∪ layerOutSet H ℓ hℓ).card
          ≤ (layerInpSet H ℓ hℓ).card + (layerOutSet H ℓ hℓ).card := Finset.card_union_le _ _
        _ = m + m := by rw [layerInpSet_card, layerOutSet_card]
        _ = 2 * m := by ring
    refine ⟨ms_out ++ remInps, hval_o.append (by rw [hexec_o]; exact hval_r), ?_, ?_, ?_⟩
    · rw [execMoves_append, hexec_o, hexec_r, hclean_eq]
    · rw [maxCard_append, hexec_o]
      have hmr : maxCard (layerInpSet H ℓ hℓ ∪ layerOutSet H ℓ hℓ) remInps ≤ 2 * m :=
        le_trans hmax_r hboth_card
      exact max_le hmax_o (by omega)
    · rw [countPlaces_append, hcnt_o, hcnt_r, Nat.add_zero]
  -- Chain layers `0, 1, …, k` inductively.
  have hbuild : ∀ (k : Nat) (hk : k < r),
      ∃ ms : List (PebMoveKind (r * H.size)),
        ValidMoves (completeBipStackedSuperconc r m) ∅ ms ∧
        execMoves ∅ ms = layerOutSet H k hk ∧
        maxCard ∅ ms ≤ 2 * m + 2 ∧
        countPlaces ms = (k + 1) * (m + m * m) := by
    intro k
    induction k with
    | zero =>
        intro h0
        -- Place the `m` source inputs of layer `0`.
        let placeInps : List (PebMoveKind (r * H.size)) :=
          (List.finRange m).map (fun i => .place (layerInp H 0 h0 i))
        have hplace : ∀ (ls : List (Fin m)) (C : PebCfg (r * H.size)),
            ValidMoves (completeBipStackedSuperconc r m) C (ls.map (fun i => .place (layerInp H 0 h0 i))) ∧
            execMoves C (ls.map (fun i => .place (layerInp H 0 h0 i))) =
              C ∪ (ls.toFinset.image (layerInp H 0 h0)) ∧
            maxCard C (ls.map (fun i => .place (layerInp H 0 h0 i))) ≤ C.card + ls.length ∧
            countPlaces (ls.map (fun i => .place (layerInp H 0 h0 i))) = ls.length := by
          intro ls
          induction ls with
          | nil => intro C; refine ⟨trivial, by simp [execMoves], by simp [maxCard], rfl⟩
          | cons i ls ih =>
              intro C
              have hsrc : validMove (completeBipStackedSuperconc r m) C (.place (layerInp H 0 h0 i)) := by
                intro u hu
                rw [completeBipStackedSuperconc, stackedSuperconc_preds_layerInp_zero] at hu
                cases hu
              obtain ⟨hval_t, hexec_t, hmax_t, hcnt_t⟩ := ih (insert (layerInp H 0 h0 i) C)
              refine ⟨⟨hsrc, hval_t⟩, ?_, ?_, ?_⟩
              · simp only [List.map_cons, execMoves, applyMove, hexec_t, List.toFinset_cons,
                  Finset.image_insert]
                ext x; simp only [Finset.mem_union, Finset.mem_insert]; tauto
              · simp only [List.map_cons, maxCard, applyMove, List.length_cons]
                have h1 : (insert (layerInp H 0 h0 i) C).card ≤ C.card + 1 := Finset.card_insert_le _ _
                omega
              · simp only [List.map_cons, List.length_cons]
                have hcons : countPlaces ((.place (layerInp H 0 h0 i)) ::
                    (ls.map (fun i => .place (layerInp H 0 h0 i)))) =
                    countPlaces (ls.map (fun i => .place (layerInp H 0 h0 i))) + 1 := rfl
                rw [hcons, hcnt_t]
        obtain ⟨hval_i, hexec_i, hmax_i, hcnt_i⟩ := hplace (List.finRange m) ∅
        have hEq_inp : (∅ : PebCfg (r * H.size)) ∪
            (List.finRange m).toFinset.image (layerInp H 0 h0) = layerInpSet H 0 h0 := by
          ext x; simp [layerInpSet]
        rw [hEq_inp] at hexec_i
        obtain ⟨ms_l, hval_l, hexec_l, hmax_l, hcnt_l⟩ := hlayer 0 h0
        refine ⟨placeInps ++ ms_l, hval_i.append (by rw [hexec_i]; exact hval_l), ?_, ?_, ?_⟩
        · rw [execMoves_append, hexec_i, hexec_l]
        · rw [maxCard_append, hexec_i]
          have hmi : maxCard ∅ placeInps ≤ m := by
            simpa only [Finset.card_empty, List.length_finRange, Nat.zero_add] using hmax_i
          exact max_le (by omega) hmax_l
        · rw [countPlaces_append, hcnt_i, hcnt_l, List.length_finRange]; ring
    | succ k ih =>
        intro hk1
        obtain ⟨ms_p, hval_p, hexec_p, hmax_p, hcnt_p⟩ := ih (by omega)
        obtain ⟨hval_tr, hexec_tr, hmax_tr, hcnt_tr⟩ := layerTransferMoves_spec H k hk1 m (le_refl m)
        have htr_eq : ((Finset.univ.filter (fun i : Fin m => i.val < m)).image
              (layerInp H (k + 1) hk1)) ∪
            ((Finset.univ.filter (fun j : Fin m => m ≤ j.val)).image
              (layerOut H k (by omega))) = layerInpSet H (k + 1) hk1 := by
          ext x
          simp only [layerInpSet, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and]
          constructor
          · rintro (⟨i, _, rfl⟩ | ⟨j, hj, rfl⟩); exact ⟨i, rfl⟩; omega
          · rintro ⟨i, rfl⟩; exact Or.inl ⟨i, i.isLt, rfl⟩
        rw [htr_eq] at hexec_tr
        obtain ⟨ms_l, hval_l, hexec_l, hmax_l, hcnt_l⟩ := hlayer (k + 1) hk1
        refine ⟨ms_p ++ layerTransferMoves H k hk1 m (le_refl m) ++ ms_l,
          (hval_p.append (by rw [hexec_p]; exact hval_tr)).append
            (by rw [execMoves_append, hexec_p, hexec_tr]; exact hval_l), ?_, ?_, ?_⟩
        · rw [execMoves_append, execMoves_append, hexec_p, hexec_tr, hexec_l]
        · rw [maxCard_append, maxCard_append, execMoves_append, hexec_p, hexec_tr]
          exact max_le (max_le hmax_p (by omega)) hmax_l
        · rw [countPlaces_append, countPlaces_append, hcnt_p, hcnt_tr, hcnt_l]
          ring
  obtain ⟨ms, hval, hexec, hmax, hcnt⟩ := hbuild (r - 1) (by omega)
  have htarg : ∀ w ∈ stackedSuperconcOutputs H hr, visited ∅ ms w := by
    intro w hw; apply visited_of_mem_end; rw [hexec]; exact hw
  let strat := validMoves_toPebStrategy ms hval htarg
  refine ⟨strat, le_trans (validMoves_toPebStrategy_space_le ms hval htarg) hmax, ?_⟩
  rw [validMoves_toPebStrategy_time_eq, hcnt, Nat.sub_add_cancel hr]

/-- **Small-Space Recursive Upper Bound on `completeBipStackedSuperconc r m`
(`stackedCompleteBip_small_space_ub`):**
For all `m ≥ 1` and `r ≥ 1`, `completeBipStackedSuperconc r m` can be pebbled using ONLY
`r + 2` pebbles (entering the `8 * S ≤ m` lower-bound regime whenever `m ≥ 8 * r + 16`) in time
at most `m * (2 * m + 2) * (m + 1) ^ (r - 1)`. -/
theorem stackedCompleteBip_small_space_ub (m r : Nat) (hm : 1 ≤ m) (hr : 1 ≤ r) :
    ∃ strat : PebStrategy (completeBipStackedSuperconc r m)
        (stackedSuperconcOutputs (completeBipIODAG m) hr),
      pebSpace strat ≤ r + 2 ∧
      pebTime strat ≤ m * (2 * m + 2) * (m + 1) ^ (r - 1) := by
  let H := completeBipIODAG m
  -- Inductive single-output recursive pebbler: starting from `∅`, pebbles `layerOut H ℓ hℓ j`
  -- ending with `{layerOut H ℓ hℓ j}`, touching ONLY vertices `< (ℓ + 1) * H.size`,
  -- using peak `≤ ℓ + 3` and placements `≤ (2 * m + 2) * (m + 1) ^ ℓ`.
  have hrec : ∀ (ℓ : Nat) (hℓ : ℓ < r) (j : Fin m),
      ∃ ms : List (PebMoveKind (r * H.size)),
        ValidMoves (completeBipStackedSuperconc r m) ∅ ms ∧
        execMoves ∅ ms = {layerOut H ℓ hℓ j} ∧
        maxCard ∅ ms ≤ ℓ + 3 ∧
        countPlaces ms ≤ (2 * m + 2) * (m + 1) ^ ℓ ∧
        ∀ v, .remove v ∈ ms → v.val < (ℓ + 1) * H.size := by
    intro ℓ
    induction ℓ with
    | zero =>
        intro h0 j
        -- Walk comb `j` of layer `0`, placing and immediately removing each source input `t`.
        have hcomb0 : ∀ (d : Nat) (hd : d ≤ m), 1 ≤ d →
            ∃ ms : List (PebMoveKind (r * H.size)),
              ValidMoves (completeBipStackedSuperconc r m) ∅ ms ∧
              execMoves ∅ ms = {cbCombVert 0 h0 j (d - 1) (by omega)} ∧
              maxCard ∅ ms ≤ 3 ∧
              countPlaces ms = 2 * d ∧
              ∀ v, .remove v ∈ ms → v.val < H.size := by
          intro d
          induction d with
          | zero => intro _ h1; omega
          | succ d ihd =>
              intro hd _
              by_cases h0d : d = 0
              · subst h0d
                let uin := layerInp H 0 h0 ⟨0, hd⟩
                let v0 := cbCombVert 0 h0 j 0 hd
                have hsrc : validMove (completeBipStackedSuperconc r m) ∅ (.place uin) := by
                  intro u hu
                  rw [completeBipStackedSuperconc, stackedSuperconc_preds_layerInp_zero] at hu
                  cases hu
                have hv0p : validMove (completeBipStackedSuperconc r m) {uin} (.place v0) := by
                  intro u hu
                  rw [cbCombVert_preds] at hu
                  simp only [↓reduceDIte, List.mem_singleton] at hu
                  subst hu; exact Finset.mem_singleton_self _
                have hne : uin ≠ v0 := fun h => by
                  have hv := congrArg Fin.val h
                  dsimp only [uin, v0, layerInp, cbCombVert, layerVert, H, completeBipIODAG] at hv
                  omega
                have hfin : (insert v0 ({uin} : PebCfg (r * H.size))).erase uin = {v0} := by
                  ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨h1, rfl | rfl⟩
                    · rfl
                    · exact absurd rfl h1
                  · rintro rfl; exact ⟨hne.symm, Or.inl rfl⟩
                refine ⟨[.place uin, .place v0, .remove uin], ⟨hsrc, ?_, trivial, trivial⟩, ?_, ?_, rfl, ?_⟩
                · simpa [applyMove] using hv0p
                · simpa [execMoves, applyMove] using hfin
                · have hins0 : insert uin (∅ : PebCfg (r * H.size)) = {uin} := rfl
                  simp only [maxCard, applyMove, Finset.card_empty, hins0, hfin,
                    Finset.card_singleton]
                  have h2 : (insert v0 ({uin} : PebCfg (r * H.size))).card ≤ 2 :=
                    le_trans (Finset.card_insert_le _ _) (by simp)
                  omega
                · intro v hv
                  simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
                    PebMoveKind.remove.injEq] at hv
                  subst hv
                  dsimp only [uin, layerInp, layerVert]
                  simpa using H.inp_lt ⟨0, hd⟩
              · obtain ⟨ms_d, hval_d, hexec_d, hmax_d, hcnt_d, hrem_d⟩ := ihd (by omega) (by omega)
                let prev := cbCombVert 0 h0 j (d - 1) (by omega)
                let uin := layerInp H 0 h0 ⟨d, hd⟩
                let cur := cbCombVert 0 h0 j d hd
                let step : List (PebMoveKind (r * H.size)) :=
                  [.place uin, .place cur, .remove uin, .remove prev]
                have hsrc : validMove (completeBipStackedSuperconc r m) {prev} (.place uin) := by
                  intro u hu
                  rw [completeBipStackedSuperconc, stackedSuperconc_preds_layerInp_zero] at hu
                  cases hu
                have hcp : validMove (completeBipStackedSuperconc r m) (insert uin {prev}) (.place cur) := by
                  intro u hu
                  rw [cbCombVert_preds] at hu
                  simp only [h0d, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at hu
                  rcases hu with rfl | rfl
                  · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
                  · exact Finset.mem_insert_self _ _
                have hne1 : cur ≠ uin := fun h => by
                  have hv := congrArg Fin.val h
                  dsimp only [cur, uin, cbCombVert, layerInp, layerVert, H, completeBipIODAG] at hv
                  omega
                have hne2 : cur ≠ prev := fun h => by
                  have hv := congrArg Fin.val h
                  dsimp only [cur, prev, cbCombVert, layerVert] at hv
                  omega
                have hfin :
                    ((insert cur (insert uin ({prev} : PebCfg (r * H.size)))).erase uin).erase prev =
                      {cur} := by
                  ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨h1, h2, rfl | rfl | rfl⟩
                    · rfl
                    · exact absurd rfl h2
                    · exact absurd rfl h1
                  · rintro rfl; exact ⟨hne2, hne1, Or.inl rfl⟩
                refine ⟨ms_d ++ step, hval_d.append (by rw [hexec_d]; exact ⟨hsrc, hcp, trivial, trivial, trivial⟩),
                  ?_, ?_, ?_, ?_⟩
                · rw [execMoves_append, hexec_d]; simpa [step, execMoves, applyMove] using hfin
                · rw [maxCard_append, hexec_d]
                  have hmax_s : maxCard {prev} step ≤ 3 := by
                    simp only [step, maxCard, applyMove, hfin, Finset.card_singleton]
                    have hc1 : (insert uin ({prev} : PebCfg (r * H.size))).card ≤ 2 :=
                      le_trans (Finset.card_insert_le _ _) (by simp)
                    have hc2 : (insert cur (insert uin ({prev} : PebCfg (r * H.size)))).card ≤ 3 :=
                      le_trans (Finset.card_insert_le _ _) (by omega)
                    have hc3 : ((insert cur (insert uin ({prev} : PebCfg (r * H.size)))).erase uin).card ≤ 3 :=
                      le_trans Finset.card_erase_le hc2
                    omega
                  exact max_le hmax_d hmax_s
                · rw [countPlaces_append, hcnt_d]
                  have hcs : countPlaces step = 2 := rfl
                  rw [hcs]; omega
                · intro v hv
                  rcases List.mem_append.mp hv with hm1 | hm2
                  · exact hrem_d v hm1
                  · simp only [step, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
                      false_or, PebMoveKind.remove.injEq] at hm2
                    rcases hm2 with rfl | rfl
                    · dsimp only [uin, layerInp, layerVert]; simpa using H.inp_lt ⟨d, hd⟩
                    · dsimp only [prev, cbCombVert, layerVert]
                      change 0 * H.size + (m + j.val * m + (d - 1)) < H.size
                      have h1 : (j.val + 1) * m ≤ m * m := Nat.mul_le_mul_right m j.isLt
                      have h2 : H.size = m + m * m := rfl
                      rw [Nat.succ_mul] at h1; omega
        obtain ⟨ms, hval, hexec, hmax, hcnt, hrem⟩ := hcomb0 m (le_refl m) hm
        refine ⟨ms, hval, hexec, hmax, ?_, fun v hv => by simpa using hrem v hv⟩
        rw [hcnt]; simp only [Nat.pow_zero, Nat.mul_one]; omega
    | succ ℓ ih =>
        intro hℓ1 j
        have hℓ : ℓ < r := by omega
        -- Walk comb `j` of layer `ℓ + 1`, recursively computing each `layerOut H ℓ hℓ t` via `ih`
        -- framed with `{prev}` using `ValidMoves.union_frame`!
        have hcomb : ∀ (d : Nat) (hd : d ≤ m), 1 ≤ d →
            ∃ ms : List (PebMoveKind (r * H.size)),
              ValidMoves (completeBipStackedSuperconc r m) ∅ ms ∧
              execMoves ∅ ms = {cbCombVert (ℓ + 1) hℓ1 j (d - 1) (by omega)} ∧
              maxCard ∅ ms ≤ ℓ + 4 ∧
              countPlaces ms ≤ d * ((2 * m + 2) * (m + 1) ^ ℓ + 2) ∧
              ∀ v, .remove v ∈ ms → v.val < (ℓ + 2) * H.size := by
          intro d
          induction d with
          | zero => intro _ h1; omega
          | succ d ihd =>
              intro hd _
              obtain ⟨ms_sub, hval_sub, hexec_sub, hmax_sub, hcnt_sub, hrem_sub⟩ :=
                ih hℓ ⟨d, hd⟩
              let uout := layerOut H ℓ hℓ ⟨d, hd⟩
              let uin := layerInp H (ℓ + 1) hℓ1 ⟨d, hd⟩
              let cur := cbCombVert (ℓ + 1) hℓ1 j d hd
              have hne_in_out : uin ≠ uout := fun h => by
                have hv := congrArg Fin.val h
                dsimp only [uin, uout, layerInp, layerOut, layerVert] at hv
                have := H.out_lt ⟨d, hd⟩
                have h1 : (ℓ + 1) * H.size = ℓ * H.size + H.size := Nat.succ_mul ℓ H.size
                omega
              have hne_cur_in : cur ≠ uin := fun h => by
                have hv := congrArg Fin.val h
                dsimp only [cur, uin, cbCombVert, layerInp, layerVert, H, completeBipIODAG] at hv
                omega
              have huin_lt : uin.val < (ℓ + 2) * H.size := by
                dsimp only [uin, layerInp, layerVert]
                have := H.inp_lt ⟨d, hd⟩
                have h1 : (ℓ + 2) * H.size = (ℓ + 1) * H.size + H.size := Nat.succ_mul (ℓ + 1) H.size
                omega
              have huout_lt : uout.val < (ℓ + 2) * H.size := by
                have := hrem_sub
                dsimp only [uout, layerOut, layerVert]
                have hout := H.out_lt ⟨d, hd⟩
                have h1 : (ℓ + 1) * H.size ≤ (ℓ + 2) * H.size :=
                  Nat.mul_le_mul_right H.size (by omega)
                have h2 : (ℓ + 1) * H.size = ℓ * H.size + H.size := Nat.succ_mul ℓ H.size
                omega
              by_cases h0d : d = 0
              · subst h0d
                let finStep : List (PebMoveKind (r * H.size)) :=
                  [.place uin, .remove uout, .place cur, .remove uin]
                have hp1 : validMove (completeBipStackedSuperconc r m) {uout} (.place uin) := by
                  intro u hu
                  rw [completeBipStackedSuperconc, stackedSuperconc_preds_layerInp_succ] at hu
                  simp only [List.mem_singleton] at hu; subst hu; exact Finset.mem_singleton_self _
                have heq1 : (insert uin ({uout} : PebCfg (r * H.size))).erase uout = {uin} := by
                  ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨h1, rfl | rfl⟩
                    · rfl
                    · exact absurd rfl h1
                  · rintro rfl; exact ⟨hne_in_out, Or.inl rfl⟩
                have hp2 : validMove (completeBipStackedSuperconc r m) {uin} (.place cur) := by
                  intro u hu
                  rw [cbCombVert_preds] at hu
                  simp only [↓reduceDIte, List.mem_singleton] at hu; subst hu
                  exact Finset.mem_singleton_self _
                have heq2 : (insert cur ({uin} : PebCfg (r * H.size))).erase uin = {cur} := by
                  ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨h1, rfl | rfl⟩
                    · rfl
                    · exact absurd rfl h1
                  · rintro rfl; exact ⟨hne_cur_in, Or.inl rfl⟩
                refine ⟨ms_sub ++ finStep,
                  hval_sub.append (by
                    rw [hexec_sub]
                    refine ⟨hp1, trivial, ?_, trivial, trivial⟩
                    change validMove (completeBipStackedSuperconc r m)
                      ((insert uin ({uout} : PebCfg (r * H.size))).erase uout) (.place cur)
                    rw [heq1]; exact hp2),
                  ?_, ?_, ?_, ?_⟩
                · rw [execMoves_append, hexec_sub]
                  change (insert cur ((insert uin ({uout} : PebCfg (r * H.size))).erase uout)).erase uin = {cur}
                  rw [heq1, heq2]
                · rw [maxCard_append, hexec_sub]
                  have hms : maxCard ({uout} : PebCfg (r * H.size)) finStep ≤ 2 := by
                    simp only [finStep, maxCard, applyMove, heq1, heq2, Finset.card_singleton]
                    have hc1 : (insert uin ({uout} : PebCfg (r * H.size))).card ≤ 2 :=
                      le_trans (Finset.card_insert_le _ _) (by simp)
                    have hc2 : (insert cur ({uin} : PebCfg (r * H.size))).card ≤ 2 :=
                      le_trans (Finset.card_insert_le _ _) (by simp)
                    omega
                  exact max_le (by omega)
                    (show maxCard ({uout} : PebCfg (r * H.size)) finStep ≤ ℓ + 4 by omega)
                · rw [countPlaces_append]
                  have hc : countPlaces finStep = 2 := rfl
                  omega
                · intro v hv
                  rcases List.mem_append.mp hv with hm1 | hm2
                  · have := hrem_sub v hm1
                    have hle : (ℓ + 1) * H.size ≤ (ℓ + 2) * H.size :=
                      Nat.mul_le_mul_right H.size (by omega)
                    omega
                  · simp only [finStep, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
                      false_or, PebMoveKind.remove.injEq] at hm2
                    rcases hm2 with rfl | rfl
                    · exact huout_lt
                    · exact huin_lt
              · obtain ⟨ms_d, hval_d, hexec_d, hmax_d, hcnt_d, hrem_d⟩ := ihd (by omega) (by omega)
                let prev := cbCombVert (ℓ + 1) hℓ1 j (d - 1) (by omega)
                have hpres : PreservesSet ({prev} : PebCfg (r * H.size)) ms_sub := by
                  intro v hv hmem
                  rw [Finset.mem_singleton] at hmem
                  subst hmem
                  have hlt := hrem_sub prev hv
                  have hsz : H.size = m + m * m := rfl
                  dsimp only [prev, cbCombVert, layerVert] at hlt
                  rw [hsz] at hlt
                  omega
                obtain ⟨hval_f, hexec_f, hmax_f, _⟩ := hval_sub.union_frame hpres
                simp only [Finset.union_empty, Finset.card_singleton] at hval_f hexec_f hmax_f
                rw [hexec_sub] at hexec_f
                let finStep : List (PebMoveKind (r * H.size)) :=
                  [.place uin, .remove uout, .place cur, .remove uin, .remove prev]
                have hne_prev_out : prev ≠ uout := fun h => by
                  have hv := congrArg Fin.val h
                  dsimp only [prev, uout, cbCombVert, layerOut, layerVert] at hv
                  have hout := H.out_lt ⟨d, hd⟩
                  have hsz : H.size = m + m * m := rfl
                  have h1 : (ℓ + 1) * H.size = ℓ * H.size + H.size := Nat.succ_mul ℓ H.size
                  rw [hsz] at h1 hout
                  change (ℓ + 1) * (m + m * m) + (m + j.val * m + (d - 1)) =
                    ℓ * (m + m * m) + H.out ⟨d, hd⟩ at hv
                  omega
                have hne_prev_in : prev ≠ uin := fun h => by
                  have hv := congrArg Fin.val h
                  dsimp only [prev, uin, cbCombVert, layerInp, layerVert, H, completeBipIODAG] at hv
                  omega
                have hne_cur_prev : cur ≠ prev := fun h => by
                  have hv := congrArg Fin.val h
                  dsimp only [cur, prev, cbCombVert, layerVert] at hv
                  omega
                have hprev_lt : prev.val < (ℓ + 2) * H.size := by
                  dsimp only [prev, cbCombVert, layerVert]
                  have hsz : H.size = m + m * m := rfl
                  have hloc : m + j.val * m + (d - 1) < H.size := by
                    rw [hsz]
                    have h1 : (j.val + 1) * m ≤ m * m := Nat.mul_le_mul_right m j.isLt
                    rw [Nat.succ_mul] at h1; omega
                  have h1 : (ℓ + 2) * H.size = (ℓ + 1) * H.size + H.size := Nat.succ_mul (ℓ + 1) H.size
                  rw [hsz] at hloc h1 ⊢
                  omega
                have hp1 : validMove (completeBipStackedSuperconc r m) ({prev} ∪ {uout}) (.place uin) := by
                  intro u hu
                  rw [completeBipStackedSuperconc, stackedSuperconc_preds_layerInp_succ] at hu
                  simp only [List.mem_singleton] at hu; subst hu
                  exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
                have heq1 : (insert uin ({prev} ∪ {uout} : PebCfg (r * H.size))).erase uout = {prev, uin} := by
                  ext x
                  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_union,
                    Finset.mem_singleton]
                  constructor
                  · rintro ⟨h1, rfl | rfl | rfl⟩
                    · exact Or.inr rfl
                    · exact Or.inl rfl
                    · exact absurd rfl h1
                  · rintro (rfl | rfl)
                    · exact ⟨hne_prev_out, Or.inr (Or.inl rfl)⟩
                    · exact ⟨hne_in_out, Or.inl rfl⟩
                have hp2 : validMove (completeBipStackedSuperconc r m) {prev, uin} (.place cur) := by
                  intro u hu
                  rw [cbCombVert_preds] at hu
                  simp only [h0d, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false] at hu
                  rcases hu with rfl | rfl
                  · exact Finset.mem_insert_self _ _
                  · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
                have heq2 : ((insert cur ({prev, uin} : PebCfg (r * H.size))).erase uin).erase prev = {cur} := by
                  ext x
                  simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨h1, h2, rfl | rfl | rfl⟩
                    · rfl
                    · exact absurd rfl h1
                    · exact absurd rfl h2
                  · rintro rfl; exact ⟨hne_cur_prev, hne_cur_in, Or.inl rfl⟩
                refine ⟨ms_d ++ ms_sub ++ finStep,
                  (hval_d.append (by rw [hexec_d]; exact hval_f)).append (by
                    rw [execMoves_append, hexec_d, hexec_f]
                    refine ⟨hp1, trivial, ?_, trivial, trivial, trivial⟩
                    change validMove (completeBipStackedSuperconc r m)
                      ((insert uin ({prev} ∪ {uout} : PebCfg (r * H.size))).erase uout) (.place cur)
                    rw [heq1]; exact hp2),
                  ?_, ?_, ?_, ?_⟩
                · rw [execMoves_append, execMoves_append, hexec_d, hexec_f]
                  change ((insert cur ((insert uin
                    ({prev} ∪ {uout} : PebCfg (r * H.size))).erase uout)).erase uin).erase prev =
                    {cur}
                  rw [heq1, heq2]
                · rw [maxCard_append, maxCard_append, execMoves_append, hexec_d, hexec_f]
                  have hms : maxCard ({prev} ∪ {uout} : PebCfg (r * H.size)) finStep ≤ 3 := by
                    simp only [finStep, maxCard, applyMove, heq1, heq2, Finset.card_singleton]
                    have hc0 : ({prev} ∪ {uout} : PebCfg (r * H.size)).card ≤ 2 :=
                      le_trans (Finset.card_union_le _ _) (by simp)
                    have hc1 : (insert uin ({prev} ∪ {uout} : PebCfg (r * H.size))).card ≤ 3 :=
                      le_trans (Finset.card_insert_le _ _) (by omega)
                    have hc2 : ({prev, uin} : PebCfg (r * H.size)).card ≤ 2 :=
                      le_trans (Finset.card_insert_le _ _) (by simp)
                    have hc3 : (insert cur ({prev, uin} : PebCfg (r * H.size))).card ≤ 3 :=
                      le_trans (Finset.card_insert_le _ _) (by omega)
                    have hc4 : ((insert cur ({prev, uin} : PebCfg (r * H.size))).erase uin).card ≤ 3 :=
                      le_trans Finset.card_erase_le hc3
                    omega
                  have hmf : maxCard {prev} ms_sub ≤ ℓ + 4 := by omega
                  exact max_le (max_le hmax_d hmf)
                    (show maxCard ({prev} ∪ {uout} : PebCfg (r * H.size)) finStep ≤ ℓ + 4 by omega)
                · rw [countPlaces_append, countPlaces_append]
                  have hc : countPlaces finStep = 2 := rfl
                  have hmul : (d + 1) * ((2 * m + 2) * (m + 1) ^ ℓ + 2) =
                      d * ((2 * m + 2) * (m + 1) ^ ℓ + 2) + ((2 * m + 2) * (m + 1) ^ ℓ + 2) :=
                    Nat.succ_mul d _
                  omega
                · intro v hv
                  rcases List.mem_append.mp hv with h1 | hm3
                  · rcases List.mem_append.mp h1 with hm1 | hm2
                    · exact hrem_d v hm1
                    · have := hrem_sub v hm2
                      have hle : (ℓ + 1) * H.size ≤ (ℓ + 2) * H.size :=
                        Nat.mul_le_mul_right H.size (by omega)
                      omega
                  · simp only [finStep, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
                      false_or, PebMoveKind.remove.injEq] at hm3
                    rcases hm3 with rfl | rfl | rfl
                    · exact huout_lt
                    · exact huin_lt
                    · exact hprev_lt
        obtain ⟨ms, hval, hexec, hmax, hcnt, hrem⟩ := hcomb m (le_refl m) hm
        refine ⟨ms, hval, hexec, hmax, ?_, hrem⟩
        have hpow_pos : 1 ≤ (m + 1) ^ ℓ := Nat.one_le_pow ℓ (m + 1) (Nat.succ_pos m)
        have h2m : 2 * m ≤ (2 * m + 2) * (m + 1) ^ ℓ := by
          calc 2 * m ≤ (2 * m + 2) * 1 := by omega
            _ ≤ (2 * m + 2) * (m + 1) ^ ℓ := Nat.mul_le_mul_left _ hpow_pos
        calc countPlaces ms
            ≤ m * ((2 * m + 2) * (m + 1) ^ ℓ + 2) := hcnt
          _ = m * ((2 * m + 2) * (m + 1) ^ ℓ) + 2 * m := by ring
          _ ≤ m * ((2 * m + 2) * (m + 1) ^ ℓ) + (2 * m + 2) * (m + 1) ^ ℓ :=
              Nat.add_le_add_left h2m _
          _ = (2 * m + 2) * (m + 1) ^ (ℓ + 1) := by rw [Nat.pow_succ]; ring
  -- Pebble all `m` top-layer outputs sequentially, clearing each output before the next.
  have hr1 : r - 1 < r := by omega
  have hall : ∀ (d : Nat) (hd : d ≤ m),
      ∃ ms : List (PebMoveKind (r * H.size)),
        ValidMoves (completeBipStackedSuperconc r m) ∅ ms ∧
        execMoves ∅ ms = ∅ ∧
        maxCard ∅ ms ≤ r + 2 ∧
        countPlaces ms ≤ d * ((2 * m + 2) * (m + 1) ^ (r - 1)) ∧
        ∀ j : Fin m, j.val < d → visited ∅ ms (layerOut H (r - 1) hr1 j) := by
    intro d
    induction d with
    | zero =>
        intro _
        refine ⟨[], trivial, rfl, by simp [maxCard], by simp [countPlaces], fun j hj => by omega⟩
    | succ d ih =>
        intro hd
        obtain ⟨ms_d, hval_d, hexec_d, hmax_d, hcnt_d, hvis_d⟩ := ih (by omega)
        obtain ⟨ms_j, hval_j, hexec_j, hmax_j, hcnt_j, _⟩ := hrec (r - 1) hr1 ⟨d, hd⟩
        let uout := layerOut H (r - 1) hr1 ⟨d, hd⟩
        let step := ms_j ++ [.remove uout]
        have hstep_val : ValidMoves (completeBipStackedSuperconc r m) ∅ step :=
          hval_j.append (by rw [hexec_j]; exact ⟨trivial, trivial⟩)
        have hstep_exec : execMoves ∅ step = ∅ := by
          rw [execMoves_append, hexec_j]
          change ({uout} : PebCfg (r * H.size)).erase uout = ∅
          exact Finset.erase_singleton uout
        have hstep_max : maxCard ∅ step ≤ r + 2 := by
          rw [maxCard_append, hexec_j]
          have hmt : maxCard ({uout} : PebCfg (r * H.size)) [.remove uout] ≤ 1 := by
            simp only [maxCard, applyMove, Finset.card_singleton]
            have : ({uout} : PebCfg (r * H.size)).erase uout = ∅ := Finset.erase_singleton uout
            rw [this, Finset.card_empty]
            omega
          exact max_le (by omega) (show maxCard ({uout} : PebCfg (r * H.size)) [.remove uout] ≤ r + 2 by omega)
        have hstep_cnt : countPlaces step ≤ (2 * m + 2) * (m + 1) ^ (r - 1) := by
          rw [countPlaces_append]; simpa [countPlaces, PebMoveKind.isPlace] using hcnt_j
        have hstep_vis : visited ∅ step uout := by
          rw [visited_append]
          left
          exact visited_of_mem_end (by rw [hexec_j]; exact Finset.mem_singleton_self _)
        refine ⟨ms_d ++ step, hval_d.append (by rw [hexec_d]; exact hstep_val), ?_, ?_, ?_, ?_⟩
        · rw [execMoves_append, hexec_d, hstep_exec]
        · rw [maxCard_append, hexec_d]; exact max_le hmax_d hstep_max
        · rw [countPlaces_append]
          have hmul : (d + 1) * ((2 * m + 2) * (m + 1) ^ (r - 1)) =
              d * ((2 * m + 2) * (m + 1) ^ (r - 1)) + (2 * m + 2) * (m + 1) ^ (r - 1) :=
            Nat.succ_mul d _
          omega
        · intro j hj
          rw [visited_append]
          by_cases hjd : j.val < d
          · exact Or.inl (hvis_d j hjd)
          · have hEq : j = ⟨d, hd⟩ := Fin.ext (by dsimp only; omega)
            subst hEq
            right
            rw [hexec_d]
            exact hstep_vis
  obtain ⟨ms, hval, _, hmax, hcnt, hvis⟩ := hall m (le_refl m)
  have htarg : ∀ w ∈ stackedSuperconcOutputs H hr, visited ∅ ms w := by
    intro w hw
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
    exact hvis j j.isLt
  let strat := validMoves_toPebStrategy ms hval htarg
  refine ⟨strat, le_trans (validMoves_toPebStrategy_space_le ms hval htarg) hmax, ?_⟩
  rw [validMoves_toPebStrategy_time_eq]
  simpa [Nat.mul_assoc] using hcnt

/-- **General Fan-in-2 Depth-Recursive Pebbling Upper Bound (`lt82_general_depth_recursive_ub`):**
In any `LTDAG n` with `G.indegreeBound ≤ 2` and topological depth function `dep : Fin n → Nat`
(`∀ v, ∀ u ∈ G.preds v, dep u < dep v`), any target vertex `w` can be pebbled in space
`≤ dep w + 2` and time `≤ 2 ^ (dep w + 1)`. -/
theorem lt82_general_depth_recursive_ub {n : Nat} (G : LTDAG n) (hdeg : G.indegreeBound ≤ 2)
    (dep : Fin n → Nat) (hdep : ∀ v : Fin n, ∀ u ∈ G.preds v, dep u < dep v) (w : Fin n) :
    ∃ strat : PebStrategy G {w},
      pebSpace strat ≤ dep w + 2 ∧
      pebTime strat ≤ 2 ^ (dep w + 1) := by
  -- Strong induction on `d = dep v`: produce `ms` from `∅` to `{v}` using only vertices `< v`
  -- for removals, peak `≤ d + 2`, and placements `≤ 2 ^ (d + 1) - 1`.
  have hrec : ∀ (d : Nat) (v : Fin n), dep v ≤ d →
      ∃ ms : List (PebMoveKind n),
        ValidMoves G ∅ ms ∧
        execMoves ∅ ms = {v} ∧
        maxCard ∅ ms ≤ d + 2 ∧
        countPlaces ms + 1 ≤ 2 ^ (d + 1) ∧
        ∀ x, .remove x ∈ ms → x.val < v.val := by
    intro d
    induction d with
    | zero =>
        intro v hv
        have hpreds_nil : G.preds v = [] := by
          cases hp : G.preds v with
          | nil => rfl
          | cons u _ =>
              have := hdep v u (by rw [hp]; exact List.mem_cons_self)
              omega
        have hval : validMove G ∅ (.place v) := by intro u hu; rw [hpreds_nil] at hu; cases hu
        refine ⟨[.place v], ⟨hval, trivial⟩, by simp [execMoves, applyMove], ?_, ?_, ?_⟩
        · simp [maxCard, applyMove]
        · have hc : countPlaces ([.place v] : List (PebMoveKind n)) = 1 := rfl
          rw [hc]; omega
        · intro x hx; simp at hx
    | succ d ih =>
        intro v hv
        have hlen : (G.preds v).length ≤ 2 := le_trans (G.indegree_le v) hdeg
        match hp : G.preds v with
        | [] =>
            have hval : validMove G ∅ (.place v) := by intro u hu; rw [hp] at hu; cases hu
            refine ⟨[.place v], ⟨hval, trivial⟩, by simp [execMoves, applyMove], ?_, ?_, ?_⟩
            · simp [maxCard, applyMove]
            · have hc : countPlaces ([.place v] : List (PebMoveKind n)) = 1 := rfl
              rw [hc]
              have h2 : 2 ≤ 2 ^ (d + 2) := by
                have := Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ d + 2 by omega)
                simpa using this
              omega
            · intro x hx; simp at hx
        | [u₁] =>
            have hu₁_dep : dep u₁ ≤ d := by
              have := hdep v u₁ (by rw [hp]; exact List.mem_cons_self); omega
            have hu₁_lt : u₁.val < v.val := G.acyclic v u₁ (by rw [hp]; exact List.mem_cons_self)
            obtain ⟨ms₁, hval₁, hexec₁, hmax₁, hcnt₁, hrem₁⟩ := ih u₁ hu₁_dep
            have hpv : validMove G {u₁} (.place v) := by
              intro u hu; rw [hp] at hu; simp only [List.mem_singleton] at hu; subst hu
              exact Finset.mem_singleton_self _
            have hne : v ≠ u₁ := fun h => by subst h; omega
            have hfin : (insert v ({u₁} : PebCfg n)).erase u₁ = {v} := by
              ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨h1, rfl | rfl⟩
                · rfl
                · exact absurd rfl h1
              · rintro rfl; exact ⟨hne, Or.inl rfl⟩
            refine ⟨ms₁ ++ [.place v, .remove u₁],
              hval₁.append (by rw [hexec₁]; exact ⟨hpv, trivial, trivial⟩), ?_, ?_, ?_, ?_⟩
            · rw [execMoves_append, hexec₁]; simpa [execMoves, applyMove] using hfin
            · rw [maxCard_append, hexec₁]
              simp only [maxCard, applyMove, hfin, Finset.card_singleton]
              have hc : (insert v ({u₁} : PebCfg n)).card ≤ 2 :=
                le_trans (Finset.card_insert_le _ _) (by simp)
              omega
            · rw [countPlaces_append]
              have h1 : countPlaces [.place v, .remove u₁] = 1 := rfl
              have hpow : 2 ^ (d + 2) = 2 ^ (d + 1) + 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
              have hpos : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
              omega
            · intro x hx
              rcases List.mem_append.mp hx with h1 | h2
              · exact lt_trans (hrem₁ x h1) hu₁_lt
              · simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or,
                  PebMoveKind.remove.injEq] at h2
                subst h2; exact hu₁_lt
        | [u₁, u₂] =>
            have hu₁_mem : u₁ ∈ G.preds v := by rw [hp]; simp
            have hu₂_mem : u₂ ∈ G.preds v := by rw [hp]; simp
            have hu₁_dep : dep u₁ ≤ d := by have := hdep v u₁ hu₁_mem; omega
            have hu₂_dep : dep u₂ ≤ d := by have := hdep v u₂ hu₂_mem; omega
            have hu₁_lt : u₁.val < v.val := G.acyclic v u₁ hu₁_mem
            have hu₂_lt : u₂.val < v.val := G.acyclic v u₂ hu₂_mem
            have hnodup : u₁ ≠ u₂ := by
              have hnd := G.preds_nodup v
              rw [hp, List.nodup_cons] at hnd
              exact fun h => hnd.1 (by simp [h])
            -- Order so the larger vertex is pebbled FIRST, then preserved while pebbling the smaller!
            -- Even simpler: pick `a, b` with `b.val < a.val` so `ms_b` never removes `a`!
            have hpair : ∀ (a b : Fin n),
                a ∈ G.preds v → b ∈ G.preds v →
                (∀ u ∈ G.preds v, u = a ∨ u = b) →
                dep a ≤ d → dep b ≤ d → b.val < a.val →
                ∃ ms : List (PebMoveKind n),
                  ValidMoves G ∅ ms ∧
                  execMoves ∅ ms = {v} ∧
                  maxCard ∅ ms ≤ d + 3 ∧
                  countPlaces ms + 1 ≤ 2 ^ (d + 2) ∧
                  ∀ x, .remove x ∈ ms → x.val < v.val := by
              intro a b ha hb hall hda hdb hba
              have ha_lt : a.val < v.val := G.acyclic v a ha
              have hb_lt : b.val < v.val := G.acyclic v b hb
              obtain ⟨ms_a, hval_a, hexec_a, hmax_a, hcnt_a, hrem_a⟩ := ih a hda
              obtain ⟨ms_b, hval_b, hexec_b, hmax_b, hcnt_b, hrem_b⟩ := ih b hdb
              have hpres : PreservesSet ({a} : PebCfg n) ms_b := by
                intro x hx hmem
                rw [Finset.mem_singleton] at hmem; subst hmem
                have := hrem_b x hx; omega
              obtain ⟨hval_bf, hexec_bf, hmax_bf, _⟩ := hval_b.union_frame hpres
              simp only [Finset.union_empty, Finset.card_singleton] at hval_bf hexec_bf hmax_bf
              rw [hexec_b] at hexec_bf
              have hpv : validMove G ({a} ∪ {b}) (.place v) := by
                intro u hu
                rcases hall u hu with rfl | rfl
                · exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
                · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
              have hne_va : v ≠ a := fun h => by subst h; omega
              have hne_vb : v ≠ b := fun h => by subst h; omega
              have hfin : ((insert v ({a} ∪ {b} : PebCfg n)).erase a).erase b = {v} := by
                ext x
                simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
                constructor
                · rintro ⟨h1, h2, rfl | rfl | rfl⟩
                  · rfl
                  · exact absurd rfl h2
                  · exact absurd rfl h1
                · rintro rfl; exact ⟨hne_vb, hne_va, Or.inl rfl⟩
              let tail : List (PebMoveKind n) := [.place v, .remove a, .remove b]
              refine ⟨ms_a ++ ms_b ++ tail,
                (hval_a.append (by rw [hexec_a]; exact hval_bf)).append
                  (by rw [execMoves_append, hexec_a, hexec_bf]; exact ⟨hpv, trivial, trivial, trivial⟩),
                ?_, ?_, ?_, ?_⟩
              · rw [execMoves_append, execMoves_append, hexec_a, hexec_bf]
                simpa [tail, execMoves, applyMove] using hfin
              · rw [maxCard_append, maxCard_append, execMoves_append, hexec_a, hexec_bf]
                have hmt : maxCard ({a} ∪ {b}) tail ≤ 3 := by
                  simp only [tail, maxCard, applyMove, hfin, Finset.card_singleton]
                  have hc0 : ({a} ∪ {b} : PebCfg n).card ≤ 2 :=
                    le_trans (Finset.card_union_le _ _) (by simp)
                  have hc1 : (insert v ({a} ∪ {b} : PebCfg n)).card ≤ 3 :=
                    le_trans (Finset.card_insert_le _ _) (by omega)
                  have hc2 : ((insert v ({a} ∪ {b} : PebCfg n)).erase a).card ≤ 3 :=
                    le_trans Finset.card_erase_le hc1
                  omega
                exact max_le (max_le (by omega) (by omega)) (by omega)
              · rw [countPlaces_append, countPlaces_append]
                have hct : countPlaces tail = 1 := rfl
                have hpow : 2 ^ (d + 2) = 2 ^ (d + 1) + 2 ^ (d + 1) := by rw [Nat.pow_succ]; omega
                omega
              · intro x hx
                rcases List.mem_append.mp hx with h1 | h3
                · rcases List.mem_append.mp h1 with h1a | h1b
                  · exact lt_trans (hrem_a x h1a) ha_lt
                  · exact lt_trans (hrem_b x h1b) hb_lt
                · simp only [tail, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq,
                    false_or, PebMoveKind.remove.injEq] at h3
                  rcases h3 with rfl | rfl
                  · exact ha_lt
                  · exact hb_lt
            have hlt_or_gt : u₂.val < u₁.val ∨ u₁.val < u₂.val := by
              have : u₁.val ≠ u₂.val := fun h => hnodup (Fin.ext h)
              omega
            rcases hlt_or_gt with h1 | h2
            · exact hpair u₁ u₂ hu₁_mem hu₂_mem
                (fun u hu => by rw [hp] at hu; simpa using hu) hu₁_dep hu₂_dep h1
            · exact hpair u₂ u₁ hu₂_mem hu₁_mem
                (fun u hu => by rw [hp] at hu; simp only [List.mem_cons, List.not_mem_nil,
                  or_false] at hu; tauto) hu₂_dep hu₁_dep h2
        | _ :: _ :: _ :: _ =>
            rw [hp] at hlen; simp at hlen
  obtain ⟨ms, hval, hexec, hmax, hcnt, _⟩ := hrec (dep w) w (le_refl _)
  have htarg : ∀ x ∈ ({w} : Finset (Fin n)), visited ∅ ms x := by
    intro x hx; rw [Finset.mem_singleton.mp hx]
    exact visited_of_mem_end (by rw [hexec]; exact Finset.mem_singleton_self _)
  let strat := validMoves_toPebStrategy ms hval htarg
  refine ⟨strat, le_trans (validMoves_toPebStrategy_space_le ms hval htarg) hmax, ?_⟩
  rw [validMoves_toPebStrategy_time_eq]
  omega

end LT82BitReversalAndSuperconcLBCore

end PNP
