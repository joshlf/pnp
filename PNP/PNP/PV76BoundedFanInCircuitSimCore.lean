/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PV76DAGSeparatorAndDepthCore
import Mathlib.Data.Nat.Log

/-!
# Paterson–Valiant `O(C / log C)` Pebble-Game Strategy and DAG Depth Compression

This module proves the core combinatorial engine of M. S. Paterson and L. G. Valiant,
*"Circuit size is nonlinear in depth"*, *Theoretical Computer Science* 2(3):397–400, 1976
(`doi:10.1016/0304-3975(76)90090-6`): every fan-in-2 DAG `G` with `C ≥ 4` gates admits a
winning strategy in the Paterson–Valiant two-player pebble game in at most
`75 * C / Nat.log 2 C` rounds—a genuine `O(C / log C)` bound with explicit constants and no
extraneous `log log C` factor.

## Proof architecture

1. **Interval and crossing edges (`intEdges`, `crossEdges`):**
   For any topological interval `[lo, hi)` and known set `K` covering `< lo`, splitting at a
   balanced midpoint `mid ∈ [lo, hi]` (`exists_balanced_edge_split`) partitions the `e` active
   edges inside `[lo, hi)` into `e_B` edges in `[lo, mid)`, `e_U` edges in `[mid, hi)`, and
   `e_BU` crossing edges, with `e / 2 ≤ e_B ≤ e / 2 + 1` and `e_U ≤ e / 2 + 1`.
2. **Cut-versus-strip dichotomy:**
   - **Small cut (`e_BU ≤ 8 * e / L`):** querying all tails of crossing edges (`pvWinIn_split_cut`)
     disconnects `[lo, mid)` from `[mid, hi)` in `e_BU + max R_B R_U` rounds, halving the active
     edge count on both sides.
   - **Large cut (`e_BU > 8 * e / L`):** stripping the prefix `[lo, mid)` without querying the
     cut (`pvWinIn_strip_prefix`) costs `R_U + 2 + R_B` rounds while discarding strictly more
     than `8 * e / L` crossing edges, which strictly dominates the `L ↦ L - 3` drop in the
     logarithmic denominator.
3. **Genuine `O(e / log e)` and `O(C / log C)` bounds:**
   Strong induction on active edge count yields `PVWinIn G lo hi K t (pvEdgeBudget e)` with
   `pvEdgeBudget e = 32 * e / Nat.log 2 e` (`pvWinIn_edge_div_log`), lifting via `e ≤ 2 * C` to
   `PVWin G ∅ target (75 * C / Nat.log 2 C)` for every fan-in-2 DAG of size `C ≥ 4`
   (`pv76_pebble_game_size_div_log`).
4. **Contrast with one-shot Valiant `msbDiff` depth reduction (`pv_valiant_one_shot_bound`):**
   We also bridge `BSIWGraphPebblingHardDAGCore.valiant_depth_reduction_fanin2` into `PVWin`,
   making explicit why one-shot bit-class cutting yields `O(C log log C / log C)` while the
   recursive cut-versus-strip strategy achieves the genuine `O(C / log C)` bound.
-/

namespace PNP

namespace PV76BoundedFanInCircuitSimCore

open PNP.BSIWGraphPebblingHardDAGCore
open PNP.PV76DAGSeparatorAndDepthCore

/-! ## Section 1: Active interval edges, crossing edges, and balanced topological split -/

/-- Active internal edges of `G` inside the topological interval `[lo, hi)` with both endpoints
outside the known set `K`. -/
def intEdges (G : IdxDAG) (K : Finset Nat) (lo hi : Nat) : Finset (Nat × Nat) :=
  G.edges.filter (fun e => lo ≤ e.1 ∧ e.2 < hi ∧ e.1 ∉ K ∧ e.2 ∉ K)

/-- Active crossing edges of `G` going from `[lo, mid)` to `[mid, hi)` with both endpoints
outside the known set `K`. -/
def crossEdges (G : IdxDAG) (K : Finset Nat) (lo mid hi : Nat) : Finset (Nat × Nat) :=
  G.edges.filter (fun e => lo ≤ e.1 ∧ e.1 < mid ∧ mid ≤ e.2 ∧ e.2 < hi ∧ e.1 ∉ K ∧ e.2 ∉ K)

/-- Freezing all vertices `< mid` does not change the active edges strictly inside `[mid, hi)`. -/
theorem intEdges_union_range (G : IdxDAG) (K : Finset Nat) (mid hi : Nat) :
    intEdges G (K ∪ Finset.range mid) mid hi = intEdges G K mid hi := by
  ext ⟨u, v⟩
  simp only [intEdges, Finset.mem_filter, IdxDAG.mem_edges, Finset.mem_union, Finset.mem_range]
  constructor
  · rintro ⟨⟨hv, hu⟩, hlo, hhi, huK, hvK⟩
    exact ⟨⟨hv, hu⟩, hlo, hhi, fun h => huK (Or.inl h), fun h => hvK (Or.inl h)⟩
  · rintro ⟨⟨hv, hu⟩, hlo, hhi, huK, hvK⟩
    have huv := G.pred_lt v hv u hu
    refine ⟨⟨hv, hu⟩, hlo, hhi, ?_, ?_⟩
    · rintro (h | h)
      · exact huK h
      · omega
    · rintro (h | h)
      · exact hvK h
      · omega

/-- Exact edge-count partition across any topological split `lo ≤ mid ≤ hi`. -/
theorem intEdges_partition (G : IdxDAG) (K : Finset Nat) {lo mid hi : Nat}
    (hlm : lo ≤ mid) (hmh : mid ≤ hi) :
    (intEdges G K lo mid).card + (crossEdges G K lo mid hi).card +
      (intEdges G K mid hi).card = (intEdges G K lo hi).card := by
  have h12 : Disjoint (intEdges G K lo mid) (crossEdges G K lo mid hi) := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [intEdges, crossEdges, Finset.mem_filter] at h1 h2
    omega
  have h12_3 : Disjoint (intEdges G K lo mid ∪ crossEdges G K lo mid hi)
      (intEdges G K mid hi) := by
    rw [Finset.disjoint_left]
    intro e h12' h3
    simp only [Finset.mem_union, intEdges, crossEdges, Finset.mem_filter, IdxDAG.mem_edges]
      at h12' h3
    rcases h12' with ⟨⟨hv, hu⟩, _, hlt, _, _⟩ | ⟨_, _, hlt, _, _, _, _⟩
    · have := G.pred_lt e.2 hv e.1 hu
      omega
    · omega
  have hunion : intEdges G K lo mid ∪ crossEdges G K lo mid hi ∪ intEdges G K mid hi =
      intEdges G K lo hi := by
    ext ⟨u, v⟩
    simp only [Finset.mem_union, intEdges, crossEdges, Finset.mem_filter, IdxDAG.mem_edges]
    constructor
    · rintro ((⟨huv, h1, h2, h3, h4⟩ | ⟨huv, h1, _, _, h2, h3, h4⟩) | ⟨huv, h1, h2, h3, h4⟩)
      · exact ⟨huv, h1, lt_of_lt_of_le h2 hmh, h3, h4⟩
      · exact ⟨huv, h1, h2, h3, h4⟩
      · exact ⟨huv, le_trans hlm h1, h2, h3, h4⟩
    · rintro ⟨⟨hv, hu⟩, hlo, hhi, huK, hvK⟩
      by_cases hvm : v < mid
      · left; left; exact ⟨⟨hv, hu⟩, hlo, hvm, huK, hvK⟩
      · by_cases hum : u < mid
        · left; right; exact ⟨⟨hv, hu⟩, hlo, hum, by omega, hhi, huK, hvK⟩
        · right; exact ⟨⟨hv, hu⟩, by omega, hhi, huK, hvK⟩
  rw [← hunion, Finset.card_union_of_disjoint h12_3, Finset.card_union_of_disjoint h12]

/-- Extending the upper endpoint of `intEdges` by `1` adds at most `2` edges in a fan-in-2 DAG. -/
theorem intEdges_step_le (G : IdxDAG) (hdeg : ∀ v, (G.preds v).length ≤ 2)
    (K : Finset Nat) (lo m : Nat) :
    (intEdges G K lo (m + 1)).card ≤ (intEdges G K lo m).card + 2 := by
  let newEdges : Finset (Nat × Nat) := ((G.preds m).map (fun u => (u, m))).toFinset
  have hsub : intEdges G K lo (m + 1) ⊆ intEdges G K lo m ∪ newEdges := by
    intro ⟨u, v⟩ he
    simp only [intEdges, Finset.mem_filter, IdxDAG.mem_edges] at he
    rw [Finset.mem_union]
    by_cases hvm : v < m
    · left
      simp only [intEdges, Finset.mem_filter, IdxDAG.mem_edges]
      exact ⟨he.1, he.2.1, hvm, he.2.2.2.1, he.2.2.2.2⟩
    · right
      have hv_eq : v = m := by omega
      subst hv_eq
      simp only [newEdges, List.mem_toFinset, List.mem_map]
      exact ⟨u, he.1.2, rfl⟩
  have hnew : newEdges.card ≤ 2 := by
    refine le_trans (List.toFinset_card_le _) ?_
    rw [List.length_map]
    exact hdeg m
  have hle := Finset.card_le_card hsub
  have hun := Finset.card_union_le (intEdges G K lo m) newEdges
  omega

/-- Monotonicity of `(intEdges G K lo m).card` in the upper endpoint `m`. -/
theorem intEdges_card_mono_hi (G : IdxDAG) (K : Finset Nat) (lo : Nat) {m₁ m₂ : Nat}
    (hm : m₁ ≤ m₂) : (intEdges G K lo m₁).card ≤ (intEdges G K lo m₂).card := by
  apply Finset.card_le_card
  intro e he
  simp only [intEdges, Finset.mem_filter] at he ⊢
  exact ⟨he.1, he.2.1, lt_of_lt_of_le he.2.2.1 hm, he.2.2.2⟩

/-- When `hi ≤ lo`, `intEdges G K lo hi` is empty. -/
theorem intEdges_empty_of_le (G : IdxDAG) (K : Finset Nat) {lo hi : Nat} (h : hi ≤ lo) :
    intEdges G K lo hi = ∅ := by
  ext ⟨u, v⟩
  simp only [intEdges, Finset.mem_filter, IdxDAG.mem_edges, Finset.notMem_empty, iff_false,
    not_and]
  intro ⟨hv, hu⟩ hlo hhi _ _
  have := G.pred_lt v hv u hu
  omega

/-- **Balanced topological edge split:** for any fan-in-2 DAG `G` and interval `[lo, hi)` with
`e = (intEdges G K lo hi).card ≥ 2`, there exists a midpoint `mid ∈ [lo, hi]` such that
`e / 2 ≤ e_B ≤ e / 2 + 1`, `e_U ≤ e / 2 + 1`, and `e_B + e_BU + e_U = e`. -/
theorem exists_balanced_edge_split (G : IdxDAG) (hdeg : ∀ v, (G.preds v).length ≤ 2)
    (K : Finset Nat) {lo hi : Nat} (hlh : lo ≤ hi) (he : 2 ≤ (intEdges G K lo hi).card) :
    ∃ mid, lo ≤ mid ∧ mid ≤ hi ∧
      (intEdges G K lo hi).card / 2 ≤ (intEdges G K lo mid).card ∧
      (intEdges G K lo mid).card ≤ (intEdges G K lo hi).card / 2 + 1 ∧
      (intEdges G K mid hi).card ≤ (intEdges G K lo hi).card / 2 + 1 ∧
      (intEdges G K lo mid).card + (crossEdges G K lo mid hi).card +
        (intEdges G K mid hi).card = (intEdges G K lo hi).card := by
  classical
  set e := (intEdges G K lo hi).card
  have hex : ∃ d, e / 2 ≤ (intEdges G K lo (lo + d)).card := by
    refine ⟨hi - lo, ?_⟩
    have heq : lo + (hi - lo) = hi := by omega
    rw [heq]
    exact Nat.div_le_self e 2
  let d := Nat.find hex
  have hd_ge : e / 2 ≤ (intEdges G K lo (lo + d)).card := Nat.find_spec hex
  have hd_pos : 0 < d := by
    by_contra hd0
    have hdz : d = 0 := by omega
    rw [hdz, Nat.add_zero, intEdges_empty_of_le G K (le_refl lo)] at hd_ge
    simp at hd_ge
    omega
  have hd_prev : (intEdges G K lo (lo + (d - 1))).card < e / 2 :=
    lt_of_not_ge (Nat.find_min hex (by omega : d - 1 < d))
  have hd_le_hi : lo + d ≤ hi := by
    have hmin := Nat.find_min' hex (show e / 2 ≤ (intEdges G K lo (lo + (hi - lo))).card by
      have heq : lo + (hi - lo) = hi := by omega
      rw [heq]; exact Nat.div_le_self e 2)
    omega
  have hstep := intEdges_step_le G hdeg K lo (lo + (d - 1))
  have hsucc : lo + (d - 1) + 1 = lo + d := by omega
  rw [hsucc] at hstep
  have hpart := intEdges_partition G K (lo := lo) (mid := lo + d) (hi := hi) (by omega) hd_le_hi
  refine ⟨lo + d, by omega, hd_le_hi, hd_ge, by omega, by omega, hpart⟩

/-! ## Section 2: Trivial edge-count strategy and cut-vs-strip combinator -/

/-- **Trivial edge-count strategy:** for every interval `[lo, hi)` with all vertices `< lo`
already known in `K`, every gate `t ∈ [lo, hi)` is winnable in at most
`(intEdges G K lo hi).card` rounds. -/
theorem pvWinIn_of_intEdges_card (G : IdxDAG) :
    ∀ e lo hi K, lo ≤ hi → hi ≤ G.size → (∀ w, w < lo → w ∈ K) →
      (intEdges G K lo hi).card ≤ e →
      ∀ t, lo ≤ t → t < hi → PVWinIn G lo hi K t e := by
  intro e
  induction e with
  | zero =>
      intro lo hi K _ hhi hknown hcard t htlo hthi
      by_cases htK : t ∈ K
      · exact PVWinIn.win_now (Or.inl htK)
      · apply PVWinIn.win_now
        right
        intro u hu
        by_contra huK
        have hulo : lo ≤ u := by
          by_contra hlt
          exact huK (hknown u (by omega))
        have hmem : (u, t) ∈ intEdges G K lo hi := by
          simp only [intEdges, Finset.mem_filter, IdxDAG.mem_edges]
          exact ⟨⟨lt_of_lt_of_le hthi hhi, hu⟩, hulo, hthi, huK, htK⟩
        have hpos : 0 < (intEdges G K lo hi).card := Finset.card_pos.mpr ⟨(u, t), hmem⟩
        omega
  | succ e ih =>
      intro lo hi K _ hhi hknown hcard t htlo hthi
      by_cases htK : t ∈ K
      · exact PVWinIn.win_now (Or.inl htK)
      · by_cases hall : ∀ u ∈ G.preds t, u ∈ K
        · exact PVWinIn.win_now (Or.inr hall)
        · push Not at hall
          obtain ⟨u, hu, huK⟩ := hall
          have hult : u < t := G.pred_lt t (lt_of_lt_of_le hthi hhi) u hu
          have hulo : lo ≤ u := by
            by_contra hlt
            exact huK (hknown u (by omega))
          have hmem : (u, t) ∈ intEdges G K lo hi := by
            simp only [intEdges, Finset.mem_filter, IdxDAG.mem_edges]
            exact ⟨⟨lt_of_lt_of_le hthi hhi, hu⟩, hulo, hthi, huK, htK⟩
          refine PVWinIn.step u hulo (lt_trans hult hthi) ?_ ?_
          · -- Challenge `u`: shrink interval to `[lo, u + 1)`, dropping `(u, t)`.
            have hsub : intEdges G K lo (u + 1) ⊆ (intEdges G K lo hi).erase (u, t) := by
              intro ⟨a, b⟩ hab
              rw [Finset.mem_erase]
              simp only [intEdges, Finset.mem_filter] at hab ⊢
              refine ⟨?_, hab.1, hab.2.1, by omega, hab.2.2.2⟩
              intro heq
              have hbt : b = t := congrArg Prod.snd heq
              omega
            have hc := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hmem] at hc
            have hwin_u := ih lo (u + 1) K (by omega) (by omega) hknown (by omega) u hulo (by omega)
            exact hwin_u.mono_interval (le_refl lo) (by omega)
          · -- Accept `u`: add `u` to `K`, dropping `(u, t)`.
            have hsub : intEdges G (insert u K) lo hi ⊆ (intEdges G K lo hi).erase (u, t) := by
              intro ⟨a, b⟩ hab
              rw [Finset.mem_erase]
              simp only [intEdges, Finset.mem_filter, Finset.mem_insert] at hab ⊢
              have hau : a ≠ u := fun h => hab.2.2.2.1 (Or.inl h)
              refine ⟨fun heq => hau (congrArg Prod.fst heq), hab.1, hab.2.1, hab.2.2.1,
                fun h => hab.2.2.2.1 (Or.inr h), fun h => hab.2.2.2.2 (Or.inr h)⟩
            have hc := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hmem] at hc
            exact ih lo hi (insert u K) (by omega) hhi
              (fun w hw => Finset.mem_insert_of_mem (hknown w hw)) (by omega) t htlo hthi

/-- **Cut-split combinator:** querying all tails of crossing edges between `[lo, mid)` and
`[mid, hi)` reduces the `[lo, hi)` game to `e_BU + max R_B R_U` rounds. -/
theorem pvWinIn_split_cut (G : IdxDAG) {lo mid hi R_B R_U : Nat} {K : Finset Nat}
    (hlm : lo ≤ mid) (hmh : mid ≤ hi) (hhi : hi ≤ G.size)
    (hknown : ∀ w, w < lo → w ∈ K)
    (hB : ∀ t, lo ≤ t → t < mid → PVWinIn G lo mid K t R_B)
    (hU : ∀ t, mid ≤ t → t < hi → PVWinIn G mid hi (K ∪ Finset.range mid) t R_U) :
    ∀ t, lo ≤ t → t < hi →
      PVWinIn G lo hi K t ((crossEdges G K lo mid hi).card + max R_B R_U) := by
  classical
  intro t htlo hthi
  by_cases htm : t < mid
  · exact ((hB t htlo htm).mono_interval (le_refl lo) hmh).mono_R (by omega)
  · have htmid : mid ≤ t := by omega
    let S : Finset Nat := (crossEdges G K lo mid hi).image Prod.fst
    let L : List Nat := S.toList
    have hLlen : L.length ≤ (crossEdges G K lo mid hi).card := by
      simp only [L, Finset.length_toList]
      exact Finset.card_image_le
    have hLtoFin : L.toFinset = S := by
      ext x; simp [L]
    have hbatch : PVWinIn G lo hi K t (L.length + max R_B R_U) := by
      apply pvWinIn_batch L
      · intro v hv
        have hvS : v ∈ S := by simpa [L] using hv
        simp only [S, Finset.mem_image, crossEdges, Finset.mem_filter] at hvS
        obtain ⟨⟨u, w⟩, hmem, rfl⟩ := hvS
        exact ⟨hmem.2.1, lt_of_lt_of_le hmem.2.2.1 hmh⟩
      · intro v hv
        have hvS : v ∈ S := by simpa [L] using hv
        simp only [S, Finset.mem_image, crossEdges, Finset.mem_filter] at hvS
        obtain ⟨⟨u, w⟩, hmem, rfl⟩ := hvS
        exact ((hB u hmem.2.1 hmem.2.2.1).mono_interval (le_refl lo) hmh).mono_R (le_max_left _ _)
      · rw [hLtoFin]
        have hcut_win : PVWinIn G mid hi (K ∪ S) t R_U := by
          apply pvWinIn_of_cut_below hhi htmid hthi _ _ (hU t htmid hthi)
          · intro w hwlo _ hw
            simp only [Finset.mem_union, Finset.mem_range] at hw ⊢
            rcases hw with h1 | h2
            · exact Or.inl h1
            · omega
          · intro v hvlo hvhi hvKS u hu hum
            by_cases huK : u ∈ K
            · exact Finset.mem_union_left _ huK
            · apply Finset.mem_union_right
              have hulo : lo ≤ u := by
                by_contra hlt
                exact huK (hknown u (by omega))
              have hvK : v ∉ K := fun h => hvKS (Finset.mem_union_left _ h)
              simp only [S, Finset.mem_image, crossEdges, Finset.mem_filter, IdxDAG.mem_edges]
              exact ⟨(u, v), ⟨⟨lt_of_lt_of_le hvhi hhi, hu⟩, hulo, hum, hvlo, hvhi, huK, hvK⟩, rfl⟩
        exact (hcut_win.mono_interval hlm (le_refl hi)).mono_R (le_max_right _ _)
    exact hbatch.mono_R (by omega)

/-! ## Section 3: Elementary `Nat.log 2` arithmetic for the cut-vs-strip recursion -/

/-- For every `L ≥ 5`, `L * L < 2 ^ L`. -/
theorem sq_lt_two_pow : ∀ L, 5 ≤ L → L * L < 2 ^ L := by
  intro L hL
  induction L with
  | zero => omega
  | succ k ih =>
      by_cases hk : k < 5
      · have hk4 : k = 4 := by omega
        subst hk4; decide
      · have hih := ih (by omega)
        have h2 : 2 * k + 1 < k * k := by nlinarith
        have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
        nlinarith

/-- For every `L ≥ 17`, `L < 2 ^ (L - L / 2)`. -/
theorem lt_two_pow_sub_half (L : Nat) (hL : 17 ≤ L) : L < 2 ^ (L - L / 2) := by
  have hk : 5 ≤ L - L / 2 := by omega
  have hsq := sq_lt_two_pow (L - L / 2) hk
  have h2 : L ≤ 2 * (L - L / 2) := by omega
  have hle : L ≤ (L - L / 2) * (L - L / 2) := by nlinarith
  omega

/-- Superadditivity of integer floor division: `a / d + b / d ≤ (a + b) / d`. -/
theorem div_add_div_le_add_div (a b d : Nat) : a / d + b / d ≤ (a + b) / d := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · rw [Nat.le_div_iff_mul_le hd, Nat.add_mul]
    have h1 := Nat.div_mul_le_self a d
    have h2 := Nat.div_mul_le_self b d
    omega

/-- Monotonicity lower bound on `Nat.log 2`: if `2 ^ k ≤ x`, then `k ≤ Nat.log 2 x`. -/
theorem nat_log2_ge_of_pow_le {k x : Nat} (h : 2 ^ k ≤ x) : k ≤ Nat.log 2 x := by
  have h1 := Nat.log_mono_right (b := 2) h
  rwa [Nat.log_pow (by decide : 1 < 2)] at h1

/-- Upper bound `x ≤ e / L` when `x < 2 ^ (L / 2)`, `2 ^ L ≤ e`, and `L ≥ 17`. -/
theorem small_x_le_div_log {e L x : Nat} (hL : 17 ≤ L) (he : 2 ^ L ≤ e) (hx : x < 2 ^ (L / 2)) :
    x ≤ e / L := by
  rw [Nat.le_div_iff_mul_le (by omega)]
  have h1 := lt_two_pow_sub_half L hL
  have hpow : 2 ^ (L / 2) * 2 ^ (L - L / 2) = 2 ^ L := by
    rw [← pow_add]; congr 1; omega
  have hmul : x * L ≤ 2 ^ (L / 2) * 2 ^ (L - L / 2) :=
    Nat.mul_le_mul (le_of_lt hx) (le_of_lt h1)
  omega

/-- Intermediate bound: for `L ≥ 17`, `2 ^ L ≤ e`, `2 ^ (L / 2) ≤ x`, and `x < 2 ^ (L - 3)`,
we have `32 * x / Nat.log 2 x ≤ 9 * e / L`. -/
theorem mid_x_bound {e L x : Nat} (hL : 17 ≤ L) (he : 2 ^ L ≤ e)
    (hxlo : 2 ^ (L / 2) ≤ x) (hxhi : x < 2 ^ (L - 3)) :
    32 * x / Nat.log 2 x ≤ 9 * e / L := by
  have hlog : L / 2 ≤ Nat.log 2 x := nat_log2_ge_of_pow_le hxlo
  have hlog_pos : 0 < L / 2 := by omega
  have hstep1 : 32 * x / Nat.log 2 x ≤ 32 * x / (L / 2) :=
    Nat.div_le_div_left hlog hlog_pos
  have hpow : 8 * 2 ^ (L - 3) = 2 ^ L := by
    have : 2 ^ L = 2 ^ 3 * 2 ^ (L - 3) := by rw [← pow_add]; congr 1; omega
    omega
  have hx8 : 8 * x ≤ e := by omega
  have hstep2 : 32 * x / (L / 2) ≤ 9 * e / L := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have hq : (32 * x / (L / 2)) * (L / 2) ≤ 32 * x := Nat.div_mul_le_self _ _
    have hlin : 17 * (L / 2) ≥ 8 * L := by omega
    have hmul : (32 * x / (L / 2)) * (8 * L) ≤ (32 * x / (L / 2)) * (17 * (L / 2)) :=
      Nat.mul_le_mul_left _ hlin
    have hmul2 : (32 * x / (L / 2)) * (17 * (L / 2)) = 17 * ((32 * x / (L / 2)) * (L / 2)) := by
      ring
    have hmul3 : 17 * (32 * x) ≤ 72 * e := by omega
    nlinarith
  exact le_trans hstep1 hstep2

/-- Half-size bound: for `L ≥ 17`, `2 ^ L ≤ e`, `2 ^ (L - 3) ≤ x`, and `x ≤ e / 2 + 1`,
we have `32 * x / Nat.log 2 x ≤ 20 * e / L`. -/
theorem half_x_bound {e L x : Nat} (hL : 17 ≤ L) (he : 2 ^ L ≤ e)
    (hxlo : 2 ^ (L - 3) ≤ x) (hxhi : x ≤ e / 2 + 1) :
    32 * x / Nat.log 2 x ≤ 20 * e / L := by
  have hlog : L - 3 ≤ Nat.log 2 x := nat_log2_ge_of_pow_le hxlo
  have hstep1 : 32 * x / Nat.log 2 x ≤ 32 * x / (L - 3) :=
    Nat.div_le_div_left hlog (by omega)
  have he_big : 2 ^ 17 ≤ e := le_trans (Nat.pow_le_pow_right (by decide) hL) he
  have hL_le_e : 32 * L ≤ e := by
    have hsq := sq_lt_two_pow L (by omega)
    have h2L : 2 ^ 17 ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hL
    have h32 : 32 * L < 2 ^ L := by
      have h17 : 2 ^ 17 = 131072 := by decide
      by_cases hL32 : L ≤ 32
      · omega
      · have : 32 * L < L * L := by nlinarith
        omega
    omega
  have hstep2 : 32 * x / (L - 3) ≤ 20 * e / L := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have hq : (32 * x / (L - 3)) * (L - 3) ≤ 32 * x := Nat.div_mul_le_self _ _
    have h32x : 32 * x ≤ 16 * e + 32 := by omega
    have hprod : (32 * x / (L - 3)) * L * (L - 3) ≤ (16 * e + 32) * L := by
      calc (32 * x / (L - 3)) * L * (L - 3)
          = ((32 * x / (L - 3)) * (L - 3)) * L := by ring
        _ ≤ (32 * x) * L := Nat.mul_le_mul_right L hq
        _ ≤ (16 * e + 32) * L := Nat.mul_le_mul_right L h32x
    have hrhs : (16 * e + 32) * L ≤ 20 * e * (L - 3) := by
      have hsub : 20 * e * (L - 3) + 60 * e = 20 * e * L := by
        have : (L - 3) + 3 = L := by omega
        nlinarith
      nlinarith
    have hfinal : (32 * x / (L - 3)) * L * (L - 3) ≤ 20 * e * (L - 3) := le_trans hprod hrhs
    exact Nat.le_of_mul_le_mul_right hfinal (by omega)
  exact le_trans hstep1 hstep2

/-- **Case 2b arithmetic lemma:** when `e_BU > 8 * e / L` and both `e_B, e_U ≥ 2 ^ (L - 3)`
with `L ≥ 17` and `2 ^ L ≤ e`, the stripped sum `R_B + 2 + R_U` strictly fits inside `32 * e / L`. -/
theorem case2b_strip_bound {e L eB eU eBU : Nat} (hL : 17 ≤ L) (he : 2 ^ L ≤ e)
    (hsum : eB + eBU + eU = e) (hbig : 8 * e / L < eBU)
    (hBlo : 2 ^ (L - 3) ≤ eB) (hUlo : 2 ^ (L - 3) ≤ eU) :
    32 * eB / Nat.log 2 eB + 2 + 32 * eU / Nat.log 2 eU ≤ 32 * e / L := by
  have hlogB : L - 3 ≤ Nat.log 2 eB := nat_log2_ge_of_pow_le hBlo
  have hlogU : L - 3 ≤ Nat.log 2 eU := nat_log2_ge_of_pow_le hUlo
  have hRB : 32 * eB / Nat.log 2 eB ≤ 32 * eB / (L - 3) := Nat.div_le_div_left hlogB (by omega)
  have hRU : 32 * eU / Nat.log 2 eU ≤ 32 * eU / (L - 3) := Nat.div_le_div_left hlogU (by omega)
  have hcomb : 32 * eB / (L - 3) + 32 * eU / (L - 3) ≤ 32 * (eB + eU) / (L - 3) := by
    have := div_add_div_le_add_div (32 * eB) (32 * eU) (L - 3)
    have hmul : 32 * eB + 32 * eU = 32 * (eB + eU) := by ring
    rwa [hmul] at this
  have hBU_mul : 8 * e ≤ eBU * L := by
    have hdm := Nat.div_add_mod (8 * e) L
    have hmod : 8 * e % L < L := Nat.mod_lt _ (by omega)
    have hge : 8 * e / L + 1 ≤ eBU := by omega
    have hmul : (8 * e / L + 1) * L ≤ eBU * L := Nat.mul_le_mul_right L hge
    nlinarith
  have hrem_mul : (eB + eU) * L ≤ e * (L - 8) := by
    have h1 : (eB + eU) * L + eBU * L = e * L := by
      have : eB + eU + eBU = e := by omega
      nlinarith
    have h2 : e * (L - 8) + 8 * e = e * L := by
      have : (L - 8) + 8 = L := by omega
      nlinarith
    omega
  set q := 32 * (eB + eU) / (L - 3)
  have hq : q * (L - 3) ≤ 32 * (eB + eU) := Nat.div_mul_le_self _ _
  have hsq : L * L < 2 ^ L := sq_lt_two_pow L (by omega)
  have hq_final : q + 2 ≤ 32 * e / L := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have h1 : q * L * (L - 3) ≤ 32 * e * (L - 8) := by
      calc q * L * (L - 3) = (q * (L - 3)) * L := by ring
        _ ≤ 32 * (eB + eU) * L := Nat.mul_le_mul_right L hq
        _ = 32 * ((eB + eU) * L) := by ring
        _ ≤ 32 * (e * (L - 8)) := Nat.mul_le_mul_left 32 hrem_mul
        _ = 32 * e * (L - 8) := by ring
    have h2 : (q + 2) * L * (L - 3) ≤ 32 * e * (L - 3) := by
      have hdiff : 32 * e * (L - 8) + 160 * e = 32 * e * (L - 3) := by
        have : (L - 8) + 5 = L - 3 := by omega
        nlinarith
      have hsubL : L - 3 ≤ L := by omega
      have h2L : 2 * L * (L - 3) ≤ 160 * e := by nlinarith
      nlinarith
    exact Nat.le_of_mul_le_mul_right h2 (by omega)
  omega

/-! ## Section 4: Paterson–Valiant `O(e / log e)` and `O(C / log C)` pebble-game theorems -/

/-- Exact Paterson–Valiant round budget as a function of active edge count `e`:
`e` for `e < 2`, and `32 * e / Nat.log 2 e` for `e ≥ 2`. -/
def pvEdgeBudget (e : Nat) : Nat :=
  if e < 2 then e else 32 * e / Nat.log 2 e

/-- **Paterson–Valiant edge-count pebble-game theorem (`O(e / log e)`):**
for every fan-in-2 index DAG `G`, every topological interval `[lo, hi)` with `hi ≤ G.size`,
and every known set `K` covering `< lo`, every target `t ∈ [lo, hi)` is winnable in
`PVWinIn G lo hi K t (pvEdgeBudget e)` where `e = (intEdges G K lo hi).card`. -/
theorem pvWinIn_edge_div_log (G : IdxDAG) (hdeg : ∀ v, (G.preds v).length ≤ 2) :
    ∀ e lo hi K, lo ≤ hi → hi ≤ G.size → (∀ w, w < lo → w ∈ K) →
      (intEdges G K lo hi).card = e →
      ∀ t, lo ≤ t → t < hi → PVWinIn G lo hi K t (pvEdgeBudget e) := by
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
      intro lo hi K hlh hhi hknown hcard t htlo hthi
      by_cases he2 : e < 2
      · -- Trivial base `e < 2`.
        simp only [pvEdgeBudget, he2, ↓reduceIte]
        exact pvWinIn_of_intEdges_card G e lo hi K hlh hhi hknown (le_of_eq hcard) t htlo hthi
      · set L := Nat.log 2 e
        have hLpos : 1 ≤ L := by
          have := Nat.log_mono_right (b := 2) (by omega : 2 ≤ e)
          have h2 : Nat.log 2 2 = 1 := by decide
          omega
        by_cases hL16 : L ≤ 16
        · -- Base case `L ≤ 16`: trivial `e`-round bound already satisfies `e ≤ 32 * e / L`.
          have htriv :=
            pvWinIn_of_intEdges_card G e lo hi K hlh hhi hknown (le_of_eq hcard) t htlo hthi
          have hbud : e ≤ pvEdgeBudget e := by
            simp only [pvEdgeBudget, he2, ↓reduceIte]
            rw [Nat.le_div_iff_mul_le (by omega)]
            nlinarith
          exact htriv.mono_R hbud
        · -- Inductive case `L ≥ 17` (`e ≥ 2 ^ 17`).
          have hL17 : 17 ≤ L := by omega
          have he_pow : 2 ^ L ≤ e := Nat.pow_log_le_self 2 (by omega)
          have he_big : 2 ^ 17 ≤ e := le_trans (Nat.pow_le_pow_right (by decide) hL17) he_pow
          -- Find a balanced topological split `mid ∈ [lo, hi]`.
          obtain ⟨mid, hlm, hmh, hB_ge, hB_le, hU_le, hpart⟩ :=
            exists_balanced_edge_split G hdeg K hlh (by omega)
          rw [hcard] at hB_ge hB_le hU_le hpart
          set eB := (intEdges G K lo mid).card
          set eU := (intEdges G K mid hi).card
          set eBU := (crossEdges G K lo mid hi).card
          have hBlt : eB < e := by omega
          have hUlt : eU < e := by omega
          -- Inductive strategies on `[lo, mid)` and `[mid, hi)`.
          have hB_win : ∀ w, lo ≤ w → w < mid → PVWinIn G lo mid K w (pvEdgeBudget eB) :=
            ih eB hBlt lo mid K hlm (le_trans hmh hhi) hknown rfl
          have hU_card : (intEdges G (K ∪ Finset.range mid) mid hi).card = eU := by
            rw [intEdges_union_range]
          have hU_known : ∀ w, w < mid → w ∈ K ∪ Finset.range mid :=
            fun w hw => Finset.mem_union_right _ (Finset.mem_range.mpr hw)
          have hU_win : ∀ w, mid ≤ w → w < hi →
              PVWinIn G mid hi (K ∪ Finset.range mid) w (pvEdgeBudget eU) :=
            ih eU hUlt mid hi (K ∪ Finset.range mid) hmh hhi hU_known hU_card
          -- Also note the trivial strategy on `[mid, hi)` takes `eU` rounds (`min(eU, pvEdgeBudget eU)`).
          have hU_triv : ∀ w, mid ≤ w → w < hi →
              PVWinIn G mid hi (K ∪ Finset.range mid) w eU :=
            pvWinIn_of_intEdges_card G eU mid hi (K ∪ Finset.range mid) hmh hhi hU_known
              (le_of_eq hU_card)
          -- Bound `eB` via `half_x_bound` (since `eB ≥ e / 2 ≥ 2 ^ (L - 1) ≥ 2 ^ (L - 3)`).
          have hB_ge_pow : 2 ^ (L - 3) ≤ eB := by
            have hpow3 : 8 * 2 ^ (L - 3) = 2 ^ L := by
              have : 2 ^ L = 2 ^ 3 * 2 ^ (L - 3) := by rw [← pow_add]; congr 1; omega
              omega
            omega
          have hB_ge2 : ¬ eB < 2 := by
            have : 2 ^ 14 ≤ 2 ^ (L - 3) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          have hRB_le : pvEdgeBudget eB ≤ 20 * e / L := by
            simp only [pvEdgeBudget, hB_ge2, ↓reduceIte]
            exact half_x_bound hL17 he_pow hB_ge_pow hB_le
          -- Bound the best strategy on `[mid, hi)` when `eU < 2 ^ (L - 3)`.
          have hU_small_win : eU < 2 ^ (L - 3) →
              ∀ w, mid ≤ w → w < hi → PVWinIn G mid hi (K ∪ Finset.range mid) w (9 * e / L) := by
            intro hUs w hwlo hwhi
            by_cases hUhalf : eU < 2 ^ (L / 2)
            · have hle1 : eU ≤ e / L := small_x_le_div_log hL17 he_pow hUhalf
              have hle9 : e / L ≤ 9 * e / L := Nat.div_le_div_right (by omega)
              exact (hU_triv w hwlo hwhi).mono_R (le_trans hle1 hle9)
            · have hUge : 2 ^ (L / 2) ≤ eU := by omega
              have hUge2 : ¬ eU < 2 := by
                have : 2 ^ 8 ≤ 2 ^ (L / 2) := Nat.pow_le_pow_right (by decide) (by omega)
                omega
              have hle9 : pvEdgeBudget eU ≤ 9 * e / L := by
                simp only [pvEdgeBudget, hUge2, ↓reduceIte]
                exact mid_x_bound hL17 he_pow hUge hUs
              exact (hU_win w hwlo hwhi).mono_R hle9
          -- Bound the best strategy on `[mid, hi)` in ALL cases by `20 * e / L`.
          have hU_any_win :
              ∀ w, mid ≤ w → w < hi → PVWinIn G mid hi (K ∪ Finset.range mid) w (20 * e / L) := by
            intro w hwlo hwhi
            by_cases hUs : eU < 2 ^ (L - 3)
            · exact (hU_small_win hUs w hwlo hwhi).mono_R (Nat.div_le_div_right (by omega))
            · have hUge : 2 ^ (L - 3) ≤ eU := by omega
              have hUge2 : ¬ eU < 2 := by
                have : 2 ^ 14 ≤ 2 ^ (L - 3) := Nat.pow_le_pow_right (by decide) (by omega)
                omega
              have hle20 : pvEdgeBudget eU ≤ 20 * e / L := by
                simp only [pvEdgeBudget, hUge2, ↓reduceIte]
                exact half_x_bound hL17 he_pow hUge hU_le
              exact (hU_win w hwlo hwhi).mono_R hle20
          -- Now split on `eBU ≤ 8 * e / L` (Case 1: Cut) vs `eBU > 8 * e / L` (Case 2: Strip)!
          simp only [pvEdgeBudget, he2, ↓reduceIte]
          by_cases hcut : eBU ≤ 8 * e / L
          · -- **Case 1 (Small cut):** query crossing tails via `pvWinIn_split_cut`.
            have hB20 : ∀ w, lo ≤ w → w < mid → PVWinIn G lo mid K w (20 * e / L) :=
              fun w hw1 hw2 => (hB_win w hw1 hw2).mono_R hRB_le
            have hres := pvWinIn_split_cut G hlm hmh hhi hknown hB20 hU_any_win t htlo hthi
            have hbound : eBU + max (20 * e / L) (20 * e / L) ≤ 32 * e / L := by
              rw [max_self]
              have hsum_div := div_add_div_le_add_div (8 * e) (20 * e) L
              have h28 : (8 * e + 20 * e) / L ≤ 32 * e / L := Nat.div_le_div_right (by omega)
              omega
            exact hres.mono_R hbound
          · -- **Case 2 (Large cut):** strip prefix via `pvWinIn_strip_prefix`.
            have hbig : 8 * e / L < eBU := by omega
            by_cases hUs : eU < 2 ^ (L - 3)
            · -- **Subcase 2a (`eU < 2 ^ (L - 3)`):** `9 * e / L + 2 + 20 * e / L ≤ 32 * e / L`.
              have hB20 : ∀ w, lo ≤ w → w < mid → PVWinIn G lo mid K w (20 * e / L) :=
                fun w hw1 hw2 => (hB_win w hw1 hw2).mono_R hRB_le
              have hres :=
                pvWinIn_strip_prefix hdeg hlm hmh hknown hB20 (hU_small_win hUs) t htlo hthi
              have hbound : 9 * e / L + 2 + 20 * e / L ≤ 32 * e / L := by
                have hsum_div := div_add_div_le_add_div (9 * e) (20 * e) L
                have h2 : 2 ≤ 3 * e / L := by
                  rw [Nat.le_div_iff_mul_le (by omega)]
                  have hsq := sq_lt_two_pow L (by omega)
                  nlinarith
                have hsum2 := div_add_div_le_add_div (9 * e + 20 * e) (3 * e) L
                have heq32 : 9 * e + 20 * e + 3 * e = 32 * e := by ring
                rw [heq32] at hsum2
                omega
              exact hres.mono_R hbound
            · -- **Subcase 2b (`eU ≥ 2 ^ (L - 3)`):** apply `case2b_strip_bound`.
              have hUge : 2 ^ (L - 3) ≤ eU := by omega
              have hUge2 : ¬ eU < 2 := by
                have : 2 ^ 14 ≤ 2 ^ (L - 3) := Nat.pow_le_pow_right (by decide) (by omega)
                omega
              have hres := pvWinIn_strip_prefix hdeg hlm hmh hknown hB_win hU_win t htlo hthi
              have hbound : pvEdgeBudget eU + 2 + pvEdgeBudget eB ≤ 32 * e / L := by
                simp only [pvEdgeBudget, hB_ge2, hUge2, ↓reduceIte]
                have hc2b := case2b_strip_bound hL17 he_pow hpart hbig hB_ge_pow hUge
                omega
              exact hres.mono_R hbound

/-- **Paterson–Valiant `O(C / log C)` pebble-game theorem (main combinatorial engine):**
every fan-in-2 index DAG `G` with `C = G.size ≥ 4` gates admits a winning strategy in the
Paterson–Valiant two-player pebble game from any gate `target < C` in at most
`75 * C / Nat.log 2 C` rounds. -/
theorem pv76_pebble_game_size_div_log (G : IdxDAG) (hdeg : ∀ v, (G.preds v).length ≤ 2)
    (hC : 4 ≤ G.size) (target : Nat) (ht : target < G.size) :
    PVWin G ∅ target (75 * G.size / Nat.log 2 G.size) := by
  set C := G.size
  set e := (intEdges G ∅ 0 C).card
  have he_le : e ≤ 2 * C := by
    have hsub : intEdges G ∅ 0 C ⊆ G.edges := Finset.filter_subset _ _
    exact le_trans (Finset.card_le_card hsub) (G.card_edges_le 2 hdeg)
  have hwin_e : PVWin G ∅ target (pvEdgeBudget e) :=
    pvWinIn_edge_div_log G hdeg e 0 C ∅ (Nat.zero_le C) (le_refl C) (fun _ h => by omega) rfl
      target (Nat.zero_le target) ht
  have htriv_e : PVWin G ∅ target e :=
    pvWinIn_of_intEdges_card G e 0 C ∅ (Nat.zero_le C) (le_refl C) (fun _ h => by omega)
      (le_refl e) target (Nat.zero_le target) ht
  set k := Nat.log 2 C
  have hk2 : 2 ≤ k := by
    have := Nat.log_mono_right (b := 2) hC
    have h4 : Nat.log 2 4 = 2 := by decide
    omega
  by_cases hk16 : k ≤ 16
  · -- Small `k ≤ 16`: `e ≤ 2 * C ≤ 75 * C / 16 ≤ 75 * C / k`.
    apply htriv_e.mono_R
    rw [Nat.le_div_iff_mul_le (by omega)]
    nlinarith
  · -- Large `k ≥ 17`: split on `e < 2 ^ (k / 2)`, `2 ^ (k / 2) ≤ e < 2 ^ (k - 2)`, `e ≥ 2 ^ (k - 2)`.
    have hk17 : 17 ≤ k := by omega
    have hC_pow : 2 ^ k ≤ C := Nat.pow_log_le_self 2 (by omega)
    by_cases he_tiny : e < 2 ^ (k / 2)
    · have hle1 : e ≤ C / k := small_x_le_div_log hk17 hC_pow he_tiny
      have hle75 : C / k ≤ 75 * C / k := Nat.div_le_div_right (by omega)
      exact htriv_e.mono_R (le_trans hle1 hle75)
    · by_cases he_mid : e < 2 ^ (k - 3)
      · have hge2 : ¬ e < 2 := by
          have : 2 ^ 8 ≤ 2 ^ (k / 2) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        apply hwin_e.mono_R
        simp only [pvEdgeBudget, hge2, ↓reduceIte]
        have h9 := mid_x_bound hk17 hC_pow (by omega) he_mid
        exact le_trans h9 (Nat.div_le_div_right (by omega))
      · have he_ge : 2 ^ (k - 3) ≤ e := by omega
        have hge2 : ¬ e < 2 := by
          have : 2 ^ 14 ≤ 2 ^ (k - 3) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        apply hwin_e.mono_R
        simp only [pvEdgeBudget, hge2, ↓reduceIte]
        have hlog_e : k - 3 ≤ Nat.log 2 e := nat_log2_ge_of_pow_le he_ge
        have hstep1 : 32 * e / Nat.log 2 e ≤ 64 * C / (k - 3) := by
          refine le_trans (Nat.div_le_div_left hlog_e (by omega)) ?_
          exact Nat.div_le_div_right (by omega)
        --Wait: for `k ≥ 17`, `64 * 17 = 1088` while `75 * 14 = 1050`; split at `k - 2`!
        by_cases he_hi : 2 ^ (k - 2) ≤ e
        · have hlog_e2 : k - 2 ≤ Nat.log 2 e := nat_log2_ge_of_pow_le he_hi
          have hs1 : 32 * e / Nat.log 2 e ≤ 64 * C / (k - 2) :=
            le_trans (Nat.div_le_div_left hlog_e2 (by omega)) (Nat.div_le_div_right (by omega))
          have hs2 : 64 * C / (k - 2) ≤ 75 * C / k := by
            rw [Nat.le_div_iff_mul_le (by omega)]
            have hq := Nat.div_mul_le_self (64 * C) (k - 2)
            have hprod : (64 * C / (k - 2)) * k * (k - 2) ≤ 75 * C * (k - 2) := by
              calc (64 * C / (k - 2)) * k * (k - 2)
                  = ((64 * C / (k - 2)) * (k - 2)) * k := by ring
                _ ≤ (64 * C) * k := Nat.mul_le_mul_right k hq
                _ ≤ 75 * C * (k - 2) := by
                    have : 75 * (k - 2) + 150 = 75 * k := by omega
                    nlinarith
            exact Nat.le_of_mul_le_mul_right hprod (by omega)
          exact le_trans hs1 hs2
        · -- `2 ^ (k - 3) ≤ e < 2 ^ (k - 2) ≤ C / 4`: `32 * e ≤ 8 * C`, huge slack!
          have hpow2 : 4 * 2 ^ (k - 2) = 2 ^ k := by
            have : 2 ^ k = 2 ^ 2 * 2 ^ (k - 2) := by rw [← pow_add]; congr 1; omega
            omega
          have h4e : 4 * e ≤ C := by omega
          have hs1 : 32 * e / Nat.log 2 e ≤ 8 * C / (k - 3) :=
            le_trans (Nat.div_le_div_left hlog_e (by omega)) (Nat.div_le_div_right (by omega))
          have hs2 : 8 * C / (k - 3) ≤ 75 * C / k := by
            rw [Nat.le_div_iff_mul_le (by omega)]
            have hq := Nat.div_mul_le_self (8 * C) (k - 3)
            have hprod : (8 * C / (k - 3)) * k * (k - 3) ≤ 75 * C * (k - 3) := by
              calc (8 * C / (k - 3)) * k * (k - 3)
                  = ((8 * C / (k - 3)) * (k - 3)) * k := by ring
                _ ≤ (8 * C) * k := Nat.mul_le_mul_right k hq
                _ ≤ 75 * C * (k - 3) := by
                    have : 75 * (k - 3) + 225 = 75 * k := by omega
                    nlinarith
            exact Nat.le_of_mul_le_mul_right hprod (by omega)
          exact le_trans hs1 hs2

/-- Trivial linear round bound `PVWin G ∅ target (2 * G.size)` holding for ALL `G.size`
(including `G.size < 4`). -/
theorem pv76_pebble_game_linear_bound (G : IdxDAG) (hdeg : ∀ v, (G.preds v).length ≤ 2)
    (target : Nat) (ht : target < G.size) :
    PVWin G ∅ target (2 * G.size) := by
  have he_le : (intEdges G ∅ 0 G.size).card ≤ 2 * G.size :=
    le_trans (Finset.card_le_card (Finset.filter_subset _ _)) (G.card_edges_le 2 hdeg)
  exact pvWinIn_of_intEdges_card G (2 * G.size) 0 G.size ∅ (Nat.zero_le _) (le_refl _)
    (fun _ h => by omega) he_le target (Nat.zero_le _) ht

/-! ## Section 5: Bridge to Valiant's `msbDiff` cut-height depth reduction -/

/-- **Cut-height pebble-game upper bound:** if `(K, ht)` is a cut height of bound `D` on a
fan-in-2 index DAG `G`, then Pebbler wins `PVWin G K target (2 * D)` for every `target < G.size`. -/
theorem pvWin_of_cutHeight (G : IdxDAG) (hdeg : ∀ v, (G.preds v).length ≤ 2)
    (K : Finset Nat) (D : Nat) (ht : Nat → Nat) (hcut : IsCutHeight G K D ht) :
    ∀ h t, t < G.size → ht t ≤ h → PVWin G K t (2 * h) := by
  intro h
  induction h with
  | zero =>
      intro t htlt hht
      apply PVWinIn.win_now
      right
      intro u hu
      by_contra huK
      have := hcut.2 t htlt u hu huK
      omega
  | succ h ih =>
      intro t htlt hht
      by_cases htK : t ∈ K
      · exact PVWinIn.win_now (Or.inl htK)
      · classical
        let L : List Nat := (G.preds t).filter (fun u => decide (u ∉ K))
        have hLlen : L.length ≤ 2 := le_trans (List.length_filter_le _ _) (hdeg t)
        have hbatch : PVWin G K t (L.length + 2 * h) := by
          apply pvWinIn_batch L
          · intro u hu
            simp only [L, List.mem_filter, decide_eq_true_eq] at hu
            exact ⟨Nat.zero_le u, lt_trans (G.pred_lt t htlt u hu.1) htlt⟩
          · intro u hu
            simp only [L, List.mem_filter, decide_eq_true_eq] at hu
            have hlt_ht := hcut.2 t htlt u hu.1 hu.2
            exact ih u (lt_trans (G.pred_lt t htlt u hu.1) htlt) (by omega)
          · apply PVWinIn.win_now
            right
            intro u hu
            by_cases huK : u ∈ K
            · exact Finset.mem_union_left _ huK
            · apply Finset.mem_union_right
              rw [List.mem_toFinset]
              simp [L, hu, huK]
        exact hbatch.mono_R (by omega)

/-- Prefix cut-height upper bound: if `(K, ht)` is a cut height of bound `D` and `P` already
contains every cut vertex `< bound`, then every `w ≤ bound` (`w < G.size`) is winnable from
`P` in `≤ 2 * ht w` rounds. -/
theorem pvWin_of_cutHeight_below (G : IdxDAG) (hdeg : ∀ v, (G.preds v).length ≤ 2)
    (K P : Finset Nat) (D bound : Nat) (ht : Nat → Nat) (hcut : IsCutHeight G K D ht)
    (hsub : ∀ w, w < bound → w ∈ K → w ∈ P) :
    ∀ h w, w ≤ bound → w < G.size → ht w ≤ h → PVWin G P w (2 * h) := by
  intro h
  induction h with
  | zero =>
      intro w hw_le hwlt hhtw
      apply PVWinIn.win_now
      right
      intro u hu
      by_contra huP
      have huK : u ∉ K := fun hK =>
        huP (hsub u (lt_of_lt_of_le (G.pred_lt w hwlt u hu) hw_le) hK)
      have := hcut.2 w hwlt u hu huK
      omega
  | succ h ih =>
      intro w hw_le hwlt hhtw
      by_cases hwP : w ∈ P
      · exact PVWinIn.win_now (Or.inl hwP)
      · let Ls : List Nat := (G.preds w).filter (fun u => decide (u ∉ P))
        have hLslen : Ls.length ≤ 2 := le_trans (List.length_filter_le _ _) (hdeg w)
        have hbt : PVWin G P w (Ls.length + 2 * h) := by
          apply pvWinIn_batch Ls
          · intro u hu
            simp only [Ls, List.mem_filter, decide_eq_true_eq] at hu
            exact ⟨Nat.zero_le u, lt_trans (G.pred_lt w hwlt u hu.1) hwlt⟩
          · intro u hu
            simp only [Ls, List.mem_filter, decide_eq_true_eq] at hu
            have huw := G.pred_lt w hwlt u hu.1
            have huK : u ∉ K := fun hK =>
              hu.2 (hsub u (lt_of_lt_of_le huw hw_le) hK)
            have hlt_ht := hcut.2 w hwlt u hu.1 huK
            exact ih u (le_trans (le_of_lt huw) hw_le) (lt_trans huw hwlt) (by omega)
          · apply PVWinIn.win_now
            right
            intro u hu
            by_cases huP : u ∈ P
            · exact Finset.mem_union_left _ huP
            · apply Finset.mem_union_right
              rw [List.mem_toFinset]
              simp [Ls, hu, huP]
        exact hbt.mono_R (by omega)

/-- **One-shot Valiant `msbDiff` pebble-game bound:** combining
`BSIWGraphPebblingHardDAGCore.valiant_depth_reduction_fanin2` with `pvWin_of_cutHeight` yields
a winning strategy in `2 * s * G.size / (r - s + 1) + 2 * 2 ^ (r - s)` rounds for any
`G.size ≤ 2 ^ r` and `s ≤ r` (giving `O(C log log C / log C)` at optimal `s`, in contrast to
the genuine `O(C / log C)` bound of `pv76_pebble_game_size_div_log`). -/
theorem pv_valiant_one_shot_bound (G : IdxDAG) (hdeg : ∀ v, (G.preds v).length ≤ 2)
    (r s : Nat) (hN : G.size ≤ 2 ^ r) (hs : s ≤ r) (target : Nat) (ht : target < G.size) :
    PVWin G ∅ target (2 * s * G.size / (r - s + 1) + 2 * 2 ^ (r - s)) := by
  obtain ⟨K, htf, hKcard, hcut⟩ := valiant_depth_reduction_fanin2 G hdeg r hN s hs
  let K' : Finset Nat := K.filter (fun v => v < G.size)
  have hcut' : IsCutHeight G K' (2 ^ (r - s)) htf := by
    refine ⟨hcut.1, fun v hv u hu huK' => ?_⟩
    apply hcut.2 v hv u hu
    intro huK
    exact huK' (Finset.mem_filter.mpr ⟨huK, lt_trans (G.pred_lt v hv u hu) hv⟩)
  have hK'card : K'.card ≤ 2 * s * G.size / (r - s + 1) := by
    refine le_trans (Finset.card_filter_le K _) ?_
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hKcard
  let L : List Nat := K'.sort (· ≤ ·)
  have hLlen : L.length = K'.card := Finset.length_sort _
  have hLmem : ∀ v, v ∈ L ↔ v ∈ K' := fun v => Finset.mem_sort _
  have hLsorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort K' (· ≤ ·)
  have hpeel : ∀ (pref suf : List Nat),
      pref ++ suf = L →
      PVWin G pref.toFinset target (suf.length + 2 * 2 ^ (r - s)) := by
    intro pref suf
    induction suf generalizing pref with
    | nil =>
        intro hcat
        simp only [List.append_nil] at hcat
        have hEq : pref.toFinset = K' := by
          ext x; rw [List.mem_toFinset, hcat, hLmem]
        rw [hEq, List.length_nil, Nat.zero_add]
        exact pvWin_of_cutHeight G hdeg K' (2 ^ (r - s)) htf hcut' (2 ^ (r - s)) target ht
          (le_of_lt (hcut'.1 target))
    | cons v vs ih =>
        intro hcat
        simp only [List.length_cons, Nat.succ_add]
        have hvK' : v ∈ K' := by rw [← hLmem, ← hcat]; simp
        have hvlt : v < G.size := (Finset.mem_filter.mp hvK').2
        refine PVWinIn.step v (Nat.zero_le v) hvlt ?_ ?_
        · have hsub_v : ∀ w, w < v → w ∈ K' → w ∈ pref.toFinset := by
            intro w hwlt hwK'
            have hwL : w ∈ pref ++ v :: vs := hcat ▸ (hLmem w).mpr hwK'
            rw [List.mem_append] at hwL
            rcases hwL with hp | hsuf
            · exact List.mem_toFinset.mpr hp
            · exfalso
              have hsorted := hLsorted
              rw [← hcat, List.pairwise_append] at hsorted
              have hcons := hsorted.2.1
              rw [List.pairwise_cons] at hcons
              simp only [List.mem_cons] at hsuf
              have hle : v ≤ w := by
                rcases hsuf with hvw | hmem_vs
                · exact le_of_eq hvw.symm
                · exact hcons.1 w hmem_vs
              omega
          have hwin_v := pvWin_of_cutHeight_below G hdeg K' pref.toFinset (2 ^ (r - s)) v htf
            hcut' hsub_v (2 ^ (r - s)) v (le_refl v) hvlt (le_of_lt (hcut'.1 v))
          exact hwin_v.mono_R (by omega)
        · have hEq : insert v pref.toFinset = (pref ++ [v]).toFinset := by
            ext x; simp
          rw [hEq]
          exact ih (pref ++ [v]) (by simpa [List.append_assoc] using hcat)
  have hmain := hpeel [] L (by simp)
  simp only [List.toFinset_nil] at hmain
  rw [hLlen] at hmain
  exact hmain.mono_R (by omega)

end PV76BoundedFanInCircuitSimCore

end PNP
