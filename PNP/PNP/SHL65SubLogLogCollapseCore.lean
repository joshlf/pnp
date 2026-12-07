/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SHL65OfflineSpaceTMCore
import Mathlib.Computability.DFA
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Ring

/-!
# Stearns–Hartmanis–Lewis Sublogarithmic Space Collapse (`DSPACE(o(log log n)) = REG`)

This module proves the sublogarithmic space collapse theorem of R. E. Stearns, J. Hartmanis,
and P. M. Lewis II, *Hierarchies of memory limited computations*, 6th Annual Symposium on
Switching Circuit Theory and Logical Design (SWCT / FOCS 1965), pp. 179–190,
`doi:10.1109/focs.1965.11`:

1. **Crossing-Sequence Length Bound (`no_repeat_cfg_up_to_first_visit`,
   `crossingSeqUpTo_length_le`):**
   Up to the first step `T*` where an `OfflineSpaceTM` visits work-tape cell `s`, no full
   configuration repeats, so every boundary crossing sequence has length at most
   `2 · |SurfaceCfg M s|`.
2. **Double-Exponential Shortest-Word Bound (`shl65_min_word_length_bound`,
   `shl65_max_space_growth_double_exp`):**
   Any shortest word `w` on which `M` reaches work-tape cell `s` satisfies
   `|w| ≤ 2 · (|C_s| + 1)^{2 |C_s|} ≤ 2^{2^{B_M · (s + 1)}}` via pigeonhole on crossing sequences
   strictly to one side of the input head at `T*` and `shl65_crossing_glue`.
3. **Sub-`log log n` Space Implies Constant Space (`shl65_o_loglog_implies_const_space`):**
   Any deterministic off-line Turing machine running within space `S(n) = o(log log n)` uses at
   most a constant number `s₀` of work-tape cells on every input.
4. **Constant-Space Collapse to Regular Languages (`shepherdsonDFA`,
   `shl65_const_space_is_regular`, `shl65_sub_loglog_space_eq_regular`):**
   Every constant-space halting `OfflineSpaceTM` is compiled via Shepherdson's crossing-table
   construction into an explicit finite-state `DFA`, yielding the exact class identity
   `DSPACE(o(log log n)) = REG`.
-/

set_option autoImplicit false

namespace PNP.SHL65SubLogLogCollapseCore

open PNP.SHL65OfflineSpaceTMCore

/-! ## Section 1: Non-Repeating Configurations and Crossing-Sequence Length Bound -/

/-- If `runCfg M w t₁ = runCfg M w t₂` with `t₁ < t₂`, then every step `t ≥ t₁` repeats a
configuration already visited strictly before `t₂`. -/
theorem runCfg_periodic_of_repeat {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ)
    (w : List α) {t₁ t₂ : ℕ} (hlt : t₁ < t₂) (heq : runCfg M w t₁ = runCfg M w t₂) :
    ∀ t : ℕ, ∃ r < t₂, runCfg M w t = runCfg M w r := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases hlt2 : t < t₂
    · exact ⟨t, hlt2, rfl⟩
    · have hsub_lt : t - (t₂ - t₁) < t := by omega
      obtain ⟨r, hr, hreq⟩ := ih (t - (t₂ - t₁)) hsub_lt
      refine ⟨r, hr, ?_⟩
      have hshift : ∀ k, runCfg M w (t₁ + k) = runCfg M w (t₂ + k) := by
        intro k
        rw [← stepCfg_iterate_runCfg, heq, stepCfg_iterate_runCfg]
      have h1 : t = t₂ + (t - t₂) := by omega
      have h2 : t - (t₂ - t₁) = t₁ + (t - t₂) := by omega
      rw [h1, ← hshift (t - t₂), ← h2, hreq]

/-- Up to the first step `T` where `workPos` hits `s`, all configurations `0..T` are pairwise
distinct. -/
theorem no_repeat_cfg_up_to_first_visit {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ)
    (w : List α) {s T : ℕ} (hprev : ∀ t < T, (runCfg M w t).workPos < s)
    (hhit : (runCfg M w T).workPos = s) {t₁ t₂ : ℕ} (h12 : t₁ < t₂) (h2T : t₂ ≤ T) :
    runCfg M w t₁ ≠ runCfg M w t₂ := by
  intro heq
  rcases Nat.eq_or_lt_of_le h2T with rfl | hltT
  · have hlt1 := hprev t₁ h12
    have hwp : (runCfg M w t₁).workPos = s := by rw [heq]; exact hhit
    omega
  · obtain ⟨r, hr, hreq⟩ := runCfg_periodic_of_repeat M w h12 heq T
    have hlt_r := hprev r (lt_trans hr hltT)
    have hwp : (runCfg M w r).workPos = s := by rw [← hreq]; exact hhit
    omega

/-- At any boundary `i`, the crossing sequence up to the first step `T` reaching work-tape cell
`s` has length at most `2 · |SurfaceCfg M s|`. -/
theorem crossingSeqUpTo_length_le {α Q Γ : Type} [Fintype Q] [DecidableEq Q]
    [Fintype Γ] [DecidableEq Γ] (M : OfflineSpaceTM α Q Γ) (w : List α) (i : ℕ) {s T : ℕ}
    (hprev : ∀ t < T, (runCfg M w t).workPos < s) (hhit : (runCfg M w T).workPos = s) :
    (crossingSeqUpTo M s w i T).length ≤ 2 * Fintype.card (SurfaceCfg M s) := by
  set ts := crossingTimesUpTo M w i T with hts_def
  have hspec := crossingTimesUpTo_spec M w i T
  dsimp only at hspec
  rw [← hts_def] at hspec
  have hts_lt : ∀ m (hm : m < ts.length), ts[m] < T := fun m hm =>
    ((mem_crossingTimesUpTo M w i T ts[m]).1 (List.getElem_mem hm)).1
  have hts_mono : ∀ m₁ m₂ (h1 : m₁ < ts.length) (h2 : m₂ < ts.length),
      m₁ < m₂ → ts[m₁] < ts[m₂] := fun m₁ m₂ h1 h2 hlt =>
    List.pairwise_iff_getElem.1 (crossingTimesUpTo_pairwise_lt M w i T) m₁ m₂ h1 h2 hlt
  have hwp_le : ∀ t ≤ T, (runCfg M w t).workPos < s + 2 := by
    intro t ht
    rcases Nat.eq_or_lt_of_le ht with rfl | hlt
    · omega
    · have := hprev t hlt; omega
  have heven_inj : Function.Injective
      (fun r : Fin ((ts.length + 1) / 2) =>
        toSurfaceCfg M s (runCfg M w (ts[2 * r.1]'(by omega) + 1))) := by
    intro r₁ r₂ heq
    by_contra hne
    have hval_ne : r₁.1 ≠ r₂.1 := fun h => hne (Fin.ext h)
    have hcfg_eq : runCfg M w (ts[2 * r₁.1]'(by omega) + 1) =
        runCfg M w (ts[2 * r₂.1]'(by omega) + 1) := by
      have h1lt := hts_lt (2 * r₁.1) (by omega)
      have h2lt := hts_lt (2 * r₂.1) (by omega)
      have hf := surface_eq_fields M s
        (hwp_le _ (by omega))
        (fun k hk => runCfg_tape_blank_of_lt M w (fun t' ht' => hprev t' (by omega)) hk)
        (hwp_le _ (by omega))
        (fun k hk => runCfg_tape_blank_of_lt M w (fun t' ht' => hprev t' (by omega)) hk)
        heq
      have hip1 := ((hspec.2.1 (2 * r₁.1) (by omega)).1 (by omega)).2
      have hip2 := ((hspec.2.1 (2 * r₂.1) (by omega)).1 (by omega)).2
      cases hc1 : runCfg M w (ts[2 * r₁.1]'(by omega) + 1) with
      | mk s1 p1 w1 t1 =>
        cases hc2 : runCfg M w (ts[2 * r₂.1]'(by omega) + 1) with
        | mk s2 p2 w2 t2 =>
          rw [hc1] at hf hip1
          rw [hc2] at hf hip2
          dsimp only at hf hip1 hip2
          congr 1; exact hf.1; omega; exact hf.2.1; exact hf.2.2
    rcases lt_or_gt_of_ne hval_ne with hlt | hlt
    · have htlt := hts_mono (2 * r₁.1) (2 * r₂.1) (by omega) (by omega) (by omega)
      exact no_repeat_cfg_up_to_first_visit M w hprev hhit (by omega)
        (by have := hts_lt (2 * r₂.1) (by omega); omega) hcfg_eq
    · have htlt := hts_mono (2 * r₂.1) (2 * r₁.1) (by omega) (by omega) (by omega)
      exact no_repeat_cfg_up_to_first_visit M w hprev hhit (by omega)
        (by have := hts_lt (2 * r₁.1) (by omega); omega) hcfg_eq.symm
  have hodd_inj : Function.Injective
      (fun r : Fin (ts.length / 2) =>
        toSurfaceCfg M s (runCfg M w (ts[2 * r.1 + 1]'(by omega) + 1))) := by
    intro r₁ r₂ heq
    by_contra hne
    have hval_ne : r₁.1 ≠ r₂.1 := fun h => hne (Fin.ext h)
    have hcfg_eq : runCfg M w (ts[2 * r₁.1 + 1]'(by omega) + 1) =
        runCfg M w (ts[2 * r₂.1 + 1]'(by omega) + 1) := by
      have h1lt := hts_lt (2 * r₁.1 + 1) (by omega)
      have h2lt := hts_lt (2 * r₂.1 + 1) (by omega)
      have hf := surface_eq_fields M s
        (hwp_le _ (by omega))
        (fun k hk => runCfg_tape_blank_of_lt M w (fun t' ht' => hprev t' (by omega)) hk)
        (hwp_le _ (by omega))
        (fun k hk => runCfg_tape_blank_of_lt M w (fun t' ht' => hprev t' (by omega)) hk)
        heq
      have hip1 := ((hspec.2.1 (2 * r₁.1 + 1) (by omega)).2 (by omega)).2
      have hip2 := ((hspec.2.1 (2 * r₂.1 + 1) (by omega)).2 (by omega)).2
      cases hc1 : runCfg M w (ts[2 * r₁.1 + 1]'(by omega) + 1) with
      | mk s1 p1 w1 t1 =>
        cases hc2 : runCfg M w (ts[2 * r₂.1 + 1]'(by omega) + 1) with
        | mk s2 p2 w2 t2 =>
          rw [hc1] at hf hip1
          rw [hc2] at hf hip2
          dsimp only at hf hip1 hip2
          congr 1; exact hf.1; omega; exact hf.2.1; exact hf.2.2
    rcases lt_or_gt_of_ne hval_ne with hlt | hlt
    · have htlt := hts_mono (2 * r₁.1 + 1) (2 * r₂.1 + 1) (by omega) (by omega) (by omega)
      exact no_repeat_cfg_up_to_first_visit M w hprev hhit (by omega)
        (by have := hts_lt (2 * r₂.1 + 1) (by omega); omega) hcfg_eq
    · have htlt := hts_mono (2 * r₂.1 + 1) (2 * r₁.1 + 1) (by omega) (by omega) (by omega)
      exact no_repeat_cfg_up_to_first_visit M w hprev hhit (by omega)
        (by have := hts_lt (2 * r₁.1 + 1) (by omega); omega) hcfg_eq.symm
  have hce := Fintype.card_le_of_injective _ heven_inj
  have hco := Fintype.card_le_of_injective _ hodd_inj
  simp only [Fintype.card_fin] at hce hco
  simp only [crossingSeqUpTo, List.length_map, ← hts_def]
  omega

/-- Encodes a list of length at most `L` into `Fin L → Option β` via indexed lookup. -/
def encodeBoundedList {β : Type} (L : ℕ) (xs : List β) : Fin L → Option β :=
  fun k => xs[k.1]?

/-- `encodeBoundedList L` is injective on lists of length at most `L`. -/
theorem encodeBoundedList_inj {β : Type} {L : ℕ} {xs ys : List β}
    (hx : xs.length ≤ L) (hy : ys.length ≤ L)
    (heq : encodeBoundedList L xs = encodeBoundedList L ys) : xs = ys := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < L
  · exact congrFun heq ⟨k, hk⟩
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

/-! ## Section 2: Shortest-Word Double-Exponential Lower Bound -/

/-- **Stearns–Hartmanis–Lewis Shortest-Word Crossing-Sequence Bound:**
If `w` is a shortest input on which `M` reaches work-tape cell `s` (all strictly shorter inputs
stay within `s` work-tape cells), then
`|w| ≤ 2 · (|SurfaceCfg M s| + 1)^{2 · |SurfaceCfg M s|}`. -/
theorem shl65_min_word_length_bound {α Q Γ : Type} [Fintype Q] [DecidableEq Q]
    [Fintype Γ] [DecidableEq Γ] (M : OfflineSpaceTM α Q Γ) {s : ℕ} {w : List α}
    (hreach : ReachesCell M w s)
    (hmin : ∀ w' : List α, w'.length < w.length → UsesAtMostSpace M w' s) :
    let C := Fintype.card (SurfaceCfg M s)
    w.length ≤ 2 * (C + 1) ^ (2 * C) := by
  classical
  dsimp only
  set C := Fintype.card (SurfaceCfg M s) with hC_def
  set N := (C + 1) ^ (2 * C) with hN_def
  by_contra hgt
  push Not at hgt
  let T := Nat.find hreach
  have hhit : (runCfg M w T).workPos = s := Nat.find_spec hreach
  have hprev : ∀ t < T, (runCfg M w t).workPos < s := by
    intro t ht
    by_contra hge
    push Not at hge
    obtain ⟨t', ht', heq⟩ := exists_workPos_eq_of_le M w hge
    exact Nat.find_min hreach (lt_of_le_of_lt ht' ht) heq
  have hlen_cs : ∀ i, (crossingSeqUpTo M s w i T).length ≤ 2 * C := fun i =>
    crossingSeqUpTo_length_le M w i hprev hhit
  have hcard_cod : Fintype.card (Fin (2 * C) → Option (SurfaceCfg M s)) = N := by
    simp [Fintype.card_option, Fintype.card_fin, hC_def, hN_def]
  set p := (runCfg M w T).inPos with hp_def
  -- Helper: given `i < j ≤ w.length` with equal crossing sequences and `p ≤ i ∨ j + 1 ≤ p`,
  -- excising `w[i..j)` produces a strictly shorter word reaching cell `s`.
  have hcut : ∀ i j, i < j → j ≤ w.length → (p ≤ i ∨ j + 1 ≤ p) →
      crossingSeqUpTo M s w i T = crossingSeqUpTo M s w j T → False := by
    intro i j hij hjw hside hcs
    let u := w.take i
    let v := (w.drop i).take (j - i)
    let z := w.drop j
    have hu_len : u.length = i := List.length_take_of_le (by omega)
    have huv_eq : u ++ v = w.take j := by
      have htake : w.take j = w.take i ++ (w.drop i).take (j - i) := by
        rw [← List.take_add (l := w) (i := i) (j := j - i), show i + (j - i) = j by omega]
      exact htake.symm
    have huv_len : (u ++ v).length = j := by
      rw [huv_eq]; exact List.length_take_of_le hjw
    have hw1 : u ++ (v ++ z) = w := by
      rw [← List.append_assoc, huv_eq, List.take_append_drop]
    have hw2 : (u ++ v) ++ z = w := by
      rw [huv_eq, List.take_append_drop]
    have hsp1 : ∀ t < T, (runCfg M (u ++ (v ++ z)) t).workPos < s := by
      rw [hw1]; exact hprev
    have hsp2 : ∀ t < T, (runCfg M ((u ++ v) ++ z) t).workPos < s := by
      rw [hw2]; exact hprev
    have hcs' : crossingSeqUpTo M s (u ++ (v ++ z)) u.length T =
        crossingSeqUpTo M s ((u ++ v) ++ z) (u ++ v).length T := by
      rw [hw1, hw2, hu_len, huv_len]; exact hcs
    obtain ⟨T', _, hL, hR, _, _⟩ :=
      shl65_crossing_glue M s u (v ++ z) (u ++ v) z T T hsp1 hsp2 hcs'
    have hshort : (u ++ z).length < w.length := by
      simp only [u, z, List.length_append, List.length_take, List.length_drop]
      omega
    have hreach' : ReachesCell M (u ++ z) s := by
      rcases hside with hle | hge
      · have hin : (runCfg M (u ++ (v ++ z)) T).inPos ≤ u.length := by
          rw [hw1, hu_len]; exact hle
        obtain ⟨t', _, heq⟩ := hL T (le_refl T) hin
        refine ⟨t', ?_⟩
        rw [heq, hw1]; exact hhit
      · have hin : (u ++ v).length + 1 ≤ (runCfg M ((u ++ v) ++ z) T).inPos := by
          rw [hw2, huv_len]; exact hge
        obtain ⟨t', _, hsh⟩ := hR T (le_refl T) hin
        refine ⟨t', ?_⟩
        rw [hsh.2.1, hw2]; exact hhit
    exact not_usesAtMostSpace_of_reachesCell hreach' (hmin (u ++ z) hshort)
  by_cases hp_gt : N < p
  · -- At least `N + 1` boundaries lie strictly to the left of `p` (and `≤ w.length`)
    have hcard_lt : Fintype.card (Fin (2 * C) → Option (SurfaceCfg M s)) <
        Fintype.card (Fin (N + 1)) := by
      rw [hcard_cod, Fintype.card_fin]; omega
    obtain ⟨a, b, hne, hmap⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun r : Fin (N + 1) => encodeBoundedList (2 * C) (crossingSeqUpTo M s w r.1 T)) hcard_lt
    have hcs : crossingSeqUpTo M s w a.1 T = crossingSeqUpTo M s w b.1 T :=
      encodeBoundedList_inj (hlen_cs a.1) (hlen_cs b.1) hmap
    have hval_ne : a.1 ≠ b.1 := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hlt
    · exact hcut a.1 b.1 hlt (by omega) (Or.inr (by omega)) hcs
    · exact hcut b.1 a.1 hlt (by omega) (Or.inr (by omega)) hcs.symm
  · -- At least `N + 1` boundaries lie at or to the right of `p` (and `≤ w.length`)
    have hcard_lt : Fintype.card (Fin (2 * C) → Option (SurfaceCfg M s)) <
        Fintype.card (Fin (N + 1)) := by
      rw [hcard_cod, Fintype.card_fin]; omega
    obtain ⟨a, b, hne, hmap⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun r : Fin (N + 1) => encodeBoundedList (2 * C) (crossingSeqUpTo M s w (p + r.1) T))
      hcard_lt
    have hcs : crossingSeqUpTo M s w (p + a.1) T = crossingSeqUpTo M s w (p + b.1) T :=
      encodeBoundedList_inj (hlen_cs (p + a.1)) (hlen_cs (p + b.1)) hmap
    have hval_ne : a.1 ≠ b.1 := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hlt
    · exact hcut (p + a.1) (p + b.1) (by omega) (by omega) (Or.inl (by omega)) hcs
    · exact hcut (p + b.1) (p + a.1) (by omega) (by omega) (Or.inl (by omega)) hcs.symm

/-- Elementary inequality `n + 1 ≤ 2 ^ n` for all natural numbers `n`. -/
theorem succ_le_two_pow (n : ℕ) : n + 1 ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.pow_succ]; omega

/-- Explicit machine-dependent constant `B_M` for the double-exponential length upper bound. -/
def doubleExpConst {α Q Γ : Type} [Fintype Q] [Fintype Γ] (_M : OfflineSpaceTM α Q Γ) : ℕ :=
  4 * (Fintype.card Q + Fintype.card Γ + 4)

/-- `doubleExpConst M` is strictly positive. -/
theorem doubleExpConst_pos {α Q Γ : Type} [Fintype Q] [Fintype Γ] (M : OfflineSpaceTM α Q Γ) :
    0 < doubleExpConst M := by
  unfold doubleExpConst; omega

/-- **Double-Exponential Space-Growth Bound (`shl65_max_space_growth_double_exp`):**
Any shortest word `w` on which `M` reaches work-tape cell `s` has length at most
`2 ^ (2 ^ (doubleExpConst M * (s + 1)))`. -/
theorem shl65_max_space_growth_double_exp {α Q Γ : Type} [Fintype Q] [DecidableEq Q]
    [Fintype Γ] [DecidableEq Γ] (M : OfflineSpaceTM α Q Γ) {s : ℕ} {w : List α}
    (hreach : ReachesCell M w s)
    (hmin : ∀ w' : List α, w'.length < w.length → UsesAtMostSpace M w' s) :
    w.length ≤ 2 ^ (2 ^ (doubleExpConst M * (s + 1))) := by
  have h1 := shl65_min_word_length_bound M hreach hmin
  dsimp only at h1
  set C := Fintype.card (SurfaceCfg M s) with hC_def
  set A := Fintype.card Q + Fintype.card Γ + 2 with hA_def
  have hC_card : C = Fintype.card Q * (s + 2) * (Fintype.card Γ) ^ s := card_surfaceCfg M s
  have hQ : Fintype.card Q ≤ 2 ^ Fintype.card Q := le_trans (Nat.le_succ _) (succ_le_two_pow _)
  have hs2 : s + 2 ≤ 2 ^ (s + 1) := succ_le_two_pow (s + 1)
  have hG : Fintype.card Γ ≤ 2 ^ Fintype.card Γ := le_trans (Nat.le_succ _) (succ_le_two_pow _)
  have hGs : (Fintype.card Γ) ^ s ≤ 2 ^ (Fintype.card Γ * s) := by
    calc (Fintype.card Γ) ^ s ≤ (2 ^ Fintype.card Γ) ^ s := Nat.pow_le_pow_left hG s
      _ = 2 ^ (Fintype.card Γ * s) := (Nat.pow_mul 2 _ _).symm
  have hC_le_pow : C ≤ 2 ^ (Fintype.card Q + (s + 1) + Fintype.card Γ * s) := by
    calc C = Fintype.card Q * (s + 2) * (Fintype.card Γ) ^ s := hC_card
      _ ≤ 2 ^ Fintype.card Q * 2 ^ (s + 1) * 2 ^ (Fintype.card Γ * s) :=
        Nat.mul_le_mul (Nat.mul_le_mul hQ hs2) hGs
      _ = 2 ^ (Fintype.card Q + (s + 1) + Fintype.card Γ * s) := by
        rw [← Nat.pow_add, ← Nat.pow_add]
  have hexp_le : Fintype.card Q + (s + 1) + Fintype.card Γ * s + 1 ≤ A * (s + 1) := by
    have hmul : A * (s + 1) = Fintype.card Q * s + Fintype.card Q +
        Fintype.card Γ * s + Fintype.card Γ + 2 * s + 2 := by
      rw [hA_def]; ring
    omega
  have hC1_le : C + 1 ≤ 2 ^ (A * (s + 1)) := by
    have hpow_pos : 1 ≤ 2 ^ (Fintype.card Q + (s + 1) + Fintype.card Γ * s) := Nat.one_le_two_pow
    calc C + 1
        ≤ 2 ^ (Fintype.card Q + (s + 1) + Fintype.card Γ * s) +
            2 ^ (Fintype.card Q + (s + 1) + Fintype.card Γ * s) := Nat.add_le_add hC_le_pow hpow_pos
      _ = 2 ^ (Fintype.card Q + (s + 1) + Fintype.card Γ * s + 1) := by
          rw [Nat.pow_succ]; omega
      _ ≤ 2 ^ (A * (s + 1)) := Nat.pow_le_pow_right (by omega) hexp_le
  have hC_le : C ≤ 2 ^ (A * (s + 1)) := le_trans (Nat.le_succ C) hC1_le
  have hAs_le : A * (s + 1) ≤ 2 ^ (A * (s + 1)) := le_trans (Nat.le_succ _) (succ_le_two_pow _)
  have hinner : 2 * (C + 1) ^ (2 * C) ≤ 2 ^ (2 * C * (A * (s + 1)) + 1) := by
    calc 2 * (C + 1) ^ (2 * C)
        ≤ 2 * (2 ^ (A * (s + 1))) ^ (2 * C) :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hC1_le (2 * C))
      _ = 2 * 2 ^ (A * (s + 1) * (2 * C)) := by rw [← Nat.pow_mul]
      _ = 2 ^ (2 * C * (A * (s + 1)) + 1) := by
          rw [Nat.mul_comm (A * (s + 1)) (2 * C), Nat.pow_succ, Nat.mul_comm]
  have hexp2 : 2 * C * (A * (s + 1)) + 1 ≤ 2 ^ (doubleExpConst M * (s + 1)) := by
    have hprod : C * (A * (s + 1)) ≤ 2 ^ (2 * A * (s + 1)) := by
      calc C * (A * (s + 1))
          ≤ 2 ^ (A * (s + 1)) * 2 ^ (A * (s + 1)) := Nat.mul_le_mul hC_le hAs_le
        _ = 2 ^ (A * (s + 1) + A * (s + 1)) := (Nat.pow_add 2 _ _).symm
        _ = 2 ^ (2 * A * (s + 1)) := by congr 1; ring
    have hpow_ge1 : 1 ≤ 2 ^ (2 * A * (s + 1)) := Nat.one_le_two_pow
    have htop_le : 2 * A * (s + 1) + 2 ≤ doubleExpConst M * (s + 1) := by
      have h1' : doubleExpConst M = 4 * A + 8 := by unfold doubleExpConst; omega
      rw [h1']
      have hmul1 : (4 * A + 8) * (s + 1) = 4 * A * (s + 1) + 8 * (s + 1) := by ring
      have hmul2 : 2 * A * (s + 1) ≤ 4 * A * (s + 1) := Nat.mul_le_mul_right (s + 1) (by omega)
      omega
    calc 2 * C * (A * (s + 1)) + 1
        = 2 * (C * (A * (s + 1))) + 1 := by ring
      _ ≤ 2 * 2 ^ (2 * A * (s + 1)) + 2 ^ (2 * A * (s + 1)) :=
          Nat.add_le_add (Nat.mul_le_mul_left 2 hprod) hpow_ge1
      _ ≤ 4 * 2 ^ (2 * A * (s + 1)) := by omega
      _ = 2 ^ (2 * A * (s + 1) + 2) := by
          rw [Nat.pow_succ, Nat.pow_succ]; ring
      _ ≤ 2 ^ (doubleExpConst M * (s + 1)) := Nat.pow_le_pow_right (by omega) htop_le
  exact le_trans h1 (le_trans hinner (Nat.pow_le_pow_right (by omega) hexp2))

/-! ## Section 3: Sub-`log log n` Space Implies Constant Space -/

/-- Asymptotic sub-`log log n` space predicate: for every constant `c > 0`, `2^{2^{c (S(n) + 1)}} < n`
for all sufficiently large `n`. -/
def SubLogLog (S : ℕ → ℕ) : Prop :=
  ∀ c : ℕ, 0 < c → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 2 ^ (2 ^ (c * (S n + 1))) < n

/-- Any function satisfying `∀ c > 0, ∃ N, ∀ n ≥ N, c * (S n + 1) < Nat.log 2 (Nat.log 2 n)`
satisfies `SubLogLog S`. -/
theorem subLogLog_of_natLog {S : ℕ → ℕ}
    (h : ∀ c : ℕ, 0 < c → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      c * (S n + 1) < Nat.log 2 (Nat.log 2 n)) : SubLogLog S := by
  intro c hc
  obtain ⟨N, hN⟩ := h c hc
  refine ⟨max N 4, fun n hn => ?_⟩
  have hlt := hN n (le_trans (le_max_left _ _) hn)
  have hn4 : 4 ≤ n := le_trans (le_max_right _ _) hn
  have hlog_pos : Nat.log 2 n ≠ 0 := by
    have : 2 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by omega) (by omega)).2 (by omega)
    omega
  have h1 : 2 ^ (c * (S n + 1) + 1) ≤ Nat.log 2 n :=
    (Nat.le_log_iff_pow_le (by omega) hlog_pos).1 (Nat.succ_le_of_lt hlt)
  have h2 : 2 ^ (c * (S n + 1)) < Nat.log 2 n := by
    have hlt2 : 2 ^ (c * (S n + 1)) < 2 ^ (c * (S n + 1) + 1) :=
      Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _)
    exact lt_of_lt_of_le hlt2 h1
  have h3 : 2 ^ (Nat.log 2 n) ≤ n := Nat.pow_log_le_self 2 (by omega)
  exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) h2) h3

/-- **Stearns–Hartmanis–Lewis Constant-Space Collapse (`shl65_o_loglog_implies_const_space`):**
If a deterministic off-line Turing machine `M` uses space at most `S(n)` on every input of length
`n` and `S(n) = o(log log n)`, then `M`'s work-tape usage is bounded by an absolute constant `s₀`
across all inputs. -/
theorem shl65_o_loglog_implies_const_space {α Q Γ : Type} [Fintype Q] [DecidableEq Q]
    [Fintype Γ] [DecidableEq Γ] (M : OfflineSpaceTM α Q Γ) {S : ℕ → ℕ}
    (hsub : SubLogLog S) (hsp : ∀ w : List α, UsesAtMostSpace M w (S w.length)) :
    ∃ s₀ : ℕ, ∀ w : List α, UsesAtMostSpace M w s₀ := by
  classical
  obtain ⟨N, hN⟩ := hsub (doubleExpConst M) (doubleExpConst_pos M)
  let M_N : ℕ := (Finset.range N).sup S
  let s₀ : ℕ := M_N + 1
  refine ⟨s₀, ?_⟩
  by_contra hnot
  push Not at hnot
  have hex_len : ∃ n : ℕ, ∃ w : List α, w.length = n ∧ ReachesCell M w s₀ := by
    obtain ⟨w, hw⟩ := hnot
    exact ⟨w.length, w, rfl, reachesCell_of_not_usesAtMostSpace hw⟩
  let nStar := Nat.find hex_len
  obtain ⟨wStar, hw_len, hreach⟩ := Nat.find_spec hex_len
  have hmin : ∀ w' : List α, w'.length < wStar.length → UsesAtMostSpace M w' s₀ := by
    intro w' hlt
    by_contra hu
    have hr := reachesCell_of_not_usesAtMostSpace hu
    exact Nat.find_min hex_len (show w'.length < nStar by omega) ⟨w', rfl, hr⟩
  -- `wStar` must have length at least `N` because `S n ≤ M_N < s₀` for `n < N`
  have hgeN : N ≤ wStar.length := by
    by_contra hltN
    push Not at hltN
    have hmem : wStar.length ∈ Finset.range N := Finset.mem_range.2 hltN
    have hle_sup : S wStar.length ≤ M_N := Finset.le_sup (f := S) hmem
    have hu : UsesAtMostSpace M wStar s₀ := usesAtMostSpace_mono (hsp wStar) (by omega)
    exact not_usesAtMostSpace_of_reachesCell hreach hu
  -- Since `wStar` reaches cell `s₀` while staying `< S wStar.length`, we have `s₀ < S wStar.length`
  have hs₀_lt : s₀ < S wStar.length := by
    obtain ⟨t, ht⟩ := hreach
    have hlt := hsp wStar t
    omega
  -- Compare double-exponential shortest-word bound against `SubLogLog`
  have hbound := shl65_max_space_growth_double_exp M hreach hmin
  have hmono : 2 ^ (2 ^ (doubleExpConst M * (s₀ + 1))) ≤
      2 ^ (2 ^ (doubleExpConst M * (S wStar.length + 1))) := by
    apply Nat.pow_le_pow_right (by omega)
    apply Nat.pow_le_pow_right (by omega)
    exact Nat.mul_le_mul_left _ (by omega)
  have hstrict := hN wStar.length hgeN
  omega

/-! ## Section 4: Shepherdson Crossing-Table Determinization (`Constant Space → REG`) -/

/-- Outcome of simulating a constant-space `OfflineSpaceTM` inside a prefix `⊢ u`:
halting accept, halting reject, loop/out-of-space sentinel, or exiting rightward in surface
configuration `c`. -/
inductive ShepOutcome (S : Type) : Type
  | acc
  | rej
  | loopOrOob
  | exit (c : S)
  deriving DecidableEq

/-- Equivalence packaging `ShepOutcome S` as `Fin 3 ⊕ S` for `Fintype`. -/
def shepOutcomeEquiv (S : Type) : ShepOutcome S ≃ Fin 3 ⊕ S where
  toFun
    | .acc => .inl 0
    | .rej => .inl 1
    | .loopOrOob => .inl 2
    | .exit c => .inr c
  invFun
    | .inl ⟨0, _⟩ => .acc
    | .inl ⟨1, _⟩ => .rej
    | .inl ⟨2, _⟩ => .loopOrOob
    | .inr c => .exit c
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨k, hk⟩ | c
    · match k, hk with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
    · rfl

instance instFintypeShepOutcome (S : Type) [Fintype S] : Fintype (ShepOutcome S) :=
  Fintype.ofEquiv _ (shepOutcomeEquiv S).symm

/-- Single-step outcome on a `SurfaceCfg M s₀` when reading one input symbol `sym`. -/
inductive SurfaceStepRes (S : Type) : Type
  | acc
  | rej
  | oob
  | left (c' : S)
  | stay (c' : S)
  | right (c' : S)

/-- Executes one bounded-space transition on a `SurfaceCfg M s₀` reading input symbol `sym`. -/
def stepSurfaceSym {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ) (s₀ : ℕ)
    (sym : InputSym α) (sc : SurfaceCfg M s₀) : SurfaceStepRes (SurfaceCfg M s₀) :=
  if sc.state = M.accept then .acc
  else if sc.state = M.reject then .rej
  else if hwp : sc.workPos.1 < s₀ then
    let res := M.step sc.state sym (sc.tape ⟨sc.workPos.1, hwp⟩)
    let wp' := moveWork sc.workPos.1 res.2.2.2
    if hwp' : wp' < s₀ then
      let sc' : SurfaceCfg M s₀ :=
        { state := res.1
          workPos := ⟨wp', by omega⟩
          tape := Function.update sc.tape ⟨sc.workPos.1, hwp⟩ res.2.2.1 }
      match res.2.1 with
      | .left => .left sc'
      | .stay => .stay sc'
      | .right => .right sc'
    else .oob
  else .oob

/-- Evaluates the outcome starting at a boundary cell reading `sym`, delegating `.left` moves to
the prefix reentry table `reenter` and clamping `.right` moves when `rightClamps = true`. -/
def evalAtSym {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ) (s₀ : ℕ)
    (reenter : SurfaceCfg M s₀ → ShepOutcome (SurfaceCfg M s₀))
    (sym : InputSym α) (rightClamps : Bool) :
    ℕ → SurfaceCfg M s₀ → ShepOutcome (SurfaceCfg M s₀)
  | 0, _ => .loopOrOob
  | fuel + 1, sc =>
      match stepSurfaceSym M s₀ sym sc with
      | .acc => .acc
      | .rej => .rej
      | .oob => .loopOrOob
      | .stay sc' => evalAtSym M s₀ reenter sym rightClamps fuel sc'
      | .right sc' =>
          if rightClamps then evalAtSym M s₀ reenter sym rightClamps fuel sc'
          else .exit sc'
      | .left sc' =>
          match reenter sc' with
          | .acc => .acc
          | .rej => .rej
          | .loopOrOob => .loopOrOob
          | .exit sc'' => evalAtSym M s₀ reenter sym rightClamps fuel sc''

/-- State space of Shepherdson's 1DFA for `M` at constant work-tape bound `s₀`: the pair
`(initOutcome, reentryTable)` over `SurfaceCfg M s₀`. -/
abbrev ShepherdsonState {α Q Γ : Type} (M : OfflineSpaceTM α Q Γ) (s₀ : ℕ) : Type :=
  ShepOutcome (SurfaceCfg M s₀) × (SurfaceCfg M s₀ → ShepOutcome (SurfaceCfg M s₀))

/-- Fuel budget `|SurfaceCfg M s₀| + 1`, strictly exceeding the maximum number of distinct
non-looping visits to a single input cell. -/
def shepFuel {α Q Γ : Type} [Fintype Q] [Fintype Γ] (M : OfflineSpaceTM α Q Γ) (s₀ : ℕ) : ℕ :=
  Fintype.card (SurfaceCfg M s₀) + 1

/-- Initial Shepherdson crossing table for the empty prefix `[]` (cell `0` holding `⊢`). -/
def shepStart {α Q Γ : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ]
    (M : OfflineSpaceTM α Q Γ) (s₀ : ℕ) : ShepherdsonState M s₀ :=
  let reenter₀ := evalAtSym M s₀ ShepOutcome.exit .leftEnd false (shepFuel M s₀)
  (reenter₀ (toSurfaceCfg M s₀ (initCfg M)), reenter₀)

/-- Shepherdson crossing-table transition upon reading the next input symbol `a : α`. -/
def shepStep {α Q Γ : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ]
    (M : OfflineSpaceTM α Q Γ) (s₀ : ℕ) (t : ShepherdsonState M s₀) (a : α) :
    ShepherdsonState M s₀ :=
  let reenter' := evalAtSym M s₀ t.2 (.sym a) false (shepFuel M s₀)
  let init' :=
    match t.1 with
    | .exit sc => reenter' sc
    | other => other
  (init', reenter')

/-- Final outcome after closing the input with the right endmarker `⊣`. -/
def shepClose {α Q Γ : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ]
    (M : OfflineSpaceTM α Q Γ) (s₀ : ℕ) (t : ShepherdsonState M s₀) :
    ShepOutcome (SurfaceCfg M s₀) :=
  match t.1 with
  | .exit sc => evalAtSym M s₀ t.2 .rightEnd true (shepFuel M s₀) sc
  | other => other

/-- Explicit finite-state `DFA` built via Shepherdson's crossing-table construction for a
constant-space `OfflineSpaceTM M` at space bound `s₀`. -/
def shepherdsonDFA {α Q Γ : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ]
    (M : OfflineSpaceTM α Q Γ) (s₀ : ℕ) : DFA α (ShepherdsonState M s₀) where
  step := shepStep M s₀
  start := shepStart M s₀
  accept := { t | shepClose M s₀ t = .acc }

/-- Exact semantic specification: starting from `cfg` inside prefix `⊢ u` (evaluated on word `u`,
which agrees with `u ++ z` on all positions `≤ u.length`), `M` reaches halting/exit outcome `out`
in `K` steps while staying within work space `< s₀` and inside `≤ u.length` before step `K`. -/
def PrefixReaches {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ) (s₀ : ℕ)
    (u : List α) (cfg : Cfg M) (K : ℕ) (out : ShepOutcome (SurfaceCfg M s₀)) : Prop :=
  (∀ r < K, ((stepCfg M u)^[r] cfg).inPos ≤ u.length ∧
    ¬ M.isHalting ((stepCfg M u)^[r] cfg).state ∧
    ((stepCfg M u)^[r] cfg).workPos < s₀) ∧
  ((stepCfg M u)^[K] cfg).workPos < s₀ ∧
  match out with
  | .acc => ((stepCfg M u)^[K] cfg).inPos ≤ u.length ∧ ((stepCfg M u)^[K] cfg).state = M.accept
  | .rej => ((stepCfg M u)^[K] cfg).inPos ≤ u.length ∧ ((stepCfg M u)^[K] cfg).state = M.reject
  | .exit sc => ((stepCfg M u)^[K] cfg).inPos = u.length + 1 ∧
      toSurfaceCfg M s₀ ((stepCfg M u)^[K] cfg) = sc
  | .loopOrOob => False

/-- Clean tape property: cells `≥ s₀` are `M.blank`. -/
def CleanTape {α Q Γ : Type} (M : OfflineSpaceTM α Q Γ) (s₀ : ℕ) (cfg : Cfg M) : Prop :=
  cfg.workPos < s₀ ∧ ∀ k ≥ s₀, cfg.tape k = M.blank

/-- `stepCfg` preserves `CleanTape` whenever the next `workPos` stays `< s₀`. -/
private lemma cleanTape_step {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ) (s₀ : ℕ)
    (w : List α) {cfg : Cfg M} (hc : CleanTape M s₀ cfg)
    (hnext : (stepCfg M w cfg).workPos < s₀) : CleanTape M s₀ (stepCfg M w cfg) := by
  refine ⟨hnext, fun k hk => ?_⟩
  unfold stepCfg
  split_ifs
  · exact hc.2 k hk
  · dsimp only
    have hne : k ≠ cfg.workPos := by have := hc.1; omega
    rw [Function.update_of_ne hne]
    exact hc.2 k hk

/-- Iterated `stepCfg` preserves `CleanTape` while `workPos < s₀`. -/
private lemma cleanTape_iterate {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ) (s₀ : ℕ)
    (w : List α) {cfg : Cfg M} (hc : CleanTape M s₀ cfg) (K : ℕ)
    (hwp : ∀ r ≤ K, ((stepCfg M w)^[r] cfg).workPos < s₀) :
    CleanTape M s₀ ((stepCfg M w)^[K] cfg) := by
  induction K with
  | zero => exact hc
  | succ K ih =>
    rw [Function.iterate_succ_apply']
    exact cleanTape_step M s₀ w (ih (fun r hr => hwp r (by omega)))
      (by rw [← Function.iterate_succ_apply' (stepCfg M w) K cfg]; exact hwp (K + 1) (le_refl _))

/-- Relates one step of `stepSurfaceSym` on `toSurfaceCfg M s₀ cfg` to `stepCfg M w cfg`. -/
private lemma stepSurfaceSym_eq_stepCfg {α Q Γ : Type} [DecidableEq Q]
    (M : OfflineSpaceTM α Q Γ) (s₀ : ℕ) (w : List α) {cfg : Cfg M}
    (hc : CleanTape M s₀ cfg) (hnext : (stepCfg M w cfg).workPos < s₀) :
    let sc := toSurfaceCfg M s₀ cfg
    let cfg' := stepCfg M w cfg
    let sym := inputSymAt w cfg.inPos
    (cfg.state = M.accept → stepSurfaceSym M s₀ sym sc = .acc) ∧
    (cfg.state = M.reject → stepSurfaceSym M s₀ sym sc = .rej) ∧
    (¬ M.isHalting cfg.state →
      let res := M.step cfg.state sym (cfg.tape cfg.workPos)
      match res.2.1 with
      | .left => stepSurfaceSym M s₀ sym sc = .left (toSurfaceCfg M s₀ cfg')
      | .stay => stepSurfaceSym M s₀ sym sc = .stay (toSurfaceCfg M s₀ cfg')
      | .right => stepSurfaceSym M s₀ sym sc = .right (toSurfaceCfg M s₀ cfg')) := by
  have hwp : cfg.workPos < s₀ := hc.1
  have hwp2 : cfg.workPos < s₀ + 2 := by omega
  have hsc_wp : (toSurfaceCfg M s₀ cfg).workPos.1 = cfg.workPos := by
    simp [toSurfaceCfg, hwp2]
  refine ⟨fun ha => by simp [stepSurfaceSym, toSurfaceCfg, ha],
    fun hr => by
      have hne : M.reject ≠ M.accept := M.accept_ne_reject.symm
      simp only [stepSurfaceSym, toSurfaceCfg, hr, hne, ↓reduceIte],
    fun hnh => ?_⟩
  have hne1 : cfg.state ≠ M.accept := fun h => hnh (Or.inl h)
  have hne2 : cfg.state ≠ M.reject := fun h => hnh (Or.inr h)
  have hstep_eq : stepCfg M w cfg =
      let res := M.step cfg.state (inputSymAt w cfg.inPos) (cfg.tape cfg.workPos)
      { state := res.1
        inPos := moveInput w.length cfg.inPos res.2.1
        workPos := moveWork cfg.workPos res.2.2.2
        tape := Function.update cfg.tape cfg.workPos res.2.2.1 } := by
    simp only [stepCfg, hnh, ↓reduceIte]
  have hwp' : moveWork cfg.workPos
      (M.step cfg.state (inputSymAt w cfg.inPos) (cfg.tape cfg.workPos)).2.2.2 < s₀ := by
    simpa [hstep_eq] using hnext
  have hwp'2 : moveWork cfg.workPos
      (M.step cfg.state (inputSymAt w cfg.inPos) (cfg.tape cfg.workPos)).2.2.2 < s₀ + 2 := by omega
  have hsc'_eq :
      let res := M.step cfg.state (inputSymAt w cfg.inPos) (cfg.tape cfg.workPos)
      ({ state := res.1
         workPos := ⟨moveWork cfg.workPos res.2.2.2, hwp'2⟩
         tape := Function.update (toSurfaceCfg M s₀ cfg).tape ⟨cfg.workPos, hwp⟩ res.2.2.1 } :
        SurfaceCfg M s₀) = toSurfaceCfg M s₀ (stepCfg M w cfg) := by
    rw [hstep_eq]
    dsimp only [toSurfaceCfg]
    simp only [hwp'2, ↓reduceDIte]
    congr 1
    funext k
    by_cases hk : k.1 = cfg.workPos
    · have hkeq : k = ⟨cfg.workPos, hwp⟩ := Fin.ext hk
      rw [hkeq, Function.update_self, Function.update_self]
    · have hkne : k ≠ ⟨cfg.workPos, hwp⟩ := fun h => hk (congrArg Fin.val h)
      rw [Function.update_of_ne hkne, Function.update_of_ne hk]
  dsimp only [stepSurfaceSym]
  simp only [toSurfaceCfg, hne1, hne2, ↓reduceIte, hwp2, ↓reduceDIte, hwp]
  have hwp'_cond : moveWork cfg.workPos
      (M.step cfg.state (inputSymAt w cfg.inPos) (cfg.tape cfg.workPos)).2.2.2 < s₀ := hwp'
  simp only [hwp'_cond, ↓reduceDIte]
  set res := M.step cfg.state (inputSymAt w cfg.inPos) (cfg.tape cfg.workPos)
  cases hd : res.2.1 with
  | left => exact congrArg SurfaceStepRes.left hsc'_eq
  | stay => exact congrArg SurfaceStepRes.stay hsc'_eq
  | right => exact congrArg SurfaceStepRes.right hsc'_eq

/-- No configuration repeats strictly before the end of a minimal `PrefixReaches` run. -/
private lemma prefixReaches_no_repeat {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ)
    (s₀ : ℕ) (u : List α) {cfg : Cfg M} {K : ℕ} {out : ShepOutcome (SurfaceCfg M s₀)}
    (hr : PrefixReaches M s₀ u cfg K out) {r₁ r₂ : ℕ} (h12 : r₁ < r₂) (h2K : r₂ ≤ K) :
    (stepCfg M u)^[r₁] cfg ≠ (stepCfg M u)^[r₂] cfg := by
  intro heq
  have hper : ∀ t : ℕ, ∃ r < r₂, (stepCfg M u)^[t] cfg = (stepCfg M u)^[r] cfg := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      by_cases hlt2 : t < r₂
      · exact ⟨t, hlt2, rfl⟩
      · obtain ⟨r, hrr, hreq⟩ := ih (t - (r₂ - r₁)) (by omega)
        refine ⟨r, hrr, ?_⟩
        have hshift : ∀ k, (stepCfg M u)^[r₁ + k] cfg = (stepCfg M u)^[r₂ + k] cfg := by
          intro k
          rw [Nat.add_comm r₁ k, Function.iterate_add_apply, heq,
            ← Function.iterate_add_apply, Nat.add_comm k r₂]
        have h1 : t = r₂ + (t - r₂) := by omega
        have h2 : t - (r₂ - r₁) = r₁ + (t - r₂) := by omega
        rw [h1, ← hshift (t - r₂), ← h2, hreq]
  -- At step `K`, `cfg_K` either halts or has `inPos = u.length + 1`, impossible for `< K`!
  obtain ⟨r, hrr, hKeq⟩ := hper K
  have hrltK : r < K := by
    rcases Nat.eq_or_lt_of_le h2K with rfl | hlt
    · exact hrr
    · exact lt_trans hrr hlt
  have hpre := hr.1 r hrltK
  have hend := hr.2.2
  rw [hKeq] at hend
  cases out with
  | acc => exact hpre.2.1 (Or.inl hend.2)
  | rej => exact hpre.2.1 (Or.inr hend.2)
  | exit _ => have := hend.1; omega
  | loopOrOob => exact hend

/-- Count of steps `r < K` at a fixed input position `pos` during a `PrefixReaches` run cannot
exceed `|SurfaceCfg M s₀|`. -/
private lemma prefixReaches_visits_le {α Q Γ : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ]
    (M : OfflineSpaceTM α Q Γ) (s₀ : ℕ) (u : List α) {cfg : Cfg M} (hc : CleanTape M s₀ cfg)
    {K : ℕ} {out : ShepOutcome (SurfaceCfg M s₀)} (hr : PrefixReaches M s₀ u cfg K out)
    (pos : ℕ) :
    ((Finset.range K).filter (fun r => ((stepCfg M u)^[r] cfg).inPos = pos)).card ≤
      Fintype.card (SurfaceCfg M s₀) := by
  classical
  set S := (Finset.range K).filter (fun r => ((stepCfg M u)^[r] cfg).inPos = pos)
  have hwp_all : ∀ r ≤ K, ((stepCfg M u)^[r] cfg).workPos < s₀ := fun r hle => by
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · exact hr.2.1
    · exact (hr.1 r hlt).2.2
  have hinj : Set.InjOn (fun r => toSurfaceCfg M s₀ ((stepCfg M u)^[r] cfg)) S := by
    intro r₁ hr₁ r₂ hr₂ heq
    simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
    by_contra hne
    have hc1 := cleanTape_iterate M s₀ u hc r₁ (fun t ht => hwp_all t (by omega))
    have hc2 := cleanTape_iterate M s₀ u hc r₂ (fun t ht => hwp_all t (by omega))
    have h1 := ofSurfaceCfg_toSurfaceCfg M s₀ (by have := hc1.1; omega) hc1.2
    have h2 := ofSurfaceCfg_toSurfaceCfg M s₀ (by have := hc2.1; omega) hc2.2
    have hcfgeq : (stepCfg M u)^[r₁] cfg = (stepCfg M u)^[r₂] cfg := by
      dsimp only at heq
      calc (stepCfg M u)^[r₁] cfg
          = ofSurfaceCfg M s₀ ((stepCfg M u)^[r₁] cfg).inPos
              (toSurfaceCfg M s₀ ((stepCfg M u)^[r₁] cfg)) := h1.symm
        _ = ofSurfaceCfg M s₀ pos (toSurfaceCfg M s₀ ((stepCfg M u)^[r₁] cfg)) := by rw [hr₁.2]
        _ = ofSurfaceCfg M s₀ pos (toSurfaceCfg M s₀ ((stepCfg M u)^[r₂] cfg)) := by rw [heq]
        _ = ofSurfaceCfg M s₀ ((stepCfg M u)^[r₂] cfg).inPos
              (toSurfaceCfg M s₀ ((stepCfg M u)^[r₂] cfg)) := by rw [hr₂.2]
        _ = (stepCfg M u)^[r₂] cfg := h2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact prefixReaches_no_repeat M s₀ u hr hlt (le_of_lt hr₂.1) hcfgeq
    · exact prefixReaches_no_repeat M s₀ u hr hlt (le_of_lt hr₁.1) hcfgeq.symm
  calc S.card = (S.image (fun r => toSurfaceCfg M s₀ ((stepCfg M u)^[r] cfg))).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ Finset.univ.card := Finset.card_le_univ _
    _ = Fintype.card (SurfaceCfg M s₀) := rfl

/-- Core inductive engine for `evalAtSym`: if `M` on `w` starting at `cfg` (at position `pos`)
reaches outcome `out` in `K` steps with `visits` visits to `pos` strictly before `K`, and
`reenter` correctly predicts every excursion into `< pos`, then `evalAtSym` with fuel `> visits`
returns `out`. -/
private lemma evalAtSym_correct {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ) (s₀ : ℕ)
    (w : List α) (pos : ℕ) (sym : InputSym α) (rightClamps : Bool)
    (reenter : SurfaceCfg M s₀ → ShepOutcome (SurfaceCfg M s₀))
    (hpos_le : pos ≤ w.length + 1)
    (hsym : inputSymAt w pos = sym)
    (hclamp : rightClamps = true ↔ pos = w.length + 1)
    (hreenter : ∀ (cfgL : Cfg M) (K' : ℕ) (out' : ShepOutcome (SurfaceCfg M s₀)),
      CleanTape M s₀ cfgL →
      ((pos = 0 ∧ cfgL.inPos = 0 ∧ out' = .exit (toSurfaceCfg M s₀ cfgL)) ∨
        (0 < pos ∧ cfgL.inPos = pos - 1 ∧
          (∀ r < K', ((stepCfg M w)^[r] cfgL).inPos < pos ∧
            ¬ M.isHalting ((stepCfg M w)^[r] cfgL).state ∧
            ((stepCfg M w)^[r] cfgL).workPos < s₀) ∧
          ((stepCfg M w)^[K'] cfgL).workPos < s₀ ∧
          match out' with
          | .acc => ((stepCfg M w)^[K'] cfgL).inPos < pos ∧
              ((stepCfg M w)^[K'] cfgL).state = M.accept
          | .rej => ((stepCfg M w)^[K'] cfgL).inPos < pos ∧
              ((stepCfg M w)^[K'] cfgL).state = M.reject
          | .exit sc => ((stepCfg M w)^[K'] cfgL).inPos = pos ∧
              toSurfaceCfg M s₀ ((stepCfg M w)^[K'] cfgL) = sc
          | .loopOrOob => False)) →
      reenter (toSurfaceCfg M s₀ cfgL) = out') :
    ∀ (K : ℕ) (fuel : ℕ) (cfg : Cfg M) (out : ShepOutcome (SurfaceCfg M s₀)),
      CleanTape M s₀ cfg →
      cfg.inPos = pos →
      ((Finset.range K).filter (fun r => ((stepCfg M w)^[r] cfg).inPos = pos)).card < fuel →
      (∀ r < K, ((stepCfg M w)^[r] cfg).inPos ≤ pos ∧
        ¬ M.isHalting ((stepCfg M w)^[r] cfg).state ∧
        ((stepCfg M w)^[r] cfg).workPos < s₀) →
      ((stepCfg M w)^[K] cfg).workPos < s₀ →
      (match out with
        | .acc => ((stepCfg M w)^[K] cfg).inPos ≤ pos ∧ ((stepCfg M w)^[K] cfg).state = M.accept
        | .rej => ((stepCfg M w)^[K] cfg).inPos ≤ pos ∧ ((stepCfg M w)^[K] cfg).state = M.reject
        | .exit sc => rightClamps = false ∧ ((stepCfg M w)^[K] cfg).inPos = pos + 1 ∧
            toSurfaceCfg M s₀ ((stepCfg M w)^[K] cfg) = sc
        | .loopOrOob => False) →
      evalAtSym M s₀ reenter sym rightClamps fuel (toSurfaceCfg M s₀ cfg) = out := by
  classical
  intro K
  induction K using Nat.strong_induction_on with
  | h K ih =>
    intro fuel cfg out hc hpos hfuel hpre hwpK hend
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases K with
      | zero =>
        simp only [Function.iterate_zero, id_eq] at hend hwpK
        have hstep := stepSurfaceSym_eq_stepCfg M s₀ w hc (by
          unfold stepCfg
          cases out with
          | acc => simp [OfflineSpaceTM.isHalting, hend.2, hwpK]
          | rej => simp [OfflineSpaceTM.isHalting, hend.2, hwpK]
          | exit _ => omega
          | loopOrOob => exact False.elim hend)
        rw [hpos, hsym] at hstep
        cases out with
        | acc => simp [evalAtSym, hstep.1 hend.2]
        | rej => simp [evalAtSym, hstep.2.1 hend.2]
        | exit _ => omega
        | loopOrOob => exact False.elim hend
      | succ K =>
        have hpre0 := hpre 0 (Nat.succ_pos K)
        simp only [Function.iterate_zero, id_eq] at hpre0
        have hwp1 : (stepCfg M w cfg).workPos < s₀ := by
          cases K with
          | zero => simpa using hwpK
          | succ K' => exact (hpre 1 (by omega)).2.2
        have hc1 : CleanTape M s₀ (stepCfg M w cfg) := cleanTape_step M s₀ w hc hwp1
        have hstep := stepSurfaceSym_eq_stepCfg M s₀ w hc hwp1
        rw [hpos, hsym] at hstep
        have hnh := hpre0.2.1
        have hstep_res := hstep.2.2 hnh
        have h0_mem : 0 ∈ (Finset.range (K + 1)).filter
            (fun r => ((stepCfg M w)^[r] cfg).inPos = pos) := by
          simp [hpos]
        have hvisits_drop : ∀ j ≤ K,
            ((Finset.range (K - j)).filter
              (fun r => ((stepCfg M w)^[r] ((stepCfg M w)^[j + 1] cfg)).inPos = pos)).card <
              fuel := by
          intro j hj
          let S_big := (Finset.range (K + 1)).filter (fun r => ((stepCfg M w)^[r] cfg).inPos = pos)
          let S_sub := (Finset.range (K - j)).filter
            (fun r => ((stepCfg M w)^[r] ((stepCfg M w)^[j + 1] cfg)).inPos = pos)
          have himg : S_sub.image (fun r => r + (j + 1)) ⊆ S_big.erase 0 := by
            intro x hx
            simp only [Finset.mem_image, S_sub, Finset.mem_filter, Finset.mem_range] at hx
            obtain ⟨r, ⟨hrlt, hrin⟩, rfl⟩ := hx
            simp only [Finset.mem_erase, S_big, Finset.mem_filter, Finset.mem_range]
            refine ⟨by omega, by omega, ?_⟩
            rw [Function.iterate_add_apply]
            exact hrin
          have hcard1 : S_sub.card ≤ (S_big.erase 0).card := by
            have hinj_add : Function.Injective (fun r : ℕ => r + (j + 1)) := by
              intro a b h; dsimp only at h; omega
            rw [← Finset.card_image_of_injective S_sub hinj_add]
            exact Finset.card_le_card himg
          have hcard2 : (S_big.erase 0).card + 1 = S_big.card :=
            Finset.card_erase_add_one h0_mem
          have hbig_lt : S_big.card < fuel + 1 := hfuel
          change S_sub.card < fuel
          omega
        set cfg1 := stepCfg M w cfg with hcfg1_def
        have hcfg1_in : cfg1.inPos = moveInput w.length pos
            (M.step cfg.state sym (cfg.tape cfg.workPos)).2.1 := by
          simp [hcfg1_def, stepCfg, hnh, hpos, hsym]
        dsimp only at hstep_res
        dsimp only [evalAtSym]
        cases hd : (M.step cfg.state sym (cfg.tape cfg.workPos)).2.1 with
        | stay =>
          rw [hd] at hstep_res hcfg1_in
          rw [hstep_res]
          have hin1 : cfg1.inPos = pos := by simpa [moveInput] using hcfg1_in
          exact ih K (Nat.lt_succ_self K) fuel cfg1 out hc1 hin1
            (by simpa [hcfg1_def] using hvisits_drop 0 (Nat.zero_le K))
            (fun r hr => by
              have := hpre (r + 1) (by omega)
              rwa [Function.iterate_succ_apply] at this)
            (by rwa [Function.iterate_succ_apply] at hwpK)
            (by
              cases out with
              | acc => simpa [Function.iterate_succ_apply] using hend
              | rej => simpa [Function.iterate_succ_apply] using hend
              | exit _ => simpa [Function.iterate_succ_apply] using hend
              | loopOrOob => exact hend)
        | right =>
          rw [hd] at hstep_res hcfg1_in
          rw [hstep_res]
          dsimp only
          cases hrc : rightClamps with
          | true =>
            simp only [↓reduceIte]
            have hpos_end : pos = w.length + 1 := hclamp.1 hrc
            have hin1 : cfg1.inPos = pos := by
              simp [moveInput, hpos_end] at hcfg1_in; omega
            rw [← hrc]
            exact ih K (Nat.lt_succ_self K) fuel cfg1 out hc1 hin1
              (by simpa [hcfg1_def] using hvisits_drop 0 (Nat.zero_le K))
              (fun r hr => by
                have := hpre (r + 1) (by omega)
                rwa [Function.iterate_succ_apply] at this)
              (by rwa [Function.iterate_succ_apply] at hwpK)
              (by
                cases out with
                | acc => simpa [Function.iterate_succ_apply] using hend
                | rej => simpa [Function.iterate_succ_apply] using hend
                | exit _ => simpa [Function.iterate_succ_apply] using hend
                | loopOrOob => exact hend)
          | false =>
            have hpos_ne : pos ≠ w.length + 1 := fun h => by
              have := hclamp.2 h; rw [hrc] at this; cases this
            have hin1 : cfg1.inPos = pos + 1 := by
              simp [moveInput] at hcfg1_in; omega
            have hK0 : K = 0 := by
              by_contra hKpos
              have h1 := (hpre 1 (by omega)).1
              rw [Function.iterate_one, ← hcfg1_def] at h1
              omega
            subst hK0
            simp only [Nat.zero_add, Function.iterate_one, ← hcfg1_def] at hend
            cases out with
            | acc => omega
            | rej => omega
            | loopOrOob => exact False.elim hend
            | exit sc =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact congrArg ShepOutcome.exit hend.2.2
        | left =>
          rw [hd] at hstep_res hcfg1_in
          rw [hstep_res]
          dsimp only
          by_cases hpos0 : pos = 0
          · have hin1 : cfg1.inPos = 0 := by
              simp [moveInput, hpos0] at hcfg1_in; omega
            have hre := hreenter cfg1 0 (.exit (toSurfaceCfg M s₀ cfg1)) hc1
              (Or.inl ⟨hpos0, hin1, rfl⟩)
            rw [hre]
            exact ih K (Nat.lt_succ_self K) fuel cfg1 out hc1 (by omega)
              (by simpa [hcfg1_def] using hvisits_drop 0 (Nat.zero_le K))
              (fun r hr => by
                have := hpre (r + 1) (by omega)
                rwa [Function.iterate_succ_apply] at this)
              (by rwa [Function.iterate_succ_apply] at hwpK)
              (by
                cases out with
                | acc => simpa [Function.iterate_succ_apply] using hend
                | rej => simpa [Function.iterate_succ_apply] using hend
                | exit _ => simpa [Function.iterate_succ_apply] using hend
                | loopOrOob => exact hend)
          · have hpos_gt : 0 < pos := Nat.pos_of_ne_zero hpos0
            have hin1 : cfg1.inPos = pos - 1 := by simpa [moveInput] using hcfg1_in
            by_cases hret : ∃ r ≤ K, ((stepCfg M w)^[r] cfg1).inPos = pos
            · let j := Nat.find hret
              have hj_spec := Nat.find_spec hret
              have hj_le : j ≤ K := hj_spec.1
              have hj_in : ((stepCfg M w)^[j] cfg1).inPos = pos := hj_spec.2
              have hj_pos : 0 < j := by
                by_contra hj0
                have hjeq : j = 0 := by omega
                rw [hjeq] at hj_in
                simp only [Function.iterate_zero, id_eq] at hj_in
                omega
              have hj_pre : ∀ r < j, ((stepCfg M w)^[r] cfg1).inPos < pos ∧
                  ¬ M.isHalting ((stepCfg M w)^[r] cfg1).state ∧
                  ((stepCfg M w)^[r] cfg1).workPos < s₀ := by
                intro r hr
                have hp := hpre (r + 1) (by omega)
                rw [Function.iterate_succ_apply, ← hcfg1_def] at hp
                have hne : ((stepCfg M w)^[r] cfg1).inPos ≠ pos := fun heq =>
                  Nat.find_min hret hr ⟨by omega, heq⟩
                exact ⟨by omega, hp.2.1, hp.2.2⟩
              have hj_wp : ((stepCfg M w)^[j] cfg1).workPos < s₀ := by
                rcases Nat.eq_or_lt_of_le hj_le with heq | hlt
                · rw [heq]; rwa [Function.iterate_succ_apply] at hwpK
                · have hp := hpre (j + 1) (by omega)
                  rw [Function.iterate_succ_apply] at hp
                  exact hp.2.2
              have hre := hreenter cfg1 j (.exit (toSurfaceCfg M s₀ ((stepCfg M w)^[j] cfg1))) hc1
                (Or.inr ⟨hpos_gt, hin1, hj_pre, hj_wp, hj_in, rfl⟩)
              rw [hre]
              have hcj : CleanTape M s₀ ((stepCfg M w)^[j] cfg1) :=
                cleanTape_iterate M s₀ w hc1 j (fun r hr => by
                  rcases Nat.eq_or_lt_of_le hr with rfl | hlt
                  · exact hj_wp
                  · exact (hj_pre r hlt).2.2)
              have hadd_eq : ∀ d, (stepCfg M w)^[d] ((stepCfg M w)^[j] cfg1) =
                  (stepCfg M w)^[j + 1 + d] cfg := by
                intro d
                rw [← Function.iterate_add_apply, hcfg1_def, ← Function.iterate_succ_apply,
                  show (d + j).succ = j + 1 + d by omega]
              have hK_eq : j + 1 + (K - j) = K + 1 := by omega
              exact ih (K - j) (by omega) fuel ((stepCfg M w)^[j] cfg1) out hcj hj_in
                (by
                  have hd := hvisits_drop j hj_le
                  rwa [Function.iterate_succ_apply] at hd)
                (fun r hr => by
                  rw [hadd_eq r]; exact hpre (j + 1 + r) (by omega))
                (by rw [hadd_eq (K - j), hK_eq]; exact hwpK)
                (by
                  cases out with
                  | acc => simpa [hadd_eq (K - j), hK_eq] using hend
                  | rej => simpa [hadd_eq (K - j), hK_eq] using hend
                  | exit _ => simpa [hadd_eq (K - j), hK_eq] using hend
                  | loopOrOob => exact hend)
            · push Not at hret
              have hall_lt : ∀ r < K, ((stepCfg M w)^[r] cfg1).inPos < pos ∧
                  ¬ M.isHalting ((stepCfg M w)^[r] cfg1).state ∧
                  ((stepCfg M w)^[r] cfg1).workPos < s₀ := by
                intro r hr
                have hp := hpre (r + 1) (by omega)
                rw [Function.iterate_succ_apply, ← hcfg1_def] at hp
                have hne := hret r (le_of_lt hr)
                exact ⟨by omega, hp.2.1, hp.2.2⟩
              have hK_in_lt : ((stepCfg M w)^[K] cfg1).inPos < pos := by
                have hne := hret K (le_refl K)
                cases K with
                | zero => simp [hin1]; omega
                | succ K' =>
                  have hprev_lt := (hall_lt K' (Nat.lt_succ_self K')).1
                  have hstep_up : ((stepCfg M w)^[K' + 1] cfg1).inPos ≤
                      ((stepCfg M w)^[K'] cfg1).inPos + 1 := by
                    rw [Function.iterate_succ_apply']
                    unfold stepCfg
                    split_ifs
                    · omega
                    · exact moveInput_le_succ _ _ _
                  omega
              have hK_wp : ((stepCfg M w)^[K] cfg1).workPos < s₀ := by
                rwa [Function.iterate_succ_apply] at hwpK
              have hend' : ((stepCfg M w)^[K] cfg1) = (stepCfg M w)^[K + 1] cfg := by
                rw [hcfg1_def, ← Function.iterate_succ_apply]
              cases out with
              | loopOrOob => exact False.elim hend
              | exit _ =>
                rw [← hend'] at hend; omega
              | acc =>
                rw [← hend'] at hend
                have hre := hreenter cfg1 K .acc hc1
                  (Or.inr ⟨hpos_gt, hin1, hall_lt, hK_wp, hK_in_lt, hend.2⟩)
                rw [hre]
              | rej =>
                rw [← hend'] at hend
                have hre := hreenter cfg1 K .rej hc1
                  (Or.inr ⟨hpos_gt, hin1, hall_lt, hK_wp, hK_in_lt, hend.2⟩)
                rw [hre]

/-- Prefix invariant of `(shepherdsonDFA M s₀).eval u`: both `initOut` and `reenter` match
every valid `PrefixReaches` run inside `⊢ u`. -/
private lemma shepherdson_prefix_correct {α Q Γ : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ]
    (M : OfflineSpaceTM α Q Γ) (s₀ : ℕ) (u : List α) :
    let t := (shepherdsonDFA M s₀).eval u
    (∀ K out, CleanTape M s₀ (initCfg M) → PrefixReaches M s₀ u (initCfg M) K out → t.1 = out) ∧
    (∀ sc K out, CleanTape M s₀ (ofSurfaceCfg M s₀ u.length sc) →
      PrefixReaches M s₀ u (ofSurfaceCfg M s₀ u.length sc) K out → t.2 sc = out) := by
  induction u using List.reverseRecOn with
  | nil =>
    have hreenter₀ : ∀ cfg K out, CleanTape M s₀ cfg → cfg.inPos = 0 →
        PrefixReaches M s₀ [] cfg K out →
        (shepStart M s₀).2 (toSurfaceCfg M s₀ cfg) = out := by
      intro cfg K out hc hpos hr
      have hvis := prefixReaches_visits_le M s₀ [] hc hr 0
      have hfuel : ((Finset.range K).filter (fun r => ((stepCfg M [])^[r] cfg).inPos = 0)).card <
          shepFuel M s₀ := by
        unfold shepFuel; omega
      exact evalAtSym_correct M s₀ [] 0 .leftEnd false ShepOutcome.exit (by simp)
        (by simp [inputSymAt]) (by simp)
        (fun cfgL _ out' _ hcase => by
          rcases hcase with ⟨_, _, rfl⟩ | ⟨hpos', _⟩
          · rfl
          · omega)
        K (shepFuel M s₀) cfg out hc hpos hfuel
        (fun r hlt => hr.1 r hlt) hr.2.1
        (by
          have hend := hr.2.2
          cases out with
          | acc => exact hend
          | rej => exact hend
          | exit sc => exact ⟨rfl, hend⟩
          | loopOrOob => exact hend)
    constructor
    · intro K out hc hr
      change (shepStart M s₀).2 (toSurfaceCfg M s₀ (initCfg M)) = out
      exact hreenter₀ (initCfg M) K out hc rfl hr
    · intro sc K out hc hr
      have hsc_eq : toSurfaceCfg M s₀ (ofSurfaceCfg M s₀ 0 sc) = sc := by
        cases sc with
        | mk st wp tp =>
          have hwp : wp.1 < s₀ := hc.1
          simp only [toSurfaceCfg, ofSurfaceCfg]
          have hwp2 : wp.1 < s₀ + 2 := by omega
          simp only [hwp2, ↓reduceDIte]
          congr 1
          funext k; simp [k.2]
      rw [← hsc_eq]
      exact hreenter₀ (ofSurfaceCfg M s₀ 0 sc) K out hc rfl hr
  | append_singleton u a ih =>
    obtain ⟨ih_init, ih_re⟩ := ih
    set t := (shepherdsonDFA M s₀).eval u with ht_def
    have heval : (shepherdsonDFA M s₀).eval (u ++ [a]) = shepStep M s₀ t a := by
      simp [DFA.eval, DFA.evalFrom_of_append, ht_def, shepherdsonDFA]
    rw [heval]
    have hreenter_next : ∀ cfg K out, CleanTape M s₀ cfg → cfg.inPos = u.length + 1 →
        PrefixReaches M s₀ (u ++ [a]) cfg K out →
        (shepStep M s₀ t a).2 (toSurfaceCfg M s₀ cfg) = out := by
      intro cfg K out hc hpos hr
      have hvis := prefixReaches_visits_le M s₀ (u ++ [a]) hc hr (u.length + 1)
      have hfuel : ((Finset.range K).filter
          (fun r => ((stepCfg M (u ++ [a]))^[r] cfg).inPos = u.length + 1)).card <
          shepFuel M s₀ := by
        unfold shepFuel; omega
      have hsym : inputSymAt (u ++ [a]) (u.length + 1) = .sym a := by
        simp [inputSymAt]
      exact evalAtSym_correct M s₀ (u ++ [a]) (u.length + 1) (.sym a) false t.2
        (by simp) hsym (by simp)
        (fun cfgL K' out' hcL hcase => by
          rcases hcase with ⟨h0, _⟩ | ⟨_, hcfgL_in, hpre', hwp', hend'⟩
          · omega
          · have hinL : cfgL.inPos = u.length := by omega
            have hlock : ∀ r ≤ K', (stepCfg M u)^[r] cfgL = (stepCfg M (u ++ [a]))^[r] cfgL := by
              intro r hrle
              have h1 := iterate_stepCfg_append_left M u [a] [] cfgL r (fun j hj => by
                have := (hpre' j (by omega)).1; omega)
              simpa using h1
            have hcfgL_eq : ofSurfaceCfg M s₀ u.length (toSurfaceCfg M s₀ cfgL) = cfgL := by
              rw [← hinL]
              exact ofSurfaceCfg_toSurfaceCfg M s₀ (by have := hcL.1; omega) hcL.2
            have hpr : PrefixReaches M s₀ u (ofSurfaceCfg M s₀ u.length (toSurfaceCfg M s₀ cfgL))
                K' out' := by
              rw [hcfgL_eq]
              refine ⟨fun r hr => ?_, ?_, ?_⟩
              · rw [hlock r (le_of_lt hr)]
                have := hpre' r hr
                exact ⟨by omega, this.2.1, this.2.2⟩
              · rw [hlock K' (le_refl K')]; exact hwp'
              · rw [hlock K' (le_refl K')]
                cases out' with
                | acc => exact ⟨by omega, hend'.2⟩
                | rej => exact ⟨by omega, hend'.2⟩
                | exit sc => exact hend'
                | loopOrOob => exact hend'
            exact ih_re (toSurfaceCfg M s₀ cfgL) K' out' (by rwa [hcfgL_eq]) hpr)
        K (shepFuel M s₀) cfg out hc hpos hfuel
        (fun r hlt => by
          have := hr.1 r hlt
          exact ⟨by simpa using this.1, this.2.1, this.2.2⟩)
        hr.2.1
        (by
          have hend := hr.2.2
          cases out with
          | acc => exact ⟨by simpa using hend.1, hend.2⟩
          | rej => exact ⟨by simpa using hend.1, hend.2⟩
          | exit sc => exact ⟨rfl, by simpa using hend.1, hend.2⟩
          | loopOrOob => exact hend)
    constructor
    · -- `initOut` on `u ++ [a]`
      intro K out hc0 hr
      -- Does the run from `initCfg M` ever cross into `u.length + 1` during `0..K`?
      by_cases hcross : ∃ r ≤ K, ((stepCfg M (u ++ [a]))^[r] (initCfg M)).inPos = u.length + 1
      · let j := Nat.find hcross
        have hj_le : j ≤ K := (Nat.find_spec hcross).1
        have hj_in : ((stepCfg M (u ++ [a]))^[j] (initCfg M)).inPos = u.length + 1 :=
          (Nat.find_spec hcross).2
        have hlock : ∀ r ≤ j, (stepCfg M u)^[r] (initCfg M) =
            (stepCfg M (u ++ [a]))^[r] (initCfg M) := by
          intro r hrle
          have h1 := iterate_stepCfg_append_left M u [a] [] (initCfg M) r (fun k hk => by
            have hk_lt : k < j := lt_of_lt_of_le hk hrle
            have hle := (hr.1 k (by omega)).1
            have hne : ((stepCfg M (u ++ [a]))^[k] (initCfg M)).inPos ≠ u.length + 1 := fun h =>
              Nat.find_min hcross hk_lt ⟨by omega, h⟩
            simp only [List.length_append, List.length_singleton] at hle
            omega)
          simpa using h1
        have hj_wp : ((stepCfg M (u ++ [a]))^[j] (initCfg M)).workPos < s₀ := by
          rcases Nat.eq_or_lt_of_le hj_le with heq | hlt
          · rw [heq]; exact hr.2.1
          · exact (hr.1 j hlt).2.2
        have hpr_u : PrefixReaches M s₀ u (initCfg M) j
            (.exit (toSurfaceCfg M s₀ ((stepCfg M (u ++ [a]))^[j] (initCfg M)))) := by
          refine ⟨fun r hlt => ?_, ?_, ?_, ?_⟩
          · rw [hlock r (le_of_lt hlt)]
            have h1 := hr.1 r (by omega)
            have hne : ((stepCfg M (u ++ [a]))^[r] (initCfg M)).inPos ≠ u.length + 1 := fun h =>
              Nat.find_min hcross hlt ⟨by omega, h⟩
            simp only [List.length_append, List.length_singleton] at h1
            exact ⟨by omega, h1.2.1, h1.2.2⟩
          · rw [hlock j (le_refl j)]; exact hj_wp
          · rw [hlock j (le_refl j)]; exact hj_in
          · rw [hlock j (le_refl j)]
        have ht1 : t.1 = .exit (toSurfaceCfg M s₀ ((stepCfg M (u ++ [a]))^[j] (initCfg M))) :=
          ih_init j _ hc0 hpr_u
        have hcj : CleanTape M s₀ ((stepCfg M (u ++ [a]))^[j] (initCfg M)) :=
          cleanTape_iterate M s₀ (u ++ [a]) hc0 j (fun r hle => by
            rcases Nat.eq_or_lt_of_le hle with rfl | hlt
            · exact hj_wp
            · exact (hr.1 r (by omega)).2.2)
        have hpr_tail : PrefixReaches M s₀ (u ++ [a]) ((stepCfg M (u ++ [a]))^[j] (initCfg M))
            (K - j) out := by
          have hiter : ∀ d, (stepCfg M (u ++ [a]))^[d] ((stepCfg M (u ++ [a]))^[j] (initCfg M)) =
              (stepCfg M (u ++ [a]))^[j + d] (initCfg M) := fun d => by
            rw [← Function.iterate_add_apply, Nat.add_comm]
          refine ⟨fun r hlt => ?_, ?_, ?_⟩
          · rw [hiter r]; exact hr.1 (j + r) (by omega)
          · rw [hiter (K - j), show j + (K - j) = K by omega]; exact hr.2.1
          · rw [hiter (K - j), show j + (K - j) = K by omega]; exact hr.2.2
        have hstep_val := hreenter_next ((stepCfg M (u ++ [a]))^[j] (initCfg M)) (K - j) out
          hcj hj_in hpr_tail
        simp only [shepStep, ht1]
        exact hstep_val
      · push Not at hcross
        have hlock : ∀ r ≤ K, (stepCfg M u)^[r] (initCfg M) =
            (stepCfg M (u ++ [a]))^[r] (initCfg M) := by
          intro r hrle
          have h1 := iterate_stepCfg_append_left M u [a] [] (initCfg M) r (fun k hk => by
            have hle := (hr.1 k (by omega)).1
            have hne := hcross k (by omega)
            simp only [List.length_append, List.length_singleton] at hle
            omega)
          simpa using h1
        have hK_le : ((stepCfg M (u ++ [a]))^[K] (initCfg M)).inPos ≤ u.length := by
          have hne := hcross K (le_refl K)
          cases K with
          | zero => simp [initCfg]
          | succ K' =>
            have hle := (hr.1 K' (Nat.lt_succ_self K')).1
            have hne' := hcross K' (by omega)
            simp only [List.length_append, List.length_singleton] at hle
            have hup : ((stepCfg M (u ++ [a]))^[K' + 1] (initCfg M)).inPos ≤
                ((stepCfg M (u ++ [a]))^[K'] (initCfg M)).inPos + 1 := by
              rw [Function.iterate_succ_apply']
              unfold stepCfg; split_ifs
              · omega
              · exact moveInput_le_succ _ _ _
            omega
        have hpr_u : PrefixReaches M s₀ u (initCfg M) K out := by
          refine ⟨fun r hlt => ?_, ?_, ?_⟩
          · rw [hlock r (le_of_lt hlt)]
            have h1 := hr.1 r hlt
            have hne := hcross r (le_of_lt hlt)
            simp only [List.length_append, List.length_singleton] at h1
            exact ⟨by omega, h1.2.1, h1.2.2⟩
          · rw [hlock K (le_refl K)]; exact hr.2.1
          · rw [hlock K (le_refl K)]
            cases out with
            | acc => exact ⟨hK_le, hr.2.2.2⟩
            | rej => exact ⟨hK_le, hr.2.2.2⟩
            | exit _ =>
              have := hr.2.2.1
              simp only [List.length_append, List.length_singleton] at this
              omega
            | loopOrOob => exact hr.2.2
        have ht1 : t.1 = out := ih_init K out hc0 hpr_u
        cases out with
        | acc => simp [shepStep, ht1]
        | rej => simp [shepStep, ht1]
        | exit _ =>
          have := hr.2.2.1
          simp only [List.length_append, List.length_singleton] at this
          omega
        | loopOrOob => exact False.elim hr.2.2
    · -- `reenter` on `u ++ [a]`
      intro sc K out hc hr
      have hsc_eq : toSurfaceCfg M s₀ (ofSurfaceCfg M s₀ (u ++ [a]).length sc) = sc := by
        cases sc with
        | mk st wp tp =>
          have hwp : wp.1 < s₀ := hc.1
          simp only [toSurfaceCfg, ofSurfaceCfg]
          have hwp2 : wp.1 < s₀ + 2 := by omega
          simp only [hwp2, ↓reduceDIte]
          congr 1
          funext k; simp [k.2]
      rw [← hsc_eq]
      exact hreenter_next (ofSurfaceCfg M s₀ (u ++ [a]).length sc) K out hc (by simp [ofSurfaceCfg]) hr

/-- **Shepherdson 1DFA Exact Equivalence (`shepherdsonDFA_accepts_iff`):**
If `M` halts and uses at most `s₀` work-tape cells on input `w`, then `shepherdsonDFA M s₀`
accepts `w` iff `M` accepts `w`. -/
theorem shepherdsonDFA_accepts_iff {α Q Γ : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ]
    (M : OfflineSpaceTM α Q Γ) (s₀ : ℕ) {w : List α}
    (hhalt : Halts M w) (hsp : UsesAtMostSpace M w s₀) :
    w ∈ (shepherdsonDFA M s₀).accepts ↔ Accepts M w := by
  classical
  have hs₀_pos : 0 < s₀ := by have := hsp 0; simp [initCfg] at this; omega
  have hc0 : CleanTape M s₀ (initCfg M) := ⟨hs₀_pos, fun _ _ => rfl⟩
  let K := Nat.find hhalt
  have hK_halt : M.isHalting (runCfg M w K).state := Nat.find_spec hhalt
  have hK_pre : ∀ r < K, ¬ M.isHalting (runCfg M w r).state := fun r hr => Nat.find_min hhalt hr
  have hrun_eq : ∀ r, (stepCfg M w)^[r] (initCfg M) = runCfg M w r := fun r => by
    simpa using stepCfg_iterate_runCfg M w 0 r
  set out : ShepOutcome (SurfaceCfg M s₀) :=
    if (runCfg M w K).state = M.accept then .acc else .rej with hout_def
  obtain ⟨hpref_init, hpref_re⟩ := shepherdson_prefix_correct M s₀ w
  set t := (shepherdsonDFA M s₀).eval w with ht_def
  have hclose : shepClose M s₀ t = out := by
    by_cases hcross : ∃ r ≤ K, (runCfg M w r).inPos = w.length + 1
    · let j := Nat.find hcross
      have hj_le : j ≤ K := (Nat.find_spec hcross).1
      have hj_in : (runCfg M w j).inPos = w.length + 1 := (Nat.find_spec hcross).2
      have hpr_w : PrefixReaches M s₀ w (initCfg M) j
          (.exit (toSurfaceCfg M s₀ (runCfg M w j))) := by
        refine ⟨fun r hlt => ?_, ?_, ?_, ?_⟩
        · rw [hrun_eq r]
          have hle := runCfg_inPos_le M w r
          have hne : (runCfg M w r).inPos ≠ w.length + 1 := fun h =>
            Nat.find_min hcross hlt ⟨by omega, h⟩
          exact ⟨by omega, hK_pre r (by omega), hsp r⟩
        · rw [hrun_eq j]; exact hsp j
        · rw [hrun_eq j]; exact hj_in
        · rw [hrun_eq j]
      have ht1 : t.1 = .exit (toSurfaceCfg M s₀ (runCfg M w j)) := hpref_init j _ hc0 hpr_w
      have hcj : CleanTape M s₀ (runCfg M w j) := by
        rw [← hrun_eq j]
        exact cleanTape_iterate M s₀ w hc0 j (fun r _ => by rw [hrun_eq r]; exact hsp r)
      -- Count of visits to `w.length + 1` strictly before `K - j` is at most `|SurfaceCfg M s₀|`
      have hvis : ((Finset.range (K - j)).filter
          (fun r => ((stepCfg M w)^[r] (runCfg M w j)).inPos = w.length + 1)).card ≤
          Fintype.card (SurfaceCfg M s₀) := by
        set S := (Finset.range (K - j)).filter
          (fun r => ((stepCfg M w)^[r] (runCfg M w j)).inPos = w.length + 1)
        have hinj : Set.InjOn (fun r => toSurfaceCfg M s₀ (runCfg M w (j + r))) S := by
          intro r₁ hr₁ r₂ hr₂ heq
          simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_range,
            stepCfg_iterate_runCfg] at hr₁ hr₂
          by_contra hne
          have hc1 : CleanTape M s₀ (runCfg M w (j + r₁)) := by
            rw [← hrun_eq]; exact cleanTape_iterate M s₀ w hc0 _ (fun t _ => by rw [hrun_eq]; exact hsp t)
          have hc2 : CleanTape M s₀ (runCfg M w (j + r₂)) := by
            rw [← hrun_eq]; exact cleanTape_iterate M s₀ w hc0 _ (fun t _ => by rw [hrun_eq]; exact hsp t)
          have h1 := ofSurfaceCfg_toSurfaceCfg M s₀ (by have := hc1.1; omega) hc1.2
          have h2 := ofSurfaceCfg_toSurfaceCfg M s₀ (by have := hc2.1; omega) hc2.2
          have hcfgeq : runCfg M w (j + r₁) = runCfg M w (j + r₂) := by
            dsimp only at heq
            calc runCfg M w (j + r₁)
                = ofSurfaceCfg M s₀ (runCfg M w (j + r₁)).inPos
                    (toSurfaceCfg M s₀ (runCfg M w (j + r₁))) := h1.symm
              _ = ofSurfaceCfg M s₀ (w.length + 1)
                    (toSurfaceCfg M s₀ (runCfg M w (j + r₁))) := by rw [hr₁.2]
              _ = ofSurfaceCfg M s₀ (w.length + 1)
                    (toSurfaceCfg M s₀ (runCfg M w (j + r₂))) := by rw [heq]
              _ = ofSurfaceCfg M s₀ (runCfg M w (j + r₂)).inPos
                    (toSurfaceCfg M s₀ (runCfg M w (j + r₂))) := by rw [hr₂.2]
              _ = runCfg M w (j + r₂) := h2
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · obtain ⟨r, hr_lt, hreq⟩ := runCfg_periodic_of_repeat M w (by omega) hcfgeq K
            exact hK_pre r (by omega) (by rw [← hreq]; exact hK_halt)
          · obtain ⟨r, hr_lt, hreq⟩ := runCfg_periodic_of_repeat M w (by omega) hcfgeq.symm K
            exact hK_pre r (by omega) (by rw [← hreq]; exact hK_halt)
        have hstep_eq : ∀ r ∈ S, toSurfaceCfg M s₀ ((stepCfg M w)^[r] (runCfg M w j)) =
            toSurfaceCfg M s₀ (runCfg M w (j + r)) := fun r _ => by rw [stepCfg_iterate_runCfg]
        calc S.card = (S.image (fun r => toSurfaceCfg M s₀ (runCfg M w (j + r)))).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ Finset.univ.card := Finset.card_le_univ _
          _ = Fintype.card (SurfaceCfg M s₀) := rfl
      have hfuel : ((Finset.range (K - j)).filter
          (fun r => ((stepCfg M w)^[r] (runCfg M w j)).inPos = w.length + 1)).card <
          shepFuel M s₀ := by
        unfold shepFuel; omega
      have hsym : inputSymAt w (w.length + 1) = .rightEnd := by
        unfold inputSymAt
        have h1 : w.length + 1 ≠ 0 := by omega
        have h2 : ¬ (w.length + 1 - 1 < w.length) := by omega
        simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
      have heval_end := evalAtSym_correct M s₀ w (w.length + 1) .rightEnd true t.2
        (le_refl _) hsym (by simp)
        (fun cfgL K' out' hcL hcase => by
          rcases hcase with ⟨h0, _⟩ | ⟨_, hcfgL_in, hpre', hwp', hend'⟩
          · omega
          · have hinL : cfgL.inPos = w.length := by omega
            have hcfgL_eq : ofSurfaceCfg M s₀ w.length (toSurfaceCfg M s₀ cfgL) = cfgL := by
              rw [← hinL]
              exact ofSurfaceCfg_toSurfaceCfg M s₀ (by have := hcL.1; omega) hcL.2
            have hpr : PrefixReaches M s₀ w (ofSurfaceCfg M s₀ w.length (toSurfaceCfg M s₀ cfgL))
                K' out' := by
              rw [hcfgL_eq]
              refine ⟨fun r hr => ?_, hwp', ?_⟩
              · have := hpre' r hr
                exact ⟨by omega, this.2.1, this.2.2⟩
              · cases out' with
                | acc => exact ⟨by omega, hend'.2⟩
                | rej => exact ⟨by omega, hend'.2⟩
                | exit sc => exact hend'
                | loopOrOob => exact hend'
            exact hpref_re (toSurfaceCfg M s₀ cfgL) K' out' (by rwa [hcfgL_eq]) hpr)
        (K - j) (shepFuel M s₀) (runCfg M w j) out hcj hj_in hfuel
        (fun r hlt => by
          rw [stepCfg_iterate_runCfg]
          exact ⟨runCfg_inPos_le M w (j + r), hK_pre (j + r) (by omega), hsp (j + r)⟩)
        (by rw [stepCfg_iterate_runCfg, show j + (K - j) = K by omega]; exact hsp K)
        (by
          rw [stepCfg_iterate_runCfg, show j + (K - j) = K by omega]
          by_cases ha : (runCfg M w K).state = M.accept
          · have hout_eq : out = .acc := by simp [hout_def, ha]
            rw [hout_eq]; exact ⟨runCfg_inPos_le M w K, ha⟩
          · have hr : (runCfg M w K).state = M.reject := by
              rcases hK_halt with h | h; exact absurd h ha; exact h
            have hout_eq : out = .rej := by simp [hout_def, ha]
            rw [hout_eq]; exact ⟨runCfg_inPos_le M w K, hr⟩)
      simp only [shepClose, ht1]
      exact heval_end
    · push Not at hcross
      have hpr_w : PrefixReaches M s₀ w (initCfg M) K out := by
        refine ⟨fun r hlt => ?_, ?_, ?_⟩
        · rw [hrun_eq r]
          have hle := runCfg_inPos_le M w r
          have hne := hcross r (le_of_lt hlt)
          exact ⟨by omega, hK_pre r hlt, hsp r⟩
        · rw [hrun_eq K]; exact hsp K
        · rw [hrun_eq K]
          have hle := runCfg_inPos_le M w K
          have hne := hcross K (le_refl K)
          by_cases ha : (runCfg M w K).state = M.accept
          · have hout_eq : out = .acc := by simp [hout_def, ha]
            rw [hout_eq]; exact ⟨by omega, ha⟩
          · have hr : (runCfg M w K).state = M.reject := by
              rcases hK_halt with h | h; exact absurd h ha; exact h
            have hout_eq : out = .rej := by simp [hout_def, ha]
            rw [hout_eq]; exact ⟨by omega, hr⟩
      have ht1 : t.1 = out := hpref_init K out hc0 hpr_w
      by_cases ha : (runCfg M w K).state = M.accept
      · simp [shepClose, ht1, hout_def, ha]
      · simp [shepClose, ht1, hout_def, ha]
  change shepClose M s₀ t = .acc ↔ Accepts M w
  rw [hclose]
  constructor
  · intro hacc
    by_cases ha : (runCfg M w K).state = M.accept
    · exact ⟨K, ha⟩
    · simp [hout_def, ha] at hacc
  · intro hacc
    by_cases ha : (runCfg M w K).state = M.accept
    · simp [hout_def, ha]
    · exfalso
      have hr : (runCfg M w K).state = M.reject := by
        rcases hK_halt with h | h; exact absurd h ha; exact h
      exact not_accepts_and_rejects M w ⟨hacc, ⟨K, hr⟩⟩

/-- **Constant-Space Collapse to Regular Languages (`shl65_const_space_is_regular`):**
Every halting `OfflineSpaceTM` whose work-tape usage is uniformly bounded by a constant `s₀`
accepts a regular language (`Language.IsRegular`). -/
theorem shl65_const_space_is_regular {α Q Γ : Type} [Fintype Q] [DecidableEq Q]
    [Fintype Γ] [DecidableEq Γ] (M : OfflineSpaceTM α Q Γ) (s₀ : ℕ)
    (hhalt : ∀ w : List α, Halts M w) (hsp : ∀ w : List α, UsesAtMostSpace M w s₀) :
    Language.IsRegular ({ w : List α | Accepts M w } : Language α) := by
  refine ⟨ShepherdsonState M s₀, inferInstance, shepherdsonDFA M s₀, ?_⟩
  ext w
  exact shepherdsonDFA_accepts_iff M s₀ (hhalt w) (hsp w)

/-! ## Section 5: `REG ⊆ DSPACE(O(1))` and Flagship `DSPACE(o(log log n)) = REG` -/

/-- Control state of the 1-cell off-line simulator of a `DFA α Q`. -/
inductive DFAState (Q : Type) : Type
  | init
  | scan (q : Q)
  | acc
  | rej
  deriving DecidableEq

/-- Equivalence packaging `DFAState Q` as `Fin 3 ⊕ Q` for `Fintype`. -/
def dfaStateEquiv (Q : Type) : DFAState Q ≃ Fin 3 ⊕ Q where
  toFun
    | .init => .inl 0
    | .acc => .inl 1
    | .rej => .inl 2
    | .scan q => .inr q
  invFun
    | .inl ⟨0, _⟩ => .init
    | .inl ⟨1, _⟩ => .acc
    | .inl ⟨2, _⟩ => .rej
    | .inr q => .scan q
  left_inv x := by cases x <;> rfl
  right_inv x := by
    rcases x with ⟨k, hk⟩ | q
    · match k, hk with
      | 0, _ => rfl
      | 1, _ => rfl
      | 2, _ => rfl
    · rfl

instance instFintypeDFAState (Q : Type) [Fintype Q] : Fintype (DFAState Q) :=
  Fintype.ofEquiv _ (dfaStateEquiv Q).symm

/-- Transition function for the 1-cell off-line simulator of a `DFA α Q`. -/
noncomputable def dfaStepFun {α Q : Type} (D : DFA α Q) :
    DFAState Q → InputSym α → Unit → DFAState Q × Dir × Unit × Dir
  | .init, _, _ => (.scan D.start, .right, (), .stay)
  | .scan q, .sym a, _ => (.scan (D.step q a), .right, (), .stay)
  | .scan q, .rightEnd, _ =>
      (by classical exact if q ∈ D.accept then .acc else .rej, .stay, (), .stay)
  | .scan _, .leftEnd, _ => (.rej, .stay, (), .stay)
  | .acc, _, _ => (.acc, .stay, (), .stay)
  | .rej, _, _ => (.rej, .stay, (), .stay)

/-- Compiles any finite-state `DFA α Q` into an equivalent 1-work-cell `OfflineSpaceTM` scanning
the input tape left-to-right. -/
noncomputable def dfaToOfflineTM {α Q : Type} (D : DFA α Q) :
    OfflineSpaceTM α (DFAState Q) Unit where
  start := .init
  accept := .acc
  reject := .rej
  blank := ()
  step := dfaStepFun D
  accept_ne_reject := fun h => by cases h

/-- Lockstep trace of `dfaToOfflineTM D` on input `w`: after `k + 1` steps (`k ≤ w.length`),
the machine is in `.scan (D.eval (w.take k))` at input position `k + 1` and work position `0`. -/
private lemma dfaToOfflineTM_trace {α Q : Type} [DecidableEq Q] (D : DFA α Q) (w : List α) :
    ∀ k ≤ w.length,
      (runCfg (dfaToOfflineTM D) w (k + 1)).state = .scan (D.eval (w.take k)) ∧
      (runCfg (dfaToOfflineTM D) w (k + 1)).inPos = k + 1 ∧
      (runCfg (dfaToOfflineTM D) w (k + 1)).workPos = 0 := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [runCfg, stepCfg, initCfg, OfflineSpaceTM.isHalting, dfaToOfflineTM, dfaStepFun,
      moveInput, moveWork, DFA.eval]
  | succ k ih =>
    intro hk
    obtain ⟨hst, hin, hwp⟩ := ih (by omega)
    have hnh : ¬ (dfaToOfflineTM D).isHalting (runCfg (dfaToOfflineTM D) w (k + 1)).state := by
      rw [hst]; simp [OfflineSpaceTM.isHalting, dfaToOfflineTM]
    have hsym : inputSymAt w (k + 1) = .sym w[k] := by
      unfold inputSymAt
      have h1 : k + 1 ≠ 0 := by omega
      have h2 : k + 1 - 1 < w.length := by omega
      simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
      have hsub : k + 1 - 1 = k := by omega
      simp [hsub]
    have htake : w.take (k + 1) = w.take k ++ [w[k]] := List.take_succ_eq_append_getElem (by omega)
    have hstep_unfold : runCfg (dfaToOfflineTM D) w (k + 1 + 1) =
        let res := dfaStepFun D (.scan (D.eval (w.take k))) (.sym w[k])
          ((runCfg (dfaToOfflineTM D) w (k + 1)).tape 0)
        { state := res.1
          inPos := moveInput w.length (k + 1) res.2.1
          workPos := moveWork 0 res.2.2.2
          tape := Function.update (runCfg (dfaToOfflineTM D) w (k + 1)).tape 0 res.2.2.1 } := by
      change stepCfg (dfaToOfflineTM D) w (runCfg (dfaToOfflineTM D) w (k + 1)) = _
      simp only [stepCfg, hnh, ↓reduceIte]
      rw [hst, hin, hwp, hsym]
      rfl
    rw [hstep_unfold]
    dsimp only [dfaStepFun, moveInput, moveWork]
    refine ⟨?_, by omega, rfl⟩
    congr 1
    rw [htake, DFA.eval, DFA.evalFrom_of_append]
    rfl

/-- `dfaToOfflineTM D` always halts in 1 work-tape cell and accepts `w` iff `w ∈ D.accepts`. -/
theorem dfaToOfflineTM_spec {α Q : Type} [DecidableEq Q] (D : DFA α Q) (w : List α) :
    Halts (dfaToOfflineTM D) w ∧
    UsesAtMostSpace (dfaToOfflineTM D) w 1 ∧
    (Accepts (dfaToOfflineTM D) w ↔ w ∈ D.accepts) := by
  classical
  obtain ⟨hst, hin, hwp⟩ := dfaToOfflineTM_trace D w w.length (le_refl _)
  rw [List.take_length] at hst
  have hnh : ¬ (dfaToOfflineTM D).isHalting (runCfg (dfaToOfflineTM D) w (w.length + 1)).state := by
    rw [hst]; simp [OfflineSpaceTM.isHalting, dfaToOfflineTM]
  have hsym : inputSymAt w (w.length + 1) = .rightEnd := by
    unfold inputSymAt
    have h1 : w.length + 1 ≠ 0 := by omega
    have h2 : ¬ (w.length + 1 - 1 < w.length) := by omega
    simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
  have hfinal : (runCfg (dfaToOfflineTM D) w (w.length + 2)).state =
      (if D.eval w ∈ D.accept then .acc else .rej) := by
    change (stepCfg (dfaToOfflineTM D) w (runCfg (dfaToOfflineTM D) w (w.length + 1))).state = _
    simp only [stepCfg, hnh, ↓reduceIte]
    rw [hst, hin, hsym]
    dsimp only [dfaToOfflineTM, dfaStepFun]
  have hhalt_at : (dfaToOfflineTM D).isHalting (runCfg (dfaToOfflineTM D) w (w.length + 2)).state := by
    rw [hfinal]; split_ifs <;> simp [OfflineSpaceTM.isHalting, dfaToOfflineTM]
  have hwp_all : ∀ t, (runCfg (dfaToOfflineTM D) w t).workPos = 0 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      have hdir : ∀ s sym u, (dfaStepFun D s sym u).2.2.2 = .stay := by
        intro s sym u
        cases s with
        | init => rfl
        | acc => rfl
        | rej => rfl
        | scan q => cases sym <;> rfl
      change (stepCfg (dfaToOfflineTM D) w (runCfg (dfaToOfflineTM D) w t)).workPos = 0
      unfold stepCfg
      split_ifs
      · exact ih
      · change moveWork (runCfg (dfaToOfflineTM D) w t).workPos
            (dfaStepFun D _ _ _).2.2.2 = 0
        rw [hdir, moveWork, ih]
  refine ⟨⟨w.length + 2, hhalt_at⟩, fun t => by rw [hwp_all t]; omega, ?_⟩
  constructor
  · intro hacc
    by_contra hnot
    have hmem : ¬ (D.eval w ∈ D.accept) := hnot
    have hrej : (runCfg (dfaToOfflineTM D) w (w.length + 2)).state = .rej := by
      rw [hfinal]; simp [hmem]
    exact not_accepts_and_rejects (dfaToOfflineTM D) w ⟨hacc, ⟨w.length + 2, hrej⟩⟩
  · intro hmem
    refine ⟨w.length + 2, ?_⟩
    rw [hfinal]
    have hmem' : D.eval w ∈ D.accept := hmem
    simp only [hmem', ↓reduceIte]
    rfl

/-- Every regular language lies in `DSPACE(S)` for any space bound `S` satisfying `∀ n, 1 ≤ S n`. -/
theorem regular_subset_dspace {α : Type} {S : ℕ → ℕ} (hS : ∀ n, 1 ≤ S n)
    {L : Language α} (hreg : L.IsRegular) : InDSPACE S (fun w => w ∈ L) := by
  classical
  obtain ⟨Q, hfin, D, hD⟩ := hreg
  refine ⟨DFAState Q, Unit, inferInstance, inferInstance, inferInstance, inferInstance,
    dfaToOfflineTM D, ?_, ?_⟩
  · intro w
    obtain ⟨hh, hsp, _⟩ := dfaToOfflineTM_spec D w
    exact ⟨hh, usesAtMostSpace_mono hsp (hS w.length)⟩
  · intro w
    rw [← hD]
    exact (dfaToOfflineTM_spec D w).2.2

/-- **Stearns–Hartmanis–Lewis Sublogarithmic Space Collapse Theorem
(`shl65_sub_loglog_space_eq_regular`):**
For every space bound `S : ℕ → ℕ` satisfying `SubLogLog S` (`S(n) = o(log log n)`) and
`∀ n, 1 ≤ S n`, deterministic off-line space `DSPACE(S)` equals the class of regular languages:
`InDSPACE S L ↔ Language.IsRegular L`. -/
theorem shl65_sub_loglog_space_eq_regular {α : Type} {S : ℕ → ℕ}
    (hsub : SubLogLog S) (hS : ∀ n, 1 ≤ S n) (L : List α → Prop) :
    InDSPACE S L ↔ Language.IsRegular (L : Language α) := by
  constructor
  · rintro ⟨Q, Γ, hFQ, hDQ, hFG, hDG, M, hRun, hAcc⟩
    obtain ⟨s₀, hs₀⟩ := shl65_o_loglog_implies_const_space M hsub (fun w => (hRun w).2)
    have hreg := shl65_const_space_is_regular M s₀ (fun w => (hRun w).1) hs₀
    have heq : ({ w : List α | Accepts M w } : Language α) = (L : Language α) := by
      ext w; exact hAcc w
    rwa [heq] at hreg
  · intro hreg
    exact regular_subset_dspace hS hreg

end PNP.SHL65SubLogLogCollapseCore

