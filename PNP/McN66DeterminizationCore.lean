/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.McN66DeterministicMullerCore
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find

/-!
# McNaughton's Determinization Theorem (`NBW ⊆ DMA`) and `ω`-Regular Decomposition

This module proves the core determinization direction of Robert McNaughton's 1966 theorem
(*Testing and generating infinite sequences by a finite automaton*, Information and Control
9(5):521–530, `doi:10.1016/s0019-9958(66)80013-x`): every language recognized by a
nondeterministic Büchi automaton (`NBW`) is constructively recognized by a deterministic Muller
automaton (`DMA`).

## Construction Overview

1. **Finite-branching König lemma for `NBW` run chains (`nbw_accepts_of_accPath_chain`):**
   Given a strictly increasing sequence of time points `g k` and nonempty state subsets `S k`
   where every state in `S (k + 1)` extends some state in `S k` via an accepting `NBW` path
   segment, extracts a single infinite accepting run of `A`.
2. **Flat labeled subset-tree determinizer (`safraDMA`):**
   Following Safra's labeled subset-tree refinement of McNaughton's theorem, encodes active
   subset trees over the bounded name pool `Fin (2 * |Q| + 1)` via flat functions
   `(label, parent, older, green)` so `Fintype` and `DecidableEq` are immediate.
   - **Private-state bound (`safra_alive_card_le`):** Strict containment of children's union
     yields an injection from active node names to `Q`, proving `|alive| ≤ |Q|`, so `2 * |Q| + 1`
     names always suffice without reusing names that died in the same macrostep.
   - **Soundness (`safraDMA_sound`):** A node staying alive forever and flashing green infinitely
     often yields an accepting path chain across consecutive green times, hence an `NBW` run via
     König's lemma.
   - **Completeness (`safraDMA_complete`):** Along any accepting `NBW` run, if no node stayed
     alive forever and flashed green infinitely often, horizontal age-rank stabilization would
     produce a strictly descending chain of `|Q| + 1` active nodes, contradicting `|alive| ≤ |Q|`.
3. **McNaughton's `ω`-regular decomposition (`IsOmegaRegular`, `nbw_to_omegaRegular`,
   `omegaRegular_to_nbw`, `dfaCatOmegaPower_to_dma`):**
   Proves `IsOmegaRegular L ↔ IsNBWRecognizable L ↔ IsDMARecognizable L`, connecting finite-word
   regular languages (`DFA`) directly to deterministic Muller automata.
-/

namespace PNP
namespace McN66DeterminizationCore

open McN66DeterministicMullerCore

/-! ### Finite `NBW` Path Segments and König's Lemma -/

/-- One-step image of a state set `S` under `NBW` transitions on symbol `a`. -/
def nbwStep {α Q : Type} [DecidableEq Q] (A : NBW α Q) (S : Finset Q) (a : α) : Finset Q :=
  S.biUnion (fun q => A.step q a)

/-- Membership characterization of `nbwStep`. -/
theorem mem_nbwStep {α Q : Type} [DecidableEq Q] {A : NBW α Q} {S : Finset Q} {a : α} {q' : Q} :
    q' ∈ nbwStep A S a ↔ ∃ q ∈ S, q' ∈ A.step q a := by
  simp [nbwStep]

/-- Existence of a valid `NBW` path from `(t₁, q₁)` to `(t₂, q₂)` along `w`. -/
def NBWPath {α Q : Type} (A : NBW α Q) (w : OmegaWord α) (t₁ t₂ : ℕ) (q₁ q₂ : Q) : Prop :=
  t₁ ≤ t₂ ∧ ∃ p : ℕ → Q, p t₁ = q₁ ∧ p t₂ = q₂ ∧
    ∀ k, t₁ ≤ k → k < t₂ → p (k + 1) ∈ A.step (p k) (w k)

/-- Existence of a valid `NBW` path from `(t₁, q₁)` to `(t₂, q₂)` visiting `A.accept`
at some index `m` with `t₁ < m ≤ t₂`. -/
def NBWAccPath {α Q : Type} (A : NBW α Q) (w : OmegaWord α) (t₁ t₂ : ℕ) (q₁ q₂ : Q) : Prop :=
  t₁ < t₂ ∧ ∃ p : ℕ → Q, p t₁ = q₁ ∧ p t₂ = q₂ ∧
    (∀ k, t₁ ≤ k → k < t₂ → p (k + 1) ∈ A.step (p k) (w k)) ∧
    ∃ m, t₁ < m ∧ m ≤ t₂ ∧ p m ∈ A.accept

/-- Zero-length `NBW` path from `q` to `q`. -/
theorem nbwPath_refl {α Q : Type} (A : NBW α Q) (w : OmegaWord α) (t : ℕ) (q : Q) :
    NBWPath A w t t q q :=
  ⟨le_refl t, fun _ => q, rfl, rfl, fun _ h1 h2 => False.elim (by omega)⟩

/-- Extending an `NBWPath` by one step on the right. -/
theorem nbwPath_step_right {α Q : Type} {A : NBW α Q} {w : OmegaWord α}
    {t₁ t₂ : ℕ} {q₁ q₂ q₃ : Q} (hp : NBWPath A w t₁ t₂ q₁ q₂)
    (hstep : q₃ ∈ A.step q₂ (w t₂)) :
    NBWPath A w t₁ (t₂ + 1) q₁ q₃ := by
  obtain ⟨hle, p, hp1, hp2, hvalid⟩ := hp
  refine ⟨by omega, fun k => if k ≤ t₂ then p k else q₃, ?_, ?_, ?_⟩
  · simp [hle, hp1]
  · have hnot : ¬ (t₂ + 1 ≤ t₂) := by omega
    simp [hnot]
  · intro k hk1 hk2
    by_cases hkt : k < t₂
    · have h1 : k ≤ t₂ := by omega
      have h2 : k + 1 ≤ t₂ := by omega
      simp only [h1, h2, ↓reduceIte]
      exact hvalid k hk1 hkt
    · have hkeq : k = t₂ := by omega
      subst hkeq
      have hnot : ¬ (k + 1 ≤ k) := by omega
      simp only [le_refl, hnot, ↓reduceIte, hp2]
      exact hstep

/-- Extending an `NBWPath` by one accepting step yields an `NBWAccPath`. -/
theorem nbwAccPath_of_path_step {α Q : Type} {A : NBW α Q} {w : OmegaWord α}
    {t₁ t₂ : ℕ} {q₁ q₂ q₃ : Q} (hp : NBWPath A w t₁ t₂ q₁ q₂)
    (hstep : q₃ ∈ A.step q₂ (w t₂)) (hacc : q₃ ∈ A.accept) :
    NBWAccPath A w t₁ (t₂ + 1) q₁ q₃ := by
  obtain ⟨hle, p, hp1, hp2, hvalid⟩ := hp
  refine ⟨by omega, fun k => if k ≤ t₂ then p k else q₃, ?_, ?_, ?_,
    t₂ + 1, by omega, le_refl _, ?_⟩
  · simp [hle, hp1]
  · have hnot : ¬ (t₂ + 1 ≤ t₂) := by omega
    simp [hnot]
  · intro k hk1 hk2
    by_cases hkt : k < t₂
    · have h1 : k ≤ t₂ := by omega
      have h2 : k + 1 ≤ t₂ := by omega
      simp only [h1, h2, ↓reduceIte]
      exact hvalid k hk1 hkt
    · have hkeq : k = t₂ := by omega
      subst hkeq
      have hnot : ¬ (k + 1 ≤ k) := by omega
      simp only [le_refl, hnot, ↓reduceIte, hp2]
      exact hstep
  · have hnot : ¬ (t₂ + 1 ≤ t₂) := by omega
    simp [hnot, hacc]

/-- Extending an `NBWAccPath` by one step on the right preserves the accepting visit. -/
theorem nbwAccPath_step_right {α Q : Type} {A : NBW α Q} {w : OmegaWord α}
    {t₁ t₂ : ℕ} {q₁ q₂ q₃ : Q} (hp : NBWAccPath A w t₁ t₂ q₁ q₂)
    (hstep : q₃ ∈ A.step q₂ (w t₂)) :
    NBWAccPath A w t₁ (t₂ + 1) q₁ q₃ := by
  obtain ⟨hlt, p, hp1, hp2, hvalid, m, hm1, hm2, hmacc⟩ := hp
  refine ⟨by omega, fun k => if k ≤ t₂ then p k else q₃, ?_, ?_, ?_,
    m, hm1, by omega, ?_⟩
  · have hle : t₁ ≤ t₂ := by omega
    simp [hle, hp1]
  · have hnot : ¬ (t₂ + 1 ≤ t₂) := by omega
    simp [hnot]
  · intro k hk1 hk2
    by_cases hkt : k < t₂
    · have h1 : k ≤ t₂ := by omega
      have h2 : k + 1 ≤ t₂ := by omega
      simp only [h1, h2, ↓reduceIte]
      exact hvalid k hk1 hkt
    · have hkeq : k = t₂ := by omega
      subst hkeq
      have hnot : ¬ (k + 1 ≤ k) := by omega
      simp only [le_refl, hnot, ↓reduceIte, hp2]
      exact hstep
  · simp [hm2, hmacc]

/-- Recursive reachability across `d` layers of an accepting path chain. -/
def ChainReach {α Q : Type} (A : NBW α Q) (w : OmegaWord α) (g : ℕ → ℕ) (S : ℕ → Finset Q) :
    ℕ → Q → ℕ → Q → Prop
  | _, q, 0, q' => q = q'
  | k, q, d + 1, q' =>
      ∃ q₁ ∈ S (k + 1), NBWAccPath A w (g k) (g (k + 1)) q q₁ ∧ ChainReach A w g S (k + 1) q₁ d q'

/-- Truncating a `ChainReach` of length `d₁ + d₂` to length `d₁`. -/
theorem chainReach_trunc {α Q : Type} {A : NBW α Q} {w : OmegaWord α}
    {g : ℕ → ℕ} {S : ℕ → Finset Q} :
    ∀ {d₁ d₂ k : ℕ} {q q' : Q}, q ∈ S k →
      ChainReach A w g S k q (d₁ + d₂) q' → ∃ q₁ ∈ S (k + d₁), ChainReach A w g S k q d₁ q₁ := by
  intro d₁
  induction d₁ with
  | zero =>
      intro d₂ k q q' hq _
      exact ⟨q, by simpa using hq, rfl⟩
  | succ d₁ ih =>
      intro d₂ k q q' _ hreach
      have hadd : d₁ + 1 + d₂ = (d₁ + d₂) + 1 := by omega
      rw [hadd] at hreach
      obtain ⟨q₁, hq₁, hpath, hrest⟩ := hreach
      obtain ⟨q₂, hq₂, hcr⟩ := ih hq₁ hrest
      have hidx : k + 1 + d₁ = k + (d₁ + 1) := by omega
      rw [hidx] at hq₂
      exact ⟨q₂, hq₂, q₁, hq₁, hpath, hcr⟩

/-- Every state in `S (k + d)` can be traced backward `d` steps to some state in `S k`. -/
theorem chainReach_back {α Q : Type} {A : NBW α Q} {w : OmegaWord α}
    {g : ℕ → ℕ} {S : ℕ → Finset Q}
    (hstep : ∀ k, ∀ q' ∈ S (k + 1), ∃ q ∈ S k, NBWAccPath A w (g k) (g (k + 1)) q q') :
    ∀ d k, ∀ q' ∈ S (k + d), ∃ q ∈ S k, ChainReach A w g S k q d q' := by
  intro d
  induction d with
  | zero =>
      intro k q' hq'
      exact ⟨q', by simpa using hq', rfl⟩
  | succ d ih =>
      intro k q' hq'
      have hidx : k + (d + 1) = (k + 1) + d := by omega
      rw [hidx] at hq'
      obtain ⟨q₁, hq₁, hcr⟩ := ih (k + 1) q' hq'
      obtain ⟨q₀, hq₀, hp⟩ := hstep k q₁ hq₁
      exact ⟨q₀, hq₀, q₁, hq₁, hp, hcr⟩

/-- Predicate stating that `(k, q)` extends arbitrarily far through the accepting path chain. -/
def HasInfExt {α Q : Type} (A : NBW α Q) (w : OmegaWord α) (g : ℕ → ℕ) (S : ℕ → Finset Q)
    (k : ℕ) (q : Q) : Prop :=
  q ∈ S k ∧ ∀ d : ℕ, ∃ q' ∈ S (k + d), ChainReach A w g S k q d q'

/-- Finite-branching König lemma: an infinite chain of nonempty finite layers connected
backward by accepting `NBW` path segments yields an infinite accepting run of `A`. -/
theorem nbw_accepts_of_accPath_chain {α Q : Type} [Fintype Q]
    (A : NBW α Q) (w : OmegaWord α) (g : ℕ → ℕ) (hg : StrictMono g) (S : ℕ → Finset Q)
    (hne : ∀ k, (S k).Nonempty)
    (hinit : ∀ q ∈ S 0, ∃ q₀ ∈ A.starts, NBWPath A w 0 (g 0) q₀ q)
    (hstep : ∀ k, ∀ q' ∈ S (k + 1), ∃ q ∈ S k, NBWAccPath A w (g k) (g (k + 1)) q q') :
    A.Accepts w := by
  have hQne : Nonempty Q := by
    obtain ⟨q, _⟩ := hne 0
    exact ⟨q⟩
  -- Find root state `q_root ∈ S 0` with infinite extensions via `infSet_nonempty`.
  have hroot_ex : ∃ q ∈ S 0, HasInfExt A w g S 0 q := by
    have hfor : ∀ d : ℕ, ∃ q ∈ S 0, ∃ q' ∈ S d, ChainReach A w g S 0 q d q' := by
      intro d
      obtain ⟨q', hq'⟩ := hne d
      obtain ⟨q, hq, hcr⟩ := chainReach_back hstep d 0 q' (by simpa using hq')
      exact ⟨q, hq, q', hq', hcr⟩
    choose f hfS hfext using hfor
    obtain ⟨q₀, hq₀inf⟩ := infSet_nonempty f
    rw [mem_infSet] at hq₀inf
    obtain ⟨d₀, _, rfl⟩ := hq₀inf 0
    refine ⟨f d₀, hfS d₀, hfS d₀, fun d => ?_⟩
    obtain ⟨d₂, hd₂, heq⟩ := hq₀inf d
    obtain ⟨q₂, _, hcr₂⟩ := hfext d₂
    rw [heq] at hcr₂
    have hsum : d + (d₂ - d) = d₂ := by omega
    rw [← hsum] at hcr₂
    obtain ⟨q₁, hq₁, hcr₁⟩ := chainReach_trunc (hfS d₀) hcr₂
    exact ⟨q₁, by simpa using hq₁, hcr₁⟩
  -- Every state with `HasInfExt k q` has a successor with `HasInfExt (k + 1) q₁`.
  have hext_step : ∀ k q, HasInfExt A w g S k q →
      ∃ q₁, HasInfExt A w g S (k + 1) q₁ ∧ NBWAccPath A w (g k) (g (k + 1)) q q₁ := by
    intro k q ⟨_, hall⟩
    have hfor : ∀ d : ℕ, ∃ q₁ ∈ S (k + 1), NBWAccPath A w (g k) (g (k + 1)) q q₁ ∧
        ∃ q' ∈ S (k + 1 + d), ChainReach A w g S (k + 1) q₁ d q' := by
      intro d
      obtain ⟨q', hq', hcr⟩ := hall (d + 1)
      obtain ⟨q₁, hq₁, hp, hrest⟩ := hcr
      have hidx : k + (d + 1) = k + 1 + d := by omega
      rw [hidx] at hq'
      exact ⟨q₁, hq₁, hp, q', hq', hrest⟩
    choose f hfS hfp hfext using hfor
    obtain ⟨q₁, hq₁inf⟩ := infSet_nonempty f
    rw [mem_infSet] at hq₁inf
    obtain ⟨d₀, _, rfl⟩ := hq₁inf 0
    refine ⟨f d₀, ⟨hfS d₀, fun d => ?_⟩, hfp d₀⟩
    obtain ⟨d₂, hd₂, heq⟩ := hq₁inf d
    obtain ⟨q₂, _, hcr₂⟩ := hfext d₂
    rw [heq] at hcr₂
    have hsum : d + (d₂ - d) = d₂ := by omega
    rw [← hsum] at hcr₂
    exact chainReach_trunc (hfS d₀) hcr₂
  -- Recursively choose the infinite backbone sequence `seq : ℕ → Q`.
  let seqSub : ∀ k : ℕ, {q : Q // HasInfExt A w g S k q} := fun k =>
    Nat.rec (motive := fun m => {q : Q // HasInfExt A w g S m q})
      ⟨Classical.choose hroot_ex, (Classical.choose_spec hroot_ex).2⟩
      (fun m prev =>
        ⟨Classical.choose (hext_step m prev.1 prev.2),
         (Classical.choose_spec (hext_step m prev.1 prev.2)).1⟩) k
  let seq : ℕ → Q := fun k => (seqSub k).1
  have hseq_ext : ∀ k, HasInfExt A w g S k (seq k) := fun k => (seqSub k).2
  have hseq_step : ∀ k, NBWAccPath A w (g k) (g (k + 1)) (seq k) (seq (k + 1)) := fun k =>
    (Classical.choose_spec (hext_step k (seqSub k).1 (seqSub k).2)).2
  -- Extract prefix path `[0, g 0]` and segment paths `[g k, g (k + 1)]`.
  have hinit0 := hinit (seq 0) (hseq_ext 0).1
  let q_start := Classical.choose hinit0
  have hq_start_mem : q_start ∈ A.starts := (Classical.choose_spec hinit0).1
  have hpref_path : NBWPath A w 0 (g 0) q_start (seq 0) := (Classical.choose_spec hinit0).2
  let pPref : ℕ → Q := Classical.choose hpref_path.2
  have hpPref_spec : pPref 0 = q_start ∧ pPref (g 0) = seq 0 ∧
      ∀ k, 0 ≤ k → k < g 0 → pPref (k + 1) ∈ A.step (pPref k) (w k) :=
    Classical.choose_spec hpref_path.2
  let segPath : ℕ → ℕ → Q := fun k => Classical.choose (hseq_step k).2
  have hseg_spec : ∀ k, segPath k (g k) = seq k ∧ segPath k (g (k + 1)) = seq (k + 1) ∧
      (∀ t, g k ≤ t → t < g (k + 1) → segPath k (t + 1) ∈ A.step (segPath k t) (w t)) ∧
      ∃ m, g k < m ∧ m ≤ g (k + 1) ∧ segPath k m ∈ A.accept :=
    fun k => Classical.choose_spec (hseq_step k).2
  -- Stitch the prefix and segments together into a single infinite run `r`.
  have hg_ge : ∀ k, k ≤ g k := fun k => hg.id_le k
  have hex_seg : ∀ t, ∃ k, t < g k := fun t => ⟨t + 1, lt_of_lt_of_le (Nat.lt_succ_self t) (hg_ge (t + 1))⟩
  classical
  let idxOf : ℕ → ℕ := fun t => Nat.find (hex_seg t)
  let r : ℕ → Q := fun t =>
    if idxOf t = 0 then pPref t else segPath (idxOf t - 1) t
  have hr_at_g : ∀ k, r (g k) = seq k := by
    intro k
    have hfind : idxOf (g k) = k + 1 := by
      refine le_antisymm ?_ ?_
      · exact Nat.find_min' (hex_seg (g k)) (hg (Nat.lt_succ_self k))
      · by_contra hlt
        push Not at hlt
        have hspec : g k < g (idxOf (g k)) := Nat.find_spec (hex_seg (g k))
        have hle : g (idxOf (g k)) ≤ g k := hg.monotone (by omega)
        omega
    simp only [r, hfind, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    exact (hseg_spec k).1
  have hr_in_seg : ∀ k t, g k ≤ t → t < g (k + 1) → r t = segPath k t := by
    intro k t h1 h2
    have hfind : idxOf t = k + 1 := by
      refine le_antisymm ?_ ?_
      · exact Nat.find_min' (hex_seg t) h2
      · by_contra hlt
        push Not at hlt
        have hspec : t < g (idxOf t) := Nat.find_spec (hex_seg t)
        have hle : g (idxOf t) ≤ g k := hg.monotone (by omega)
        omega
    simp only [r, hfind, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
  have hr_in_pref : ∀ t, t < g 0 → r t = pPref t := by
    intro t ht
    have hfind : idxOf t = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' (hex_seg t) ht)
    simp [r, hfind]
  refine ⟨r, ⟨?_, ?_⟩, ?_⟩
  · by_cases hg0 : 0 < g 0
    · rw [hr_in_pref 0 hg0, hpPref_spec.1]
      exact hq_start_mem
    · have hg0eq : g 0 = 0 := by omega
      have h0 : r 0 = seq 0 := by simpa [hg0eq] using hr_at_g 0
      rw [h0, ← hpPref_spec.2.1, hg0eq, hpPref_spec.1]
      exact hq_start_mem
  · intro t
    by_cases ht0 : t < g 0
    · rw [hr_in_pref t ht0]
      by_cases ht1 : t + 1 < g 0
      · rw [hr_in_pref (t + 1) ht1]
        exact hpPref_spec.2.2 t (Nat.zero_le t) ht0
      · have heq : t + 1 = g 0 := by omega
        rw [heq, hr_at_g 0, ← hpPref_spec.2.1, ← heq]
        exact hpPref_spec.2.2 t (Nat.zero_le t) ht0
    · have hfind_pos : 0 < idxOf t := by
        by_contra h0
        have h0eq : idxOf t = 0 := by omega
        have hlt : t < g 0 := h0eq ▸ Nat.find_spec (hex_seg t)
        exact ht0 hlt
      let k := idxOf t - 1
      have hk1 : g k ≤ t := by
        have hlt : k < idxOf t := by omega
        have hnot := Nat.find_min (hex_seg t) hlt
        omega
      have hk2 : t < g (k + 1) := by
        have heq : k + 1 = idxOf t := by omega
        rw [heq]
        exact Nat.find_spec (hex_seg t)
      rw [hr_in_seg k t hk1 hk2]
      by_cases htn : t + 1 < g (k + 1)
      · rw [hr_in_seg k (t + 1) (by omega) htn]
        exact (hseg_spec k).2.2.1 t hk1 hk2
      · have heq : t + 1 = g (k + 1) := by omega
        rw [heq, hr_at_g (k + 1), ← (hseg_spec k).2.1, ← heq]
        exact (hseg_spec k).2.2.1 t hk1 hk2
  · intro N
    obtain ⟨m, hm1, hm2, hmacc⟩ := (hseg_spec N).2.2.2
    refine ⟨m, le_trans (hg_ge N) (le_of_lt hm1), ?_⟩
    by_cases hmlt : m < g (N + 1)
    · rw [hr_in_seg N m (le_of_lt hm1) hmlt]
      exact hmacc
    · have hmeq : m = g (N + 1) := by omega
      rw [hmeq, hr_at_g (N + 1), ← (hseg_spec N).2.1, ← hmeq]
      exact hmacc

/-! ### Flat Labeled Subset-Tree Determinizer (`safraDMA`) -/

/-- Bounded pool of node names `Fin (2 * |Q| + 1)` for Safra subset trees. -/
abbrev SafraName (Q : Type) [Fintype Q] := Fin (2 * Fintype.card Q + 1)

/-- Root node name `0` inside `SafraName Q`. -/
def safraRoot (Q : Type) [Fintype Q] : SafraName Q := ⟨0, Nat.succ_pos _⟩

/-- Flat representation of a Safra subset tree over `SafraName Q`. -/
structure SafraState (Q : Type) [Fintype Q] [DecidableEq Q] where
  -- Subset of `NBW` states assigned to each node name (empty iff dead).
  label : SafraName Q → Finset Q
  -- Parent pointer (`none` for root and dead nodes).
  parent : SafraName Q → Option (SafraName Q)
  -- Strict sibling age order (`older u w = true` iff `u` is an older sibling of `w`).
  older : SafraName Q → SafraName Q → Bool
  -- Set of surviving nodes whose children merged into them on the most recent transition.
  green : Finset (SafraName Q)

/-- Equivalence between `SafraState Q` and a product of finite function types. -/
def safraStateEquiv (Q : Type) [Fintype Q] [DecidableEq Q] :
    SafraState Q ≃
      (SafraName Q → Finset Q) × (SafraName Q → Option (SafraName Q)) ×
      (SafraName Q → SafraName Q → Bool) × Finset (SafraName Q) where
  toFun T := (T.label, T.parent, T.older, T.green)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance safraStateDecidableEq (Q : Type) [Fintype Q] [DecidableEq Q] :
    DecidableEq (SafraState Q) := fun T₁ T₂ =>
  decidable_of_iff
    ((∀ v, T₁.label v = T₂.label v) ∧ (∀ v, T₁.parent v = T₂.parent v) ∧
     (∀ u v, T₁.older u v = T₂.older u v) ∧ T₁.green = T₂.green)
    (by
      cases T₁; cases T₂
      simp [funext_iff])

instance safraStateFintype (Q : Type) [Fintype Q] [DecidableEq Q] : Fintype (SafraState Q) :=
  Fintype.ofEquiv _ (safraStateEquiv Q).symm

/-- Iterates the parent pointer `k` steps starting from node `u`. -/
def ancSteps {N : ℕ} (parent : Fin N → Option (Fin N)) : ℕ → Fin N → Option (Fin N)
  | 0, u => some u
  | k + 1, u => (ancSteps parent k u).bind parent

/-- Taking `k + 1` parent steps equals taking one step from `u` then `k` steps. -/
theorem ancSteps_succ_right {N : ℕ} (parent : Fin N → Option (Fin N)) (k : ℕ) (u : Fin N) :
    ancSteps parent (k + 1) u = (parent u).bind (ancSteps parent k) := by
  induction k with
  | zero =>
      simp only [ancSteps, Option.bind_some]
      cases parent u <;> rfl
  | succ k ih =>
      change (ancSteps parent (k + 1) u).bind parent = (parent u).bind (ancSteps parent (k + 1))
      rw [ih]
      cases parent u <;> rfl

/-- Composing `k₁` and `k₂` parent steps gives `k₁ + k₂` parent steps. -/
theorem ancSteps_add {N : ℕ} (parent : Fin N → Option (Fin N)) (k₁ k₂ : ℕ) (u : Fin N) :
    (ancSteps parent k₁ u).bind (ancSteps parent k₂) = ancSteps parent (k₁ + k₂) u := by
  induction k₁ generalizing u with
  | zero => simp [ancSteps]
  | succ k₁ ih =>
      rw [ancSteps_succ_right]
      have hadd : k₁ + 1 + k₂ = (k₁ + k₂) + 1 := by omega
      rw [hadd, ancSteps_succ_right]
      cases parent u with
      | none => rfl
      | some p => exact ih p

/-- `ancSteps` reaching `none` stays `none` for all larger step counts. -/
theorem ancSteps_none_mono {N : ℕ} (parent : Fin N → Option (Fin N)) {k₁ k₂ : ℕ} {u : Fin N}
    (hle : k₁ ≤ k₂) (h : ancSteps parent k₁ u = none) :
    ancSteps parent k₂ u = none := by
  have hsum : k₁ + (k₂ - k₁) = k₂ := by omega
  rw [← hsum, ← ancSteps_add, h]
  rfl

/-- Decidable check whether `x` is an ancestor of `u` (including `x = u`) within `< N` steps. -/
def isAnc {N : ℕ} (parent : Fin N → Option (Fin N)) (x u : Fin N) : Bool :=
  (List.finRange N).any (fun k => ancSteps parent k.1 u == some x)

/-- Decidable check whether `x` is a strict ancestor of `u` within `1 .. N - 1` steps. -/
def isStrictAnc {N : ℕ} (parent : Fin N → Option (Fin N)) (x u : Fin N) : Bool :=
  (List.finRange N).any (fun k => decide (0 < k.1) && (ancSteps parent k.1 u == some x))

/-- Characterization of `isAnc parent x u = true`. -/
theorem isAnc_eq_true {N : ℕ} {parent : Fin N → Option (Fin N)} {x u : Fin N} :
    isAnc parent x u = true ↔ ∃ k : Fin N, ancSteps parent k.1 u = some x := by
  simp [isAnc, List.mem_finRange]

/-- Characterization of `isStrictAnc parent x u = true`. -/
theorem isStrictAnc_eq_true {N : ℕ} {parent : Fin N → Option (Fin N)} {x u : Fin N} :
    isStrictAnc parent x u = true ↔ ∃ k : Fin N, 0 < k.1 ∧ ancSteps parent k.1 u = some x := by
  simp [isStrictAnc, List.mem_finRange]

/-- Union of labels of all direct children of node `v`. -/
def childUnion {Q : Type} [Fintype Q] [DecidableEq Q]
    (label : SafraName Q → Finset Q) (parent : SafraName Q → Option (SafraName Q))
    (v : SafraName Q) : Finset Q :=
  (Finset.univ.filter (fun c => parent c = some v)).biUnion label

/-- Set of currently alive node names (those with nonempty label). -/
def aliveNodes {Q : Type} [Fintype Q] [DecidableEq Q] (T : SafraState Q) : Finset (SafraName Q) :=
  Finset.univ.filter (fun v => (T.label v).Nonempty)

/-- Initial Safra tree state for an `NBW` `A`. -/
def safraInit {α Q : Type} [Fintype Q] [DecidableEq Q] (A : NBW α Q) : SafraState Q where
  label := fun v => if v = safraRoot Q then A.starts else ∅
  parent := fun _ => none
  older := fun _ _ => false
  green := ∅

/-- Pair list `(parent, freshName)` for Step 2 (spawn) of Safra's transition. -/
def safraSpawnPairs {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : NBW α Q) (T : SafraState Q) (a : α) : List (SafraName Q × SafraName Q) :=
  let need := (List.finRange (2 * Fintype.card Q + 1)).filter
    (fun v => (nbwStep A (T.label v) a ∩ A.accept).Nonempty)
  let free := (List.finRange (2 * Fintype.card Q + 1)).filter (fun v => T.label v = ∅)
  need.zip free

/-- Looks up the parent `v` that spawned name `c`, if `c` is a newly spawned child. -/
def spawnParentOf {Q : Type} [Fintype Q]
    (pairs : List (SafraName Q × SafraName Q)) (c : SafraName Q) : Option (SafraName Q) :=
  (pairs.find? (fun p => p.2 == c)).map Prod.fst

/-- Label function after Step 2 (macrostep + spawn). -/
def safraLabel2 {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : NBW α Q) (T : SafraState Q) (a : α) (u : SafraName Q) : Finset Q :=
  match spawnParentOf (safraSpawnPairs A T a) u with
  | some v => nbwStep A (T.label v) a ∩ A.accept
  | none => nbwStep A (T.label u) a

/-- Parent function after Step 2 (macrostep + spawn). -/
def safraParent2 {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : NBW α Q) (T : SafraState Q) (a : α) (u : SafraName Q) : Option (SafraName Q) :=
  match spawnParentOf (safraSpawnPairs A T a) u with
  | some v => some v
  | none => T.parent u

/-- Sibling age relation after Step 2: existing children of `v` are older than `v`'s new child. -/
def safraOlder2 {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : NBW α Q) (T : SafraState Q) (a : α) (u w : SafraName Q) : Bool :=
  match spawnParentOf (safraSpawnPairs A T a) u, spawnParentOf (safraSpawnPairs A T a) w with
  | none, none => T.older u w
  | none, some v => T.parent u == some v
  | some _, _ => false

/-- States stolen from node `u` by older siblings of ancestors of `u` (Step 3). -/
def safraStolen {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : NBW α Q) (T : SafraState Q) (a : α) (u : SafraName Q) : Finset Q :=
  let p2 := safraParent2 A T a
  let o2 := safraOlder2 A T a
  let l2 := safraLabel2 A T a
  (Finset.univ.filter (fun y =>
    (List.finRange (2 * Fintype.card Q + 1)).any (fun x => isAnc p2 x u && o2 y x))).biUnion l2

/-- Label function after Step 3 (horizontal merge). -/
def safraLabel3 {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : NBW α Q) (T : SafraState Q) (a : α) (u : SafraName Q) : Finset Q :=
  safraLabel2 A T a u \ safraStolen A T a u

/-- Green test in Step 5: `label3 v` is nonempty and covered by its children's `label3`. -/
def safraIsGreen {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : NBW α Q) (T : SafraState Q) (a : α) (v : SafraName Q) : Bool :=
  let l3 := safraLabel3 A T a
  let p2 := safraParent2 A T a
  decide ((l3 v).Nonempty ∧ l3 v ⊆ childUnion l3 p2 v)

/-- Wipe test in Step 5: some strict ancestor of `u` flashed green. -/
def safraWiped {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : NBW α Q) (T : SafraState Q) (a : α) (u : SafraName Q) : Bool :=
  let p2 := safraParent2 A T a
  (List.finRange (2 * Fintype.card Q + 1)).any
    (fun x => isStrictAnc p2 x u && safraIsGreen A T a x)

/-- Survival test in Steps 4–5: nonempty `label3` and not wiped by a green strict ancestor. -/
def safraSurvives {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : NBW α Q) (T : SafraState Q) (a : α) (u : SafraName Q) : Bool :=
  decide ((safraLabel3 A T a u).Nonempty) && !(safraWiped A T a u)

/-- Complete deterministic transition function of the Safra `DMA`. -/
def safraStep {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : NBW α Q) (T : SafraState Q) (a : α) : SafraState Q where
  label := fun u => if safraSurvives A T a u then safraLabel3 A T a u else ∅
  parent := fun u => if safraSurvives A T a u then safraParent2 A T a u else none
  older := fun u w => safraSurvives A T a u && safraSurvives A T a w && safraOlder2 A T a u w
  green := Finset.univ.filter (fun v => safraSurvives A T a v && safraIsGreen A T a v)

/-- Constructive Deterministic Muller Automaton equivalent to an `NBW` `A`. -/
def safraDMA {α Q : Type} [Fintype Q] [DecidableEq Q] (A : NBW α Q) :
    DMA α (SafraState Q) where
  start := safraInit A
  step := safraStep A
  table := Finset.univ.filter (fun S : Finset (SafraState Q) =>
    ∃ v : SafraName Q, (∀ T ∈ S, (T.label v).Nonempty) ∧ (∃ T ∈ S, v ∈ T.green))

/-! ### Structural Invariants of Safra Subset Trees -/

/-- Structural invariant preserved along every run of `safraDMA A`. -/
structure ValidSafra {Q : Type} [Fintype Q] [DecidableEq Q] (T : SafraState Q) : Prop where
  -- Dead nodes have no parent.
  parent_dead : ∀ v, T.label v = ∅ → T.parent v = none
  -- Every child's label is a subset of its parent's label.
  parent_subset : ∀ c p, T.parent c = some p → T.label c ⊆ T.label p
  -- Strict sibling order implies shared parent.
  older_sib : ∀ u w, T.older u w = true → ∃ p, T.parent u = some p ∧ T.parent w = some p
  -- Sibling order is irreflexive.
  older_irrefl : ∀ u, T.older u u = false
  -- Sibling order is transitive.
  older_trans : ∀ u v w, T.older u v = true → T.older v w = true → T.older u w = true
  -- Sibling order is total on distinct siblings.
  older_total : ∀ u w p, T.parent u = some p → T.parent w = some p → u ≠ w →
    T.older u w = true ∨ T.older w u = true
  -- Distinct siblings have disjoint labels.
  sib_disjoint : ∀ u w p, T.parent u = some p → T.parent w = some p → u ≠ w →
    Disjoint (T.label u) (T.label w)
  -- Every alive node has at least one state outside the union of its children's labels.
  strict_child : ∀ v, (T.label v).Nonempty → ¬ (T.label v ⊆ childUnion T.label T.parent v)
  -- The only alive node without a parent is `safraRoot Q`.
  root_unique : ∀ v, (T.label v).Nonempty → T.parent v = none → v = safraRoot Q
  -- Every node in `T.green` is alive and has no children.
  green_spec : ∀ v ∈ T.green, (T.label v).Nonempty ∧ ∀ c, T.parent c ≠ some v

/-- Every child in a valid Safra tree has strictly smaller label cardinality than its parent. -/
theorem validSafra_card_lt {Q : Type} [Fintype Q] [DecidableEq Q] {T : SafraState Q}
    (hV : ValidSafra T) {c p : SafraName Q} (hcp : T.parent c = some p) :
    (T.label c).card < (T.label p).card := by
  have hsub : T.label c ⊆ T.label p := hV.parent_subset c p hcp
  have hcne : (T.label c).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have heq := (hV.parent_dead c h).symm.trans hcp
    cases heq
  have hpne : (T.label p).Nonempty := hcne.mono hsub
  have hnot : ¬ (T.label p ⊆ childUnion T.label T.parent p) := hV.strict_child p hpne
  have hcsubu : T.label c ⊆ childUnion T.label T.parent p := by
    intro q hq
    exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcp⟩, hq⟩
  have hssub : T.label c ⊂ T.label p := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hsub, fun heq => hnot ?_⟩
    rw [← heq]
    exact hcsubu
  exact Finset.card_lt_card hssub

/-- Along any parent chain of length `k`, label cardinality strictly increases by at least `k`. -/
theorem validSafra_ancSteps_card {Q : Type} [Fintype Q] [DecidableEq Q] {T : SafraState Q}
    (hV : ValidSafra T) :
    ∀ k u x, ancSteps T.parent k u = some x → (T.label u).card + k ≤ (T.label x).card := by
  intro k
  induction k with
  | zero =>
      intro u x hx
      simp only [ancSteps, Option.some.injEq] at hx
      subst hx
      omega
  | succ k ih =>
      intro u x hx
      rw [ancSteps_succ_right] at hx
      cases hpu : T.parent u with
      | none => rw [hpu] at hx; simp at hx
      | some p =>
          rw [hpu, Option.bind_some] at hx
          have h1 := validSafra_card_lt hV hpu
          have h2 := ih p x hx
          omega

/-- In a valid Safra tree, any positive parent chain starts at an alive node and has length `< |Q|`. -/
theorem validSafra_ancSteps_lt {Q : Type} [Fintype Q] [DecidableEq Q] {T : SafraState Q}
    (hV : ValidSafra T) {k : ℕ} {u x : SafraName Q} (hk : 0 < k)
    (h : ancSteps T.parent k u = some x) :
    k < Fintype.card Q := by
  cases k with
  | zero => exact False.elim (Nat.lt_irrefl 0 hk)
  | succ k' =>
      have hpu : T.parent u ≠ none := by
        intro hnone
        rw [ancSteps_succ_right, hnone] at h
        simp at h
      have hune : (T.label u).Nonempty := by
        by_contra h0
        rw [Finset.not_nonempty_iff_eq_empty] at h0
        exact hpu (hV.parent_dead u h0)
      have hcard_u : 1 ≤ (T.label u).card := Finset.one_le_card.mpr hune
      have hle := validSafra_ancSteps_card hV (k' + 1) u x h
      have hmax : (T.label x).card ≤ Fintype.card Q := Finset.card_le_univ _
      omega

/-- Every parent chain in a valid Safra tree terminates within `|Q| + 1` steps. -/
theorem validSafra_acyclic {Q : Type} [Fintype Q] [DecidableEq Q] {T : SafraState Q}
    (hV : ValidSafra T) (u : SafraName Q) :
    ancSteps T.parent (Fintype.card Q + 1) u = none := by
  cases h : ancSteps T.parent (Fintype.card Q + 1) u with
  | none => rfl
  | some x =>
      have hlt := validSafra_ancSteps_lt hV (Nat.succ_pos _) h
      omega

/-- Ancestors always have superset labels in a valid Safra tree. -/
theorem validSafra_ancSteps_subset {Q : Type} [Fintype Q] [DecidableEq Q] {T : SafraState Q}
    (hV : ValidSafra T) :
    ∀ k u x, ancSteps T.parent k u = some x → T.label u ⊆ T.label x := by
  intro k
  induction k with
  | zero =>
      intro u x hx
      simp only [ancSteps, Option.some.injEq] at hx
      subst hx
      exact Finset.Subset.rfl
  | succ k ih =>
      intro u x hx
      rw [ancSteps_succ_right] at hx
      cases hpu : T.parent u with
      | none => rw [hpu] at hx; simp at hx
      | some p =>
          rw [hpu, Option.bind_some] at hx
          exact (hV.parent_subset u p hpu).trans (ih p x hx)

/-- Every alive node in a valid Safra tree reaches `safraRoot Q` in some `k` parent steps. -/
theorem validSafra_reaches_root {Q : Type} [Fintype Q] [DecidableEq Q] {T : SafraState Q}
    (hV : ValidSafra T) {u : SafraName Q} (hu : (T.label u).Nonempty) :
    ∃ k ≤ Fintype.card Q, ancSteps T.parent k u = some (safraRoot Q) := by
  have hex : ∃ k, ancSteps T.parent k u ≠ none ∧ ancSteps T.parent (k + 1) u = none := by
    have hfin : ∃ k, ancSteps T.parent k u = none := ⟨Fintype.card Q + 1, validSafra_acyclic hV u⟩
    classical
    let m := Nat.find hfin
    have hm : ancSteps T.parent m u = none := Nat.find_spec hfin
    have hmpos : 0 < m := by
      by_contra h0
      have h0eq : m = 0 := by omega
      rw [h0eq] at hm
      simp [ancSteps] at hm
    refine ⟨m - 1, ?_, ?_⟩
    · exact Nat.find_min hfin (by omega)
    · have heq : m - 1 + 1 = m := by omega
      rw [heq]
      exact hm
  obtain ⟨k, hk1, hk2⟩ := hex
  cases hkx : ancSteps T.parent k u with
  | none => exact False.elim (hk1 hkx)
  | some x =>
      have hpx : T.parent x = none := by
        simpa [ancSteps, hkx] using hk2
      have hxne : (T.label x).Nonempty := hu.mono (validSafra_ancSteps_subset hV k u x hkx)
      have hxroot : x = safraRoot Q := hV.root_unique x hxne hpx
      subst hxroot
      have hkle : k ≤ Fintype.card Q := by
        cases k with
        | zero => exact Nat.zero_le _
        | succ k' => exact le_of_lt (validSafra_ancSteps_lt hV (Nat.succ_pos _) hkx)
      exact ⟨k, hkle, hkx⟩

/-- Two distinct alive nodes with a private state outside each node's children union
must have distinct private states; hence `|(aliveNodes T)| ≤ |Q|`. -/
theorem safra_alive_card_le {Q : Type} [Fintype Q] [DecidableEq Q] {T : SafraState Q}
    (hV : ValidSafra T) :
    (aliveNodes T).card ≤ Fintype.card Q := by
  have hpriv : ∀ v : SafraName Q, ∃ q : Option Q,
      (T.label v).Nonempty → ∃ q₀, q = some q₀ ∧ q₀ ∈ T.label v ∧
        q₀ ∉ childUnion T.label T.parent v := by
    intro v
    by_cases hv : (T.label v).Nonempty
    · have hnot := hV.strict_child v hv
      rw [Finset.not_subset] at hnot
      obtain ⟨q₀, hq₀, hq₀not⟩ := hnot
      exact ⟨some q₀, fun _ => ⟨q₀, rfl, hq₀, hq₀not⟩⟩
    · exact ⟨none, fun h => False.elim (hv h)⟩
  choose f hf using hpriv
  -- Map `aliveNodes T` injectively into `Q` via `f`.
  have hinj : ∀ u ∈ aliveNodes T, ∀ v ∈ aliveNodes T, f u = f v → u = v := by
    intro u hu v hv heq
    simp only [aliveNodes, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    obtain ⟨qu, hfu, hqu_in, hqu_not⟩ := hf u hu
    obtain ⟨qv, hfv, hqv_in, hqv_not⟩ := hf v hv
    have hqeq : qu = qv := Option.some.inj (hfu.symm.trans (heq.trans hfv))
    subst hqeq
    by_contra hne
    obtain ⟨du, _, hdu⟩ := validSafra_reaches_root hV hu
    obtain ⟨dv, _, hdv⟩ := validSafra_reaches_root hV hv
    -- Prove by induction on `du + dv` that two distinct nodes with a common ancestor `r`
    -- either have one as a strict ancestor of the other or split at distinct siblings.
    have hsplit : ∀ (m : ℕ) (r a b : SafraName Q) (da db : ℕ), da + db ≤ m →
        a ≠ b → ancSteps T.parent da a = some r → ancSteps T.parent db b = some r →
        (∃ k > 0, ancSteps T.parent k b = some a) ∨
        (∃ k > 0, ancSteps T.parent k a = some b) ∨
        (∃ p c₁ c₂ k₁ k₂, T.parent c₁ = some p ∧ T.parent c₂ = some p ∧ c₁ ≠ c₂ ∧
          ancSteps T.parent k₁ a = some c₁ ∧ ancSteps T.parent k₂ b = some c₂) := by
      intro m
      induction m with
      | zero =>
          intro r a b da db hle hab ha hb
          have hda0 : da = 0 := by omega
          have hdb0 : db = 0 := by omega
          subst hda0; subst hdb0
          simp only [ancSteps, Option.some.injEq] at ha hb
          exact False.elim (hab (ha.trans hb.symm))
      | succ m ih =>
          intro r a b da db hle hab ha hb
          cases da with
          | zero =>
              simp only [ancSteps, Option.some.injEq] at ha
              subst ha
              cases db with
              | zero =>
                  simp only [ancSteps, Option.some.injEq] at hb
                  exact False.elim (hab hb.symm)
              | succ db' =>
                  exact Or.inl ⟨db' + 1, Nat.succ_pos _, hb⟩
          | succ da' =>
              cases db with
              | zero =>
                  simp only [ancSteps, Option.some.injEq] at hb
                  subst hb
                  exact Or.inr (Or.inl ⟨da' + 1, Nat.succ_pos _, ha⟩)
              | succ db' =>
                  cases ha' : ancSteps T.parent da' a with
                  | none => simp [ancSteps, ha'] at ha
                  | some pa =>
                      cases hb' : ancSteps T.parent db' b with
                      | none => simp [ancSteps, hb'] at hb
                      | some pb =>
                          simp only [ancSteps, ha', hb', Option.bind_some] at ha hb
                          by_cases hpeq : pa = pb
                          · subst hpeq
                            exact ih pa a b da' db' (by omega) hab ha' hb'
                          · exact Or.inr (Or.inr ⟨r, pa, pb, da', db', ha, hb, hpeq, ha', hb'⟩)
    rcases hsplit (du + dv) (safraRoot Q) u v du dv (le_refl _) hne hdu hdv with
      ⟨k, hk, hkv⟩ | ⟨k, hk, hku⟩ | ⟨p, c₁, c₂, k₁, k₂, hc₁, hc₂, hcne, hk₁, hk₂⟩
    · cases k with
      | zero => exact False.elim (Nat.lt_irrefl 0 hk)
      | succ k' =>
          cases hc : ancSteps T.parent k' v with
          | none => simp [ancSteps, hc] at hkv
          | some c =>
              simp only [ancSteps, hc, Option.bind_some] at hkv
              have hq_in_c : qu ∈ T.label c := validSafra_ancSteps_subset hV k' v c hc hqv_in
              exact hqu_not (Finset.mem_biUnion.mpr
                ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkv⟩, hq_in_c⟩)
    · cases k with
      | zero => exact False.elim (Nat.lt_irrefl 0 hk)
      | succ k' =>
          cases hc : ancSteps T.parent k' u with
          | none => simp [ancSteps, hc] at hku
          | some c =>
              simp only [ancSteps, hc, Option.bind_some] at hku
              have hq_in_c : qu ∈ T.label c := validSafra_ancSteps_subset hV k' u c hc hqu_in
              exact hqv_not (Finset.mem_biUnion.mpr
                ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hku⟩, hq_in_c⟩)
    · have hq₁ : qu ∈ T.label c₁ := validSafra_ancSteps_subset hV k₁ u c₁ hk₁ hqu_in
      have hq₂ : qu ∈ T.label c₂ := validSafra_ancSteps_subset hV k₂ v c₂ hk₂ hqv_in
      exact Finset.disjoint_left.mp (hV.sib_disjoint c₁ c₂ p hc₁ hc₂ hcne) hq₁ hq₂
  -- Every `f u` for `u ∈ aliveNodes T` is `some qu`, so `image f` embeds into `Finset.univ.image some`.
  have himg_sub : (aliveNodes T).image f ⊆ (Finset.univ : Finset Q).image some := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    simp only [aliveNodes, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨qu, hfu, _, _⟩ := hf u hu
    rw [hfu]
    exact Finset.mem_image_of_mem some (Finset.mem_univ qu)
  calc
    (aliveNodes T).card = ((aliveNodes T).image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((Finset.univ : Finset Q).image some).card := Finset.card_le_card himg_sub
    _ ≤ (Finset.univ : Finset Q).card := Finset.card_image_le
    _ = Fintype.card Q := Finset.card_univ

/-- The initial Safra tree `safraInit A` satisfies `ValidSafra`. -/
theorem validSafra_init {α Q : Type} [Fintype Q] [DecidableEq Q] (A : NBW α Q) :
    ValidSafra (safraInit A) where
  parent_dead := fun _ _ => rfl
  parent_subset := fun _ _ h => nomatch h
  older_sib := fun _ _ h => nomatch h
  older_irrefl := fun _ => rfl
  older_trans := fun _ _ _ h => nomatch h
  older_total := fun _ _ _ h _ _ => nomatch h
  sib_disjoint := fun _ _ _ h _ _ => nomatch h
  strict_child := fun v hv hsub => by
    have hempty : childUnion (safraInit A).label (safraInit A).parent v = ∅ := by
      simp [childUnion, safraInit]
    rw [hempty, Finset.subset_empty] at hsub
    exact hv.ne_empty hsub
  root_unique := fun v hv _ => by
    by_contra hne
    simp [safraInit, hne] at hv
  green_spec := fun _ h => False.elim (Finset.notMem_empty _ h)

/-! ### Preservation of `ValidSafra` Under `safraStep` -/

/-- Helper: in `l₁.zip l₂` with `l₁.Nodup` and `l₂.Nodup`, any pair `(v, c)` in the zip
has `v ∈ l₁`, `c ∈ l₂`, and unique lookup by either coordinate. -/
theorem spawnParentOf_spec {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : NBW α Q) {T : SafraState Q} (hV : ValidSafra T) (a : α) :
    (∀ v c, spawnParentOf (safraSpawnPairs A T a) c = some v →
      (nbwStep A (T.label v) a ∩ A.accept).Nonempty ∧ T.label c = ∅ ∧ (T.label v).Nonempty) ∧
    (∀ v c₁ c₂, spawnParentOf (safraSpawnPairs A T a) c₁ = some v →
      spawnParentOf (safraSpawnPairs A T a) c₂ = some v → c₁ = c₂) ∧
    (∀ v, (nbwStep A (T.label v) a ∩ A.accept).Nonempty →
      ∃ c, spawnParentOf (safraSpawnPairs A T a) c = some v) := by
  let N := 2 * Fintype.card Q + 1
  let need := (List.finRange N).filter (fun v => (nbwStep A (T.label v) a ∩ A.accept).Nonempty)
  let free := (List.finRange N).filter (fun v => T.label v = ∅)
  have hneed_nodup : need.Nodup := (List.nodup_finRange N).filter _
  have hfree_nodup : free.Nodup := (List.nodup_finRange N).filter _
  have hlen_le : need.length ≤ free.length := by
    have hneed_le : need.length ≤ (aliveNodes T).card := by
      have hsub : need.toFinset ⊆ aliveNodes T := by
        intro v hv
        simp only [need, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq] at hv
        obtain ⟨q', hq'⟩ := hv
        rw [Finset.mem_inter, mem_nbwStep] at hq'
        obtain ⟨⟨q, hq, _⟩, _⟩ := hq'
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨q, hq⟩⟩
      calc
        need.length = need.toFinset.card := (List.toFinset_card_of_nodup hneed_nodup).symm
        _ ≤ (aliveNodes T).card := Finset.card_le_card hsub
    have hfree_eq : free.length + (aliveNodes T).card = N := by
      have hfree_set : free.toFinset = (aliveNodes T)ᶜ := by
        ext v
        simp [free, aliveNodes, Finset.not_nonempty_iff_eq_empty]
      have hcard_free : free.length = free.toFinset.card :=
        (List.toFinset_card_of_nodup hfree_nodup).symm
      rw [hcard_free, hfree_set]
      have hsum := Finset.card_add_card_compl (aliveNodes T)
      have huniv : Fintype.card (SafraName Q) = N := Fintype.card_fin N
      omega
    have halive_le : (aliveNodes T).card ≤ Fintype.card Q := safra_alive_card_le hV
    omega
  have hzip_mem : ∀ p, p ∈ need.zip free →
      (nbwStep A (T.label p.1) a ∩ A.accept).Nonempty ∧ T.label p.2 = ∅ := by
    intro p hp
    have h1 : p.1 ∈ need := List.of_mem_zip hp |>.1
    have h2 : p.2 ∈ free := List.of_mem_zip hp |>.2
    simp only [need, free, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at h1 h2
    exact ⟨h1, h2⟩
  have hzip_nodup_fst : ((need.zip free).map Prod.fst).Nodup := by
    rw [List.map_fst_zip hlen_le]
    exact hneed_nodup
  have hzip_nodup_snd : ((need.zip free).map Prod.snd).Nodup := by
    have hsub : ∀ {α β : Type} (l₁ : List α) (l₂ : List β),
        ((l₁.zip l₂).map Prod.snd).Sublist l₂ := by
      intro α β l₁
      induction l₁ with
      | nil => intro l₂; simp
      | cons a l₁ ih =>
          intro l₂
          cases l₂ with
          | nil => simp
          | cons b l₂ =>
              simp only [List.zip_cons_cons, List.map_cons]
              exact (ih l₂).cons_cons b
    exact hfree_nodup.sublist (hsub need free)
  have hfind_iff : ∀ c v, spawnParentOf (need.zip free) c = some v ↔ (v, c) ∈ need.zip free := by
    intro c v
    constructor
    · intro h
      simp only [spawnParentOf, Option.map_eq_some_iff] at h
      obtain ⟨⟨v', c'⟩, hfind, hv'⟩ := h
      have hmem := List.mem_of_find?_eq_some hfind
      have hpred := List.find?_some hfind
      simp only [beq_iff_eq] at hpred
      subst hpred; subst hv'
      exact hmem
    · intro hmem
      cases hf : (need.zip free).find? (fun p => p.2 == c) with
      | none =>
          exfalso
          exact (List.find?_eq_none.mp hf (v, c) hmem) (by simp)
      | some p =>
          have hpmem := List.mem_of_find?_eq_some hf
          have hpc : p.2 = c := by
            have hpred := List.find?_some hf
            simpa using hpred
          have hpeq : p = (v, c) := by
            have hinj : ∀ (L : List (SafraName Q × SafraName Q)),
                (L.map Prod.snd).Nodup → ∀ a b, a ∈ L → b ∈ L → a.2 = b.2 → a = b := by
              intro L
              induction L with
              | nil => intro _ _ _ h; cases h
              | cons x xs ih =>
                  intro hnd a b ha hb heq
                  simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
                  simp only [List.mem_cons] at ha hb
                  rcases ha with rfl | ha <;> rcases hb with rfl | hb
                  · rfl
                  · exact False.elim (hnd.1 ⟨b, hb, heq.symm⟩)
                  · exact False.elim (hnd.1 ⟨a, ha, heq⟩)
                  · exact ih hnd.2 a b ha hb heq
            exact hinj (need.zip free) hzip_nodup_snd p (v, c) hpmem hmem hpc
          simp [spawnParentOf, hf, hpeq]
  refine ⟨?_, ?_, ?_⟩
  · intro v c h
    have hmem : (v, c) ∈ need.zip free := (hfind_iff c v).mp h
    obtain ⟨hacc, hc0⟩ := hzip_mem (v, c) hmem
    have ⟨q', hq'⟩ := hacc
    rw [Finset.mem_inter, mem_nbwStep] at hq'
    obtain ⟨⟨q, hq, _⟩, _⟩ := hq'
    exact ⟨hacc, hc0, ⟨q, hq⟩⟩
  · intro v c₁ c₂ h1 h2
    have hm1 : (v, c₁) ∈ need.zip free := (hfind_iff c₁ v).mp h1
    have hm2 : (v, c₂) ∈ need.zip free := (hfind_iff c₂ v).mp h2
    have hinj : ∀ (L : List (SafraName Q × SafraName Q)),
        (L.map Prod.fst).Nodup → ∀ a b, a ∈ L → b ∈ L → a.1 = b.1 → a = b := by
      intro L
      induction L with
      | nil => intro _ _ _ h; cases h
      | cons x xs ih =>
          intro hnd a b ha hb heq
          simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
          simp only [List.mem_cons] at ha hb
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · rfl
          · exact False.elim (hnd.1 ⟨b, hb, heq.symm⟩)
          · exact False.elim (hnd.1 ⟨a, ha, heq⟩)
          · exact ih hnd.2 a b ha hb heq
    have heq := hinj (need.zip free) hzip_nodup_fst (v, c₁) (v, c₂) hm1 hm2 rfl
    exact congrArg Prod.snd heq
  · intro v hv
    have hvmem : v ∈ need := by
      simp [need, List.mem_finRange, hv]
    have hvmap : v ∈ (need.zip free).map Prod.fst := by
      rw [List.map_fst_zip hlen_le]
      exact hvmem
    rw [List.mem_map] at hvmap
    obtain ⟨⟨v', c⟩, hmem, hv'⟩ := hvmap
    dsimp at hv'
    rw [hv'] at hmem
    exact ⟨c, (hfind_iff c v).mpr hmem⟩

/-- In any valid Safra tree, `safraRoot Q` never has a parent. -/
theorem validSafra_root_parent_none {Q : Type} [Fintype Q] [DecidableEq Q] {T : SafraState Q}
    (hV : ValidSafra T) : T.parent (safraRoot Q) = none := by
  cases hp : T.parent (safraRoot Q) with
  | none => rfl
  | some p =>
      exfalso
      have hrne : (T.label (safraRoot Q)).Nonempty := by
        by_contra h0
        rw [Finset.not_nonempty_iff_eq_empty] at h0
        have heq := (hV.parent_dead (safraRoot Q) h0).symm.trans hp
        cases heq
      have hpne : (T.label p).Nonempty := hrne.mono (hV.parent_subset _ _ hp)
      obtain ⟨k, _, hk⟩ := validSafra_reaches_root hV hpne
      have hcyc : ancSteps T.parent (k + 1) (safraRoot Q) = some (safraRoot Q) := by
        rw [ancSteps_succ_right, hp, Option.bind_some]
        exact hk
      have hcard := validSafra_ancSteps_card hV (k + 1) (safraRoot Q) (safraRoot Q) hcyc
      omega

/-- If `safraRoot Q` is dead in a valid Safra tree, every node in the tree is dead. -/
theorem validSafra_all_dead_of_root_dead {Q : Type} [Fintype Q] [DecidableEq Q] {T : SafraState Q}
    (hV : ValidSafra T) (h0 : T.label (safraRoot Q) = ∅) (v : SafraName Q) :
    T.label v = ∅ := by
  by_contra hne
  have hv : (T.label v).Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
  obtain ⟨k, _, hk⟩ := validSafra_reaches_root hV hv
  have hsub := validSafra_ancSteps_subset hV k v (safraRoot Q) hk
  rw [h0, Finset.subset_empty] at hsub
  exact hne hsub

/-- Non-spawned nodes have the same ancestor chains under `safraParent2` as under `T.parent`. -/
theorem safraParent2_ancSteps_old {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : NBW α Q) {T : SafraState Q} (hV : ValidSafra T) (a : α) :
    ∀ k u, spawnParentOf (safraSpawnPairs A T a) u = none →
      ancSteps (safraParent2 A T a) k u = ancSteps T.parent k u := by
  intro k
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
      intro u hu
      rw [ancSteps_succ_right, ancSteps_succ_right]
      have hp2 : safraParent2 A T a u = T.parent u := by simp [safraParent2, hu]
      rw [hp2]
      cases hpu : T.parent u with
      | none => rfl
      | some p =>
          simp only [Option.bind_some]
          have hpne : (T.label p).Nonempty := by
            have hune : (T.label u).Nonempty := by
              by_contra h0
              rw [Finset.not_nonempty_iff_eq_empty] at h0
              have heq := (hV.parent_dead u h0).symm.trans hpu
              cases heq
            exact hune.mono (hV.parent_subset u p hpu)
          have hpold : spawnParentOf (safraSpawnPairs A T a) p = none := by
            cases hsp : spawnParentOf (safraSpawnPairs A T a) p with
            | none => rfl
            | some v =>
                exfalso
                have hp0 := ((spawnParentOf_spec A hV a).1 v p hsp).2.1
                exact hpne.ne_empty hp0
          exact ih p hpold

/-- Every `ancSteps` chain in `safraParent2` has length strictly less than `2 * |Q| + 1`. -/
theorem safraParent2_ancSteps_lt {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : NBW α Q) {T : SafraState Q} (hV : ValidSafra T) (a : α)
    {k : ℕ} {u x : SafraName Q} (h : ancSteps (safraParent2 A T a) k u = some x) :
    k < 2 * Fintype.card Q + 1 := by
  cases hsp : spawnParentOf (safraSpawnPairs A T a) u with
  | none =>
      rw [safraParent2_ancSteps_old A hV a k u hsp] at h
      cases k with
      | zero => exact Nat.succ_pos _
      | succ k' =>
          have hlt := validSafra_ancSteps_lt hV (Nat.succ_pos _) h
          omega
  | some v =>
      have hvne : (T.label v).Nonempty := ((spawnParentOf_spec A hV a).1 v u hsp).2.2
      have hQpos : 0 < Fintype.card Q := by
        have h1 : 1 ≤ (T.label v).card := Finset.one_le_card.mpr hvne
        have h2 : (T.label v).card ≤ Fintype.card Q := Finset.card_le_univ _
        omega
      cases k with
      | zero => exact Nat.succ_pos _
      | succ k' =>
          rw [ancSteps_succ_right] at h
          have hp2 : safraParent2 A T a u = some v := by simp [safraParent2, hsp]
          rw [hp2, Option.bind_some] at h
          have hvold : spawnParentOf (safraSpawnPairs A T a) v = none := by
            cases hspv : spawnParentOf (safraSpawnPairs A T a) v with
            | none => rfl
            | some v' =>
                exfalso
                exact hvne.ne_empty ((spawnParentOf_spec A hV a).1 v' v hspv).2.1
          rw [safraParent2_ancSteps_old A hV a k' v hvold] at h
          cases k' with
          | zero => omega
          | succ k'' =>
              have hlt := validSafra_ancSteps_lt hV (Nat.succ_pos _) h
              omega

/-- Reflexivity of `isAnc` on `SafraName Q`. -/
theorem isAnc_self {Q : Type} [Fintype Q]
    (parent : SafraName Q → Option (SafraName Q)) (u : SafraName Q) :
    isAnc parent u u = true := by
  rw [isAnc_eq_true]
  exact ⟨⟨0, Nat.succ_pos _⟩, rfl⟩

/-- Stepping from a child `c` to its parent `p` lifts `isAnc` in `safraParent2`. -/
theorem isAnc_of_parent2 {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : NBW α Q) {T : SafraState Q} (hV : ValidSafra T) (a : α)
    {c p x : SafraName Q} (hcp : safraParent2 A T a c = some p)
    (hx : isAnc (safraParent2 A T a) x p = true) :
    isAnc (safraParent2 A T a) x c = true := by
  rw [isAnc_eq_true] at hx ⊢
  obtain ⟨k, hk⟩ := hx
  have hstep : ancSteps (safraParent2 A T a) (k.1 + 1) c = some x := by
    rw [ancSteps_succ_right, hcp, Option.bind_some]
    exact hk
  exact ⟨⟨k.1 + 1, safraParent2_ancSteps_lt A hV a hstep⟩, hstep⟩

/-- Stepping from a child `c` to its parent `p` lifts `isAnc` to `isStrictAnc` in `safraParent2`. -/
theorem isStrictAnc_of_parent2 {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : NBW α Q) {T : SafraState Q} (hV : ValidSafra T) (a : α)
    {c p x : SafraName Q} (hcp : safraParent2 A T a c = some p)
    (hx : isAnc (safraParent2 A T a) x p = true) :
    isStrictAnc (safraParent2 A T a) x c = true := by
  rw [isAnc_eq_true] at hx
  rw [isStrictAnc_eq_true]
  obtain ⟨k, hk⟩ := hx
  have hstep : ancSteps (safraParent2 A T a) (k.1 + 1) c = some x := by
    rw [ancSteps_succ_right, hcp, Option.bind_some]
    exact hk
  exact ⟨⟨k.1 + 1, safraParent2_ancSteps_lt A hV a hstep⟩, Nat.succ_pos _, hstep⟩

/-- If `x` is a strict ancestor of `p` and `p` is the parent of `c`, then `x` is a strict
ancestor of `c` in `safraParent2`. -/
theorem isStrictAnc_step_child {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : NBW α Q) {T : SafraState Q} (hV : ValidSafra T) (a : α)
    {c p x : SafraName Q} (hcp : safraParent2 A T a c = some p)
    (hx : isStrictAnc (safraParent2 A T a) x p = true) :
    isStrictAnc (safraParent2 A T a) x c = true := by
  rw [isStrictAnc_eq_true] at hx
  obtain ⟨k, _, hk⟩ := hx
  exact isStrictAnc_of_parent2 A hV a hcp (isAnc_eq_true.mpr ⟨k, hk⟩)

/-- `safraParent2` keeps `safraRoot Q` parentless. -/
theorem safraParent2_root_none {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : NBW α Q) {T : SafraState Q} (hV : ValidSafra T) (a : α) :
    safraParent2 A T a (safraRoot Q) = none := by
  cases hsp : spawnParentOf (safraSpawnPairs A T a) (safraRoot Q) with
  | none =>
      simp [safraParent2, hsp, validSafra_root_parent_none hV]
  | some v =>
      exfalso
      have hspec := (spawnParentOf_spec A hV a).1 v (safraRoot Q) hsp
      have hv0 := validSafra_all_dead_of_root_dead hV hspec.2.1 v
      exact hspec.2.2.ne_empty hv0

/-- Properties of `safraOlder2`: shared parent, irreflexivity, transitivity, and totality. -/
theorem safraOlder2_props {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : NBW α Q) {T : SafraState Q} (hV : ValidSafra T) (a : α) :
    (∀ u w, safraOlder2 A T a u w = true →
      ∃ p, safraParent2 A T a u = some p ∧ safraParent2 A T a w = some p) ∧
    (∀ u, safraOlder2 A T a u u = false) ∧
    (∀ u v w, safraOlder2 A T a u v = true → safraOlder2 A T a v w = true →
      safraOlder2 A T a u w = true) ∧
    (∀ u w p, safraParent2 A T a u = some p → safraParent2 A T a w = some p → u ≠ w →
      safraOlder2 A T a u w = true ∨ safraOlder2 A T a w u = true) := by
  have hsp := spawnParentOf_spec A hV a
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u w h
    simp only [safraOlder2] at h
    cases hu : spawnParentOf (safraSpawnPairs A T a) u with
    | some _ => rw [hu] at h; simp at h
    | none =>
        cases hw : spawnParentOf (safraSpawnPairs A T a) w with
        | none =>
            rw [hu, hw] at h
            obtain ⟨p, hpu, hpw⟩ := hV.older_sib u w h
            exact ⟨p, by simp [safraParent2, hu, hpu], by simp [safraParent2, hw, hpw]⟩
        | some v =>
            rw [hu, hw] at h
            simp only [beq_iff_eq] at h
            exact ⟨v, by simp [safraParent2, hu, h], by simp [safraParent2, hw]⟩
  · intro u
    simp only [safraOlder2]
    cases hu : spawnParentOf (safraSpawnPairs A T a) u with
    | none => exact hV.older_irrefl u
    | some _ => rfl
  · intro u v w h1 h2
    simp only [safraOlder2] at h1 h2 ⊢
    cases hu : spawnParentOf (safraSpawnPairs A T a) u with
    | some _ => rw [hu] at h1; simp at h1
    | none =>
        cases hv : spawnParentOf (safraSpawnPairs A T a) v with
        | some _ => rw [hv] at h2; simp at h2
        | none =>
            cases hw : spawnParentOf (safraSpawnPairs A T a) w with
            | none =>
                rw [hu, hv] at h1
                rw [hv, hw] at h2
                exact hV.older_trans u v w h1 h2
            | some p =>
                rw [hu, hv] at h1
                rw [hv, hw] at h2
                simp only [beq_iff_eq] at h2 ⊢
                obtain ⟨p', hpu, hpv⟩ := hV.older_sib u v h1
                have heq : p' = p := Option.some.inj (hpv.symm.trans h2)
                subst heq
                exact hpu
  · intro u w p hpu hpw hne
    simp only [safraParent2] at hpu hpw
    simp only [safraOlder2]
    cases hu : spawnParentOf (safraSpawnPairs A T a) u with
    | none =>
        cases hw : spawnParentOf (safraSpawnPairs A T a) w with
        | none =>
            rw [hu] at hpu; rw [hw] at hpw
            exact hV.older_total u w p hpu hpw hne
        | some vw =>
            rw [hu] at hpu; rw [hw] at hpw
            have heq : vw = p := Option.some.inj hpw
            subst heq
            left; simp [hpu]
    | some vu =>
        cases hw : spawnParentOf (safraSpawnPairs A T a) w with
        | none =>
            rw [hu] at hpu; rw [hw] at hpw
            have heq : vu = p := Option.some.inj hpu
            subst heq
            right; simp [hpw]
        | some vw =>
            rw [hu] at hpu; rw [hw] at hpw
            have heq1 : vu = p := Option.some.inj hpu
            have heq2 : vw = p := Option.some.inj hpw
            rw [heq1] at hu
            rw [heq2] at hw
            exact False.elim (hne (hsp.2.1 p u w hu hw))

/-- Child-subset relation after Step 2 (`safraLabel2`). -/
theorem safraLabel2_subset {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : NBW α Q) {T : SafraState Q} (hV : ValidSafra T) (a : α)
    {c p : SafraName Q} (hcp : safraParent2 A T a c = some p) :
    safraLabel2 A T a c ⊆ safraLabel2 A T a p := by
  have hsp := spawnParentOf_spec A hV a
  have hp_old : spawnParentOf (safraSpawnPairs A T a) p = none := by
    cases hspp : spawnParentOf (safraSpawnPairs A T a) p with
    | none => rfl
    | some vp =>
        exfalso
        have hp0 := (hsp.1 vp p hspp).2.1
        cases hspc : spawnParentOf (safraSpawnPairs A T a) c with
        | some vc =>
            simp only [safraParent2, hspc, Option.some.injEq] at hcp
            subst hcp
            exact (hsp.1 vc c hspc).2.2.ne_empty hp0
        | none =>
            simp only [safraParent2, hspc] at hcp
            have hcne : (T.label c).Nonempty := by
              by_contra h0
              rw [Finset.not_nonempty_iff_eq_empty] at h0
              have heq := (hV.parent_dead c h0).symm.trans hcp
              cases heq
            exact (hcne.mono (hV.parent_subset c p hcp)).ne_empty hp0
  simp only [safraLabel2, hp_old]
  cases hspc : spawnParentOf (safraSpawnPairs A T a) c with
  | some vc =>
      simp only [safraParent2, hspc, Option.some.injEq] at hcp
      subst hcp
      exact Finset.inter_subset_left
  | none =>
      simp only [safraParent2, hspc] at hcp
      intro q hq
      rw [mem_nbwStep] at hq ⊢
      obtain ⟨q₀, hq₀, hst⟩ := hq
      exact ⟨q₀, hV.parent_subset c p hcp hq₀, hst⟩

/-- Child-subset relation after Step 3 (`safraLabel3`). -/
theorem safraLabel3_subset {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : NBW α Q) {T : SafraState Q} (hV : ValidSafra T) (a : α)
    {c p : SafraName Q} (hcp : safraParent2 A T a c = some p) :
    safraLabel3 A T a c ⊆ safraLabel3 A T a p := by
  intro q hq
  simp only [safraLabel3, Finset.mem_sdiff] at hq ⊢
  refine ⟨safraLabel2_subset A hV a hcp hq.1, fun hst => hq.2 ?_⟩
  simp only [safraStolen, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    List.any_eq_true, List.mem_finRange, Bool.and_eq_true] at hst ⊢
  obtain ⟨y, ⟨x, hxp, hyx⟩, hqy⟩ := hst
  exact ⟨y, ⟨x, isAnc_of_parent2 A hV a hcp hxp, hyx⟩, hqy⟩

/-- Distinct siblings have disjoint labels after Step 3 (`safraLabel3`). -/
theorem safraLabel3_sib_disjoint {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : NBW α Q) {T : SafraState Q} (hV : ValidSafra T) (a : α)
    {u w p : SafraName Q} (hu : safraParent2 A T a u = some p)
    (hw : safraParent2 A T a w = some p) (hne : u ≠ w) :
    Disjoint (safraLabel3 A T a u) (safraLabel3 A T a w) := by
  rw [Finset.disjoint_left]
  intro q hqu hqw
  rcases (safraOlder2_props A hV a).2.2.2 u w p hu hw hne with ho | ho
  · simp only [safraLabel3, Finset.mem_sdiff] at hqu hqw
    apply hqw.2
    simp only [safraStolen, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      List.any_eq_true, List.mem_finRange, Bool.and_eq_true]
    exact ⟨u, ⟨w, isAnc_self _ w, ho⟩, hqu.1⟩
  · simp only [safraLabel3, Finset.mem_sdiff] at hqu hqw
    apply hqu.2
    simp only [safraStolen, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      List.any_eq_true, List.mem_finRange, Bool.and_eq_true]
    exact ⟨w, ⟨u, isAnc_self _ u, ho⟩, hqw.1⟩

/-- The root `safraRoot Q` has no states stolen in Step 3 and is never wiped in Step 5. -/
theorem safraLabel3_root {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : NBW α Q) {T : SafraState Q} (hV : ValidSafra T) (a : α) :
    safraLabel3 A T a (safraRoot Q) = nbwStep A (T.label (safraRoot Q)) a ∧
    safraWiped A T a (safraRoot Q) = false := by
  have hp0 : safraParent2 A T a (safraRoot Q) = none := safraParent2_root_none A hV a
  have hsp0 : spawnParentOf (safraSpawnPairs A T a) (safraRoot Q) = none := by
    cases h : spawnParentOf (safraSpawnPairs A T a) (safraRoot Q) with
    | none => rfl
    | some v =>
        exfalso
        have hspec := (spawnParentOf_spec A hV a).1 v (safraRoot Q) h
        exact hspec.2.2.ne_empty (validSafra_all_dead_of_root_dead hV hspec.2.1 v)
  have hanc0 : ∀ x, isAnc (safraParent2 A T a) x (safraRoot Q) = true → x = safraRoot Q := by
    intro x hx
    rw [isAnc_eq_true] at hx
    obtain ⟨k, hk⟩ := hx
    cases hk0 : k.1 with
    | zero =>
        rw [hk0] at hk
        exact (Option.some.inj hk).symm
    | succ k' =>
        rw [hk0, ancSteps_succ_right, hp0] at hk
        simp at hk
  have hsanc0 : ∀ x, isStrictAnc (safraParent2 A T a) x (safraRoot Q) = false := by
    intro x
    cases h : isStrictAnc (safraParent2 A T a) x (safraRoot Q) with
    | false => rfl
    | true =>
        exfalso
        rw [isStrictAnc_eq_true] at h
        obtain ⟨k, hkpos, hk⟩ := h
        cases hk0 : k.1 with
        | zero => omega
        | succ k' =>
            rw [hk0, ancSteps_succ_right, hp0] at hk
            simp at hk
  constructor
  · have hst0 : safraStolen A T a (safraRoot Q) = ∅ := by
      ext q
      simp only [safraStolen, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        List.any_eq_true, List.mem_finRange, Bool.and_eq_true, Finset.notMem_empty, iff_false]
      rintro ⟨y, ⟨x, hx, hyx⟩, _⟩
      have hxeq := hanc0 x hx
      subst hxeq
      obtain ⟨p, _, hp0'⟩ := (safraOlder2_props A hV a).1 y (safraRoot Q) hyx
      rw [hp0] at hp0'
      cases hp0'
    simp [safraLabel3, safraLabel2, hsp0, hst0]
  · simp [safraWiped, hsanc0]

/-- If a child `c` survives Steps 4–5, its parent `p` also survives Steps 4–5. -/
theorem safraSurvives_parent {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : NBW α Q) {T : SafraState Q} (hV : ValidSafra T) (a : α)
    {c p : SafraName Q} (hcp : safraParent2 A T a c = some p)
    (hc : safraSurvives A T a c = true) :
    safraSurvives A T a p = true := by
  simp only [safraSurvives, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc ⊢
  refine ⟨hc.1.mono (safraLabel3_subset A hV a hcp), ?_⟩
  cases hw : safraWiped A T a p with
  | false => rfl
  | true =>
      exfalso
      simp only [safraWiped, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true] at hw
      obtain ⟨x, hxanc, hxgr⟩ := hw
      have hwc : safraWiped A T a c = true := by
        simp only [safraWiped, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
        exact ⟨x, isStrictAnc_step_child A hV a hcp hxanc, hxgr⟩
      rw [hc.2] at hwc
      cases hwc

/-- Preservation of `ValidSafra` under `safraStep`. -/
theorem validSafra_step {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : NBW α Q) {T : SafraState Q} (hV : ValidSafra T) (a : α) :
    ValidSafra (safraStep A T a) := by
  have ho2 := safraOlder2_props A hV a
  have hsp := spawnParentOf_spec A hV a
  refine
    { parent_dead := ?_
      parent_subset := ?_
      older_sib := ?_
      older_irrefl := ?_
      older_trans := ?_
      older_total := ?_
      sib_disjoint := ?_
      strict_child := ?_
      root_unique := ?_
      green_spec := ?_ }
  · intro v hv
    simp only [safraStep] at hv ⊢
    by_cases hs : safraSurvives A T a v = true
    · exfalso
      simp only [hs, ↓reduceIte] at hv
      simp only [safraSurvives, Bool.and_eq_true, decide_eq_true_eq] at hs
      exact hs.1.ne_empty hv
    · simp [hs]
  · intro c p hcp
    simp only [safraStep] at hcp ⊢
    by_cases hsc : safraSurvives A T a c = true
    · simp only [hsc, ↓reduceIte] at hcp ⊢
      have hsp_surv := safraSurvives_parent A hV a hcp hsc
      simp only [hsp_surv, ↓reduceIte]
      exact safraLabel3_subset A hV a hcp
    · simp [hsc] at hcp
  · intro u w h
    simp only [safraStep, Bool.and_eq_true] at h ⊢
    obtain ⟨⟨hu, hw⟩, ho⟩ := h
    obtain ⟨p, hpu, hpw⟩ := ho2.1 u w ho
    exact ⟨p, by simp [hu, hpu], by simp [hw, hpw]⟩
  · intro u
    simp [safraStep, ho2.2.1 u]
  · intro u v w h1 h2
    simp only [safraStep, Bool.and_eq_true] at h1 h2 ⊢
    exact ⟨⟨h1.1.1, h2.1.2⟩, ho2.2.2.1 u v w h1.2 h2.2⟩
  · intro u w p hu hw hne
    simp only [safraStep] at hu hw ⊢
    by_cases hsu : safraSurvives A T a u = true
    · by_cases hsw : safraSurvives A T a w = true
      · simp only [hsu, hsw, ↓reduceIte] at hu hw
        rcases ho2.2.2.2 u w p hu hw hne with h | h
        · left; simp [hsu, hsw, h]
        · right; simp [hsu, hsw, h]
      · simp [hsw] at hw
    · simp [hsu] at hu
  · intro u w p hu hw hne
    simp only [safraStep] at hu hw ⊢
    by_cases hsu : safraSurvives A T a u = true
    · by_cases hsw : safraSurvives A T a w = true
      · simp only [hsu, hsw, ↓reduceIte] at hu hw ⊢
        exact safraLabel3_sib_disjoint A hV a hu hw hne
      · simp [hsw] at hw
    · simp [hsu] at hu
  · intro v hv hsub
    simp only [safraStep] at hv hsub
    by_cases hsv : safraSurvives A T a v = true
    · simp only [hsv, ↓reduceIte] at hv hsub
      by_cases hgr : safraIsGreen A T a v = true
      · have hempty : childUnion (safraStep A T a).label (safraStep A T a).parent v = ∅ := by
          ext q
          simp only [childUnion, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false]
          rintro ⟨c, hc, _⟩
          simp only [safraStep] at hc
          by_cases hsc : safraSurvives A T a c = true
          · simp only [hsc, ↓reduceIte] at hc
            have hwc : safraWiped A T a c = true := by
              simp only [safraWiped, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
              exact ⟨v, isStrictAnc_of_parent2 A hV a hc (isAnc_self _ v), hgr⟩
            simp only [safraSurvives, Bool.and_eq_true, Bool.not_eq_true'] at hsc
            rw [hsc.2] at hwc
            cases hwc
          · simp [hsc] at hc
        change safraLabel3 A T a v ⊆
          childUnion (safraStep A T a).label (safraStep A T a).parent v at hsub
        rw [hempty, Finset.subset_empty] at hsub
        exact hv.ne_empty hsub
      · have hcu_sub : childUnion (safraStep A T a).label (safraStep A T a).parent v ⊆
            childUnion (safraLabel3 A T a) (safraParent2 A T a) v := by
          intro q hq
          simp only [childUnion, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
            true_and] at hq ⊢
          obtain ⟨c, hcp, hqc⟩ := hq
          simp only [safraStep] at hcp hqc
          by_cases hsc : safraSurvives A T a c = true
          · simp only [hsc, ↓reduceIte] at hcp hqc
            exact ⟨c, hcp, hqc⟩
          · simp [hsc] at hcp
        have htot : safraLabel3 A T a v ⊆ childUnion (safraLabel3 A T a) (safraParent2 A T a) v :=
          hsub.trans hcu_sub
        have hgr_true : safraIsGreen A T a v = true := by
          simp [safraIsGreen, hv, htot]
        exact hgr hgr_true
    · simp [hsv] at hv
  · intro v hv hp
    simp only [safraStep] at hv hp
    by_cases hsv : safraSurvives A T a v = true
    · simp only [hsv, ↓reduceIte] at hv hp
      cases hspv : spawnParentOf (safraSpawnPairs A T a) v with
      | some _ => simp [safraParent2, hspv] at hp
      | none =>
          simp only [safraParent2, hspv] at hp
          have hvne : (T.label v).Nonempty := by
            obtain ⟨q', hq'⟩ := hv
            simp only [safraLabel3, Finset.mem_sdiff, safraLabel2, hspv, mem_nbwStep] at hq'
            obtain ⟨⟨q, hq, _⟩, _⟩ := hq'
            exact ⟨q, hq⟩
          exact hV.root_unique v hvne hp
    · simp [hsv] at hv
  · intro v hv
    simp only [safraStep, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hv
    obtain ⟨hsv, hgr⟩ := hv
    have hvne : ((safraStep A T a).label v).Nonempty := by
      simp only [safraStep, hsv, ↓reduceIte]
      simp only [safraSurvives, Bool.and_eq_true, decide_eq_true_eq] at hsv
      exact hsv.1
    refine ⟨hvne, fun c hc => ?_⟩
    simp only [safraStep] at hc
    by_cases hsc : safraSurvives A T a c = true
    · simp only [hsc, ↓reduceIte] at hc
      have hwc : safraWiped A T a c = true := by
        simp only [safraWiped, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
        exact ⟨v, isStrictAnc_of_parent2 A hV a hc (isAnc_self _ v), hgr⟩
      simp only [safraSurvives, Bool.and_eq_true, Bool.not_eq_true'] at hsc
      rw [hsc.2] at hwc
      cases hwc
    · simp [hsc] at hc

/-- Every state along a run of `safraDMA A` satisfies `ValidSafra`. -/
theorem validSafra_run {α Q : Type} [Fintype Q] [DecidableEq Q] (A : NBW α Q)
    (w : OmegaWord α) (t : ℕ) :
    ValidSafra ((safraDMA A).run w t) := by
  induction t with
  | zero => exact validSafra_init A
  | succ t ih => exact validSafra_step A ih (w t)

/-! ### Soundness and Completeness of `safraDMA` -/

/-- One-step backward tracking for surviving non-spawned nodes: any state in `(safraStep A T a).label v`
comes from a state in `T.label v` via `A.step` whenever `(T.label v).Nonempty`. -/
theorem safraStep_label_back {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : NBW α Q) {T : SafraState Q} (hV : ValidSafra T) (a : α)
    {v : SafraName Q} (hv : (T.label v).Nonempty)
    {q' : Q} (hq' : q' ∈ (safraStep A T a).label v) :
    ∃ q ∈ T.label v, q' ∈ A.step q a := by
  have hv_old : spawnParentOf (safraSpawnPairs A T a) v = none := by
    cases h : spawnParentOf (safraSpawnPairs A T a) v with
    | none => rfl
    | some p => exfalso; exact hv.ne_empty ((spawnParentOf_spec A hV a).1 p v h).2.1
  simp only [safraStep] at hq'
  by_cases hs : safraSurvives A T a v = true
  · simp only [hs, ↓reduceIte, safraLabel3, Finset.mem_sdiff, safraLabel2, hv_old,
      mem_nbwStep] at hq'
    exact hq'.1
  · simp [hs] at hq'

/-- Multi-step backward tracking for a node `v` that stays alive throughout `[t₁, t₂]`. -/
theorem safraRun_label_back {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : NBW α Q) (w : OmegaWord α) (v : SafraName Q) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (halive : ∀ t, t₁ ≤ t → t ≤ t₂ → (((safraDMA A).run w t).label v).Nonempty) :
    ∀ q' ∈ ((safraDMA A).run w t₂).label v,
      ∃ q ∈ ((safraDMA A).run w t₁).label v, NBWPath A w t₁ t₂ q q' := by
  induction t₂ with
  | zero =>
      have h0 : t₁ = 0 := by omega
      subst h0
      intro q' hq'
      exact ⟨q', hq', nbwPath_refl A w 0 q'⟩
  | succ t₂ ih =>
      by_cases hlt : t₁ ≤ t₂
      · intro q' hq'
        have hV := validSafra_run A w t₂
        have hback := safraStep_label_back A hV (w t₂) (halive t₂ hlt (by omega)) hq'
        obtain ⟨qmid, hqmid, hstep⟩ := hback
        obtain ⟨q₀, hq₀, hp⟩ := ih hlt (fun t h1 h2 => halive t h1 (by omega)) qmid hqmid
        exact ⟨q₀, hq₀, nbwPath_step_right hp hstep⟩
      · have heq : t₁ = t₂ + 1 := by omega
        subst heq
        intro q' hq'
        exact ⟨q', hq', nbwPath_refl A w (t₂ + 1) q'⟩

/-- Every state in the root label at time `t` is reachable from `A.starts` along `[0, t]`. -/
theorem safraRun_root_back {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : NBW α Q) (w : OmegaWord α) (t : ℕ) :
    ∀ q ∈ ((safraDMA A).run w t).label (safraRoot Q),
      ∃ q₀ ∈ A.starts, NBWPath A w 0 t q₀ q := by
  induction t with
  | zero =>
      intro q hq
      simp only [DMA.run, detRun, safraDMA, safraInit, ↓reduceIte] at hq
      exact ⟨q, hq, nbwPath_refl A w 0 q⟩
  | succ t ih =>
      intro q' hq'
      have hV := validSafra_run A w t
      have hroot := (safraLabel3_root A hV (w t)).1
      change q' ∈ (safraStep A ((safraDMA A).run w t) (w t)).label (safraRoot Q) at hq'
      simp only [safraStep] at hq'
      by_cases hs : safraSurvives A ((safraDMA A).run w t) (w t) (safraRoot Q) = true
      · simp only [hs, ↓reduceIte, hroot, mem_nbwStep] at hq'
        obtain ⟨qmid, hqmid, hstep⟩ := hq'
        obtain ⟨q₀, hq₀, hp⟩ := ih qmid hqmid
        exact ⟨q₀, hq₀, nbwPath_step_right hp hstep⟩
      · simp [hs] at hq'

/-- Soundness of `safraDMA`: if some node stays alive forever and flashes green infinitely often,
then `A` accepts `w`. -/
theorem safraDMA_sound {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : NBW α Q) (w : OmegaWord α) (h : (safraDMA A).Accepts w) :
    A.Accepts w := by
  have hmem : infSet ((safraDMA A).run w) ∈ (safraDMA A).table := h
  simp only [safraDMA, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  obtain ⟨v, hvalive_inf, T_gr, hTgr_inf, hvgr_in⟩ := hmem
  obtain ⟨N₀, hN₀⟩ := infSet_stabilizes ((safraDMA A).run w)
  have halive_after : ∀ t ≥ N₀, (((safraDMA A).run w t).label v).Nonempty :=
    fun t ht => hvalive_inf _ (hN₀ t ht)
  have hgr_io : ∀ M : ℕ, ∃ t ≥ M, v ∈ ((safraDMA A).run w t).green := by
    intro M
    rw [mem_infSet] at hTgr_inf
    obtain ⟨t, ht, hteq⟩ := hTgr_inf M
    exact ⟨t, ht, hteq ▸ hvgr_in⟩
  -- Build strictly increasing sequence of green times `g : ℕ → ℕ` with `N₀ ≤ g 0`.
  have hnext : ∀ M : ℕ, ∃ t, M < t ∧ v ∈ ((safraDMA A).run w t).green := by
    intro M
    obtain ⟨t, ht, hg⟩ := hgr_io (M + 1)
    exact ⟨t, by omega, hg⟩
  let g : ℕ → ℕ := Nat.rec (Classical.choose (hnext N₀))
    (fun _ prev => Classical.choose (hnext prev))
  have hg_ge0 : N₀ < g 0 := (Classical.choose_spec (hnext N₀)).1
  have hg_green : ∀ k, v ∈ ((safraDMA A).run w (g k)).green := by
    intro k
    cases k with
    | zero => exact (Classical.choose_spec (hnext N₀)).2
    | succ k => exact (Classical.choose_spec (hnext (g k))).2
  have hg_step_lt : ∀ k, g k < g (k + 1) := fun k => (Classical.choose_spec (hnext (g k))).1
  have hg_mono : StrictMono g := strictMono_nat_of_lt_succ hg_step_lt
  have hg_ge : ∀ k, N₀ ≤ g k := fun k => le_trans (le_of_lt hg_ge0) (hg_mono.monotone (Nat.zero_le k))
  -- Apply König's lemma to `S k := ((safraDMA A).run w (g k)).label v`.
  let S : ℕ → Finset Q := fun k => ((safraDMA A).run w (g k)).label v
  refine nbw_accepts_of_accPath_chain A w g hg_mono S ?_ ?_ ?_
  · intro k
    exact halive_after (g k) (hg_ge k)
  · intro q hq
    have hV0 := validSafra_run A w (g 0)
    obtain ⟨d, _, hd⟩ := validSafra_reaches_root hV0 (halive_after (g 0) (hg_ge 0))
    have hqroot : q ∈ ((safraDMA A).run w (g 0)).label (safraRoot Q) :=
      validSafra_ancSteps_subset hV0 d v (safraRoot Q) hd hq
    exact safraRun_root_back A w (g 0) q hqroot
  · -- Key accepting-path lemma between `g k` and `g (k + 1)`.
    intro k q' hq'
    let t₁ := g k
    let t₂ := g (k + 1)
    have htlt : t₁ < t₂ := hg_step_lt k
    -- Prove by induction on `t ≥ t₁` that every state in any child of `v` at `t` comes
    -- from `S k` via an `NBWAccPath`.
    have hchild_acc : ∀ d : ℕ, t₁ + d ≤ t₂ →
        ∀ c, ((safraDMA A).run w (t₁ + d)).parent c = some v →
        ∀ q ∈ ((safraDMA A).run w (t₁ + d)).label c,
        ∃ q₀ ∈ S k, NBWAccPath A w t₁ (t₁ + d) q₀ q := by
      intro d
      induction d with
      | zero =>
          intro _ c hc
          exfalso
          have hV1 := validSafra_run A w t₁
          exact (hV1.green_spec v (hg_green k)).2 c (by simpa using hc)
      | succ d ih =>
          intro hle c hc q hq
          have hVt := validSafra_run A w (t₁ + d)
          have hteq : t₁ + (d + 1) = (t₁ + d) + 1 := by omega
          rw [hteq] at hc hq ⊢
          change (safraStep A ((safraDMA A).run w (t₁ + d)) (w (t₁ + d))).parent c = some v at hc
          change q ∈ (safraStep A ((safraDMA A).run w (t₁ + d)) (w (t₁ + d))).label c at hq
          simp only [safraStep] at hc hq
          by_cases hsc : safraSurvives A ((safraDMA A).run w (t₁ + d)) (w (t₁ + d)) c = true
          · simp only [hsc, ↓reduceIte] at hc hq
            have hq2 : q ∈ safraLabel2 A ((safraDMA A).run w (t₁ + d)) (w (t₁ + d)) c :=
              (Finset.mem_sdiff.mp hq).1
            cases hspc : spawnParentOf (safraSpawnPairs A ((safraDMA A).run w (t₁ + d)) (w (t₁ + d))) c with
            | some pv =>
                simp only [safraParent2, hspc, Option.some.injEq] at hc
                rw [hc] at hspc
                simp only [safraLabel2, hspc, Finset.mem_inter, mem_nbwStep] at hq2
                obtain ⟨⟨qmid, hqmid, hstep⟩, hqacc⟩ := hq2
                have hback := safraRun_label_back A w v (by omega : t₁ ≤ t₁ + d)
                  (fun t h1 _ => halive_after t (le_trans (hg_ge k) h1)) qmid hqmid
                obtain ⟨q₀, hq₀, hp⟩ := hback
                exact ⟨q₀, hq₀, nbwAccPath_of_path_step hp hstep hqacc⟩
            | none =>
                simp only [safraParent2, hspc] at hc
                simp only [safraLabel2, hspc, mem_nbwStep] at hq2
                obtain ⟨qmid, hqmid, hstep⟩ := hq2
                obtain ⟨q₀, hq₀, hp⟩ := ih (by omega) c hc qmid hqmid
                exact ⟨q₀, hq₀, nbwAccPath_step_right hp hstep⟩
          · simp [hsc] at hc
    -- At `t₂ = g (k + 1) = (t₂ - 1) + 1`, `v` flashes green so `label3 v ⊆ childUnion3 v`.
    have htpred : t₁ ≤ t₂ - 1 := by omega
    have htsucc : (t₂ - 1) + 1 = t₂ := by omega
    have hVprev := validSafra_run A w (t₂ - 1)
    have hgr2 : v ∈ ((safraDMA A).run w ((t₂ - 1) + 1)).green := htsucc.symm ▸ hg_green (k + 1)
    change v ∈ (safraStep A ((safraDMA A).run w (t₂ - 1)) (w (t₂ - 1))).green at hgr2
    simp only [safraStep, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true] at hgr2
    have hvgr_bool : safraIsGreen A ((safraDMA A).run w (t₂ - 1)) (w (t₂ - 1)) v = true := hgr2.2
    simp only [safraIsGreen, decide_eq_true_eq] at hvgr_bool
    have hq'3 : q' ∈ safraLabel3 A ((safraDMA A).run w (t₂ - 1)) (w (t₂ - 1)) v := by
      have hq'' : q' ∈ ((safraDMA A).run w ((t₂ - 1) + 1)).label v := htsucc.symm ▸ hq'
      change q' ∈ (safraStep A ((safraDMA A).run w (t₂ - 1)) (w (t₂ - 1))).label v at hq''
      simpa [safraStep, hgr2.1] using hq''
    have hcu := hvgr_bool.2 hq'3
    simp only [childUnion, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hcu
    obtain ⟨c, hcp2, hqc3⟩ := hcu
    have hqc2 : q' ∈ safraLabel2 A ((safraDMA A).run w (t₂ - 1)) (w (t₂ - 1)) c :=
      (Finset.mem_sdiff.mp hqc3).1
    cases hspc : spawnParentOf (safraSpawnPairs A ((safraDMA A).run w (t₂ - 1)) (w (t₂ - 1))) c with
    | some pv =>
        simp only [safraParent2, hspc, Option.some.injEq] at hcp2
        rw [hcp2] at hspc
        simp only [safraLabel2, hspc, Finset.mem_inter, mem_nbwStep] at hqc2
        obtain ⟨⟨qmid, hqmid, hstep⟩, hqacc⟩ := hqc2
        have hback := safraRun_label_back A w v htpred
          (fun t h1 _ => halive_after t (le_trans (hg_ge k) h1)) qmid hqmid
        obtain ⟨q₀, hq₀, hp⟩ := hback
        change ∃ q ∈ S k, NBWAccPath A w t₁ t₂ q q'
        rw [← htsucc]
        exact ⟨q₀, hq₀, nbwAccPath_of_path_step hp hstep hqacc⟩
    | none =>
        simp only [safraParent2, hspc] at hcp2
        simp only [safraLabel2, hspc, mem_nbwStep] at hqc2
        obtain ⟨qmid, hqmid, hstep⟩ := hqc2
        have hsub_d : t₁ + (t₂ - 1 - t₁) = t₂ - 1 := by omega
        obtain ⟨q₀, hq₀, hp⟩ := hchild_acc (t₂ - 1 - t₁) (by omega) c
          (hsub_d.symm ▸ hcp2) qmid (hsub_d.symm ▸ hqmid)
        rw [hsub_d] at hp
        change ∃ q ∈ S k, NBWAccPath A w t₁ t₂ q q'
        rw [← htsucc]
        exact ⟨q₀, hq₀, nbwAccPath_step_right hp hstep⟩

/-- Helper for Completeness: in Step 3 (`safraLabel3`), if `q ∈ safraLabel3 A T a v` and
`q ∈ safraLabel2 A T a c` for some child `c` of `v`, then there is a child `c'` of `v`
with `q ∈ safraLabel3 A T a c'` and either `c' = c` or `safraOlder2 A T a c' c = true`. -/
theorem safraLabel3_oldest_child {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : NBW α Q) {T : SafraState Q} (hV : ValidSafra T) (a : α)
    {v c : SafraName Q} {q : Q}
    (hqv : q ∈ safraLabel3 A T a v)
    (hcp : safraParent2 A T a c = some v)
    (hqc : q ∈ safraLabel2 A T a c) :
    ∃ c', safraParent2 A T a c' = some v ∧ q ∈ safraLabel3 A T a c' ∧
      (c' = c ∨ safraOlder2 A T a c' c = true) := by
  have ho2 := safraOlder2_props A hV a
  let C : Finset (SafraName Q) := Finset.univ.filter (fun u =>
    safraParent2 A T a u = some v ∧ q ∈ safraLabel2 A T a u ∧
    (u = c ∨ safraOlder2 A T a u c = true))
  have hc_mem : c ∈ C := by simp [C, hcp, hqc]
  -- Pick `c' ∈ C` minimizing the number of older siblings in `C`.
  let olderCount : SafraName Q → ℕ := fun u =>
    (C.filter (fun y => safraOlder2 A T a y u = true)).card
  have hCne : C.Nonempty := ⟨c, hc_mem⟩
  obtain ⟨c', hc'C, hmin⟩ := Finset.exists_min_image C olderCount hCne
  have hc'spec := hc'C
  simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at hc'spec
  refine ⟨c', hc'spec.1, ?_, hc'spec.2.2⟩
  simp only [safraLabel3, Finset.mem_sdiff]
  refine ⟨hc'spec.2.1, fun hst => ?_⟩
  simp only [safraStolen, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true] at hst
  obtain ⟨y, ⟨x, hxc', hyx⟩, hqy⟩ := hst
  rw [isAnc_eq_true] at hxc'
  obtain ⟨k, hk⟩ := hxc'
  cases hk0 : k.1 with
  | zero =>
      rw [hk0] at hk
      have hxeq : x = c' := (Option.some.inj hk).symm
      rw [hxeq] at hyx
      -- `y` is an older sibling of `c'` with `q ∈ label2 y`, contradicting minimality of `c'`.
      obtain ⟨py, hpy, hpc'⟩ := ho2.1 y c' hyx
      have hpyv : py = v := Option.some.inj (hpc'.symm.trans hc'spec.1)
      rw [hpyv] at hpy
      have hyC : y ∈ C := by
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hpy, hqy, ?_⟩
        rcases hc'spec.2.2 with rfl | hc'c
        · exact Or.inr hyx
        · exact Or.inr (ho2.2.2.1 y c' c hyx hc'c)
      have hssub : C.filter (fun z => safraOlder2 A T a z y = true) ⊂
          C.filter (fun z => safraOlder2 A T a z c' = true) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro z hz
          simp only [Finset.mem_filter] at hz ⊢
          exact ⟨hz.1, ho2.2.2.1 z y c' hz.2 hyx⟩
        · intro heq
          have hyin : y ∈ C.filter (fun z => safraOlder2 A T a z c' = true) :=
            Finset.mem_filter.mpr ⟨hyC, hyx⟩
          rw [← heq, Finset.mem_filter] at hyin
          have hirr := ho2.2.1 y
          rw [hirr] at hyin
          exact Bool.noConfusion hyin.2
      have hlt : olderCount y < olderCount c' := Finset.card_lt_card hssub
      have hle : olderCount c' ≤ olderCount y := hmin y hyC
      omega
  | succ k' =>
      -- `x` is an ancestor of `v`, so `q ∈ safraStolen A T a v`, contradicting `hqv`.
      rw [hk0, ancSteps_succ_right, hc'spec.1, Option.bind_some] at hk
      have hxv : isAnc (safraParent2 A T a) x v = true := by
        rw [isAnc_eq_true]
        exact ⟨⟨k', safraParent2_ancSteps_lt A hV a hk⟩, hk⟩
      have hqvst : q ∈ safraStolen A T a v := by
        simp only [safraStolen, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
        exact ⟨y, ⟨x, hxv, hyx⟩, hqy⟩
      exact (Finset.mem_sdiff.mp hqv).2 hqvst

/-- Completeness of `safraDMA`: every word accepted by `A` is accepted by `safraDMA A`. -/
theorem safraDMA_complete {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : NBW α Q) (w : OmegaWord α) (h : A.Accepts w) :
    (safraDMA A).Accepts w := by
  obtain ⟨r, hr, hracc⟩ := h
  -- First, `r t ∈ label (safraRoot Q)` for all `t`.
  have hroot_mem : ∀ t : ℕ, r t ∈ ((safraDMA A).run w t).label (safraRoot Q) := by
    intro t
    induction t with
    | zero =>
        simp only [DMA.run, detRun, safraDMA, safraInit, ↓reduceIte]
        exact hr.1
    | succ t ih =>
        have hV := validSafra_run A w t
        have hroot := safraLabel3_root A hV (w t)
        have hmem3 : r (t + 1) ∈ safraLabel3 A ((safraDMA A).run w t) (w t) (safraRoot Q) := by
          rw [hroot.1, mem_nbwStep]
          exact ⟨r t, ih, hr.2 t⟩
        have hsurv : safraSurvives A ((safraDMA A).run w t) (w t) (safraRoot Q) = true := by
          simp only [safraSurvives, hroot.2, Bool.not_false, Bool.and_true, decide_eq_true_eq]
          exact ⟨r (t + 1), hmem3⟩
        change r (t + 1) ∈ (safraStep A ((safraDMA A).run w t) (w t)).label (safraRoot Q)
        simp [safraStep, hsurv, hmem3]
  -- Suppose for contradiction that `(safraDMA A).Accepts w` fails.
  by_contra hnot
  have hno_green : ∀ v : SafraName Q,
      (∀ T ∈ infSet ((safraDMA A).run w), (T.label v).Nonempty) →
      ∃ M : ℕ, ∀ t ≥ M, v ∉ ((safraDMA A).run w t).green := by
    intro v hvalive
    have hnot_in : ¬ ∃ T ∈ infSet ((safraDMA A).run w), v ∈ T.green := by
      intro hex
      apply hnot
      change infSet ((safraDMA A).run w) ∈ (safraDMA A).table
      simp only [safraDMA, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨v, hvalive, hex⟩
    obtain ⟨N, hN⟩ := infSet_stabilizes ((safraDMA A).run w)
    refine ⟨N, fun t ht hgr => hnot_in ⟨(safraDMA A).run w t, hN t ht, hgr⟩⟩
  -- Key descent step: if node `v` contains `r t` for all `t ≥ t₀` and is never green after `t₁`,
  -- then some child `v'` of `v` contains `r t` for all `t ≥ t₃` (hence has strictly smaller label).
  have hdescend : ∀ (v : SafraName Q) (t₀ : ℕ),
      (∀ t ≥ t₀, r t ∈ ((safraDMA A).run w t).label v) →
      ∃ (v' : SafraName Q) (t₃ : ℕ),
        t₀ ≤ t₃ ∧
        (∀ t ≥ t₃, ((safraDMA A).run w t).parent v' = some v ∧
          r t ∈ ((safraDMA A).run w t).label v') := by
    intro v t₀ hvmem
    have hvalive : ∀ T ∈ infSet ((safraDMA A).run w), (T.label v).Nonempty := by
      intro T hT
      rw [mem_infSet] at hT
      obtain ⟨t, ht, hteq⟩ := hT t₀
      rw [← hteq]
      exact ⟨r t, hvmem t ht⟩
    obtain ⟨M, hM⟩ := hno_green v hvalive
    let t₁ := max t₀ M
    -- Because `v` survives at every step `t ≥ t₁` and is never green after `t₁`,
    -- no strict ancestor of `v` (nor `v` itself) flashes green at `t + 1` for `t ≥ t₁`.
    have hnot_wiped_child : ∀ t ≥ t₁, ∀ c,
        safraParent2 A ((safraDMA A).run w t) (w t) c = some v →
        safraWiped A ((safraDMA A).run w t) (w t) c = false := by
      intro t ht c hcv
      have hVt := validSafra_run A w t
      have hv_surv : safraSurvives A ((safraDMA A).run w t) (w t) v = true := by
        have hv1 : ((((safraDMA A).run w (t + 1)).label v)).Nonempty :=
          ⟨r (t + 1), hvmem (t + 1) (by omega)⟩
        change ((safraStep A ((safraDMA A).run w t) (w t)).label v).Nonempty at hv1
        by_contra hns
        simp [safraStep, hns] at hv1
      have hv_notgr : safraIsGreen A ((safraDMA A).run w t) (w t) v = false := by
        cases hgr : safraIsGreen A ((safraDMA A).run w t) (w t) v with
        | false => rfl
        | true =>
            exfalso
            have hvgr : v ∈ ((safraDMA A).run w (t + 1)).green := by
              change v ∈ (safraStep A ((safraDMA A).run w t) (w t)).green
              simp [safraStep, hv_surv, hgr]
            exact hM (t + 1) (by omega) hvgr
      have hv_nw : safraWiped A ((safraDMA A).run w t) (w t) v = false := by
        simp only [safraSurvives, Bool.and_eq_true, Bool.not_eq_true'] at hv_surv
        exact hv_surv.2
      cases hw : safraWiped A ((safraDMA A).run w t) (w t) c with
      | false => rfl
      | true =>
          exfalso
          simp only [safraWiped, List.any_eq_true, List.mem_finRange, true_and,
            Bool.and_eq_true] at hw
          obtain ⟨x, hxanc, hxgr⟩ := hw
          rw [isStrictAnc_eq_true] at hxanc
          obtain ⟨k, hkpos, hk⟩ := hxanc
          cases hk0 : k.1 with
          | zero => omega
          | succ k' =>
              rw [hk0, ancSteps_succ_right, hcv, Option.bind_some] at hk
              cases k' with
              | zero =>
                  have hxeq : x = v := (Option.some.inj hk).symm
                  rw [hxeq] at hxgr
                  rw [hv_notgr] at hxgr
                  cases hxgr
              | succ k'' =>
                  have hxv : isStrictAnc (safraParent2 A ((safraDMA A).run w t) (w t)) x v = true := by
                    rw [isStrictAnc_eq_true]
                    exact ⟨⟨k'' + 1, safraParent2_ancSteps_lt A hVt (w t) hk⟩, Nat.succ_pos _, hk⟩
                  have hvw : safraWiped A ((safraDMA A).run w t) (w t) v = true := by
                    simp only [safraWiped, List.any_eq_true, List.mem_finRange, true_and,
                      Bool.and_eq_true]
                    exact ⟨x, hxv, hxgr⟩
                  rw [hv_nw] at hvw
                  cases hvw
    -- Find an accepting time `t₂ > t₁` so `v` spawns a child containing `r t₂`.
    obtain ⟨t₂, ht₂ge, ht₂acc⟩ := hracc (t₁ + 1)
    have hchild_at_t₂ : ∃ c, ((safraDMA A).run w t₂).parent c = some v ∧
        r t₂ ∈ ((safraDMA A).run w t₂).label c := by
      have htsucc : (t₂ - 1) + 1 = t₂ := by omega
      have hVt := validSafra_run A w (t₂ - 1)
      have hrv : r (t₂ - 1) ∈ ((safraDMA A).run w (t₂ - 1)).label v := hvmem (t₂ - 1) (by omega)
      have hstep_r : r t₂ ∈ nbwStep A (((safraDMA A).run w (t₂ - 1)).label v) (w (t₂ - 1)) := by
        rw [mem_nbwStep]
        refine ⟨r (t₂ - 1), hrv, ?_⟩
        rw [← htsucc]
        exact hr.2 (t₂ - 1)
      have hneed : (nbwStep A (((safraDMA A).run w (t₂ - 1)).label v) (w (t₂ - 1)) ∩ A.accept).Nonempty :=
        ⟨r t₂, Finset.mem_inter.mpr ⟨hstep_r, ht₂acc⟩⟩
      obtain ⟨c₀, hc₀sp⟩ := (spawnParentOf_spec A hVt (w (t₂ - 1))).2.2 v hneed
      have hc₀p2 : safraParent2 A ((safraDMA A).run w (t₂ - 1)) (w (t₂ - 1)) c₀ = some v := by
        simp [safraParent2, hc₀sp]
      have hc₀l2 : r t₂ ∈ safraLabel2 A ((safraDMA A).run w (t₂ - 1)) (w (t₂ - 1)) c₀ := by
        simp [safraLabel2, hc₀sp, hstep_r, ht₂acc]
      have hrv3 : r t₂ ∈ safraLabel3 A ((safraDMA A).run w (t₂ - 1)) (w (t₂ - 1)) v := by
        have hmem := hvmem t₂ (by omega)
        rw [← htsucc] at hmem
        change r ((t₂ - 1) + 1) ∈ (safraStep A ((safraDMA A).run w (t₂ - 1)) (w (t₂ - 1))).label v at hmem
        simp only [safraStep] at hmem
        by_cases hs : safraSurvives A ((safraDMA A).run w (t₂ - 1)) (w (t₂ - 1)) v = true
        · simpa [hs, htsucc] using hmem
        · simp [hs] at hmem
      obtain ⟨c', hc'p2, hc'l3, _⟩ := safraLabel3_oldest_child A hVt (w (t₂ - 1)) hrv3 hc₀p2 hc₀l2
      have hc'nw := hnot_wiped_child (t₂ - 1) (by omega) c' hc'p2
      have hc'surv : safraSurvives A ((safraDMA A).run w (t₂ - 1)) (w (t₂ - 1)) c' = true := by
        simp only [safraSurvives, hc'nw, Bool.not_false, Bool.and_true, decide_eq_true_eq]
        exact ⟨r t₂, hc'l3⟩
      refine ⟨c', ?_, ?_⟩
      · rw [← htsucc]
        change (safraStep A ((safraDMA A).run w (t₂ - 1)) (w (t₂ - 1))).parent c' = some v
        simp [safraStep, hc'surv, hc'p2]
      · rw [← htsucc]
        change r ((t₂ - 1) + 1) ∈ (safraStep A ((safraDMA A).run w (t₂ - 1)) (w (t₂ - 1))).label c'
        simp [safraStep, hc'surv, htsucc, hc'l3]
    -- One-step tracking of the child containing `r t` for `t ≥ t₂`: its age-rank cannot increase!
    let ageRank : ℕ → SafraName Q → ℕ := fun t c =>
      (Finset.univ.filter (fun y => ((safraDMA A).run w t).older y c = true)).card
    have hchild_step : ∀ t ≥ t₂, ∀ c,
        ((safraDMA A).run w t).parent c = some v → r t ∈ ((safraDMA A).run w t).label c →
        ∃ c', ((safraDMA A).run w (t + 1)).parent c' = some v ∧
          r (t + 1) ∈ ((safraDMA A).run w (t + 1)).label c' ∧
          (c' = c → ageRank (t + 1) c' ≤ ageRank t c) ∧
          (c' ≠ c → ageRank (t + 1) c' < ageRank t c) := by
      intro t ht c hcp hrc
      have hVt := validSafra_run A w t
      have hcold : spawnParentOf (safraSpawnPairs A ((safraDMA A).run w t) (w t)) c = none := by
        cases hsp : spawnParentOf (safraSpawnPairs A ((safraDMA A).run w t) (w t)) c with
        | none => rfl
        | some p =>
            exfalso
            have hc0 := ((spawnParentOf_spec A hVt (w t)).1 p c hsp).2.1
            exact (Finset.Nonempty.ne_empty ⟨r t, hrc⟩) hc0
      have hcp2 : safraParent2 A ((safraDMA A).run w t) (w t) c = some v := by
        simp [safraParent2, hcold, hcp]
      have hcl2 : r (t + 1) ∈ safraLabel2 A ((safraDMA A).run w t) (w t) c := by
        simp only [safraLabel2, hcold, mem_nbwStep]
        exact ⟨r t, hrc, hr.2 t⟩
      have hrv3 : r (t + 1) ∈ safraLabel3 A ((safraDMA A).run w t) (w t) v := by
        have hmem := hvmem (t + 1) (by omega)
        change r (t + 1) ∈ (safraStep A ((safraDMA A).run w t) (w t)).label v at hmem
        simp only [safraStep] at hmem
        by_cases hs : safraSurvives A ((safraDMA A).run w t) (w t) v = true
        · simpa [hs] using hmem
        · simp [hs] at hmem
      obtain ⟨c', hc'p2, hc'l3, hc'age⟩ := safraLabel3_oldest_child A hVt (w t) hrv3 hcp2 hcl2
      have hc'nw := hnot_wiped_child t (by omega) c' hc'p2
      have hc'surv : safraSurvives A ((safraDMA A).run w t) (w t) c' = true := by
        simp only [safraSurvives, hc'nw, Bool.not_false, Bool.and_true, decide_eq_true_eq]
        exact ⟨r (t + 1), hc'l3⟩
      -- Note `c'` cannot be newly spawned (since `c` is old and `c' = c` or `older2 c' c = true`).
      have hc'old : spawnParentOf (safraSpawnPairs A ((safraDMA A).run w t) (w t)) c' = none := by
        rcases hc'age with rfl | ho
        · exact hcold
        · simp only [safraOlder2, hcold] at ho
          cases hsp' : spawnParentOf (safraSpawnPairs A ((safraDMA A).run w t) (w t)) c' with
          | none => rfl
          | some _ => rw [hsp'] at ho; simp at ho
      have hold_sub : Finset.univ.filter (fun y => ((safraDMA A).run w (t + 1)).older y c' = true) ⊆
          Finset.univ.filter (fun y => ((safraDMA A).run w t).older y c = true) := by
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        change (safraStep A ((safraDMA A).run w t) (w t)).older y c' = true at hy
        simp only [safraStep, Bool.and_eq_true] at hy
        have hy2 : safraOlder2 A ((safraDMA A).run w t) (w t) y c' = true := hy.2
        simp only [safraOlder2, hc'old] at hy2
        cases hspy : spawnParentOf (safraSpawnPairs A ((safraDMA A).run w t) (w t)) y with
        | some _ => rw [hspy] at hy2; simp at hy2
        | none =>
            rw [hspy] at hy2
            rcases hc'age with rfl | ho
            · exact hy2
            · simp only [safraOlder2, hc'old, hcold] at ho
              exact hVt.older_trans y c' c hy2 ho
      refine ⟨c', ?_, ?_, ?_, ?_⟩
      · change (safraStep A ((safraDMA A).run w t) (w t)).parent c' = some v
        simp [safraStep, hc'surv, hc'p2]
      · change r (t + 1) ∈ (safraStep A ((safraDMA A).run w t) (w t)).label c'
        simp [safraStep, hc'surv, hc'l3]
      · intro _
        exact Finset.card_le_card hold_sub
      · intro hne
        have ho : ((safraDMA A).run w t).older c' c = true := by
          rcases hc'age with heq | ho
          · exact False.elim (hne heq)
          · simpa [safraOlder2, hc'old, hcold] using ho
        have hssub : Finset.univ.filter (fun y => ((safraDMA A).run w (t + 1)).older y c' = true) ⊂
            Finset.univ.filter (fun y => ((safraDMA A).run w t).older y c = true) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨hold_sub, fun heq => ?_⟩
          have hc'in : c' ∈ Finset.univ.filter (fun y => ((safraDMA A).run w t).older y c = true) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩
          rw [← heq, Finset.mem_filter] at hc'in
          have hirr := (validSafra_run A w (t + 1)).older_irrefl c'
          rw [hirr] at hc'in
          exact Bool.noConfusion hc'in.2
        exact Finset.card_lt_card hssub
    -- Follow the child chain from `t₂` onward; since `ageRank` decreases strictly on every change,
    -- it must stabilize at some time `t₃ ≥ t₂`.
    have hex_child_all : ∀ d : ℕ, ∃ c,
        ((safraDMA A).run w (t₂ + d)).parent c = some v ∧
        r (t₂ + d) ∈ ((safraDMA A).run w (t₂ + d)).label c := by
      intro d
      induction d with
      | zero => simpa using hchild_at_t₂
      | succ d ih =>
          obtain ⟨c, hcp, hrc⟩ := ih
          obtain ⟨c', hc'p, hc'r, _, _⟩ := hchild_step (t₂ + d) (by omega) c hcp hrc
          have heq : t₂ + (d + 1) = (t₂ + d) + 1 := by omega
          rw [heq]
          exact ⟨c', hc'p, hc'r⟩
    -- Notice at each `t ≥ t₂`, the child `c` containing `r t` is UNIQUE by `sib_disjoint`!
    have hchild_uniq : ∀ t c₁ c₂, ((safraDMA A).run w t).parent c₁ = some v →
        ((safraDMA A).run w t).parent c₂ = some v →
        r t ∈ ((safraDMA A).run w t).label c₁ →
        r t ∈ ((safraDMA A).run w t).label c₂ → c₁ = c₂ := by
      intro t c₁ c₂ h1 h2 hr1 hr2
      by_contra hne
      exact Finset.disjoint_left.mp
        ((validSafra_run A w t).sib_disjoint c₁ c₂ v h1 h2 hne) hr1 hr2
    choose ch hch_p hch_r using hex_child_all
    have hch_mono : ∀ d : ℕ, ageRank (t₂ + (d + 1)) (ch (d + 1)) ≤ ageRank (t₂ + d) (ch d) ∧
        (ch (d + 1) ≠ ch d → ageRank (t₂ + (d + 1)) (ch (d + 1)) < ageRank (t₂ + d) (ch d)) := by
      intro d
      obtain ⟨c', hc'p, hc'r, hle, hlt⟩ := hchild_step (t₂ + d) (by omega) (ch d) (hch_p d) (hch_r d)
      have heq : t₂ + (d + 1) = (t₂ + d) + 1 := by omega
      have hce : ch (d + 1) = c' := hchild_uniq ((t₂ + d) + 1) (ch (d + 1)) c'
        (heq ▸ hch_p (d + 1)) hc'p (heq ▸ hch_r (d + 1)) hc'r
      rw [heq, hce]
      by_cases hsame : c' = ch d
      · exact ⟨hle hsame, fun hne => False.elim (hne hsame)⟩
      · exact ⟨le_of_lt (hlt hsame), fun _ => hlt hsame⟩
    -- Find `d*` minimizing `ageRank (t₂ + d) (ch d)`; for all `d ≥ d*`, `ch d = ch d*`!
    have hmin_ex : ∃ m, ∃ d, ageRank (t₂ + d) (ch d) = m := ⟨_, 0, rfl⟩
    classical
    let m := Nat.find hmin_ex
    obtain ⟨d₀, hd₀⟩ := Nat.find_spec hmin_ex
    have hch_const : ∀ d ≥ d₀, ch d = ch d₀ := by
      intro d hd
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
      induction k with
      | zero => simp
      | succ k ih =>
          have hstep_m := hch_mono (d₀ + k)
          have hge_m : m ≤ ageRank (t₂ + (d₀ + k + 1)) (ch (d₀ + k + 1)) :=
            Nat.find_min' hmin_ex ⟨d₀ + k + 1, rfl⟩
          have hle_m : ageRank (t₂ + (d₀ + k)) (ch (d₀ + k)) ≤ m := by
            have hle_prev : ∀ j, ageRank (t₂ + (d₀ + j)) (ch (d₀ + j)) ≤ ageRank (t₂ + d₀) (ch d₀) := by
              intro j
              induction j with
              | zero => exact le_refl _
              | succ j ihj => exact le_trans (hch_mono (d₀ + j)).1 ihj
            change ageRank (t₂ + (d₀ + k)) (ch (d₀ + k)) ≤ Nat.find hmin_ex
            rw [← hd₀]
            exact hle_prev k
          have heq_step : ch (d₀ + (k + 1)) = ch (d₀ + k) := by
            by_contra hne
            have hlt := hstep_m.2 (by simpa [Nat.add_assoc] using hne)
            omega
          exact heq_step.trans (ih (Nat.le_add_right d₀ k))
    refine ⟨ch d₀, t₂ + d₀, by omega, fun t ht => ?_⟩
    have hsub : t₂ + (t - t₂) = t := by omega
    have hconst := hch_const (t - t₂) (by omega)
    rw [← hconst]
    simpa [hsub] using And.intro (hch_p (t - t₂)) (hch_r (t - t₂))
  -- Iterate `hdescend` `|Q| + 1` times to obtain a node with `|Q| + 1` parent steps, contradiction!
  have hchain : ∀ k : ℕ, ∃ (v : SafraName Q) (t : ℕ),
      (∀ s ≥ t, r s ∈ ((safraDMA A).run w s).label v) ∧
      (∀ s ≥ t, ancSteps ((safraDMA A).run w s).parent k v = some (safraRoot Q)) := by
    intro k
    induction k with
    | zero =>
        exact ⟨safraRoot Q, 0, fun s _ => hroot_mem s, fun _ _ => rfl⟩
    | succ k ih =>
        obtain ⟨v, t, hvmem, hanc⟩ := ih
        obtain ⟨v', t', ht'ge, hv'⟩ := hdescend v t hvmem
        refine ⟨v', t', fun s hs => (hv' s hs).2, fun s hs => ?_⟩
        rw [ancSteps_succ_right, (hv' s hs).1, Option.bind_some]
        exact hanc s (le_trans ht'ge hs)
  obtain ⟨v, t, _, hanc⟩ := hchain (Fintype.card Q + 1)
  have h1 := hanc t (le_refl t)
  rw [validSafra_acyclic (validSafra_run A w t) v] at h1
  cases h1

/-- Exact language equivalence of `safraDMA A` with `NBW` `A`. -/
theorem safraDMA_accepts {α Q : Type} [Fintype Q] [DecidableEq Q] (A : NBW α Q) :
    (safraDMA A).accepts = A.accepts := by
  ext w
  exact ⟨safraDMA_sound A w, safraDMA_complete A w⟩

/-- **McNaughton's Determinization Theorem (1966):** every `NBW`-recognizable `ω`-language
is constructively recognized by a deterministic Muller automaton (`DMA`). -/
theorem mcn66_nbw_to_dma {α : Type} {L : OmegaLang α} (h : IsNBWRecognizable L) :
    IsDMARecognizable L := by
  rcases h with ⟨Q, hF, hD, A, rfl⟩
  exact ⟨SafraState Q, inferInstance, inferInstance, safraDMA A, safraDMA_accepts A⟩

/-! ### McNaughton's `ω`-Regular Decomposition (`⋃ U_i · V_i^ω`) -/

/-- A language of infinite words is `ω`-regular if it is a finite union of `U_i · V_i^ω`
where each `U_i` and `V_i` is a regular finite-word language. -/
def IsOmegaRegular {α : Type} (L : OmegaLang α) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (U V : ι → Set (List α)),
    (∀ i, Language.IsRegular (U i)) ∧
    (∀ i, Language.IsRegular (V i)) ∧
    L = ⋃ i : ι, omegaCatLang (U i) (omegaPower (V i))

/-- Subset-construction DFA recognizing words taking `starts` to `target` in `NBW` `A`. -/
def nbwReachDFA {α Q : Type} [DecidableEq Q] (A : NBW α Q)
    (starts target : Finset Q) : DFA α (Finset Q) where
  step := nbwStep A
  start := starts
  accept := {S | (S ∩ target).Nonempty}

/-- Evaluation of `nbwReachDFA` tracks finite `NBW` reachability along a finite word `u`. -/
theorem nbwReachDFA_evalFrom_iff {α Q : Type} [DecidableEq Q] (A : NBW α Q)
    (starts target : Finset Q) (u : List α) (S : Finset Q) (q' : Q) :
    q' ∈ (nbwReachDFA A starts target).evalFrom S u ↔
      ∃ (p : ℕ → Q), p 0 ∈ S ∧ p u.length = q' ∧
        ∀ (i : ℕ) (hi : i < u.length), p (i + 1) ∈ A.step (p i) (u[i]'hi) := by
  induction u generalizing S with
  | nil =>
      simp only [DFA.evalFrom_nil, List.length_nil]
      constructor
      · intro hq'
        exact ⟨fun _ => q', hq', rfl, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
      · rintro ⟨p, hp0, hpeq, _⟩
        exact hpeq ▸ hp0
  | cons a as ih =>
      rw [DFA.evalFrom_cons]
      change q' ∈ (nbwReachDFA A starts target).evalFrom (nbwStep A S a) as ↔ _
      rw [ih (nbwStep A S a)]
      constructor
      · rintro ⟨p, hp0, hpeq, hvalid⟩
        rw [mem_nbwStep] at hp0
        obtain ⟨q₀, hq₀, hstep0⟩ := hp0
        refine ⟨fun i => match i with | 0 => q₀ | i + 1 => p i, hq₀, by simpa using hpeq, ?_⟩
        intro i hi
        cases i with
        | zero => simpa using hstep0
        | succ i =>
            have hi' : i < as.length := by simpa using hi
            simpa using hvalid i hi'
      · rintro ⟨p, hp0, hpeq, hvalid⟩
        refine ⟨fun i => p (i + 1), ?_, by simpa using hpeq, ?_⟩
        · rw [mem_nbwStep]
          exact ⟨p 0, hp0, by simpa using hvalid 0 (Nat.succ_pos _)⟩
        · intro i hi
          have hi' : i + 1 < (a :: as).length := by simpa using hi
          simpa using hvalid (i + 1) hi'

/-- Subset-construction DFA recognizing nonempty words looping from `f` to `f` in `NBW` `A`. -/
def nbwLoopDFA {α Q : Type} [DecidableEq Q] (A : NBW α Q) (f : Q) :
    DFA α (Bool × Finset Q) where
  step := fun s a => (true, nbwStep A s.2 a)
  start := (false, {f})
  accept := {s | s.1 = true ∧ f ∈ s.2}

/-- Exact characterization of `(nbwLoopDFA A f).accepts`. -/
theorem nbwLoopDFA_accepts {α Q : Type} [DecidableEq Q] (A : NBW α Q) (f : Q) (u : List α) :
    u ∈ (nbwLoopDFA A f).accepts ↔
      0 < u.length ∧ ∃ (p : ℕ → Q), p 0 = f ∧ p u.length = f ∧
        ∀ (i : ℕ) (hi : i < u.length), p (i + 1) ∈ A.step (p i) (u[i]'hi) := by
  have heval : ∀ (b : Bool) (S : Finset Q) (xs : List α),
      (nbwLoopDFA A f).evalFrom (b, S) xs =
        (b || !xs.isEmpty, (nbwReachDFA A {f} {f}).evalFrom S xs) := by
    intro b S xs
    induction xs generalizing b S with
    | nil => simp [DFA.evalFrom_nil]
    | cons a as ih =>
        rw [DFA.evalFrom_cons, DFA.evalFrom_cons]
        change (nbwLoopDFA A f).evalFrom (true, nbwStep A S a) as = _
        rw [ih true (nbwStep A S a)]
        simp [nbwReachDFA]
  change (nbwLoopDFA A f).evalFrom (false, {f}) u ∈ (nbwLoopDFA A f).accept ↔ _
  rw [heval false {f} u]
  simp only [nbwLoopDFA, Set.mem_ofPred_eq, Bool.false_or, Bool.not_eq_true',
    List.isEmpty_eq_false_iff]
  rw [nbwReachDFA_evalFrom_iff]
  constructor
  · rintro ⟨hne, p, hp0, hpeq, hvalid⟩
    simp only [Finset.mem_singleton] at hp0
    exact ⟨List.length_pos_iff.mpr hne, p, hp0, hpeq, hvalid⟩
  · rintro ⟨hpos, p, hp0, hpeq, hvalid⟩
    exact ⟨List.length_pos_iff.mp hpos, p, Finset.mem_singleton.mpr hp0, hpeq, hvalid⟩

/-- Every `NBW`-recognizable language decomposes as a finite union `⋃ f ∈ A.accept, U_f · V_f^ω`
and is therefore `ω`-regular. -/
theorem nbw_to_omegaRegular {α Q : Type} [Fintype Q] [DecidableEq Q] (A : NBW α Q) :
    IsOmegaRegular A.accepts := by
  let ι := {f : Q // f ∈ A.accept}
  let U : ι → Set (List α) := fun f => (nbwReachDFA A A.starts {f.1}).accepts
  let V : ι → Set (List α) := fun f => (nbwLoopDFA A f.1).accepts
  refine ⟨ι, inferInstance, U, V, ?_, ?_, ?_⟩
  · intro f
    exact ⟨Finset Q, inferInstance, nbwReachDFA A A.starts {f.1}, rfl⟩
  · intro f
    exact ⟨Bool × Finset Q, inferInstance, nbwLoopDFA A f.1, rfl⟩
  · ext w
    simp only [NBW.accepts, Set.mem_ofPred_eq, Set.mem_iUnion, omegaCatLang, omegaPower]
    constructor
    · rintro ⟨r, hr, hacc⟩
      -- By `infSet_stabilizes`, some accepting state `f ∈ A.accept` occurs infinitely often.
      obtain ⟨N, hN⟩ := infSet_stabilizes r
      obtain ⟨k₀, hk₀, hacc₀⟩ := hacc N
      let f : ι := ⟨r k₀, hacc₀⟩
      have hf_io : ∀ M : ℕ, ∃ k > M, r k = f.1 := by
        intro M
        have hmem : f.1 ∈ infSet r := hN k₀ hk₀
        rw [mem_infSet] at hmem
        obtain ⟨k, hk, hkf⟩ := hmem (M + 1)
        exact ⟨k, by omega, hkf⟩
      -- Build strictly increasing sequence of visit indices `g : ℕ → ℕ` with `g 0 = k₀`.
      let g : ℕ → ℕ := Nat.rec k₀ (fun _ prev => Classical.choose (hf_io prev))
      have hg_eq : ∀ m, r (g m) = f.1 := by
        intro m
        cases m with
        | zero => rfl
        | succ m => exact (Classical.choose_spec (hf_io (g m))).2
      have hg_lt : ∀ m, g m < g (m + 1) := fun m => (Classical.choose_spec (hf_io (g m))).1
      have hg_mono : StrictMono g := strictMono_nat_of_lt_succ hg_lt
      refine ⟨f, k₀, ?_, fun m => g m - k₀, ?_, ?_, ?_⟩
      · change ((nbwReachDFA A A.starts {f.1}).evalFrom A.starts (slice w 0 k₀) ∩ {f.1}).Nonempty
        refine ⟨f.1, Finset.mem_inter.mpr ⟨?_, Finset.mem_singleton_self _⟩⟩
        rw [nbwReachDFA_evalFrom_iff]
        refine ⟨r, hr.1, by simp [f], fun i hi => ?_⟩
        simp only [slice_length, Nat.sub_zero] at hi
        have hget : (slice w 0 k₀)[i]'(by simpa using hi) = w i := by
          simp [slice]
        rw [hget]
        exact hr.2 i
      · simp [g]
      · intro a b hab
        have h1 : k₀ ≤ g a := hg_mono.monotone (Nat.zero_le a)
        have h2 : g a < g b := hg_mono hab
        change g a - k₀ < g b - k₀
        omega
      · intro m
        rw [slice_dropWord]
        have h1 : k₀ + (g m - k₀) = g m := by
          have hge : k₀ ≤ g m := hg_mono.monotone (Nat.zero_le m); omega
        have h2 : k₀ + (g (m + 1) - k₀) = g (m + 1) := by
          have hge : k₀ ≤ g (m + 1) := hg_mono.monotone (Nat.zero_le (m + 1)); omega
        rw [h1, h2]
        change slice w (g m) (g (m + 1)) ∈ (nbwLoopDFA A f.1).accepts
        rw [nbwLoopDFA_accepts]
        refine ⟨by simp [hg_lt m], fun i => r (g m + i),
          by simp [hg_eq m], ?_, ?_⟩
        · dsimp only
          simp only [slice_length]
          have hadd : g m + (g (m + 1) - g m) = g (m + 1) := by
            have := hg_lt m; omega
          rw [hadd]
          exact hg_eq (m + 1)
        · intro i hi
          dsimp only
          simp only [slice_length] at hi
          have hget : (slice w (g m) (g (m + 1)))[i]'(by simpa using hi) = w (g m + i) := by
            simp [slice]
          rw [hget]
          have hadd : g m + (i + 1) = (g m + i) + 1 := by omega
          rw [hadd]
          exact hr.2 (g m + i)
    · rintro ⟨f, n, hnU, g, hg0, hgmono, hgV⟩
      -- Stitch prefix path on `[0, n]` and loop paths on `[n + g m, n + g (m + 1)]`.
      change ((nbwReachDFA A A.starts {f.1}).evalFrom A.starts (slice w 0 n) ∩ {f.1}).Nonempty at hnU
      obtain ⟨q_hit, hq_hit⟩ := hnU
      rw [Finset.mem_inter, Finset.mem_singleton] at hq_hit
      rcases hq_hit with ⟨hq_in, rfl⟩
      rw [nbwReachDFA_evalFrom_iff] at hq_in
      obtain ⟨p₀, hp₀_start, hp₀_end, hp₀_step⟩ := hq_in
      have hseg : ∀ m, NBWAccPath A w (n + g m) (n + g (m + 1)) f.1 f.1 := by
        intro m
        have hm : slice (dropWord w n) (g m) (g (m + 1)) ∈ (nbwLoopDFA A f.1).accepts := hgV m
        rw [slice_dropWord, nbwLoopDFA_accepts] at hm
        obtain ⟨_, pm, hpm0, hpmend, hpmstep⟩ := hm
        have hlt : n + g m < n + g (m + 1) := Nat.add_lt_add_left (hgmono (Nat.lt_succ_self m)) n
        refine ⟨hlt, fun k => pm (k - (n + g m)), by simp [hpm0], ?_, ?_,
          n + g (m + 1), hlt, le_refl _, ?_⟩
        · dsimp only
          have hsub : n + g (m + 1) - (n + g m) = (slice w (n + g m) (n + g (m + 1))).length := by
            simp
          rw [hsub, hpmend]
        · intro k hk1 hk2
          dsimp only
          have hi : k - (n + g m) < (slice w (n + g m) (n + g (m + 1))).length := by
            simp; omega
          have hstep := hpmstep (k - (n + g m)) hi
          have hget : (slice w (n + g m) (n + g (m + 1)))[k - (n + g m)]'hi = w k := by
            simp only [slice, List.getElem_map, List.getElem_range]
            congr 1; omega
          have hsub1 : k + 1 - (n + g m) = (k - (n + g m)) + 1 := by omega
          rw [hget] at hstep
          rw [hsub1]
          exact hstep
        · dsimp only
          have hsub : n + g (m + 1) - (n + g m) = (slice w (n + g m) (n + g (m + 1))).length := by
            simp
          rw [hsub, hpmend]
          exact f.2
      have hpref : NBWPath A w 0 n (p₀ 0) f.1 := by
        refine ⟨Nat.zero_le n, p₀, rfl, by simpa using hp₀_end, fun k _ hk => ?_⟩
        have hi : k < (slice w 0 n).length := by simpa using hk
        have hstep := hp₀_step k hi
        have hget : (slice w 0 n)[k]'hi = w k := by simp [slice]
        rw [hget] at hstep
        exact hstep
      refine nbw_accepts_of_accPath_chain A w (fun m => n + g m)
        (fun a b hab => Nat.add_lt_add_left (hgmono hab) n) (fun _ => {f.1})
        (fun _ => Finset.singleton_nonempty _) ?_ ?_
      · intro q hq
        simp only [Finset.mem_singleton] at hq
        subst hq
        refine ⟨p₀ 0, hp₀_start, ?_⟩
        simpa [hg0] using hpref
      · intro m q' hq'
        simp only [Finset.mem_singleton] at hq'
        subst hq'
        exact ⟨f.1, Finset.mem_singleton_self _, hseg m⟩

/-- Explicit `NBW` recognizing `D_U.accepts · (D_V.accepts)^ω` for any two finite DFAs. -/
def dfaCatOmegaPowerNBW {α Q_U Q_V : Type} [DecidableEq Q_U] [DecidableEq Q_V]
    (D_U : DFA α Q_U) (D_V : DFA α Q_V)
    [DecidablePred (· ∈ D_U.accept)] [DecidablePred (· ∈ D_V.accept)] :
    NBW α (Q_U ⊕ (Bool × Q_V)) where
  starts :=
    if D_U.start ∈ D_U.accept then {Sum.inl D_U.start, Sum.inr (true, D_V.start)}
    else {Sum.inl D_U.start}
  step := fun s a =>
    match s with
    | Sum.inl u =>
        let u' := D_U.step u a
        if u' ∈ D_U.accept then {Sum.inl u', Sum.inr (true, D_V.start)}
        else {Sum.inl u'}
    | Sum.inr (_, v) =>
        let v' := D_V.step v a
        if v' ∈ D_V.accept then {Sum.inr (false, v'), Sum.inr (true, D_V.start)}
        else {Sum.inr (false, v')}
  accept := {Sum.inr (true, D_V.start)}

/-- Exact language characterization of `dfaCatOmegaPowerNBW`. -/
theorem dfaCatOmegaPowerNBW_accepts {α Q_U Q_V : Type} [DecidableEq Q_U] [DecidableEq Q_V]
    (D_U : DFA α Q_U) (D_V : DFA α Q_V)
    [DecidablePred (· ∈ D_U.accept)] [DecidablePred (· ∈ D_V.accept)] :
    (dfaCatOmegaPowerNBW D_U D_V).accepts = omegaCatLang D_U.accepts (omegaPower D_V.accepts) := by
  have hUeval : ∀ (w : OmegaWord α) (k : ℕ),
      D_U.evalFrom D_U.start (slice w 0 k) = detRun D_U.start D_U.step w k := by
    intro w k
    induction k with
    | zero => simp [detRun]
    | succ k ih =>
        rw [slice_succ w (Nat.zero_le k), DFA.evalFrom_append_singleton, ih]
        rfl
  have hVeval : ∀ (w : OmegaWord α) (s : Q_V) (i j : ℕ), i ≤ j →
      D_V.evalFrom s (slice w i j) = detRun s D_V.step (dropWord w i) (j - i) := by
    intro w s i j hij
    induction j with
    | zero =>
        have hi0 : i = 0 := by omega
        subst hi0; simp [detRun]
    | succ j ih =>
        by_cases hij' : i ≤ j
        · rw [slice_succ w hij', DFA.evalFrom_append_singleton, ih hij']
          have hsub : j + 1 - i = (j - i) + 1 := by omega
          rw [hsub]
          simp only [detRun, dropWord]
          have hadd : i + (j - i) = j := by omega
          rw [hadd]
        · have hjeq : i = j + 1 := by omega
          subst hjeq; simp [detRun]
  ext w
  simp only [NBW.accepts, Set.mem_ofPred_eq, omegaCatLang, omegaPower]
  constructor
  · rintro ⟨r, hr, hacc⟩
    -- Locate the first index `n` where `r n = Sum.inr (true, D_V.start)`.
    have hex0 : ∃ k, r k = Sum.inr (true, D_V.start) := by
      obtain ⟨k, _, hk⟩ := hacc 0
      exact ⟨k, by simpa [dfaCatOmegaPowerNBW] using hk⟩
    classical
    let n := Nat.find hex0
    have hn_eq : r n = Sum.inr (true, D_V.start) := Nat.find_spec hex0
    have hpref_inl : ∀ k < n, r k = Sum.inl (detRun D_U.start D_U.step w k) := by
      intro k hk
      induction k with
      | zero =>
          have h0 := hr.1
          simp only [dfaCatOmegaPowerNBW] at h0
          split_ifs at h0
          · simp only [Finset.mem_insert, Finset.mem_singleton] at h0
            rcases h0 with h | h
            · exact h
            · exfalso
              exact Nat.find_min hex0 hk h
          · exact Finset.mem_singleton.mp h0
      | succ k ih =>
          have hprev := ih (by omega)
          have hstep := hr.2 k
          simp only [dfaCatOmegaPowerNBW, hprev] at hstep
          split_ifs at hstep
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hstep
            rcases hstep with h | h
            · exact h
            · exfalso
              exact Nat.find_min hex0 hk h
          · exact Finset.mem_singleton.mp hstep
    have hnU : slice w 0 n ∈ D_U.accepts := by
      change D_U.evalFrom D_U.start (slice w 0 n) ∈ D_U.accept
      rw [hUeval]
      cases hn : n with
      | zero =>
          have h0 := hr.1
          simp only [dfaCatOmegaPowerNBW] at h0
          split_ifs at h0 with haccU
          · exact haccU
          · have heq := Finset.mem_singleton.mp h0
            rw [hn] at hn_eq
            rw [hn_eq] at heq; cases heq
      | succ n' =>
          have hprev := hpref_inl n' (by omega)
          have hstep := hr.2 n'
          simp only [dfaCatOmegaPowerNBW, hprev] at hstep
          split_ifs at hstep with haccU
          · exact haccU
          · have heq := Finset.mem_singleton.mp hstep
            rw [hn] at hn_eq
            rw [hn_eq] at heq; cases heq
    -- Enumerate all accepting times `≥ n` strictly increasing via `Nat.find`.
    have hnext_acc : ∀ m, ∃ k > m, r k = Sum.inr (true, D_V.start) := by
      intro m
      obtain ⟨k, hk, hka⟩ := hacc (m + 1)
      exact ⟨k, by omega, by simpa [dfaCatOmegaPowerNBW] using hka⟩
    let nextAcc : ℕ → ℕ := fun m => Nat.find (hnext_acc m)
    have hnext_spec : ∀ m, m < nextAcc m ∧ r (nextAcc m) = Sum.inr (true, D_V.start) ∧
        ∀ j, m < j → j < nextAcc m → r j ≠ Sum.inr (true, D_V.start) := by
      intro m
      have hs := Nat.find_spec (hnext_acc m)
      refine ⟨hs.1, hs.2, fun j hj1 hj2 heq => ?_⟩
      exact (Nat.find_min (hnext_acc m) hj2) ⟨hj1, heq⟩
    let g : ℕ → ℕ := Nat.rec n (fun _ prev => nextAcc prev)
    have hg_eq : ∀ k, r (g k) = Sum.inr (true, D_V.start) := by
      intro k
      cases k with
      | zero => exact hn_eq
      | succ k => exact (hnext_spec (g k)).2.1
    have hg_lt : ∀ k, g k < g (k + 1) := fun k => (hnext_spec (g k)).1
    have hg_mono : StrictMono g := strictMono_nat_of_lt_succ hg_lt
    -- Between `g k` and `g (k + 1)`, the run stays in `Sum.inr (false, detRun D_V.start ...)`.
    have hseg_V : ∀ k, slice w (g k) (g (k + 1)) ∈ D_V.accepts := by
      intro k
      have hmid : ∀ d, g k + d < g (k + 1) →
          r (g k + d) = Sum.inr (if d = 0 then true else false,
            detRun D_V.start D_V.step (dropWord w (g k)) d) := by
        intro d
        induction d with
        | zero => intro _; simpa [detRun] using hg_eq k
        | succ d ih =>
            intro hlt
            have hprev := ih (by omega)
            have hstep := hr.2 (g k + d)
            have heq : g k + (d + 1) = (g k + d) + 1 := by omega
            have hnot_acc : r ((g k + d) + 1) ≠ Sum.inr (true, D_V.start) :=
              (hnext_spec (g k)).2.2 ((g k + d) + 1) (by omega) (by omega)
            rw [heq]
            simp only [dfaCatOmegaPowerNBW, hprev] at hstep
            split_ifs at hstep
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hstep
              rcases hstep with h | h
              · simpa [detRun, dropWord] using h
              · exact False.elim (hnot_acc h)
            · simpa [detRun, dropWord] using Finset.mem_singleton.mp hstep
      let L := g (k + 1) - g k
      have hLpos : 0 < L := Nat.sub_pos_of_lt (hg_lt k)
      have hprev := hmid (L - 1) (by omega)
      have hstep := hr.2 (g k + (L - 1))
      have hadd : g k + (L - 1) + 1 = g (k + 1) := by omega
      simp only [dfaCatOmegaPowerNBW, hprev] at hstep
      change D_V.evalFrom D_V.start (slice w (g k) (g (k + 1))) ∈ D_V.accept
      rw [hVeval w D_V.start (g k) (g (k + 1)) (le_of_lt (hg_lt k))]
      have hLsucc : (L - 1) + 1 = L := by omega
      rw [show g (k + 1) - g k = (L - 1) + 1 from hLsucc.symm]
      simp only [detRun, dropWord]
      split_ifs at hstep with haccV
      · exact haccV
      · have heq := Finset.mem_singleton.mp hstep
        rw [hadd, hg_eq (k + 1)] at heq
        cases heq
    refine ⟨n, hnU, fun k => g k - n, by simp [g], ?_, ?_⟩
    · intro a b hab
      have h1 : n ≤ g a := hg_mono.monotone (Nat.zero_le a)
      have h2 : g a < g b := hg_mono hab
      change g a - n < g b - n
      omega
    · intro k
      rw [slice_dropWord]
      have h1 : n + (g k - n) = g k := by
        have hge : n ≤ g k := hg_mono.monotone (Nat.zero_le k); omega
      have h2 : n + (g (k + 1) - n) = g (k + 1) := by
        have hge : n ≤ g (k + 1) := hg_mono.monotone (Nat.zero_le (k + 1)); omega
      rw [h1, h2]
      exact hseg_V k
  · rintro ⟨n, hnU, g, hg0, hgmono, hgV⟩
    -- Build an accepting run of `dfaCatOmegaPowerNBW D_U D_V` directly via `nbw_accepts_of_accPath_chain`.
    have hpref : ∃ q₀ ∈ (dfaCatOmegaPowerNBW D_U D_V).starts,
        NBWPath (dfaCatOmegaPowerNBW D_U D_V) w 0 n q₀ (Sum.inr (true, D_V.start)) := by
      change D_U.evalFrom D_U.start (slice w 0 n) ∈ D_U.accept at hnU
      rw [hUeval] at hnU
      cases n with
      | zero =>
          refine ⟨Sum.inr (true, D_V.start), ?_, nbwPath_refl _ _ 0 _⟩
          simp [dfaCatOmegaPowerNBW, show D_U.start ∈ D_U.accept from hnU]
      | succ n' =>
          refine ⟨Sum.inl D_U.start, ?_, Nat.zero_le _,
            fun k => if k ≤ n' then Sum.inl (detRun D_U.start D_U.step w k)
                     else Sum.inr (true, D_V.start),
            by simp [detRun], by simp, ?_⟩
          · simp only [dfaCatOmegaPowerNBW]
            split_ifs <;> simp
          · intro k _ hk
            by_cases hkn : k < n'
            · have h1 : k ≤ n' := by omega
              have h2 : k + 1 ≤ n' := by omega
              simp only [h1, h2, ↓reduceIte, dfaCatOmegaPowerNBW]
              split_ifs <;> simp [detRun]
            · have hkeq : k = n' := by omega
              subst hkeq
              have hnot : ¬ (k + 1 ≤ k) := by omega
              simp only [le_refl, hnot, ↓reduceIte, dfaCatOmegaPowerNBW]
              have haccU : D_U.step (detRun D_U.start D_U.step w k) (w k) ∈ D_U.accept := hnU
              simp [haccU]
    have hseg : ∀ m, NBWAccPath (dfaCatOmegaPowerNBW D_U D_V) w (n + g m) (n + g (m + 1))
        (Sum.inr (true, D_V.start)) (Sum.inr (true, D_V.start)) := by
      intro m
      have hm := hgV m
      rw [slice_dropWord] at hm
      change D_V.evalFrom D_V.start (slice w (n + g m) (n + g (m + 1))) ∈ D_V.accept at hm
      have hlt : n + g m < n + g (m + 1) := Nat.add_lt_add_left (hgmono (Nat.lt_succ_self m)) n
      rw [hVeval w D_V.start (n + g m) (n + g (m + 1)) (le_of_lt hlt)] at hm
      let t₁ := n + g m
      let t₂ := n + g (m + 1)
      let p : ℕ → Q_U ⊕ (Bool × Q_V) := fun k =>
        if k = t₁ ∨ k = t₂ then Sum.inr (true, D_V.start)
        else Sum.inr (false, detRun D_V.start D_V.step (dropWord w t₁) (k - t₁))
      refine ⟨hlt, p, by simp [p, t₁], by simp [p, t₂], ?_, t₂, hlt, le_refl _,
        by simp [p, t₂, dfaCatOmegaPowerNBW]⟩
      intro k hk1 hk2
      have hstep_from : p k = Sum.inr (if k = t₁ then true else false,
          detRun D_V.start D_V.step (dropWord w t₁) (k - t₁)) := by
        by_cases hkt1 : k = t₁
        · subst hkt1; simp [p, detRun]
        · have hkt2 : k ≠ t₂ := by omega
          simp [p, hkt1, hkt2]
      rw [hstep_from]
      by_cases hnext : k + 1 < t₂
      · have hne1 : k + 1 ≠ t₁ := by omega
        have hne2 : k + 1 ≠ t₂ := by omega
        have hpnext : p (k + 1) =
            Sum.inr (false, detRun D_V.start D_V.step (dropWord w t₁) (k + 1 - t₁)) := by
          simp [p, hne1, hne2]
        rw [hpnext]
        have hsub : k + 1 - t₁ = (k - t₁) + 1 := by omega
        rw [hsub]
        simp only [detRun, dropWord, dfaCatOmegaPowerNBW]
        have hadd : t₁ + (k - t₁) = k := by omega
        rw [hadd]
        split_ifs <;> simp
      · have hkeq : k + 1 = t₂ := by omega
        have hpnext : p (k + 1) = Sum.inr (true, D_V.start) := by simp [p, hkeq]
        rw [hpnext]
        simp only [dfaCatOmegaPowerNBW]
        have haccV : D_V.step (detRun D_V.start D_V.step (dropWord w t₁) (k - t₁)) (w k) ∈
            D_V.accept := by
          have hsub : t₂ - t₁ = (k - t₁) + 1 := by omega
          have hadd : t₁ + (k - t₁) = k := by omega
          have hm' : detRun D_V.start D_V.step (dropWord w t₁) ((k - t₁) + 1) ∈ D_V.accept := by
            simpa [t₁, t₂, hsub] using hm
          simpa [detRun, dropWord, hadd] using hm'
        simp [haccV]
    -- Use `nbw_accepts_of_accPath_chain` on a single-state chain? Note `Q_U ⊕ (Bool × Q_V)` may
    -- not have `[Fintype]` here, so stitch directly in 10 lines!
    obtain ⟨q₀, hq₀, hpref_path⟩ := hpref
    let pPref := Classical.choose hpref_path.2
    have hpPref : pPref 0 = q₀ ∧ pPref n = Sum.inr (true, D_V.start) ∧
        ∀ k, 0 ≤ k → k < n → pPref (k + 1) ∈ (dfaCatOmegaPowerNBW D_U D_V).step (pPref k) (w k) :=
      Classical.choose_spec hpref_path.2
    let segP : ℕ → ℕ → Q_U ⊕ (Bool × Q_V) := fun m => Classical.choose (hseg m).2
    have hsegP : ∀ m, segP m (n + g m) = Sum.inr (true, D_V.start) ∧
        segP m (n + g (m + 1)) = Sum.inr (true, D_V.start) ∧
        (∀ k, n + g m ≤ k → k < n + g (m + 1) →
          segP m (k + 1) ∈ (dfaCatOmegaPowerNBW D_U D_V).step (segP m k) (w k)) :=
      fun m =>
        let hs := Classical.choose_spec (hseg m).2
        ⟨hs.1, hs.2.1, hs.2.2.1⟩
    have hex_seg : ∀ t, ∃ m, t < n + g m := fun t =>
      ⟨t + 1, by have h1 : t + 1 ≤ g (t + 1) := hgmono.id_le (t + 1); omega⟩
    classical
    let idxOf : ℕ → ℕ := fun t => Nat.find (hex_seg t)
    let r : ℕ → Q_U ⊕ (Bool × Q_V) := fun t =>
      if idxOf t = 0 then pPref t else segP (idxOf t - 1) t
    have hr_g : ∀ m, r (n + g m) = Sum.inr (true, D_V.start) := by
      intro m
      have hfind : idxOf (n + g m) = m + 1 := by
        refine le_antisymm (Nat.find_min' (hex_seg _) (Nat.add_lt_add_left (hgmono (Nat.lt_succ_self m)) n)) ?_
        by_contra hlt
        push Not at hlt
        have hspec : n + g m < n + g (idxOf (n + g m)) := Nat.find_spec (hex_seg (n + g m))
        have hle : g (idxOf (n + g m)) ≤ g m := hgmono.monotone (show idxOf (n + g m) ≤ m by omega)
        omega
      simp only [r, hfind, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      exact (hsegP m).1
    have hr_seg : ∀ m t, n + g m ≤ t → t < n + g (m + 1) → r t = segP m t := by
      intro m t h1 h2
      have hfind : idxOf t = m + 1 := by
        refine le_antisymm (Nat.find_min' (hex_seg t) h2) ?_
        by_contra hlt
        push Not at hlt
        have hspec : t < n + g (idxOf t) := Nat.find_spec (hex_seg t)
        have hle : g (idxOf t) ≤ g m := hgmono.monotone (show idxOf t ≤ m by omega)
        omega
      simp only [r, hfind, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
    have hr_pref : ∀ t, t < n → r t = pPref t := by
      intro t ht
      have hfind : idxOf t = 0 :=
        Nat.eq_zero_of_le_zero (Nat.find_min' (hex_seg t) (by simpa [hg0] using ht))
      simp [r, hfind]
    refine ⟨r, ⟨?_, ?_⟩, ?_⟩
    · by_cases hn0 : 0 < n
      · rw [hr_pref 0 hn0, hpPref.1]; exact hq₀
      · have hneq : n = 0 := by omega
        have h0 : r 0 = Sum.inr (true, D_V.start) := by simpa [hneq, hg0] using hr_g 0
        rw [h0, ← hpPref.2.1, hneq, hpPref.1]; exact hq₀
    · intro t
      by_cases htn : t < n
      · rw [hr_pref t htn]
        by_cases ht1 : t + 1 < n
        · rw [hr_pref (t + 1) ht1]
          exact hpPref.2.2 t (Nat.zero_le t) htn
        · have heq : t + 1 = n := by omega
          rw [heq, show r n = Sum.inr (true, D_V.start) by simpa [hg0] using hr_g 0,
            ← hpPref.2.1, ← heq]
          exact hpPref.2.2 t (Nat.zero_le t) htn
      · have hpos : 0 < idxOf t := by
          by_contra h0
          have h0eq : idxOf t = 0 := by omega
          have hlt : t < n + g (idxOf t) := Nat.find_spec (hex_seg t)
          rw [h0eq, hg0] at hlt; omega
        let m := idxOf t - 1
        have hm1 : n + g m ≤ t := by
          have hnot : ¬ (t < n + g m) := Nat.find_min (hex_seg t) (show m < idxOf t by omega)
          omega
        have hm2 : t < n + g (m + 1) := by
          have heq : m + 1 = idxOf t := by omega
          rw [heq]
          exact Nat.find_spec (hex_seg t)
        rw [hr_seg m t hm1 hm2]
        by_cases ht1 : t + 1 < n + g (m + 1)
        · rw [hr_seg m (t + 1) (by omega) ht1]
          exact (hsegP m).2.2 t hm1 hm2
        · have heq : t + 1 = n + g (m + 1) := by omega
          rw [heq, hr_g (m + 1), ← (hsegP m).2.1, ← heq]
          exact (hsegP m).2.2 t hm1 hm2
    · intro M
      have hgm : M ≤ g M := hgmono.id_le M
      refine ⟨n + g M, by omega, ?_⟩
      rw [hr_g M]
      simp [dfaCatOmegaPowerNBW]

/-- Every `U · V^ω` formed from two regular finite-word languages `U, V` is `DMA`-recognizable. -/
theorem dfaCatOmegaPower_to_dma {α Q_U Q_V : Type} [Fintype Q_U] [DecidableEq Q_U]
    [Fintype Q_V] [DecidableEq Q_V] (D_U : DFA α Q_U) (D_V : DFA α Q_V) :
    IsDMARecognizable (omegaCatLang D_U.accepts (omegaPower D_V.accepts)) := by
  classical
  exact mcn66_nbw_to_dma
    ⟨Q_U ⊕ (Bool × Q_V), inferInstance, inferInstance, dfaCatOmegaPowerNBW D_U D_V,
     dfaCatOmegaPowerNBW_accepts D_U D_V⟩

/-- Every `ω`-regular language is `DMA`-recognizable. -/
theorem omegaRegular_to_dma {α : Type} {L : OmegaLang α} (h : IsOmegaRegular L) :
    IsDMARecognizable L := by
  rcases h with ⟨ι, hF, U, V, hU, hV, rfl⟩
  classical
  have hfin : (⋃ i : ι, omegaCatLang (U i) (omegaPower (V i))) =
      ⋃ i ∈ (Finset.univ : Finset ι), omegaCatLang (U i) (omegaPower (V i)) := by
    ext w; simp
  rw [hfin]
  refine isDMARecognizable_biUnion Finset.univ _ (fun i _ => ?_)
  rcases hU i with ⟨Q_U, hFU, D_U, hDU⟩
  rcases hV i with ⟨Q_V, hFV, D_V, hDV⟩
  rw [← hDU, ← hDV]
  exact dfaCatOmegaPower_to_dma D_U D_V

/-- Equivalence between `ω`-regular languages, `NBW`-recognizable languages,
and `DMA`-recognizable languages. -/
theorem omegaRegular_iff_nbw_and_dma {α : Type} (L : OmegaLang α) :
    (IsOmegaRegular L ↔ IsNBWRecognizable L) ∧
    (IsNBWRecognizable L ↔ IsDMARecognizable L) := by
  have h1 : IsOmegaRegular L → IsDMARecognizable L := omegaRegular_to_dma
  have h2 : IsDMARecognizable L → IsNBWRecognizable L := isDMARecognizable_to_nbw
  have h3 : IsNBWRecognizable L → IsOmegaRegular L := by
    rintro ⟨Q, hF, hD, A, rfl⟩
    exact nbw_to_omegaRegular A
  exact ⟨⟨fun h => h2 (h1 h), h3⟩, ⟨mcn66_nbw_to_dma, h2⟩⟩

end McN66DeterminizationCore
end PNP




