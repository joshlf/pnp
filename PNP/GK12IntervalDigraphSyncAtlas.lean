/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Moore56SequentialMachineCore
import PNP.Moore56HomingAndSyncCore
import PNP.Moore56GedankenExperimentsTheorem
import PNP.RS59FiniteAutomataCore
import PNP.GK12DigraphIntervalCore
import PNP.GK12CernyFamilyCollapseCore
import PNP.GK12IntervalQuotientCernyTheorem

/-!
# Interval-Digraph Synchronization — Unified Atlas (Grech–Kisielewicz 2013)

Unified zero-black-box, zero-`Real`, zero-`ℚ`, zero-`MeasureTheory`, zero-direct-Mathlib-import
atlas packaging every definition, lemma, theorem, corollary, boundary control, and cross-anchor
bridge for Mariusz Grech and Andrzej Kisielewicz, *"The Černý conjecture for automata respecting
intervals of a directed graph"*, *Discrete Mathematics & Theoretical Computer Science (DMTCS)*
15(3):61–72, 2013 (`https://doi.org/10.46298/dmtcs.619`,
`https://doi.org/10.48550/arXiv.1207.2556`):

1. **`Moore56` Bridges and `cernyMach` Tightness (`Section 1`):** connects `DetAuto` directly to
   `PNP.Moore56SequentialMachineCore.MooreMach` and `PNP.Moore56HomingAndSyncCore.IsSyncWord`,
   strictly upgrading `moore56_sync_word_cubic_bound` (`(N - 1) N (N - 1) / 2`) to the exact tight
   quadratic Černý bound `(N - 1)²` for every interval-respecting strongly connected machine whose
   weak-component quotient satisfies Černý's conjecture, and certifies exact sharpness on
   `PNP.Moore56GedankenExperimentsTheorem.cernyMach` (`n ≥ 2`).
2. **`RS59` Bridges (`Section 2`):** transfers Theorem 3.2 and Corollaries 4.1–4.3 directly to
   `PNP.RS59FiniteAutomataCore.RS59DFA` over `RS59DFA.evalFrom`.
3. **Consolidated Boundary Controls and Repairs (`Section 3`):** bundles the kernel-checked
   witnesses for the `n = 1` pair-count gap, the 3-vertex bidirectional-path refutation of unique
   return paths, the concrete 4-state disjoint-two-cycle witness, the Claim 1 `k = n` overflow
   boundary, the Proposition 1.1 `uw` word-order counterexample, pure-`ℤ` Claim 3 convexity, the
   4-cycle unguarded `(iii)` counterexample, and the 2-state chain refutation of transitive
   closure vs. `Relation.EqvGen`.
4. **Master Atlas Theorem (`Section 4`):** `gk12_interval_digraph_sync_atlas` uniting all flagship
   theorems, corollaries, and cross-anchor bridges.
-/

set_option autoImplicit false

namespace PNP.GK12IntervalDigraphSyncAtlas

open PNP.Moore56SequentialMachineCore
open PNP.Moore56HomingAndSyncCore
open PNP.Moore56GedankenExperimentsTheorem
open PNP.RS59FiniteAutomataCore
open PNP.GK12DigraphIntervalCore
open PNP.GK12DigraphIntervalCore.DetAuto
open PNP.GK12DigraphIntervalCore.Digraph
open PNP.GK12CernyFamilyCollapseCore
open PNP.GK12IntervalQuotientCernyTheorem

/-! ## Section 1: `Moore56` Bridges and `cernyMach` Exact Sharpness -/

section Moore56Bridges

variable {Q α Ω : Type*}

/-- Forgets the output function of a `MooreMach` to obtain its underlying `DetAuto`. -/
def mooreToDetAuto (M : MooreMach Q α Ω) : DetAuto Q α where
  step := M.step

/-- Word execution on `mooreToDetAuto M` coincides identically with `MooreMach.run`. -/
@[simp] theorem mooreToDetAuto_run (M : MooreMach Q α Ω) (s : Q) (w : List α) :
    (mooreToDetAuto M).run s w = M.run s w := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih => exact ih (M.step s a)

/-- Synchronizing words of `mooreToDetAuto M` coincide with `Moore56HomingAndSyncCore.IsSyncWord`. -/
theorem mooreToDetAuto_isSyncWord_iff (M : MooreMach Q α Ω) (w : List α) :
    (mooreToDetAuto M).IsSyncWord w ↔ Moore56HomingAndSyncCore.IsSyncWord M w := by
  simp only [DetAuto.IsSyncWord, Moore56HomingAndSyncCore.IsSyncWord, mooreToDetAuto_run]

/-- Synchronizability of `mooreToDetAuto M` coincides with
`Moore56HomingAndSyncCore.IsSynchronizable`. -/
theorem mooreToDetAuto_isSynchronizable_iff (M : MooreMach Q α Ω) :
    (mooreToDetAuto M).IsSynchronizable ↔ Moore56HomingAndSyncCore.IsSynchronizable M := by
  simp only [DetAuto.IsSynchronizable, Moore56HomingAndSyncCore.IsSynchronizable,
    mooreToDetAuto_isSyncWord_iff]

/-- **Strict Quadratic Upgrade over Moore's Cubic Bound:** for every state count `N ≥ 3`, the
exact Černý bound `(N - 1)²` is strictly smaller than `moore56_sync_word_cubic_bound`'s
`(N - 1) * N * (N - 1) / 2`. -/
theorem gk12_strictly_improves_moore56_cubic_bound {N : ℕ} (hN : 3 ≤ N) :
    (N - 1) ^ 2 < (N - 1) * N * (N - 1) / 2 := by
  have heven : 2 ∣ N * (N - 1) := even_mul_pred N
  obtain ⟨m, hm⟩ := heven
  have hdiv : (N - 1) * N * (N - 1) / 2 = (N - 1) * m := by
    have hmul : (N - 1) * N * (N - 1) = 2 * ((N - 1) * m) := by
      calc (N - 1) * N * (N - 1) = (N - 1) * (N * (N - 1)) := by ring
        _ = (N - 1) * (2 * m) := by rw [hm]
        _ = 2 * ((N - 1) * m) := by ring
    rw [hmul, Nat.mul_div_right _ (by omega)]
  rw [hdiv]
  have h1 : 1 ≤ N - 1 := by omega
  have h2 : 2 * (N - 1) < 2 * m := by
    have : 2 * m = N * (N - 1) := hm.symm
    zify [show 1 ≤ N by omega] at hN this ⊢
    nlinarith
  have hlt : N - 1 < m := by omega
  calc (N - 1) ^ 2 = (N - 1) * (N - 1) := sq (N - 1)
    _ < (N - 1) * m := Nat.mul_lt_mul_of_pos_left hlt (by omega)

/-- **Theorem 3.2 on `MooreMach`:** any finite strongly connected `MooreMach` that respects the
intervals of an `scc-dense` digraph `D`, has pairwise-mergeable states (equivalently is
synchronizable), and whose weak-component quotient satisfies Černý's conjecture admits a
synchronizing word of length at most `(N - 1)²` (upgrading `moore56_sync_word_cubic_bound`). -/
theorem gk12_moore56_interval_quotient_cerny [Fintype Q]
    (M : MooreMach Q α Ω) (D : Digraph Q)
    [Fintype (Quotient D.wcSetoid)]
    (hSC : (mooreToDetAuto M).StronglyConnected)
    (hDense : D.IsSccDense)
    (hResp : RespectsIntervals (mooreToDetAuto M) D)
    (hQuot : ((mooreToDetAuto M).quotient D.wcSetoid
      (wcCongruence_of_respectsIntervals hResp)).SatisfiesCernyConjecture)
    (hPairs : PairsMergeable M) :
    ∃ w : List α, Moore56HomingAndSyncCore.IsSyncWord M w ∧
      w.length ≤ (Fintype.card Q - 1) ^ 2 := by
  have hSyncM : Moore56HomingAndSyncCore.IsSynchronizable M :=
    (moore56_synchronizable_iff_pairs_mergeable M).mpr hPairs
  have hSyncA : (mooreToDetAuto M).IsSynchronizable :=
    (mooreToDetAuto_isSynchronizable_iff M).mpr hSyncM
  obtain ⟨w, hw, hwlen⟩ :=
    gk12_interval_digraph_cerny_quotient (mooreToDetAuto M) D hSC hDense hResp hQuot hSyncA
  exact ⟨w, (mooreToDetAuto_isSyncWord_iff M w).mp hw, hwlen⟩

/-- **Corollary 4.1 on `MooreMach` (Eppstein Orientable Machines):** any finite strongly connected
synchronizable `MooreMach` on `Fin n` respecting intervals of `cycleDigraph n` admits a
synchronizing word of length at most `(n - 1)²`. -/
theorem gk12_moore56_eppstein_cycle_cerny {n : ℕ} (hn : 1 ≤ n)
    (M : MooreMach (Fin n) α Ω)
    (hSC : (mooreToDetAuto M).StronglyConnected)
    (hResp : RespectsIntervals (mooreToDetAuto M) (cycleDigraph n hn))
    (hSync : Moore56HomingAndSyncCore.IsSynchronizable M) :
    ∃ w : List α, Moore56HomingAndSyncCore.IsSyncWord M w ∧ w.length ≤ (n - 1) ^ 2 := by
  obtain ⟨w, hw, hwlen⟩ := corollary4_1_eppstein_cycle hn (mooreToDetAuto M) hSC hResp
    ((mooreToDetAuto_isSynchronizable_iff M).mpr hSync)
  rw [Fintype.card_fin] at hwlen
  exact ⟨w, (mooreToDetAuto_isSyncWord_iff M w).mp hw, hwlen⟩

/-- Every singular path from `x` to `y` (`x ≠ y`) in `cycleDigraph n` is the unique forward arc
`cycleWalk n hn x ((y.val + n - x.val) % n)`. -/
private theorem cycleDigraph_singular_eq_cycleWalk {n : ℕ} (hn : 1 ≤ n)
    {x y : Fin n} (hxy : x ≠ y) {p : List (Fin n)}
    (hp : (cycleDigraph n hn).IsSingularPath x y p) :
    p = cycleWalk n hn x ((y.val + n - x.val) % n) := by
  have hstep : ∀ (p : List (Fin n)) (a : Fin n),
      (cycleDigraph n hn).IsPath p → p.head? = some a →
      p = cycleWalk n hn a (p.length - 1) := by
    intro p
    induction p with
    | nil => intro _ hp'; exact absurd rfl (isPath_ne_nil hp')
    | cons u r ih =>
      intro a hp' hh
      simp only [List.head?_cons, Option.some.injEq] at hh
      rcases hh with rfl
      cases r with
      | nil => rfl
      | cons v s =>
        cases hp' with
        | cons huv hrest =>
          have hv : v = ⟨(u.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := Fin.ext huv
          subst hv
          have hih := ih _ hrest rfl
          simpa [cycleWalk] using hih
  obtain ⟨hpath, hh, hl, hxnot, hynot⟩ := hp
  have hp_eq := hstep p x hpath hh
  set k := p.length - 1
  have hkpos : 0 < k := by
    cases p with
    | nil => exact absurd rfl (isPath_ne_nil hpath)
    | cons a t =>
      cases t with
      | nil =>
        simp only [List.head?_cons, Option.some.injEq] at hh
        simp only [List.getLast?_singleton, Option.some.injEq] at hl
        exact absurd (hh.symm.trans hl) hxy
      | cons _ _ => simp [k]
  have hlast : (x.val + k) % n = y.val := by
    have hgl := cycleWalk_getLast? hn x k
    rw [← hp_eq, hl] at hgl
    exact (congrArg Fin.val (Option.some.inj hgl)).symm
  have hk_lt_n : k < n := by
    by_contra hge
    have hnlt : n ≤ k := by omega
    by_cases hkn : k = n
    · rw [hkn, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt] at hlast
      exact hxy (Fin.ext hlast)
    · apply hxnot
      rw [hp_eq, mem_internalVerts_cycleWalk_iff]
      exact ⟨n, hn, by omega, by rw [Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]⟩
  have hk_eq : k = (y.val + n - x.val) % n := by
    have hmod_add : (x.val + (y.val + n - x.val) % n) % n = y.val := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h1 : x.val + (y.val + n - x.val) = y.val + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
    have hEq : (x.val + k) % n = (x.val + (y.val + n - x.val) % n) % n :=
      hlast.trans hmod_add.symm
    have hlt2 : (y.val + n - x.val) % n < n := Nat.mod_lt _ (by omega)
    have hmod_lt : ∀ u : ℕ, u < n → (x.val + u) % n = if x.val + u < n then x.val + u else x.val + u - n := by
      intro u hu
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod_lt k hk_lt_n, hmod_lt _ hlt2] at hEq
    split_ifs at hEq <;> omega
  rw [hp_eq, hk_eq]

/-- Exact cyclic-distance characterization of intervals `[x, y]` (`x ≠ y`) in `cycleDigraph n`. -/
theorem mem_interval_cycleDigraph_iff {n : ℕ} (hn : 1 ≤ n)
    {x y : Fin n} (hxy : x ≠ y) (z : Fin n) :
    z ∈ (cycleDigraph n hn).interval x y ↔
      (z.val + n - x.val) % n ≤ (y.val + n - x.val) % n := by
  have hmod_add : ∀ a b : Fin n, (a.val + (b.val + n - a.val) % n) % n = b.val := by
    intro a b
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h1 : a.val + (b.val + n - a.val) = b.val + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt b.isLt]
  have hmod_inj : ∀ a i j : ℕ, a < n → i < n → j < n → (a + i) % n = (a + j) % n → i = j := by
    intro a i j ha hi hj heq
    have hmod_lt : ∀ u : ℕ, u < n → (a + u) % n = if a + u < n then a + u else a + u - n := by
      intro u hu
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod_lt i hi, hmod_lt j hj] at heq
    split_ifs at heq <;> omega
  constructor
  · rintro ⟨p, hp, hzp⟩
    rw [cycleDigraph_singular_eq_cycleWalk hn hxy hp, mem_cycleWalk_iff] at hzp
    obtain ⟨j, hj, hzv⟩ := hzp
    have hj_lt : j < n := lt_of_le_of_lt hj (Nat.mod_lt _ (by omega))
    have hEq : (x.val + j) % n = (x.val + (z.val + n - x.val) % n) % n :=
      hzv.symm.trans (hmod_add x z).symm
    have hjeq := hmod_inj x.val j ((z.val + n - x.val) % n) x.isLt hj_lt (Nat.mod_lt _ (by omega)) hEq
    omega
  · intro hle
    have hsing : (cycleDigraph n hn).IsSingularPath x y
        (cycleWalk n hn x ((y.val + n - x.val) % n)) := by
      obtain ⟨p, hp, _⟩ := ((cycleDigraph n hn).left_mem_interval_iff x y).mpr
        (cycleDigraph_scEquiv hn x y).1
      rwa [cycleDigraph_singular_eq_cycleWalk hn hxy hp] at hp
    refine ⟨cycleWalk n hn x ((y.val + n - x.val) % n), hsing, ?_⟩
    exact (mem_cycleWalk_iff hn x z _).mpr ⟨(z.val + n - x.val) % n, hle, (hmod_add x z).symm⟩

/-- The classic `n`-state Černý automaton `cernyMach n` (`n ≥ 2`) is strongly connected. -/
theorem cernyMach_stronglyConnected (n : ℕ) (hn : 2 ≤ n) :
    (mooreToDetAuto (cernyMach n hn)).StronglyConnected := by
  intro x y
  let k := (y.val + n - x.val) % n
  refine ⟨List.replicate k false, ?_⟩
  rw [mooreToDetAuto_run]
  apply Fin.ext
  rw [cernyMach_run_false_rep n hn k x]
  dsimp only [k]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h1 : x.val + (y.val + n - x.val) = y.val + n := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]

/-- The classic `n`-state Černý automaton `cernyMach n` (`n ≥ 2`) respects the intervals of the
simple directed `n`-cycle `cycleDigraph n`. -/
theorem cernyMach_respects_cycleDigraph (n : ℕ) (hn : 2 ≤ n) :
    RespectsIntervals (mooreToDetAuto (cernyMach n hn)) (cycleDigraph n (by omega)) := by
  have hn1 : 1 ≤ n := by omega
  have hstep_false : ∀ i : Fin n,
      (mooreToDetAuto (cernyMach n hn)).step i false =
        ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩ := fun _ => rfl
  have hfalse_inj : Function.Injective (fun i : Fin n =>
      (mooreToDetAuto (cernyMach n hn)).step i false) := by
    intro a b h
    have hv := congrArg Fin.val h
    simp only [hstep_false] at hv
    have hmod_lt : ∀ u : Fin n, (u.val + 1) % n = if u.val + 1 < n then u.val + 1 else 0 := by
      intro u
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have heq : u.val + 1 = n := by omega
        rw [heq, Nat.mod_self]
    rw [hmod_lt a, hmod_lt b] at hv
    apply Fin.ext
    split_ifs at hv <;> omega
  have hdist_nat : ∀ a b : ℕ, a < n → b < n →
      (b + n - a) % n = if a ≤ b then b - a else b + n - a := by
    intro a b ha hb
    split_ifs with hle
    · have h1 : b + n - a = (b - a) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  have hdist_calc : ∀ a b : Fin n,
      (b.val + n - a.val) % n = if a.val ≤ b.val then b.val - a.val else b.val + n - a.val :=
    fun a b => hdist_nat a.val b.val a.isLt b.isLt
  refine ⟨?_, ?_, ?_⟩
  · intro _ x y _
    exact ((cycleDigraph n hn1).interval_nonempty_iff _ _).mpr (cycleDigraph_scEquiv hn1 _ _).1
  · intro a x y _ _ z hz
    cases a with
    | false =>
      by_cases hxy : x = y
      · subst hxy
        exact ((cycleDigraph n hn1).mem_interval_self_iff _ _).mpr (cycleDigraph_scEquiv hn1 _ _)
      · have hxy' : (mooreToDetAuto (cernyMach n hn)).step x false ≠
            (mooreToDetAuto (cernyMach n hn)).step y false := fun h => hxy (hfalse_inj h)
        rw [mem_interval_cycleDigraph_iff hn1 hxy] at hz
        rw [mem_interval_cycleDigraph_iff hn1 hxy']
        have hrot_dist : ∀ u v : Fin n,
            (((u.val + 1) % n) + n - ((v.val + 1) % n)) % n = (u.val + n - v.val) % n := by
          intro u v
          have hmod_lt : ∀ w : Fin n, (w.val + 1) % n = if w.val + 1 < n then w.val + 1 else 0 := by
            intro w
            split_ifs with hlt
            · exact Nat.mod_eq_of_lt hlt
            · have heq : w.val + 1 = n := by omega
              rw [heq, Nat.mod_self]
          rw [hdist_nat _ _ (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)), hdist_calc]
          simp only [hmod_lt]
          split_ifs <;> omega
        simpa only [hstep_false, hrot_dist] using hz
    | true =>
      by_cases hstep_eq : (mooreToDetAuto (cernyMach n hn)).step x true =
          (mooreToDetAuto (cernyMach n hn)).step y true
      · rw [hstep_eq]
        exact ((cycleDigraph n hn1).mem_interval_self_iff _ _).mpr (cycleDigraph_scEquiv hn1 _ _)
      · have hxy : x ≠ y := fun h => hstep_eq (by rw [h])
        rw [mem_interval_cycleDigraph_iff hn1 hxy] at hz
        rw [mem_interval_cycleDigraph_iff hn1 hstep_eq]
        rw [hdist_calc, hdist_calc] at hz ⊢
        have hstep_val : ∀ u : Fin n,
            ((mooreToDetAuto (cernyMach n hn)).step u true).val =
              if u.val = n - 1 then 0 else u.val := by
          intro u
          simp only [mooreToDetAuto, cernyMach, ↓reduceIte]
          split_ifs <;> rfl
        have hne_val : ((mooreToDetAuto (cernyMach n hn)).step x true).val ≠
            ((mooreToDetAuto (cernyMach n hn)).step y true).val :=
          fun h => hstep_eq (Fin.ext h)
        simp only [hstep_val] at hne_val ⊢
        split_ifs at hz hne_val ⊢ <;> omega
  · intro a x y hne hmerge
    cases a with
    | false => exact absurd (hfalse_inj hmerge) hne
    | true =>
      have hstep_val : ∀ u : Fin n,
          ((mooreToDetAuto (cernyMach n hn)).step u true).val =
            if u.val = n - 1 then 0 else u.val := by
        intro u
        simp only [mooreToDetAuto, cernyMach, ↓reduceIte]
        split_ifs <;> rfl
      have hm_val := congrArg Fin.val hmerge
      simp only [hstep_val] at hm_val
      have hne_val : x.val ≠ y.val := fun h => hne (Fin.ext h)
      have hcases : (x.val = n - 1 ∧ y.val = 0) ∨ (x.val = 0 ∧ y.val = n - 1) := by
        split_ifs at hm_val <;> omega
      rcases hcases with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · left
        intro z₁ hz₁ z₂ hz₂
        rw [mem_interval_cycleDigraph_iff hn1 hne, hdist_calc, hdist_calc] at hz₁ hz₂
        apply Fin.ext
        simp only [hstep_val]
        split_ifs at hz₁ hz₂ ⊢ <;> omega
      · right
        intro z₁ hz₁ z₂ hz₂
        rw [mem_interval_cycleDigraph_iff hn1 (Ne.symm hne), hdist_calc, hdist_calc] at hz₁ hz₂
        apply Fin.ext
        simp only [hstep_val]
        split_ifs at hz₁ hz₂ ⊢ <;> omega

/-- **Exact Tightness Witness on `cernyMach n` (`n ≥ 2`):** `cernyMach n` is strongly connected,
respects intervals of `cycleDigraph n` (weakly connected & `scc-dense`), receives the exact
`(n - 1)²` upper bound from Corollary 4.1, and attains length `(n - 1)²` via `cernySyncWord n`. -/
theorem gk12_moore56_cernyMach_exact_sharpness (n : ℕ) (hn : 2 ≤ n) :
    (mooreToDetAuto (cernyMach n hn)).StronglyConnected ∧
    RespectsIntervals (mooreToDetAuto (cernyMach n hn)) (cycleDigraph n (by omega)) ∧
    (∃ w : List Bool, Moore56HomingAndSyncCore.IsSyncWord (cernyMach n hn) w ∧
      w.length ≤ (n - 1) ^ 2) ∧
    Moore56HomingAndSyncCore.IsSyncWord (cernyMach n hn) (cernySyncWord n) ∧
    (cernySyncWord n).length = (n - 1) ^ 2 := by
  have hSC := cernyMach_stronglyConnected n hn
  have hResp := cernyMach_respects_cycleDigraph n hn
  have hSync : Moore56HomingAndSyncCore.IsSynchronizable (cernyMach n hn) :=
    ⟨cernySyncWord n, cernyMach_syncWord n hn⟩
  exact ⟨hSC, hResp, gk12_moore56_eppstein_cycle_cerny (by omega) (cernyMach n hn) hSC hResp hSync,
    cernyMach_syncWord n hn, cernySyncWord_length n hn⟩

end Moore56Bridges

/-! ## Section 2: `RS59` Finite Automata Bridges -/

section RS59Bridges

variable {Q α : Type}

/-- Forgets start and accepting states of an `RS59DFA` to obtain its underlying `DetAuto`. -/
def rs59ToDetAuto (A : RS59DFA Q α) : DetAuto Q α where
  step := A.step

/-- Word execution on `rs59ToDetAuto A` coincides identically with `RS59DFA.evalFrom`. -/
@[simp] theorem rs59ToDetAuto_run (A : RS59DFA Q α) (q : Q) (w : List α) :
    (rs59ToDetAuto A).run q w = A.evalFrom q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih (A.step q a)

/-- **Theorem 3.2 on `RS59DFA`:** any finite strongly connected synchronizing `RS59DFA` respecting
the intervals of an `scc-dense` digraph `D` whose weak-component quotient satisfies Černý's
conjecture has a reset word of length at most `(|Q| - 1)²`. -/
theorem gk12_rs59_interval_quotient_cerny [Fintype Q]
    (A : RS59DFA Q α) (D : Digraph Q)
    [Fintype (Quotient D.wcSetoid)]
    (hSC : (rs59ToDetAuto A).StronglyConnected)
    (hDense : D.IsSccDense)
    (hResp : RespectsIntervals (rs59ToDetAuto A) D)
    (hQuot : ((rs59ToDetAuto A).quotient D.wcSetoid
      (wcCongruence_of_respectsIntervals hResp)).SatisfiesCernyConjecture)
    (hSync : ∃ w : List α, ∀ s t : Q, A.evalFrom s w = A.evalFrom t w) :
    ∃ w : List α, (∀ s t : Q, A.evalFrom s w = A.evalFrom t w) ∧
      w.length ≤ (Fintype.card Q - 1) ^ 2 := by
  have hSyncA : (rs59ToDetAuto A).IsSynchronizable := by
    obtain ⟨w, hw⟩ := hSync
    exact ⟨w, fun s t => by simpa [rs59ToDetAuto_run] using hw s t⟩
  obtain ⟨w, hw, hwlen⟩ :=
    gk12_interval_digraph_cerny_quotient (rs59ToDetAuto A) D hSC hDense hResp hQuot hSyncA
  exact ⟨w, fun s t => by simpa [rs59ToDetAuto_run] using hw s t, hwlen⟩

/-- **Corollary 4.1 on `RS59DFA`:** weakly connected `scc-dense` interval-respecting `RS59DFA`s
satisfy the exact `(N - 1)²` Černý bound. -/
theorem gk12_rs59_weakly_connected_cerny [Fintype Q]
    (A : RS59DFA Q α) (D : Digraph Q)
    (hSC : (rs59ToDetAuto A).StronglyConnected)
    (hWC : ∀ x y : Q, D.wcEquiv x y)
    (hDense : D.IsSccDense)
    (hResp : RespectsIntervals (rs59ToDetAuto A) D)
    (hSync : ∃ w : List α, ∀ s t : Q, A.evalFrom s w = A.evalFrom t w) :
    ∃ w : List α, (∀ s t : Q, A.evalFrom s w = A.evalFrom t w) ∧
      w.length ≤ (Fintype.card Q - 1) ^ 2 := by
  have hSyncA : (rs59ToDetAuto A).IsSynchronizable := by
    obtain ⟨w, hw⟩ := hSync
    exact ⟨w, fun s t => by simpa [rs59ToDetAuto_run] using hw s t⟩
  obtain ⟨w, hw, hwlen⟩ :=
    corollary4_1_weakly_connected_sccDense (rs59ToDetAuto A) D hSC hWC hDense hResp hSyncA
  exact ⟨w, fun s t => by simpa [rs59ToDetAuto_run] using hw s t, hwlen⟩

/-- **Corollary 4.2 on `RS59DFA`:** weakly connected disjoint-simple-cycle `RS59DFA`s satisfy the
exact `(N - 1)²` Černý bound. -/
theorem gk12_rs59_disjoint_cycle_cerny [Fintype Q]
    (A : RS59DFA Q α) (D : Digraph Q)
    (hSC : (rs59ToDetAuto A).StronglyConnected)
    (hWC : ∀ x y : Q, D.wcEquiv x y)
    (hDC : IsDisjointCycleDigraph D)
    (hResp : RespectsIntervals (rs59ToDetAuto A) D)
    (hSync : ∃ w : List α, ∀ s t : Q, A.evalFrom s w = A.evalFrom t w) :
    ∃ w : List α, (∀ s t : Q, A.evalFrom s w = A.evalFrom t w) ∧
      w.length ≤ (Fintype.card Q - 1) ^ 2 :=
  gk12_rs59_weakly_connected_cerny A D hSC hWC
    (isSccDense_of_isDisjointCycleDigraph hDC) hResp hSync

/-- **Corollary 4.3 on `RS59DFA`:** every strongly connected synchronizing weakly monotonic
`RS59DFA` of arbitrary level `ℓ` admits a reset word of length at most `(|Q| - 1)²`. -/
theorem gk12_rs59_weakly_monotonic_cerny [Fintype Q]
    {ℓ : ℕ} (A : RS59DFA Q α)
    (hSC : (rs59ToDetAuto A).StronglyConnected)
    (hwm : WeaklyMonotonicChain ℓ (rs59ToDetAuto A))
    (hSync : ∃ w : List α, ∀ s t : Q, A.evalFrom s w = A.evalFrom t w) :
    ∃ w : List α, (∀ s t : Q, A.evalFrom s w = A.evalFrom t w) ∧
      w.length ≤ (Fintype.card Q - 1) ^ 2 := by
  have hSyncA : (rs59ToDetAuto A).IsSynchronizable := by
    obtain ⟨w, hw⟩ := hSync
    exact ⟨w, fun s t => by simpa [rs59ToDetAuto_run] using hw s t⟩
  obtain ⟨w, hw, hwlen⟩ := corollary4_3_weakly_monotonic_cerny (rs59ToDetAuto A) hSC hwm hSyncA
  exact ⟨w, fun s t => by simpa [rs59ToDetAuto_run] using hw s t, hwlen⟩

end RS59Bridges

/-! ## Section 3: Consolidated Boundary Controls and Audit Repairs -/

/-- **Consolidated Boundary and Sharpness Controls:** packages every kernel-checked counterexample
and repair control established across the Grech–Kisielewicz formalization:
1. `n = 1` raw pair-count overflow `N(N - 1) > (N - 1)²` vs. unified `n ≥ 1` identity.
2. Refutation of the published unique-return-path claim on `0 ↔ 1 ↔ 2` (`bidiPath3`) + non-vacuity
   of the repaired disjoint-simple-cycle class on `twoCycleAuto`.
3. Claim 1 `k = n` overflow `(n - 1)² + (n - 1) > (n - 1)²` and Proposition 1.1 `uw` word-order
   counterexample (`prop11OrderAuto`).
4. Pure-`ℤ` Claim 3 AM-GM, discrete convexity `Δ² P(k) = 24k - 8`, and strict negativity for
   `n ≥ 4, 1 ≤ k ≤ n - 1`.
5. Mandatory `x ≠ y` guard counterexample on the 4-cycle rotation `cycle4_unguarded_iii_fails`.
6. Refutation of transitive closure vs. equivalence closure `Relation.EqvGen` on `0 ≤ 1`. -/
theorem gk12_boundary_and_repair_controls :
    (∀ N : ℕ, 2 ≤ N → (N - 1) ^ 2 < N * (N - 1)) ∧
    (∀ n N : ℕ, 1 ≤ n → 2 * n ≤ N →
      ((N - 2 * n + 1) ^ 2 + (n - 1)) + (4 * N - 5 * n) * (n - 1) = (N - 1) ^ 2 - (n - 1) ^ 2) ∧
    (¬ bidiPath3.IsSccDense ∧
      bidiPath3.IsCheckPoint ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩ ∧
      twoCycleAuto.SatisfiesCernyConjecture) ∧
    (∀ n : ℕ, 2 ≤ n → (n - 1) ^ 2 < (n - 1) ^ 2 + (n - 1)) ∧
    (prop11OrderAuto.IsSyncWord ([false] ++ [true]) ∧
      ¬ prop11OrderAuto.IsSyncWord ([true] ++ [false])) ∧
    (∀ n k : ℤ, 4 ≤ n → 1 ≤ k → k ≤ n - 1 → claim3Poly n k < 0) ∧
    (let D := cycleDigraph 4 (by omega)
     let rot : DetAuto (Fin 4) Unit :=
       ⟨fun i _ => ⟨(i.val + 1) % 4, Nat.mod_lt _ (by omega)⟩⟩
     RespectsIntervals rot D ∧
       ∃ z₁ ∈ D.interval ⟨0, by omega⟩ ⟨0, by omega⟩,
       ∃ z₂ ∈ D.interval ⟨0, by omega⟩ ⟨0, by omega⟩,
         rot.step z₁ () ≠ rot.step z₂ ()) ∧
    (¬ Relation.TransGen chain2 ⟨1, by omega⟩ ⟨0, by omega⟩ ∧
      ∀ x y : Fin 2, Relation.EqvGen chain2 x y) := by
  refine ⟨fun _ hN => n1_pair_count_exceeds_cerny_bound hN,
    fun _ _ hn hN => extremal_pred_sq_add_margin hn hN,
    ⟨corollary4_2_unique_return_path_refutation.2.2.2,
      corollary4_2_unique_return_path_refutation.2.2.1,
      twoCycleExample_satisfies_cor4_2.2.2.2.2⟩,
    fun _ hn => claim1_k_eq_n_overflow_witness hn,
    ⟨prop1_1_uw_order_counterexample.2.2.2.2.1,
      prop1_1_uw_order_counterexample.2.2.2.2.2⟩,
    fun _ _ hn hk hkn => claim3Poly_neg hn hk hkn,
    cycle4_unguarded_iii_fails,
    ⟨weakly_monotonic_transGen_refutation.2.1,
      weakly_monotonic_transGen_refutation.2.2⟩⟩

/-! ## Section 4: Master Atlas Theorem -/

/-- **Master Atlas Theorem (`gk12_interval_digraph_sync_atlas`):** unified entry point combining
Grech–Kisielewicz (2013) Theorem 3.2, Corollaries 4.1–4.3 (including Eppstein's circular automata,
repaired disjoint-simple-cycle digraphs, and arbitrary-level weakly monotonic automata), the strict
quadratic upgrade over `Moore56HomingAndSyncCore.moore56_sync_word_cubic_bound`, exact sharpness on
`Moore56GedankenExperimentsTheorem.cernyMach`, the `RS59DFA` bridge, and all boundary controls. -/
theorem gk12_interval_digraph_sync_atlas :
    (∀ {Q α : Type} [Fintype Q] (A : DetAuto Q α) (D : Digraph Q)
        [Fintype (Quotient D.wcSetoid)],
        A.StronglyConnected → D.IsSccDense → ∀ (hResp : RespectsIntervals A D),
        (A.quotient D.wcSetoid (wcCongruence_of_respectsIntervals hResp)).SatisfiesCernyConjecture →
        A.SatisfiesCernyConjecture) ∧
    (∀ {Q α : Type} [Fintype Q] (A : DetAuto Q α) (D : Digraph Q),
        A.StronglyConnected → (∀ x y : Q, D.wcEquiv x y) → D.IsSccDense →
        RespectsIntervals A D → A.SatisfiesCernyConjecture) ∧
    (∀ {Q α : Type} [Fintype Q] (A : DetAuto Q α) (D : Digraph Q),
        A.StronglyConnected → (∀ x y : Q, D.wcEquiv x y) → IsDisjointCycleDigraph D →
        RespectsIntervals A D → A.SatisfiesCernyConjecture) ∧
    (∀ {Q α : Type} [Fintype Q] {ℓ : ℕ} (A : DetAuto Q α),
        A.StronglyConnected → WeaklyMonotonicChain ℓ A → A.SatisfiesCernyConjecture) ∧
    (∀ {n : ℕ} (hn : 2 ≤ n),
        (mooreToDetAuto (cernyMach n hn)).StronglyConnected ∧
        RespectsIntervals (mooreToDetAuto (cernyMach n hn)) (cycleDigraph n (by omega)) ∧
        Moore56HomingAndSyncCore.IsSyncWord (cernyMach n hn) (cernySyncWord n) ∧
        (cernySyncWord n).length = (n - 1) ^ 2) ∧
    (∀ {N : ℕ}, 3 ≤ N → (N - 1) ^ 2 < (N - 1) * N * (N - 1) / 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun hN => gk12_strictly_improves_moore56_cubic_bound hN⟩
  · intro Q α _ A D _ hSC hDense hResp hQuot
    exact gk12_interval_digraph_cerny_quotient A D hSC hDense hResp hQuot
  · intro Q α _ A D hSC hWC hDense hResp
    exact corollary4_1_weakly_connected_sccDense A D hSC hWC hDense hResp
  · intro Q α _ A D hSC hWC hDC hResp
    exact corollary4_2_disjoint_cycle_digraph A D hSC hWC hDC hResp
  · intro Q α _ ℓ A hSC hwm
    exact corollary4_3_weakly_monotonic_cerny A hSC hwm
  · intro n hn
    have h := gk12_moore56_cernyMach_exact_sharpness n hn
    exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩

end PNP.GK12IntervalDigraphSyncAtlas
