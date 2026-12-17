/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.EllenGS16SyncHierarchyCore
import PNP.EllenGS16MaxRegAndIncTheorem
import PNP.EllenGS16BufferUpperBoundTheorem

/-!
# Buffer Packing Bounds and Multi-Location Assignment (EGSZ 2016/2020, Sections 6–7)

This module formalizes Sections 6–7 of Faith Ellen, Rati Gelashvili, Nir Shavit, and Leqi Zhu,
*"A Complexity-Based Hierarchy for Multiprocessor Synchronization"* (`PODC 2016`,
`doi:10.1145/2933057.2933113`; *Distributed Computing* **33**:21–37, 2020,
`doi:10.1007/s00446-019-00361-3`; `arXiv:1607.06139v2`):

1. **Shared Bivalence & Multi-Assignment Helpers (`Lemmas 6.4, 6.6`):**
   - Parameterized deterministic binary consensus bivalence/valency engine (`AbstractBinSys`),
     proving `Lemma 6.4` (bivalent initial configuration) and `Lemma 6.6` (solo deciding pair)
     once for both `Ovens23SwapModelCore.DetAlgo` and `EllenGS16SyncHierarchyCore.MultiAssignAlgo`.
   - Exact `lBufferPush` obliteration identities, block multi-assignment semantics, and
     indistinguishability lemmas over `MultiAssignAlgo`.
2. **Upper Bound Integration (`PNP.EllenGS16BufferUpperBoundTheorem`, `Lemmas 6.1–6.2`,
   `Theorem 6.3`):**
   - Imports `theorem63_lbuffer_m_consensus` and `theorem63_lbuffer_binary_consensus` (`⌈n / ℓ⌉`
     `ℓ`-buffers) to pair directly with Section 6.2's lower bound (`⌈(n - 1) / ℓ⌉`).
3. **Buffer Lower Bound (`Section 6.2`, `Lemmas 6.5, 6.7`, `Theorem 6.8`, `[EllenGS16-E3]`):**
   - Covering and block-write bivalence induction for single-location `ℓ`-buffers (including the
     `R = ∅` / `n = 2` base-case repair `[EllenGS16-E3]`), proving `∑ o, cap o ≥ n - 1` and
     `⌈(n - 1) / ℓ⌉` uniform lower bound, plus history-bounded instruction-set extension.
4. **Multiple Assignment & `k`-Packings (`Section 7`, `Lemmas 7.1–7.4`, `Theorem 7.5`, `[E4, E5]`):**
   - Concrete `4`-process, `3`-location `2`-packing counterexample refuting the published arbitrary
     maximal Eulerian trail claim in `Lemma 7.1`, paired with the repaired first-deficit trail
     construction (`[EllenGS16-E5]`).
   - `Lemma 7.2` (fully `2ℓ`-packed processes touch only `L`), `Lemma 7.3` (`Cξβ₁` bivalence with
     `R = ∅` repair `[EllenGS16-E3]`), `Lemma 7.4`, and `Theorem 7.5` (`≥ ⌈(n - 1) / (2ℓ)⌉`
     locations over `MultiAssignAlgo`, noting the `[EllenGS16-E4]` `⌈n / (2ℓ)⌉` divergence at
     `n = 3, ℓ = 1`).
-/

set_option autoImplicit false

namespace PNP.EllenGS16BufferPackingBoundsTheorem

open PNP.Ovens23SwapModelCore
open PNP.ChenWei16RegisterModelCore
open PNP.EllenGS16SyncHierarchyCore
open PNP.EllenGS16MaxRegAndIncTheorem

/-! ## Section 0: Shared Bivalence Machinery and `lBuffer` Obliteration -/

section SharedBivalenceAndBuffer

/-- Predicate asserting that every process identifier in schedule `α` belongs to finset `P`. -/
def ScheduleOnly {n : ℕ} (P : Finset (Fin n)) (α : List (Fin n)) : Prop :=
  ∀ p ∈ α, p ∈ P

/-- Empty schedule belongs to `ScheduleOnly P`. -/
@[simp]
lemma scheduleOnly_nil {n : ℕ} (P : Finset (Fin n)) : ScheduleOnly P [] :=
  fun _ h => by cases h

/-- `ScheduleOnly P` over list concatenation splits into the two parts. -/
lemma scheduleOnly_append {n : ℕ} (P : Finset (Fin n)) (α β : List (Fin n)) :
    ScheduleOnly P (α ++ β) ↔ ScheduleOnly P α ∧ ScheduleOnly P β := by
  simp only [ScheduleOnly, List.mem_append]
  exact ⟨fun h => ⟨fun p hp => h p (Or.inl hp), fun p hp => h p (Or.inr hp)⟩,
    fun h p hp => hp.elim (h.1 p) (h.2 p)⟩

/-- Monotonicity of `ScheduleOnly` under finset inclusion. -/
lemma scheduleOnly_mono {n : ℕ} {P Q : Finset (Fin n)} (hPQ : P ⊆ Q) {α : List (Fin n)}
    (h : ScheduleOnly P α) : ScheduleOnly Q α :=
  fun p hp => hPQ (h p hp)

/-- Abstract deterministic binary consensus system parameterizing `Lemma 6.4` and `Lemma 6.6`
across both `DetAlgo` and `MultiAssignAlgo`. -/
structure AbstractBinSys (n : ℕ) where
  -- Global configuration type.
  Config : Type
  -- Local process state type.
  State : Type
  -- Initial configuration on Boolean input assignment.
  initConfig : (Fin n → Bool) → Config
  -- Extract process `p`'s local state from a configuration.
  procState : Config → Fin n → State
  -- Write-once decision readout (`none` if undecided).
  decided : State → Option Bool
  -- Single deterministic step by process `p`.
  step : Config → Fin n → Config
  -- Reachability predicate on global configurations.
  Reachable : Config → Prop
  -- Initial configuration is reachable.
  reachable_init : ∀ inp, Reachable (initConfig inp)
  -- Single step preserves reachability.
  reachable_step : ∀ C p, Reachable C → Reachable (step C p)
  -- Stepping `p` leaves distinct `q ≠ p`'s local state intact.
  step_procState_ne : ∀ C p q, q ≠ p → procState (step C p) q = procState C q
  -- Stepping preserves already-decided local values.
  step_decided_mono : ∀ C p q v,
    decided (procState C q) = some v → decided (procState (step C p) q) = some v
  -- Agreement across all reachable configurations.
  agreement : ∀ C, Reachable C → ∀ p q u v,
    decided (procState C p) = some u → decided (procState C q) = some v → u = v
  -- Solo termination from any reachable configuration.
  obstructionFree : ∀ C, Reachable C → ∀ p,
    ∃ t : ℕ, (decided (procState (Nat.iterate (fun cfg => step cfg p) t C) p)).isSome
  -- Solo execution from `initConfig inp` decides `inp p`.
  init_solo_decide : ∀ inp p,
    ∃ t : ℕ, decided (procState (Nat.iterate (fun cfg => step cfg p) t (initConfig inp)) p) =
      some (inp p)

/-- Execute a finite schedule `α : List (Fin n)` in an `AbstractBinSys`. -/
def AbstractBinSys.exec {n : ℕ} (S : AbstractBinSys n) (C : S.Config) :
    List (Fin n) → S.Config
  | [] => C
  | p :: α => S.exec (S.step C p) α

/-- `AbstractBinSys.exec` on empty schedule is the identity. -/
@[simp]
lemma AbstractBinSys.exec_nil {n : ℕ} (S : AbstractBinSys n) (C : S.Config) :
    S.exec C [] = C := rfl

/-- `AbstractBinSys.exec` on a cons schedule steps once and continues. -/
@[simp]
lemma AbstractBinSys.exec_cons {n : ℕ} (S : AbstractBinSys n) (C : S.Config) (p : Fin n)
    (α : List (Fin n)) : S.exec C (p :: α) = S.exec (S.step C p) α := rfl

/-- `AbstractBinSys.exec` distributes over schedule concatenation. -/
lemma AbstractBinSys.exec_append {n : ℕ} (S : AbstractBinSys n) (C : S.Config)
    (α β : List (Fin n)) : S.exec C (α ++ β) = S.exec (S.exec C α) β := by
  induction α generalizing C with
  | nil => rfl
  | cons p α ih => exact ih (S.step C p)

/-- `AbstractBinSys.exec` over `List.replicate t p` agrees with `Nat.iterate`. -/
lemma AbstractBinSys.exec_replicate {n : ℕ} (S : AbstractBinSys n) (C : S.Config) (p : Fin n)
    (t : ℕ) : S.exec C (List.replicate t p) = Nat.iterate (fun cfg => S.step cfg p) t C := by
  induction t generalizing C with
  | zero => rfl
  | succ t ih => rw [List.replicate_succ, S.exec_cons, ih, Function.iterate_succ_apply]

/-- `AbstractBinSys.exec` preserves reachability. -/
lemma AbstractBinSys.reachable_exec {n : ℕ} (S : AbstractBinSys n) {C : S.Config}
    (hC : S.Reachable C) (α : List (Fin n)) : S.Reachable (S.exec C α) := by
  induction α generalizing C with
  | nil => exact hC
  | cons p α ih => exact ih (S.reachable_step C p hC)

/-- Write-once decision monotonicity across `AbstractBinSys.exec`. -/
lemma AbstractBinSys.exec_decided_mono {n : ℕ} (S : AbstractBinSys n) (C : S.Config)
    (α : List (Fin n)) {q : Fin n} {v : Bool} (h : S.decided (S.procState C q) = some v) :
    S.decided (S.procState (S.exec C α) q) = some v := by
  induction α generalizing C with
  | nil => exact h
  | cons p α ih => exact ih (S.step C p) (S.step_decided_mono C p q v h)

/-- Process set `P` can decide `v` from `C` via a `P`-only execution. -/
def SysCanDecide {n : ℕ} (S : AbstractBinSys n) (P : Finset (Fin n)) (C : S.Config)
    (v : Bool) : Prop :=
  ∃ α : List (Fin n), ScheduleOnly P α ∧ ∃ p ∈ P, S.decided (S.procState (S.exec C α) p) = some v

/-- Process set `P` is bivalent from `C` when `P` can decide both `false` and `true`. -/
def SysBivalent {n : ℕ} (S : AbstractBinSys n) (P : Finset (Fin n)) (C : S.Config) : Prop :=
  SysCanDecide S P C false ∧ SysCanDecide S P C true

/-- `SysCanDecide` is monotone in `P`. -/
lemma sysCanDecide_mono {n : ℕ} (S : AbstractBinSys n) {P Q : Finset (Fin n)} (hPQ : P ⊆ Q)
    {C : S.Config} {v : Bool} (h : SysCanDecide S P C v) : SysCanDecide S Q C v := by
  rcases h with ⟨α, hα, p, hp, hdec⟩
  exact ⟨α, scheduleOnly_mono hPQ hα, p, hPQ hp, hdec⟩

/-- `SysBivalent` is monotone in `P`. -/
lemma sysBivalent_mono {n : ℕ} (S : AbstractBinSys n) {P Q : Finset (Fin n)} (hPQ : P ⊆ Q)
    {C : S.Config} (h : SysBivalent S P C) : SysBivalent S Q C :=
  ⟨sysCanDecide_mono S hPQ h.1, sysCanDecide_mono S hPQ h.2⟩

/-- **Lemma 6.4 (Initial Bivalence):** For `n ≥ 2`, there exists an initial configuration from
which `Finset.univ` is bivalent. -/
theorem abstract_lemma64_init_bivalent {n : ℕ} (S : AbstractBinSys n) (hn : 2 ≤ n) :
    ∃ inp : Fin n → Bool, SysBivalent S Finset.univ (S.initConfig inp) := by
  let p₀ : Fin n := ⟨0, by omega⟩
  let p₁ : Fin n := ⟨1, by omega⟩
  let inp : Fin n → Bool := fun p => decide (p = p₁)
  refine ⟨inp, ?_, ?_⟩
  · obtain ⟨t, ht⟩ := S.init_solo_decide inp p₀
    rw [← S.exec_replicate] at ht
    refine ⟨List.replicate t p₀, fun _ _ => Finset.mem_univ _, p₀, Finset.mem_univ _, ?_⟩
    have h01 : p₀ ≠ p₁ := fun h => by have := congrArg Fin.val h; dsimp [p₀, p₁] at this; omega
    simpa [inp, h01] using ht
  · obtain ⟨t, ht⟩ := S.init_solo_decide inp p₁
    rw [← S.exec_replicate] at ht
    refine ⟨List.replicate t p₁, fun _ _ => Finset.mem_univ _, p₁, Finset.mem_univ _, ?_⟩
    simpa [inp] using ht

/-- In a reachable configuration, if `SysCanDecide S P C (!v)` fails, then any `p ∈ P` running solo
from `C` must decide `v`. -/
private lemma solo_decides_of_not_canDecide {n : ℕ} (S : AbstractBinSys n) {P : Finset (Fin n)}
    {C : S.Config} (hC : S.Reachable C) {p : Fin n} (hp : p ∈ P) {v : Bool}
    (hnot : ¬ SysCanDecide S P C (!v)) :
    ∃ t : ℕ, S.decided (S.procState (S.exec C (List.replicate t p)) p) = some v := by
  obtain ⟨t, ht⟩ := S.obstructionFree C hC p
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ht
  rw [← S.exec_replicate] at hw
  cases hbv : (w == v) with
  | true =>
    have hwv : w = v := by simpa using hbv
    exact ⟨t, hwv ▸ hw⟩
  | false =>
    have hwnv : w = !v := by cases w <;> cases v <;> simp_all
    exfalso
    exact hnot ⟨List.replicate t p, fun q hq => by
      rw [List.mem_replicate.mp hq |>.2]; exact hp, p, hp, hwnv ▸ hw⟩

private lemma list_take_succ_getElem {α : Type*} :
    ∀ (l : List α) (m : ℕ) (hm : m < l.length),
      l.take (m + 1) = l.take m ++ [l[m]'hm]
  | [], _, hm => by cases hm
  | _ :: _, 0, _ => rfl
  | _ :: xs, m + 1, hm => by
    simp only [List.take_succ_cons, List.cons_append, List.getElem_cons_succ]
    congr 1
    exact list_take_succ_getElem xs m (Nat.lt_of_succ_lt_succ hm)

/-- A singleton set `{p}` cannot be bivalent from any configuration. -/
private lemma not_bivalent_singleton {n : ℕ} (S : AbstractBinSys n) (p : Fin n) (C : S.Config) :
    ¬ SysBivalent S {p} C := by
  rintro ⟨⟨α₀, hα₀, q₀, hq₀, hd₀⟩, ⟨α₁, hα₁, q₁, hq₁, hd₁⟩⟩
  rw [Finset.mem_singleton] at hq₀ hq₁
  rw [hq₀] at hd₀; rw [hq₁] at hd₁
  have hrep : ∀ α, ScheduleOnly ({p} : Finset (Fin n)) α → α = List.replicate α.length p := by
    intro α hα; apply List.ext_getElem (by simp)
    intro i hi _
    have hmem : α[i] ∈ ({p} : Finset (Fin n)) := hα α[i] (List.getElem_mem hi)
    rw [Finset.mem_singleton] at hmem
    simpa using hmem
  have h0 : α₀ = List.replicate α₀.length p := hrep α₀ hα₀
  have h1 : α₁ = List.replicate α₁.length p := hrep α₁ hα₁
  rw [h0] at hd₀; rw [h1] at hd₁
  rcases le_total α₀.length α₁.length with hle | hle
  · have hsplit : List.replicate α₁.length p =
        List.replicate α₀.length p ++ List.replicate (α₁.length - α₀.length) p := by
      rw [← List.replicate_add, Nat.add_sub_cancel' hle]
    rw [hsplit, S.exec_append] at hd₁
    have hm := S.exec_decided_mono (S.exec C (List.replicate α₀.length p))
      (List.replicate (α₁.length - α₀.length) p) hd₀
    rw [hm] at hd₁; cases hd₁
  · have hsplit : List.replicate α₀.length p =
        List.replicate α₁.length p ++ List.replicate (α₀.length - α₁.length) p := by
      rw [← List.replicate_add, Nat.add_sub_cancel' hle]
    rw [hsplit, S.exec_append] at hd₀
    have hm := S.exec_decided_mono (S.exec C (List.replicate α₁.length p))
      (List.replicate (α₀.length - α₁.length) p) hd₁
    rw [hm] at hd₀; cases hd₀

/-- Discrete intermediate value helper: if `P 0` holds and `P N` fails, there exists `m < N`
with `P m` and `¬ P (m + 1)`. -/
lemma exists_last_pred_before (P : ℕ → Prop) :
    ∀ (N : ℕ), P 0 → ¬ P N → ∃ m < N, P m ∧ ¬ P (m + 1)
  | 0, h0, hN => False.elim (hN h0)
  | k + 1, h0, hN => by
    by_cases hk : P k
    · exact ⟨k, Nat.lt_succ_self k, hk, hN⟩
    · obtain ⟨m, hm, hPm, hPm1⟩ := exists_last_pred_before P k h0 hk
      exact ⟨m, Nat.lt_succ_of_lt hm, hPm, hPm1⟩

/-- **Lemma 6.6 (Solo Deciding Pair):** If `U ⊆ Fin n` (`|U| ≥ 2`) is bivalent from reachable `C`,
there is a `U`-only execution `γ` from `C` and distinct `q₀, q₁ ∈ U` such that `qᵢ` decides `i` in a
solo execution from `C γ`. -/
theorem abstract_lemma66_solo_deciding_pair {n : ℕ} (S : AbstractBinSys n)
    {U : Finset (Fin n)} (_hU : 2 ≤ U.card) {C : S.Config} (hC : S.Reachable C)
    (hbiv : SysBivalent S U C) :
    ∃ γ : List (Fin n), ScheduleOnly U γ ∧
      ∃ q₀ ∈ U, ∃ q₁ ∈ U, q₀ ≠ q₁ ∧
        (∃ t₀, S.decided (S.procState (S.exec (S.exec C γ) (List.replicate t₀ q₀)) q₀) = some false) ∧
        (∃ t₁, S.decided (S.procState (S.exec (S.exec C γ) (List.replicate t₁ q₁)) q₁) = some true) := by
  classical
  let GoodK : ℕ → Prop := fun k =>
    ∃ (U' : Finset (Fin n)) (γ : List (Fin n)),
      U' ⊆ U ∧ ScheduleOnly U γ ∧ U'.card = k ∧ SysBivalent S U' (S.exec C γ)
  have hexK : ∃ k, GoodK k := ⟨U.card, U, [], le_rfl, scheduleOnly_nil U, rfl, hbiv⟩
  let k := Nat.find hexK
  have hk_spec : GoodK k := Nat.find_spec hexK
  have hk_min : ∀ m < k, ¬ GoodK m := fun m hm => Nat.find_min hexK hm
  rcases hk_spec with ⟨U', γ, hU'sub, hγU, hkcard, hbiv'⟩
  let C'' := S.exec C γ
  have hC'' : S.Reachable C'' := S.reachable_exec hC γ
  have hk2 : 2 ≤ k := by
    by_contra hklt
    have hk_cases : k = 0 ∨ k = 1 := by omega
    rcases hk_cases with h0 | h1
    · have hEmpty : U' = ∅ := Finset.card_eq_zero.mp (hkcard.trans h0)
      rcases hbiv'.1 with ⟨_, _, p, hp, _⟩
      rw [hEmpty] at hp; cases hp
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (hkcard.trans h1)
      rw [hp] at hbiv'
      exact not_bivalent_singleton S p C'' hbiv'
  obtain ⟨p, hpU'⟩ := Finset.card_pos.mp (by omega : 0 < U'.card)
  let U'' := U'.erase p
  have hU''sub : U'' ⊆ U' := Finset.erase_subset p U'
  have hU''card : U''.card = k - 1 := by
    rw [Finset.card_erase_of_mem hpU', hkcard]
  obtain ⟨q, hqU''⟩ := Finset.card_pos.mp (by omega : 0 < U''.card)
  have hq_ne_p : q ≠ p := (Finset.mem_erase.mp hqU'').1
  have hqU' : q ∈ U' := Finset.mem_of_mem_erase hqU''
  have hnot_biv'' : ∀ (β : List (Fin n)), ScheduleOnly U β →
      ¬ SysBivalent S U'' (S.exec C (γ ++ β)) := by
    intro β hβ hbivβ
    exact hk_min (k - 1) (by omega) ⟨U'', γ ++ β, hU''sub.trans hU'sub,
      (scheduleOnly_append U γ β).2 ⟨hγU, hβ⟩, hU''card, hbivβ⟩
  have hU''_not_biv : ¬ SysBivalent S U'' C'' := by
    simpa [C''] using hnot_biv'' [] (scheduleOnly_nil U)
  have hv_exists : ∃ v : Bool, ¬ SysCanDecide S U'' C'' (!v) := by
    by_cases h0 : SysCanDecide S U'' C'' true
    · by_cases h1 : SysCanDecide S U'' C'' false
      · exact False.elim (hU''_not_biv ⟨h1, h0⟩)
      · exact ⟨true, by simpa using h1⟩
    · exact ⟨false, by simpa using h0⟩
  rcases hv_exists with ⟨v, hU''_no_nv⟩
  have hpair_of_C : ∀ {C₁ : S.Config} {α_ext : List (Fin n)}, ScheduleOnly U α_ext →
      C₁ = S.exec C'' α_ext →
      (∃ t₀, S.decided (S.procState (S.exec C₁ (List.replicate t₀ p)) p) = some (!v)) →
      (∃ t₁, S.decided (S.procState (S.exec C₁ (List.replicate t₁ q)) q) = some v) →
      ∃ γ₁ : List (Fin n), ScheduleOnly U γ₁ ∧
        ∃ q₀ ∈ U, ∃ q₁ ∈ U, q₀ ≠ q₁ ∧
          (∃ t₀, S.decided (S.procState (S.exec (S.exec C γ₁) (List.replicate t₀ q₀)) q₀) = some false) ∧
          (∃ t₁, S.decided (S.procState (S.exec (S.exec C γ₁) (List.replicate t₁ q₁)) q₁) = some true) := by
    intro C₁ α_ext hα_ext hC₁ hps hqs
    refine ⟨γ ++ α_ext, (scheduleOnly_append U γ α_ext).2 ⟨hγU, hα_ext⟩, ?_⟩
    rw [S.exec_append, ← hC₁]
    cases v with
    | false => exact ⟨q, hU'sub hqU', p, hU'sub hpU', hq_ne_p, hqs, hps⟩
    | true => exact ⟨p, hU'sub hpU', q, hU'sub hqU', hq_ne_p.symm, hps, hqs⟩
  by_cases hp_nv : SysCanDecide S {p} C'' (!v)
  · have hp_solo : ∃ t, S.decided (S.procState (S.exec C'' (List.replicate t p)) p) = some (!v) := by
      rcases hp_nv with ⟨αp, hαp, r, hr, hdr⟩
      rw [Finset.mem_singleton] at hr; rw [hr] at hdr
      have hrep : αp = List.replicate αp.length p := by
        apply List.ext_getElem (by simp)
        intro i hi _
        have hmem : αp[i] ∈ ({p} : Finset (Fin n)) := hαp αp[i] (List.getElem_mem hi)
        rw [Finset.mem_singleton] at hmem
        simpa using hmem
      exact ⟨αp.length, hrep ▸ hdr⟩
    have hq_solo := solo_decides_of_not_canDecide S hC'' hqU'' hU''_no_nv
    exact hpair_of_C (scheduleOnly_nil U) (by simp [C'']) hp_solo hq_solo
  · have hα_nv : SysCanDecide S U' C'' (!v) := by
      cases v <;> [exact hbiv'.2; exact hbiv'.1]
    rcases hα_nv with ⟨α, hαU', r_end, hr_end, hdr_end⟩
    let GoodPref : ℕ → Prop := fun m =>
      ¬ SysCanDecide S {p} (S.exec C'' (α.take m)) (!v) ∧
      ¬ SysCanDecide S U'' (S.exec C'' (α.take m)) (!v)
    have hm0 : GoodPref 0 := ⟨by simpa using hp_nv, by simpa using hU''_no_nv⟩
    have hm_end : ¬ GoodPref α.length := by
      intro hbad
      dsimp only [GoodPref] at hbad
      rw [List.take_length] at hbad
      have hr_cases : r_end = p ∨ r_end ∈ U'' := by
        by_cases hrp : r_end = p
        · exact Or.inl hrp
        · exact Or.inr (Finset.mem_erase.mpr ⟨hrp, hr_end⟩)
      rcases hr_cases with rfl | hrU''
      · exact hbad.1 ⟨[], scheduleOnly_nil _, r_end, Finset.mem_singleton.mpr rfl, by simpa using hdr_end⟩
      · exact hbad.2 ⟨[], scheduleOnly_nil _, r_end, hrU'', by simpa using hdr_end⟩
    obtain ⟨m, hm_lt, hm_good, hm_bad⟩ := exists_last_pred_before GoodPref α.length hm0 hm_end
    let α' := α.take m
    let d := α[m]'hm_lt
    have hd_mem : d ∈ α := List.getElem_mem hm_lt
    have hdU' : d ∈ U' := hαU' d hd_mem
    have htake_succ : α.take (m + 1) = α' ++ [d] := list_take_succ_getElem α m hm_lt
    let C₁ := S.exec C'' (α' ++ [d])
    have hC₁_step : C₁ = S.step (S.exec C'' α') d := by
      dsimp only [C₁]; rw [S.exec_append]; rfl
    have hα'_only : ScheduleOnly U α' := fun x hx => hU'sub (hαU' x (List.mem_of_mem_take hx))
    have hα'd_only : ScheduleOnly U (α' ++ [d]) :=
      (scheduleOnly_append U α' [d]).2 ⟨hα'_only, fun x hx => by
        rw [List.mem_singleton.mp hx]; exact hU'sub hdU'⟩
    have hC₁_reach : S.Reachable C₁ := S.reachable_exec hC'' _
    have hbad' : SysCanDecide S {p} C₁ (!v) ∨ SysCanDecide S U'' C₁ (!v) := by
      dsimp only [GoodPref] at hm_bad
      rw [htake_succ] at hm_bad
      by_cases h1 : SysCanDecide S {p} C₁ (!v)
      · exact Or.inl h1
      · exact Or.inr (by by_contra h2; exact hm_bad ⟨h1, h2⟩)
    by_cases hdp : d = p
    · have hp_no : ¬ SysCanDecide S {p} C₁ (!v) := by
        rintro ⟨β, hβ, r, hr, hdr⟩
        apply hm_good.1
        refine ⟨d :: β, fun x hx => ?_, r, hr, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hxβ
          · exact Finset.mem_singleton.mpr hdp
          · exact hβ x hxβ
        · rw [S.exec_cons, ← hC₁_step]; exact hdr
      have hU''_yes : SysCanDecide S U'' C₁ (!v) := hbad'.resolve_left hp_no
      have hU''_no_v : ¬ SysCanDecide S U'' C₁ v := by
        intro hcanv
        apply hnot_biv'' (α' ++ [d]) hα'd_only
        rw [S.exec_append]
        change SysBivalent S U'' C₁
        cases v with
        | false => exact ⟨hcanv, hU''_yes⟩
        | true => exact ⟨hU''_yes, hcanv⟩
      have hp_solo := solo_decides_of_not_canDecide S hC₁_reach (Finset.mem_singleton.mpr rfl) hp_no
      have hq_solo := @solo_decides_of_not_canDecide n S U'' C₁ hC₁_reach q hqU'' (!v)
        (by simpa using hU''_no_v)
      refine ⟨γ ++ (α' ++ [d]), (scheduleOnly_append U γ (α' ++ [d])).2 ⟨hγU, hα'd_only⟩, ?_⟩
      rw [S.exec_append]
      cases v with
      | false => exact ⟨p, hU'sub hpU', q, hU'sub hqU', hq_ne_p.symm, hp_solo, hq_solo⟩
      | true => exact ⟨q, hU'sub hqU', p, hU'sub hpU', hq_ne_p, hq_solo, hp_solo⟩
    · have hdU'' : d ∈ U'' := Finset.mem_erase.mpr ⟨hdp, hdU'⟩
      have hU''_no : ¬ SysCanDecide S U'' C₁ (!v) := by
        rintro ⟨β, hβ, r, hr, hdr⟩
        apply hm_good.2
        refine ⟨d :: β, fun x hx => ?_, r, hr, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hxβ
          · exact hdU''
          · exact hβ x hxβ
        · rw [S.exec_cons, ← hC₁_step]; exact hdr
      have hp_yes : SysCanDecide S {p} C₁ (!v) := hbad'.resolve_right hU''_no
      have hp_solo : ∃ t, S.decided (S.procState (S.exec C₁ (List.replicate t p)) p) = some (!v) := by
        rcases hp_yes with ⟨αp, hαp, r, hr, hdr⟩
        rw [Finset.mem_singleton] at hr; rw [hr] at hdr
        have hrep : αp = List.replicate αp.length p := by
          apply List.ext_getElem (by simp)
          intro i hi _
          have hmem : αp[i] ∈ ({p} : Finset (Fin n)) := hαp αp[i] (List.getElem_mem hi)
          rw [Finset.mem_singleton] at hmem
          simpa using hmem
        exact ⟨αp.length, hrep ▸ hdr⟩
      have hq_solo := solo_decides_of_not_canDecide S hC₁_reach hqU'' hU''_no
      exact hpair_of_C hα'd_only rfl hp_solo hq_solo

/-- Stepping `MultiAssignAlgo` at `p` leaves every distinct `q ≠ p`'s local state intact. -/
lemma multiAssign_step_procState_ne {n numObj : ℕ} {cap : Fin numObj → ℕ}
    {Val InVal OutVal : Type} (A : MultiAssignAlgo n numObj cap Val InVal OutVal)
    (C : MultiAssignConfig A) (p : Fin n) {q : Fin n} (hq : q ≠ p) :
    (A.step C p).procState q = C.procState q := by
  unfold MultiAssignAlgo.step
  cases A.decided (C.procState p) with
  | some _ => rfl
  | none =>
    cases A.nextAct p (C.procState p) <;> simp [Function.update_of_ne hq]

/-- Single-step write-once decision monotonicity for `MultiAssignAlgo`. -/
lemma multiAssign_step_decided_mono {n numObj : ℕ} {cap : Fin numObj → ℕ}
    {Val InVal OutVal : Type} (A : MultiAssignAlgo n numObj cap Val InVal OutVal)
    (C : MultiAssignConfig A) (p : Fin n) {q : Fin n} {v : OutVal}
    (hdec : A.decided (C.procState q) = some v) :
    A.decided ((A.step C p).procState q) = some v := by
  by_cases hqp : q = p
  · subst hqp; unfold MultiAssignAlgo.step; rw [hdec]; exact hdec
  · rw [multiAssign_step_procState_ne A C p hqp]; exact hdec

/-- Execution write-once decision monotonicity for `MultiAssignAlgo`. -/
lemma multiAssign_exec_decided_mono {n numObj : ℕ} {cap : Fin numObj → ℕ}
    {Val InVal OutVal : Type} (A : MultiAssignAlgo n numObj cap Val InVal OutVal)
    (C : MultiAssignConfig A) (α : List (Fin n)) {q : Fin n} {v : OutVal}
    (hdec : A.decided (C.procState q) = some v) :
    A.decided ((A.exec C α).procState q) = some v := by
  induction α generalizing C with
  | nil => exact hdec
  | cons p α ih => exact ih (A.step C p) (multiAssign_step_decided_mono A C p hdec)

/-- Processes omitted from schedule `α` keep their local state in `MultiAssignAlgo.exec`. -/
lemma multiAssign_exec_procState_of_not_mem {n numObj : ℕ} {cap : Fin numObj → ℕ}
    {Val InVal OutVal : Type} (A : MultiAssignAlgo n numObj cap Val InVal OutVal)
    (C : MultiAssignConfig A) (α : List (Fin n)) {q : Fin n} (hnot : q ∉ α) :
    (A.exec C α).procState q = C.procState q := by
  induction α generalizing C with
  | nil => rfl
  | cons p α ih =>
    have hne : q ≠ p := fun h => hnot (h ▸ List.mem_cons_self)
    have htail : q ∉ α := fun h => hnot (List.mem_cons_of_mem p h)
    rw [MultiAssignAlgo.exec_cons, ih (A.step C p) htail, multiAssign_step_procState_ne A C p hne]

/-- Single-step reachability closure for `MultiAssignAlgo`. -/
lemma multiAssign_reachable_step {n numObj : ℕ} {cap : Fin numObj → ℕ}
    {Val InVal OutVal : Type} {A : MultiAssignAlgo n numObj cap Val InVal OutVal}
    {C : MultiAssignConfig A} (hC : A.Reachable C) (p : Fin n) :
    A.Reachable (A.step C p) := by
  rcases hC with ⟨inp, α, rfl⟩
  exact ⟨inp, α ++ [p], by rw [A.exec_append]; rfl⟩

/-- Execution reachability closure for `MultiAssignAlgo`. -/
lemma multiAssign_reachable_exec {n numObj : ℕ} {cap : Fin numObj → ℕ}
    {Val InVal OutVal : Type} {A : MultiAssignAlgo n numObj cap Val InVal OutVal}
    {C : MultiAssignConfig A} (hC : A.Reachable C) (α : List (Fin n)) :
    A.Reachable (A.exec C α) := by
  rcases hC with ⟨inp, β, rfl⟩
  exact ⟨inp, β ++ α, A.exec_append _ β α⟩

/-- Indistinguishability across `MultiAssignAlgo.exec` on a process subset `P` when buffers agree. -/
lemma multiAssign_exec_indist_all_obj {n numObj : ℕ} {cap : Fin numObj → ℕ}
    {Val InVal OutVal : Type} (A : MultiAssignAlgo n numObj cap Val InVal OutVal)
    {P : Finset (Fin n)} (C₁ C₂ : MultiAssignConfig A) (α : List (Fin n))
    (hP : ∀ p ∈ P, C₁.procState p = C₂.procState p) (hB : C₁.bufVal = C₂.bufVal)
    (hα : ScheduleOnly P α) :
    (∀ p ∈ P, (A.exec C₁ α).procState p = (A.exec C₂ α).procState p) ∧
    (A.exec C₁ α).bufVal = (A.exec C₂ α).bufVal := by
  induction α generalizing C₁ C₂ with
  | nil => exact ⟨hP, hB⟩
  | cons q α ih =>
    have hqP : q ∈ P := hα q List.mem_cons_self
    have hα' : ScheduleOnly P α := fun r hr => hα r (List.mem_cons_of_mem q hr)
    have hsq : C₁.procState q = C₂.procState q := hP q hqP
    have hstepP : ∀ p ∈ P, (A.step C₁ q).procState p = (A.step C₂ q).procState p := by
      intro p hp
      by_cases hpq : p = q
      · subst hpq; unfold MultiAssignAlgo.step; rw [hsq, hB]
        cases A.decided (C₂.procState p) with
        | some _ => exact hsq
        | none => cases A.nextAct p (C₂.procState p) <;> simp
      · rw [multiAssign_step_procState_ne A C₁ q hpq, multiAssign_step_procState_ne A C₂ q hpq]
        exact hP p hp
    have hstepB : (A.step C₁ q).bufVal = (A.step C₂ q).bufVal := by
      unfold MultiAssignAlgo.step; rw [hsq]
      cases hdec : A.decided (C₂.procState q) with
      | some _ => exact hB
      | none =>
        cases A.nextAct q (C₂.procState q) with
        | localStep | readBuf _ => exact hB
        | multiWrite _ => simp [hB]
    exact ih (A.step C₁ q) (A.step C₂ q) hstepP hstepB hα'

private lemma detAlgo_exec_replicate {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    {InVal OutVal : Type} (A : DetAlgo n numObj obj InVal OutVal)
    (p : Fin n) : ∀ (t : ℕ) (C : DetConfig A),
      A.exec C (List.replicate t p) = Nat.iterate (fun cfg => A.step cfg p) t C
  | 0, _ => rfl
  | t + 1, C => by
    rw [List.replicate_succ, DetAlgo.exec_cons, detAlgo_exec_replicate A p t (A.step C p),
      Function.iterate_succ_apply]

private lemma multiAssign_exec_replicate {n numObj : ℕ} {cap : Fin numObj → ℕ}
    {Val InVal OutVal : Type} (M : MultiAssignAlgo n numObj cap Val InVal OutVal)
    (p : Fin n) : ∀ (t : ℕ) (C : MultiAssignConfig M),
      M.exec C (List.replicate t p) = Nat.iterate (fun cfg => M.step cfg p) t C
  | 0, _ => rfl
  | t + 1, C => by
    rw [List.replicate_succ, MultiAssignAlgo.exec_cons,
      multiAssign_exec_replicate M p t (M.step C p), Function.iterate_succ_apply]

/-- Embed an obstruction-free binary consensus `DetAlgo` into `AbstractBinSys`. -/
def detAlgoToAbstract {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    (A : DetAlgo n numObj obj Bool Bool) (hA : A.SolvesOFBinaryConsensus) :
    AbstractBinSys n where
  Config := DetConfig A
  State := A.State
  initConfig := A.initConfig
  procState := DetConfig.procState
  decided := A.decided
  step := A.step
  Reachable := A.Reachable
  reachable_init := A.reachable_init
  reachable_step := fun _ p hC => det_reachable_step hC p
  step_procState_ne := fun C p _ hqp => A.step_procState_ne C p hqp
  step_decided_mono := fun C p _ _ h => A.step_decided_mono C p h
  agreement := hA.agreement
  obstructionFree := fun C hC p => by
    obtain ⟨t, ht⟩ := hA.obstructionFree C hC p
    exact ⟨t, by rwa [← detAlgo_exec_replicate A p t C]⟩
  init_solo_decide := fun inp p => by
    obtain ⟨t, ht⟩ := solo_validity_outcome A hA p (inp p)
    have hind := A.exec_indist_all_obj (P := fun q => q = p)
      (A.initConfig inp) (A.initConfig (fun _ => inp p)) (List.replicate t p)
      (fun q hq => by subst hq; rfl) rfl (fun q hq => (List.mem_replicate.mp hq).2)
    refine ⟨t, ?_⟩
    rw [← detAlgo_exec_replicate A p t (A.initConfig inp), hind.1 p rfl]
    exact ht

/-- **Lemma 6.4 for `DetAlgo`:** Every obstruction-free binary consensus `DetAlgo` (`n ≥ 2`)
admits a bivalent initial configuration. -/
theorem lemma64_detAlgo_init_bivalent {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    (A : DetAlgo n numObj obj Bool Bool) (hA : A.SolvesOFBinaryConsensus) (hn : 2 ≤ n) :
    ∃ inp : Fin n → Bool, SysBivalent (detAlgoToAbstract A hA) Finset.univ (A.initConfig inp) :=
  abstract_lemma64_init_bivalent (detAlgoToAbstract A hA) hn

private lemma detAlgoToAbstract_exec {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    (A : DetAlgo n numObj obj Bool Bool) (hA : A.SolvesOFBinaryConsensus)
    (C : DetConfig A) (α : List (Fin n)) :
    (detAlgoToAbstract A hA).exec C α = A.exec C α := by
  induction α generalizing C with
  | nil => rfl
  | cons p α ih => exact ih (A.step C p)

/-- **Lemma 6.6 for `DetAlgo`:** If `U ⊆ Fin n` (`|U| ≥ 2`) is bivalent from reachable `C`,
a `U`-only execution reaches `C γ` where two distinct processes in `U` decide `false` and `true`
solo. -/
theorem lemma66_detAlgo_solo_deciding_pair {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    (A : DetAlgo n numObj obj Bool Bool) (hA : A.SolvesOFBinaryConsensus)
    {U : Finset (Fin n)} (hU : 2 ≤ U.card) {C : DetConfig A} (hC : A.Reachable C)
    (hbiv : SysBivalent (detAlgoToAbstract A hA) U C) :
    ∃ γ : List (Fin n), ScheduleOnly U γ ∧
      ∃ q₀ ∈ U, ∃ q₁ ∈ U, q₀ ≠ q₁ ∧
        (∃ t₀, A.decided ((A.exec (A.exec C γ) (List.replicate t₀ q₀)).procState q₀) = some false) ∧
        (∃ t₁, A.decided ((A.exec (A.exec C γ) (List.replicate t₁ q₁)).procState q₁) = some true) := by
  obtain ⟨γ, hγ, q₀, hq₀, q₁, hq₁, hne, ht₀, ht₁⟩ :=
    abstract_lemma66_solo_deciding_pair (detAlgoToAbstract A hA) hU hC hbiv
  simp only [detAlgoToAbstract_exec] at ht₀ ht₁
  exact ⟨γ, hγ, q₀, hq₀, q₁, hq₁, hne, ht₀, ht₁⟩

/-- Embed an obstruction-free binary consensus `MultiAssignAlgo` into `AbstractBinSys`. -/
def multiAssignToAbstract {n numObj : ℕ} {cap : Fin numObj → ℕ} {Val : Type}
    (M : MultiAssignAlgo n numObj cap Val Bool Bool) (hM : M.SolvesOFBinaryConsensus) :
    AbstractBinSys n where
  Config := MultiAssignConfig M
  State := M.State
  initConfig := M.initConfig
  procState := MultiAssignConfig.procState
  decided := M.decided
  step := M.step
  Reachable := M.Reachable
  reachable_init := fun inp => ⟨inp, [], rfl⟩
  reachable_step := fun _ p hC => multiAssign_reachable_step hC p
  step_procState_ne := fun C p _ hqp => multiAssign_step_procState_ne M C p hqp
  step_decided_mono := fun C p _ _ h => multiAssign_step_decided_mono M C p h
  agreement := hM.agreement
  obstructionFree := fun C hC p => by
    obtain ⟨t, ht⟩ := hM.obstructionFree C hC p
    exact ⟨t, by rwa [← multiAssign_exec_replicate M p t C]⟩
  init_solo_decide := fun inp p => by
    obtain ⟨t, ht⟩ := hM.obstructionFree (M.initConfig (fun _ => inp p)) ⟨fun _ => inp p, [], rfl⟩ p
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ht
    obtain ⟨q, hq⟩ := hM.validity (fun _ => inp p) (List.replicate t p) p v hv
    have hvb : v = inp p := hq.symm
    have hind := multiAssign_exec_indist_all_obj M (P := {p})
      (M.initConfig inp) (M.initConfig (fun _ => inp p)) (List.replicate t p)
      (fun q hq => by rw [Finset.mem_singleton.mp hq]; rfl) rfl
      (fun q hq => by rw [(List.mem_replicate.mp hq).2]; exact Finset.mem_singleton.mpr rfl)
    refine ⟨t, ?_⟩
    rw [← multiAssign_exec_replicate M p t (M.initConfig inp),
      hind.1 p (Finset.mem_singleton.mpr rfl), hv, hvb]

private lemma multiAssignToAbstract_exec {n numObj : ℕ} {cap : Fin numObj → ℕ} {Val : Type}
    (M : MultiAssignAlgo n numObj cap Val Bool Bool) (hM : M.SolvesOFBinaryConsensus)
    (C : MultiAssignConfig M) (α : List (Fin n)) :
    (multiAssignToAbstract M hM).exec C α = M.exec C α := by
  induction α generalizing C with
  | nil => rfl
  | cons p α ih => exact ih (M.step C p)

/-- Transfer `DetAlgo.SolvesOFBinaryConsensus` on `lBufferObjSpec` through
`detLBufferToMultiAssign`. -/
theorem detLBufferToMultiAssign_solvesOFBinaryConsensus {n numObj : ℕ} (cap : Fin numObj → ℕ)
    (Val : Type) (A : DetAlgo n numObj (fun o => lBufferObjSpec (cap o) Val) Bool Bool)
    (hA : A.SolvesOFBinaryConsensus) :
    (detLBufferToMultiAssign cap Val Bool Bool A).SolvesOFBinaryConsensus := by
  let M := detLBufferToMultiAssign cap Val Bool Bool A
  refine ⟨?_, ?_, ?_⟩
  · rintro C ⟨inp, α, rfl⟩ p q u v hp hq
    have heq := (detLBufferToMultiAssign_exec cap Val Bool Bool A inp α).1
    change A.decided ((M.exec (M.initConfig inp) α).procState p) = some u at hp
    change A.decided ((M.exec (M.initConfig inp) α).procState q) = some v at hq
    rw [heq] at hp hq
    exact hA.agreement (A.exec (A.initConfig inp) α) ⟨inp, α, rfl⟩ p q u v hp hq
  · intro inp α p v hp
    have heq := (detLBufferToMultiAssign_exec cap Val Bool Bool A inp α).1
    change A.decided ((M.exec (M.initConfig inp) α).procState p) = some v at hp
    rw [heq] at hp
    exact hA.validity inp α p v hp
  · rintro C ⟨inp, α, rfl⟩ p
    obtain ⟨t, ht⟩ := hA.obstructionFree (A.exec (A.initConfig inp) α) ⟨inp, α, rfl⟩ p
    refine ⟨t, ?_⟩
    have heq := (detLBufferToMultiAssign_exec cap Val Bool Bool A inp (α ++ List.replicate t p)).1
    rw [M.exec_append, A.exec_append] at heq
    change (A.decided (((M.exec (M.exec (M.initConfig inp) α) (List.replicate t p))).procState p)).isSome = true
    rwa [heq]

/-- Helper: flattening two consecutive window truncations `A.drop (m - ℓ) ++ B` keeps the exact
last `ℓ` elements of `A ++ B`. -/
private lemma drop_append_drop_eq {α : Type*} (ℓ : ℕ) (A B : List α) :
    (A.drop (A.length - ℓ) ++ B).drop ((A.drop (A.length - ℓ)).length + B.length - ℓ) =
      (A ++ B).drop ((A ++ B).length - ℓ) := by
  rw [List.drop_append, List.drop_append, List.drop_drop, List.length_drop, List.length_append]
  by_cases hB : ℓ ≤ B.length
  · rw [List.drop_eq_nil_of_le (by omega : A.length ≤ A.length - ℓ + (A.length - (A.length - ℓ) + B.length - ℓ)),
      List.drop_eq_nil_of_le (by omega : A.length ≤ A.length + B.length - ℓ),
      List.nil_append, List.nil_append]
    congr 1; omega
  · rw [show A.length - (A.length - ℓ) + B.length - ℓ - (A.length - (A.length - ℓ)) = 0 by omega,
      show A.length + B.length - ℓ - A.length = 0 by omega, List.drop_zero]
    congr 2; omega

/-- Pushing a list `xs` of values onto buffer `old` yields `(old ++ xs)` truncated to `ℓ`
entries whenever `old.length ≤ ℓ`. -/
lemma foldl_lBufferPush_of_le {Val : Type} (ℓ : ℕ) :
    ∀ (xs old : List Val), old.length ≤ ℓ →
      xs.foldl (lBufferPush ℓ) old = (old ++ xs).drop ((old ++ xs).length - ℓ)
  | [], old, hold => by simp [Nat.sub_eq_zero_of_le hold]
  | x :: xs, old, _ => by
    simp only [List.foldl_cons, lBufferPush]
    have hlen : ((old ++ [x]).drop ((old ++ [x]).length - ℓ)).length ≤ ℓ := by
      simp only [List.length_drop, List.length_append, List.length_singleton]; omega
    rw [foldl_lBufferPush_of_le ℓ xs _ hlen, List.length_append,
      drop_append_drop_eq ℓ (old ++ [x]) xs, List.append_assoc, List.singleton_append]

/-- Pushing `xs` with `ℓ ≤ xs.length` onto any buffer `old` of length `≤ ℓ` completely overwrites
`old`, yielding `xs.drop (xs.length - ℓ)`. -/
lemma foldl_lBufferPush_obliterate {Val : Type} (ℓ : ℕ) (old xs : List Val)
    (hold : old.length ≤ ℓ) (hℓ : ℓ ≤ xs.length) :
    xs.foldl (lBufferPush ℓ) old = xs.drop (xs.length - ℓ) := by
  rw [foldl_lBufferPush_of_le ℓ xs old hold, List.drop_append, List.length_append]
  have hle : old.length ≤ old.length + xs.length - ℓ := by omega
  rw [List.drop_eq_nil_of_le hle, List.nil_append]
  congr 1; omega

/-- Every reachable `MultiAssignConfig` satisfies `(C.bufVal o).length ≤ cap o`. -/
lemma multiAssign_bufVal_length_le {n numObj : ℕ} {cap : Fin numObj → ℕ}
    {Val InVal OutVal : Type} (M : MultiAssignAlgo n numObj cap Val InVal OutVal)
    {C : MultiAssignConfig M} (hC : M.Reachable C) (o : Fin numObj) :
    (C.bufVal o).length ≤ cap o := by
  rcases hC with ⟨inp, α, rfl⟩
  have hinit : ∀ o', ((M.initConfig inp).bufVal o').length ≤ cap o' := fun o' => by
    simp [MultiAssignAlgo.initConfig]
  have hstep : ∀ C₀ p, (∀ o', (C₀.bufVal o').length ≤ cap o') →
      ∀ o', ((M.step C₀ p).bufVal o').length ≤ cap o' := by
    intro C₀ p hlen o'
    unfold MultiAssignAlgo.step
    cases M.decided (C₀.procState p) with
    | some _ => exact hlen o'
    | none =>
      cases M.nextAct p (C₀.procState p) with
      | localStep | readBuf _ => exact hlen o'
      | multiWrite w =>
        dsimp only
        cases w o' with
        | none => exact hlen o'
        | some v =>
          simp only [lBufferPush, List.length_drop, List.length_append, List.length_singleton]
          omega
  have hall : ∀ α o', ((M.exec (M.initConfig inp) α).bufVal o').length ≤ cap o' := by
    intro α; induction α using List.reverseRecOn with
    | nil => exact hinit
    | append_singleton α p ih =>
      intro o'
      rw [M.exec_append, M.exec_cons, M.exec_nil]
      exact hstep _ p ih o'
  exact hall α o

/-- Process `p` covers location `o` in `MultiAssignConfig C` when `p` is undecided and poised
to perform a `multiWrite` writing `some _` to `o`. -/
def MultiCovers {n numObj : ℕ} {cap : Fin numObj → ℕ} {Val InVal OutVal : Type}
    (M : MultiAssignAlgo n numObj cap Val InVal OutVal) (C : MultiAssignConfig M)
    (p : Fin n) (o : Fin numObj) : Prop :=
  M.decided (C.procState p) = none ∧
  ∃ w : Fin numObj → Option Val,
    M.nextAct p (C.procState p) = .multiWrite w ∧ (w o).isSome

/-- A single step of `M` by `p` leaves `MultiCovers` unchanged for every `q ≠ p`. -/
lemma multiCovers_step_ne {n numObj : ℕ} {cap : Fin numObj → ℕ} {Val InVal OutVal : Type}
    (M : MultiAssignAlgo n numObj cap Val InVal OutVal) (C : MultiAssignConfig M)
    {p q : Fin n} (hqp : q ≠ p) (o : Fin numObj) :
    MultiCovers M (M.step C p) q o ↔ MultiCovers M C q o := by
  unfold MultiCovers
  rw [multiAssign_step_procState_ne M C p hqp]

/-- Execution of a schedule not containing `q` preserves `MultiCovers` for `q`. -/
lemma multiCovers_exec_of_not_mem {n numObj : ℕ} {cap : Fin numObj → ℕ} {Val InVal OutVal : Type}
    (M : MultiAssignAlgo n numObj cap Val InVal OutVal) (C : MultiAssignConfig M)
    (α : List (Fin n)) {q : Fin n} (hnot : q ∉ α) (o : Fin numObj) :
    MultiCovers M (M.exec C α) q o ↔ MultiCovers M C q o := by
  unfold MultiCovers
  rw [multiAssign_exec_procState_of_not_mem M C α hnot]

/-- A duplicate-free list enumerating finset `S` exactly once. -/
structure IsBlockList {n : ℕ} (S : Finset (Fin n)) (β : List (Fin n)) : Prop where
  -- No process appears twice in `β`.
  nodup : β.Nodup
  -- `β` contains exactly the processes in `S`.
  mem_iff : ∀ p : Fin n, p ∈ β ↔ p ∈ S

/-- Every finset `S : Finset (Fin n)` admits a canonical block list `S.toList`. -/
lemma exists_isBlockList {n : ℕ} (S : Finset (Fin n)) : ∃ β : List (Fin n), IsBlockList S β :=
  ⟨S.toList, S.nodup_toList, fun _ => Finset.mem_toList⟩

/-- Every process `p ∈ S` is undecided and poised on `multiWrite (f p)` in `C`. -/
def MultiBlockWrites {n numObj : ℕ} {cap : Fin numObj → ℕ} {Val InVal OutVal : Type}
    (M : MultiAssignAlgo n numObj cap Val InVal OutVal) (C : MultiAssignConfig M)
    (S : Finset (Fin n)) (f : Fin n → Fin numObj → Option Val) : Prop :=
  ∀ p ∈ S, M.decided (C.procState p) = none ∧ M.nextAct p (C.procState p) = .multiWrite (f p)

/-- Helper: length of `β.filterMap g` equals the cardinality of the filtered finset when `β`
enumerates `S` without duplicates. -/
lemma length_filterMap_of_isBlockList {n : ℕ} {α : Type} {S : Finset (Fin n)} {β : List (Fin n)}
    (hβ : IsBlockList S β) (g : Fin n → Option α) :
    (β.filterMap g).length = (S.filter (fun p => (g p).isSome)).card := by
  classical
  rcases hβ with ⟨hnodup, hmem⟩
  induction β generalizing S with
  | nil =>
    have hS : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun p hp => by simp [← hmem p] at hp)
    subst hS; simp
  | cons p β ih =>
    rcases List.nodup_cons.mp hnodup with ⟨hpnot, hnodup'⟩
    have hpS : p ∈ S := (hmem p).mp List.mem_cons_self
    have hmem' : ∀ q, q ∈ β ↔ q ∈ S.erase p := fun q => by
      rw [Finset.mem_erase, ← hmem q]
      constructor
      · intro hq; exact ⟨fun h => hpnot (h ▸ hq), List.mem_cons_of_mem p hq⟩
      · rintro ⟨hqp, hq⟩; rcases List.mem_cons.mp hq with rfl | hq'; exact absurd rfl hqp; exact hq'
    have hih := ih hnodup' hmem'
    have hS_ins : insert p (S.erase p) = S := Finset.insert_erase hpS
    cases hg : g p with
    | none =>
      simp only [List.filterMap_cons, hg]
      rw [hih, ← hS_ins, Finset.filter_insert]
      simp [hg]
    | some v =>
      simp only [List.filterMap_cons, hg, List.length_cons]
      rw [hih, ← hS_ins, Finset.filter_insert]
      have hp_not_filt : p ∉ (S.erase p).filter (fun q => (g q).isSome) := fun h =>
        (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
      simp [hg, Finset.card_insert_of_notMem hp_not_filt]

/-- Exact state and buffer transformation of a block multi-assignment `β` for `S`. -/
lemma multiAssign_exec_blockMultiWrite {n numObj : ℕ} {cap : Fin numObj → ℕ}
    {Val InVal OutVal : Type} (M : MultiAssignAlgo n numObj cap Val InVal OutVal)
    (C : MultiAssignConfig M) (S : Finset (Fin n)) (β : List (Fin n))
    (f : Fin n → Fin numObj → Option Val)
    (hβ : IsBlockList S β) (hblk : MultiBlockWrites M C S f) :
    (∀ q ∉ S, (M.exec C β).procState q = C.procState q) ∧
    (∀ p ∈ S, (M.exec C β).procState p = M.stepState p (C.procState p) []) ∧
    (∀ o : Fin numObj,
      (M.exec C β).bufVal o = (β.filterMap (fun p => f p o)).foldl (lBufferPush (cap o)) (C.bufVal o)) := by
  classical
  rcases hβ with ⟨hnodup, hmem⟩
  induction β generalizing S C with
  | nil =>
    have hS : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun p hp => by simp [← hmem p] at hp)
    subst hS
    exact ⟨fun _ _ => rfl, fun _ hp => False.elim (Finset.notMem_empty _ hp), fun _ => rfl⟩
  | cons p β ih =>
    rcases List.nodup_cons.mp hnodup with ⟨hpnot, hnodup'⟩
    have hpS : p ∈ S := (hmem p).mp List.mem_cons_self
    have hmem' : ∀ q, q ∈ β ↔ q ∈ S.erase p := fun q => by
      rw [Finset.mem_erase, ← hmem q]
      constructor
      · intro hq; exact ⟨fun h => hpnot (h ▸ hq), List.mem_cons_of_mem p hq⟩
      · rintro ⟨hqp, hq⟩; rcases List.mem_cons.mp hq with rfl | hq'; exact absurd rfl hqp; exact hq'
    have hdec_p := (hblk p hpS).1
    have hact_p := (hblk p hpS).2
    have hstep_p : (M.step C p).procState p = M.stepState p (C.procState p) [] := by
      unfold MultiAssignAlgo.step; rw [hdec_p, hact_p]; simp
    have hstep_buf : ∀ o, (M.step C p).bufVal o =
        match f p o with
        | none => C.bufVal o
        | some v => lBufferPush (cap o) (C.bufVal o) v := by
      intro o; unfold MultiAssignAlgo.step; rw [hdec_p, hact_p]; rfl
    have hblk' : MultiBlockWrites M (M.step C p) (S.erase p) f := by
      intro q hq
      have ⟨hqp, hqS⟩ := Finset.mem_erase.mp hq
      rw [multiAssign_step_procState_ne M C p hqp]
      exact hblk q hqS
    obtain ⟨hout, hin, hbuf⟩ := ih (M.step C p) (S.erase p) hblk' hnodup' hmem'
    refine ⟨?_, ?_, ?_⟩
    · intro q hqS
      have hqp : q ≠ p := fun h => hqS (h ▸ hpS)
      have hqEr : q ∉ S.erase p := fun h => hqS (Finset.mem_of_mem_erase h)
      rw [MultiAssignAlgo.exec_cons, hout q hqEr, multiAssign_step_procState_ne M C p hqp]
    · intro q hqS
      by_cases hqp : q = p
      · subst hqp
        rw [MultiAssignAlgo.exec_cons, hout q (Finset.notMem_erase q S), hstep_p]
      · have hqEr : q ∈ S.erase p := Finset.mem_erase.mpr ⟨hqp, hqS⟩
        rw [MultiAssignAlgo.exec_cons, hin q hqEr, multiAssign_step_procState_ne M C p hqp]
    · intro o
      rw [MultiAssignAlgo.exec_cons, hbuf o, hstep_buf o]
      cases hfo : f p o with
      | none => simp [hfo]
      | some v => simp [hfo]

/-- If no step of `α` starting from `C` writes to any location outside `L`, then every location
outside `L` keeps its exact buffer value `C.bufVal o` across `M.exec C α`. -/
lemma multiAssign_exec_no_write_outside {n numObj : ℕ} {cap : Fin numObj → ℕ}
    {Val InVal OutVal : Type} (M : MultiAssignAlgo n numObj cap Val InVal OutVal)
    (L : Finset (Fin numObj)) :
    ∀ (α : List (Fin n)) (C : MultiAssignConfig M),
      (∀ k (hk : k < α.length), ∀ o ∉ L,
        ¬ MultiCovers M (M.exec C (α.take k)) (α[k]'hk) o) →
      ∀ o ∉ L, (M.exec C α).bufVal o = C.bufVal o
  | [], _, _, _, _ => rfl
  | p :: α, C, hnow, o, hoL => by
    have h0 : ¬ MultiCovers M C p o := by
      simpa using hnow 0 (Nat.zero_lt_succ α.length) o hoL
    have hstep_buf : (M.step C p).bufVal o = C.bufVal o := by
      unfold MultiAssignAlgo.step
      cases hdec : M.decided (C.procState p) with
      | some _ => rfl
      | none =>
        cases hact : M.nextAct p (C.procState p) with
        | localStep | readBuf _ => rfl
        | multiWrite w =>
          dsimp only
          cases hwo : w o with
          | none => rfl
          | some _ =>
            exfalso
            exact h0 ⟨hdec, w, hact, by simp [hwo]⟩
    have hnow' : ∀ k (hk : k < α.length), ∀ o' ∉ L,
        ¬ MultiCovers M (M.exec (M.step C p) (α.take k)) (α[k]'hk) o' := by
      intro k hk o' ho'
      simpa [MultiAssignAlgo.exec_cons] using hnow (k + 1) (Nat.succ_lt_succ hk) o' ho'
    rw [MultiAssignAlgo.exec_cons,
      multiAssign_exec_no_write_outside M L α (M.step C p) hnow' o hoL, hstep_buf]

end SharedBivalenceAndBuffer

/-! ## Section 6.2: Buffer Lower Bound (`Lemmas 6.5, 6.7`, `Theorem 6.8`, `[EllenGS16-E3]`) -/

section BufferLowerBound

/-- Extract the multi-write map poised by process `p` in configuration `C`, or `fun _ => none`. -/
def multiWriteOf {n numObj : ℕ} {cap : Fin numObj → ℕ} {Val InVal OutVal : Type}
    (M : MultiAssignAlgo n numObj cap Val InVal OutVal) (C : MultiAssignConfig M)
    (p : Fin n) : Fin numObj → Option Val :=
  match M.nextAct p (C.procState p) with
  | .multiWrite w => w
  | _ => fun _ => none

private lemma multiCovers_iff_multiWriteOf {n numObj : ℕ} {cap : Fin numObj → ℕ}
    {Val InVal OutVal : Type} (M : MultiAssignAlgo n numObj cap Val InVal OutVal)
    (C : MultiAssignConfig M) (p : Fin n) (o : Fin numObj) :
    MultiCovers M C p o ↔
      M.decided (C.procState p) = none ∧ (multiWriteOf M C p o).isSome := by
  unfold MultiCovers multiWriteOf
  constructor
  · rintro ⟨hdec, w, hact, hsome⟩
    rw [hact]
    exact ⟨hdec, hsome⟩
  · rintro ⟨hdec, hsome⟩
    cases hact : M.nextAct p (C.procState p) with
    | localStep | readBuf _ => simp [hact] at hsome
    | multiWrite w => exact ⟨hdec, w, rfl, by simpa [hact] using hsome⟩

private lemma multiBlockWrites_of_covers {n numObj : ℕ} {cap : Fin numObj → ℕ}
    {Val InVal OutVal : Type} (M : MultiAssignAlgo n numObj cap Val InVal OutVal)
    (C : MultiAssignConfig M) (S : Finset (Fin n))
    (hcov : ∀ p ∈ S, ∃ o : Fin numObj, MultiCovers M C p o) :
    MultiBlockWrites M C S (multiWriteOf M C) := by
  intro p hp
  obtain ⟨o, hdec, w, hact, _⟩ := hcov p hp
  exact ⟨hdec, by unfold multiWriteOf; rw [hact]⟩

private lemma sysCanDecide_eq_of_indist {n numObj : ℕ} {cap : Fin numObj → ℕ} {Val : Type}
    (M : MultiAssignAlgo n numObj cap Val Bool Bool) (hM : M.SolvesOFBinaryConsensus)
    {P : Finset (Fin n)} {C₁ C₂ : MultiAssignConfig M}
    (hP : ∀ p ∈ P, C₁.procState p = C₂.procState p) (hB : C₁.bufVal = C₂.bufVal)
    {Q : Finset (Fin n)} (hQP : Q ⊆ P) (v : Bool) :
    SysCanDecide (multiAssignToAbstract M hM) Q C₁ v ↔
      SysCanDecide (multiAssignToAbstract M hM) Q C₂ v := by
  constructor <;> rintro ⟨α, hα, p, hp, hdec⟩
  · refine ⟨α, hα, p, hp, ?_⟩
    rw [multiAssignToAbstract_exec] at hdec ⊢
    change M.decided ((M.exec C₁ α).procState p) = some v at hdec
    change M.decided ((M.exec C₂ α).procState p) = some v
    have hind := multiAssign_exec_indist_all_obj M C₁ C₂ α hP hB (scheduleOnly_mono hQP hα)
    rwa [← hind.1 p (hQP hp)]
  · refine ⟨α, hα, p, hp, ?_⟩
    rw [multiAssignToAbstract_exec] at hdec ⊢
    change M.decided ((M.exec C₂ α).procState p) = some v at hdec
    change M.decided ((M.exec C₁ α).procState p) = some v
    have hind := multiAssign_exec_indist_all_obj M C₁ C₂ α hP hB (scheduleOnly_mono hQP hα)
    rwa [hind.1 p (hQP hp)]

private lemma sysBivalent_eq_of_indist {n numObj : ℕ} {cap : Fin numObj → ℕ} {Val : Type}
    (M : MultiAssignAlgo n numObj cap Val Bool Bool) (hM : M.SolvesOFBinaryConsensus)
    {P : Finset (Fin n)} {C₁ C₂ : MultiAssignConfig M}
    (hP : ∀ p ∈ P, C₁.procState p = C₂.procState p) (hB : C₁.bufVal = C₂.bufVal)
    {Q : Finset (Fin n)} (hQP : Q ⊆ P) :
    SysBivalent (multiAssignToAbstract M hM) Q C₁ ↔
      SysBivalent (multiAssignToAbstract M hM) Q C₂ :=
  ⟨fun h => ⟨(sysCanDecide_eq_of_indist M hM hP hB hQP false).mp h.1,
             (sysCanDecide_eq_of_indist M hM hP hB hQP true).mp h.2⟩,
   fun h => ⟨(sysCanDecide_eq_of_indist M hM hP hB hQP false).mpr h.1,
             (sysCanDecide_eq_of_indist M hM hP hB hQP true).mpr h.2⟩⟩

private lemma solo_decides_eq_of_indist {n numObj : ℕ} {cap : Fin numObj → ℕ} {Val : Type}
    (M : MultiAssignAlgo n numObj cap Val Bool Bool)
    {C₁ C₂ : MultiAssignConfig M} {p : Fin n}
    (hp : C₁.procState p = C₂.procState p) (hB : C₁.bufVal = C₂.bufVal) (v : Bool) :
    (∃ t : ℕ, M.decided ((M.exec C₁ (List.replicate t p)).procState p) = some v) ↔
      (∃ t : ℕ, M.decided ((M.exec C₂ (List.replicate t p)).procState p) = some v) := by
  constructor <;> rintro ⟨t, ht⟩ <;> refine ⟨t, ?_⟩
  · have hind := multiAssign_exec_indist_all_obj M (P := {p}) C₁ C₂ (List.replicate t p)
      (fun q hq => by rw [Finset.mem_singleton.mp hq]; exact hp) hB
      (fun q hq => by rw [(List.mem_replicate.mp hq).2]; exact Finset.mem_singleton.mpr rfl)
    rwa [← hind.1 p (Finset.mem_singleton.mpr rfl)]
  · have hind := multiAssign_exec_indist_all_obj M (P := {p}) C₁ C₂ (List.replicate t p)
      (fun q hq => by rw [Finset.mem_singleton.mp hq]; exact hp) hB
      (fun q hq => by rw [(List.mem_replicate.mp hq).2]; exact Finset.mem_singleton.mpr rfl)
    rwa [hind.1 p (Finset.mem_singleton.mpr rfl)]

private lemma blockMultiWrite_obliterate_bufVal {n numObj : ℕ} {cap : Fin numObj → ℕ}
    {Val InVal OutVal : Type} (M : MultiAssignAlgo n numObj cap Val InVal OutVal)
    {C : MultiAssignConfig M} (hC : M.Reachable C) (S : Finset (Fin n)) (β : List (Fin n))
    (f : Fin n → Fin numObj → Option Val) (hβ : IsBlockList S β) (hblk : MultiBlockWrites M C S f)
    (L : Finset (Fin numObj))
    (hnoOut : ∀ p ∈ S, ∀ o ∉ L, f p o = none)
    (hcap : ∀ o ∈ L, cap o ≤ (S.filter (fun p => (f p o).isSome)).card) :
    (∀ o ∉ L, (M.exec C β).bufVal o = C.bufVal o) ∧
    (∀ o ∈ L, (M.exec C β).bufVal o =
      (β.filterMap (fun p => f p o)).drop ((β.filterMap (fun p => f p o)).length - cap o)) := by
  have hbm := (multiAssign_exec_blockMultiWrite M C S β f hβ hblk).2.2
  refine ⟨fun o hoL => ?_, fun o hoL => ?_⟩
  · rw [hbm o]
    have hnil : β.filterMap (fun p => f p o) = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro p hp
      exact hnoOut p ((hβ.mem_iff p).mp hp) o hoL
    rw [hnil]; rfl
  · rw [hbm o]
    have hlen : cap o ≤ (β.filterMap (fun p => f p o)).length := by
      rw [length_filterMap_of_isBlockList hβ]
      exact hcap o hoL
    exact foldl_lBufferPush_obliterate (cap o) (C.bufVal o) (β.filterMap (fun p => f p o))
      (multiAssign_bufVal_length_le M hC o) hlen

private lemma blockMultiWrite_eq_bufVal {n numObj : ℕ} {cap : Fin numObj → ℕ}
    {Val InVal OutVal : Type} (M : MultiAssignAlgo n numObj cap Val InVal OutVal)
    {C₁ C₂ : MultiAssignConfig M} (hC₁ : M.Reachable C₁) (hC₂ : M.Reachable C₂)
    (S : Finset (Fin n)) (β : List (Fin n)) (f : Fin n → Fin numObj → Option Val)
    (hβ : IsBlockList S β) (hblk₁ : MultiBlockWrites M C₁ S f)
    (hS : ∀ p ∈ S, C₁.procState p = C₂.procState p)
    (L : Finset (Fin numObj))
    (hnoOut : ∀ p ∈ S, ∀ o ∉ L, f p o = none)
    (hcap : ∀ o ∈ L, cap o ≤ (S.filter (fun p => (f p o).isSome)).card)
    (hout : ∀ o ∉ L, C₁.bufVal o = C₂.bufVal o) :
    (M.exec C₁ β).bufVal = (M.exec C₂ β).bufVal := by
  have hblk₂ : MultiBlockWrites M C₂ S f := fun p hp => by
    rw [← hS p hp]; exact hblk₁ p hp
  have hb₁ := blockMultiWrite_obliterate_bufVal M hC₁ S β f hβ hblk₁ L hnoOut hcap
  have hb₂ := blockMultiWrite_obliterate_bufVal M hC₂ S β f hβ hblk₂ L hnoOut hcap
  ext o
  by_cases ho : o ∈ L
  · rw [hb₁.2 o ho, hb₂.2 o ho]
  · rw [hb₁.1 o ho, hb₂.1 o ho, hout o ho]

private lemma no_write_outside_exec {n numObj : ℕ} {cap : Fin numObj → ℕ}
    {Val InVal OutVal : Type} (M : MultiAssignAlgo n numObj cap Val InVal OutVal)
    (L : Finset (Fin numObj)) {C : MultiAssignConfig M} {p : Fin n} (t : ℕ)
    (hnow : ∀ k < t, ∀ o ∉ L, ¬ MultiCovers M (M.exec C (List.replicate k p)) p o)
    (o : Fin numObj) (ho : o ∉ L) :
    (M.exec C (List.replicate t p)).bufVal o = C.bufVal o := by
  apply multiAssign_exec_no_write_outside M L (List.replicate t p) C _ o ho
  intro k hk o' ho'
  have hk' : k < t := by simpa using hk
  have hget : (List.replicate t p)[k]'hk = p := by simp
  have htake : (List.replicate t p).take k = List.replicate k p := by
    rw [List.take_replicate, min_eq_left (Nat.le_of_lt hk')]
  rw [hget, htake]
  exact hnow k hk' o' ho'

/-- Single-location multi-write restriction: every poised `multiWrite` modifies at most one
location (satisfied by every single-location `DetAlgo` via `detLBufferToMultiAssign`). -/
def IsSingleLocMultiAssign {n numObj : ℕ} {cap : Fin numObj → ℕ} {Val InVal OutVal : Type}
    (M : MultiAssignAlgo n numObj cap Val InVal OutVal) : Prop :=
  ∀ p s w, M.decided s = none → M.nextAct p s = .multiWrite w →
    ∃ o : Fin numObj, ∀ o', (w o').isSome → o' = o

/-- Every `DetAlgo` embedded via `detLBufferToMultiAssign` satisfies `IsSingleLocMultiAssign`. -/
lemma detLBufferToMultiAssign_isSingleLoc {n numObj : ℕ} (cap : Fin numObj → ℕ)
    (Val InVal OutVal : Type)
    (A : DetAlgo n numObj (fun o => lBufferObjSpec (cap o) Val) InVal OutVal) :
    IsSingleLocMultiAssign (detLBufferToMultiAssign cap Val InVal OutVal A) := by
  intro p s w _ hact
  dsimp [detLBufferToMultiAssign] at hact
  cases hA : A.nextAct p s with
  | none => simp [hA] at hact
  | some act =>
    rcases act with ⟨o, op⟩
    cases op with
    | read => simp [hA] at hact
    | write v =>
      simp only [hA, MultiAssignAct.multiWrite.injEq] at hact
      refine ⟨o, fun o' hsome => ?_⟩
      rw [← hact] at hsome
      by_contra hne
      simp [hne] at hsome

/-- Configuration `C` is at most `cap`-covered by process set `R` when every `p ∈ R` covers
some location and each location `o` is covered by at most `cap o` processes in `R`. -/
def SingleLocCovered {n numObj : ℕ} (cap : Fin numObj → ℕ) {Val InVal OutVal : Type}
    (M : MultiAssignAlgo n numObj cap Val InVal OutVal) (C : MultiAssignConfig M)
    (R : Finset (Fin n)) : Prop :=
  (∀ p ∈ R, ∃ o : Fin numObj, MultiCovers M C p o) ∧
  (∀ o : Fin numObj, (by classical exact (R.filter (fun p => MultiCovers M C p o)).card) ≤ cap o)

private lemma singleLocCovered_empty {n numObj : ℕ} (cap : Fin numObj → ℕ)
    {Val InVal OutVal : Type} (M : MultiAssignAlgo n numObj cap Val InVal OutVal)
    (C : MultiAssignConfig M) :
    SingleLocCovered cap M C ∅ :=
  ⟨fun _ hp => False.elim (Finset.notMem_empty _ hp), fun _ => by simp⟩

private lemma singleLocCovered_of_procState_eq {n numObj : ℕ} {cap : Fin numObj → ℕ}
    {Val InVal OutVal : Type} (M : MultiAssignAlgo n numObj cap Val InVal OutVal)
    {C₁ C₂ : MultiAssignConfig M} {R : Finset (Fin n)}
    (hR : ∀ p ∈ R, C₁.procState p = C₂.procState p) (hcov : SingleLocCovered cap M C₁ R) :
    SingleLocCovered cap M C₂ R := by
  classical
  have hmc : ∀ p ∈ R, ∀ o, MultiCovers M C₂ p o ↔ MultiCovers M C₁ p o := fun p hp o => by
    unfold MultiCovers; rw [hR p hp]
  refine ⟨fun p hp => ?_, fun o => ?_⟩
  · obtain ⟨o, ho⟩ := hcov.1 p hp
    exact ⟨o, (hmc p hp o).mpr ho⟩
  · have hfilt : R.filter (fun p => MultiCovers M C₂ p o) =
        R.filter (fun p => MultiCovers M C₁ p o) := by
      ext p
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hp, hc⟩ => ⟨hp, (hmc p hp o).mp hc⟩,
             fun ⟨hp, hc⟩ => ⟨hp, (hmc p hp o).mpr hc⟩⟩
    rw [hfilt]
    exact hcov.2 o

private lemma singleLoc_step_commute_block {n numObj : ℕ} {cap : Fin numObj → ℕ}
    {Val InVal OutVal : Type} (M : MultiAssignAlgo n numObj cap Val InVal OutVal)
    (hsl : IsSingleLocMultiAssign M) {C : MultiAssignConfig M} (hC : M.Reachable C)
    {S : Finset (Fin n)} {β : List (Fin n)} {L : Finset (Fin numObj)}
    (f : Fin n → Fin numObj → Option Val)
    (hβ : IsBlockList S β) (hblk : MultiBlockWrites M C S f)
    (hnoOut : ∀ p ∈ S, ∀ o ∉ L, f p o = none)
    (hcap : ∀ o ∈ L, cap o ≤ (S.filter (fun p => (f p o).isSome)).card)
    {q : Fin n} (hqS : q ∉ S)
    {w : Fin numObj → Option Val} (hdecq : M.decided (C.procState q) = none)
    (hactq : M.nextAct q (C.procState q) = .multiWrite w)
    (hw_out : ∃ o₀ ∉ L, (w o₀).isSome) :
    M.exec (M.step C q) β = M.step (M.exec C β) q := by
  obtain ⟨o₀, ho₀L, hwo₀⟩ := hw_out
  obtain ⟨o_u, hou⟩ := hsl q (C.procState q) w hdecq hactq
  have ho_eq : o₀ = o_u := hou o₀ hwo₀
  subst ho_eq
  have hwL : ∀ o ∈ L, w o = none := fun o hoL => by
    cases hwo : w o with
    | none => rfl
    | some _ =>
      have : o = o₀ := hou o (by simp [hwo])
      exact False.elim (ho₀L (this ▸ hoL))
  have hblk_step : MultiBlockWrites M (M.step C q) S f := fun r hrS => by
    have hrq : r ≠ q := fun h => hqS (h ▸ hrS)
    rw [multiAssign_step_procState_ne M C q hrq]
    exact hblk r hrS
  have hbm₁ := multiAssign_exec_blockMultiWrite M C S β f hβ hblk
  have hbm₂ := multiAssign_exec_blockMultiWrite M (M.step C q) S β f hβ hblk_step
  have hob₁ := blockMultiWrite_obliterate_bufVal M hC S β f hβ hblk L hnoOut hcap
  have hob₂ := blockMultiWrite_obliterate_bufVal M (multiAssign_reachable_step hC q)
    S β f hβ hblk_step L hnoOut hcap
  have hq_state_β : (M.exec C β).procState q = C.procState q := hbm₁.1 q hqS
  have hq_step : (M.step C q).procState q = M.stepState q (C.procState q) [] := by
    simp [MultiAssignAlgo.step, hdecq, hactq]
  have hq_step_β : (M.step (M.exec C β) q).procState q = M.stepState q (C.procState q) [] := by
    simp [MultiAssignAlgo.step, hq_state_β, hdecq, hactq]
  apply MultiAssignConfig.ext
  · funext x
    by_cases hxL : x ∈ L
    · rw [hob₂.2 x hxL]
      unfold MultiAssignAlgo.step
      rw [hq_state_β, hdecq, hactq]
      dsimp only
      rw [hwL x hxL]
      exact (hob₁.2 x hxL).symm
    · rw [hob₂.1 x hxL]
      unfold MultiAssignAlgo.step
      rw [hq_state_β, hdecq, hactq]
      dsimp only
      rw [hob₁.1 x hxL]
  · funext x
    by_cases hxq : x = q
    · subst hxq
      rw [hbm₂.1 x hqS, hq_step, hq_step_β]
    · rw [multiAssign_step_procState_ne M (M.exec C β) q hxq]
      by_cases hxS : x ∈ S
      · rw [hbm₂.2.1 x hxS, hbm₁.2.1 x hxS, multiAssign_step_procState_ne M C q hxq]
      · rw [hbm₂.1 x hxS, hbm₁.1 x hxS, multiAssign_step_procState_ne M C q hxq]

/-- **Lemma 6.5 (`[EllenGS16-E3]` `R = ∅` Repaired):** If `Q` (`|Q| ≥ 2`) is bivalent from
reachable `C`, `SingleLocCovered cap M C R` with `R ∩ Q = ∅`, and `L` is `cap`-covered by `R` in
`C`, then for the block list `β` of `R`-processes covering `L`, there is a `Q`-only execution `ξ`
such that `R ∪ Q` is bivalent from `Cξβ` and in `Cξ` some `q ∈ Q` covers a location outside `L`. -/
theorem lemma65_singleLoc_block_extend {n numObj : ℕ} {cap : Fin numObj → ℕ} {Val : Type}
    (M : MultiAssignAlgo n numObj cap Val Bool Bool) (hM : M.SolvesOFBinaryConsensus)
    (hsl : IsSingleLocMultiAssign M) {C : MultiAssignConfig M} (hC : M.Reachable C)
    {Q R : Finset (Fin n)} (hQ2 : 2 ≤ Q.card) (hRQ : Disjoint R Q)
    (hbivQ : SysBivalent (multiAssignToAbstract M hM) Q C)
    (_hcov : SingleLocCovered cap M C R)
    (L : Finset (Fin numObj))
    (hL : ∀ o ∈ L, (by classical exact (R.filter (fun p => MultiCovers M C p o)).card) = cap o) :
    ∃ (S_L : Finset (Fin n)) (β : List (Fin n)) (ξ : List (Fin n)),
      IsBlockList S_L β ∧ S_L ⊆ R ∧ MultiBlockWrites M C S_L (multiWriteOf M C) ∧
      (∀ p ∈ S_L, ∀ o ∉ L, multiWriteOf M C p o = none) ∧
      (∀ o ∈ L, cap o ≤ (S_L.filter (fun p => (multiWriteOf M C p o).isSome)).card) ∧
      ScheduleOnly Q ξ ∧
      SysBivalent (multiAssignToAbstract M hM) (R ∪ Q) (M.exec (M.exec C ξ) β) ∧
      ∃ q ∈ Q, ∃ o ∉ L, MultiCovers M (M.exec C ξ) q o := by
  classical
  let S_L := R.filter (fun p => ∃ o ∈ L, MultiCovers M C p o)
  have hS_sub : S_L ⊆ R := Finset.filter_subset _ _
  have hS_cov : ∀ p ∈ S_L, ∃ o, MultiCovers M C p o := fun p hp =>
    let ⟨o, _, ho⟩ := (Finset.mem_filter.mp hp).2; ⟨o, ho⟩
  have hblk : MultiBlockWrites M C S_L (multiWriteOf M C) := multiBlockWrites_of_covers M C S_L hS_cov
  have hnoOut : ∀ p ∈ S_L, ∀ o ∉ L, multiWriteOf M C p o = none := by
    intro p hp o hoL
    obtain ⟨o₁, ho₁L, hmc₁⟩ := (Finset.mem_filter.mp hp).2
    have hdec := hmc₁.1
    have hact := (hblk p hp).2
    obtain ⟨o_u, hou⟩ := hsl p (C.procState p) (multiWriteOf M C p) hdec hact
    have ho₁_eq : o₁ = o_u := hou o₁ ((multiCovers_iff_multiWriteOf M C p o₁).mp hmc₁).2
    cases hval : multiWriteOf M C p o with
    | none => rfl
    | some _ =>
      have : o = o_u := hou o (by simp [hval])
      exact False.elim (hoL (this.trans ho₁_eq.symm ▸ ho₁L))
  have hcap_S : ∀ o ∈ L, cap o ≤ (S_L.filter (fun p => (multiWriteOf M C p o).isSome)).card := by
    intro o hoL
    rw [← hL o hoL]
    refine Finset.card_le_card fun p hp => ?_
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨Finset.mem_filter.mpr ⟨hp.1, ⟨o, hoL, hp.2⟩⟩,
      ((multiCovers_iff_multiWriteOf M C p o).mp hp.2).2⟩
  obtain ⟨β, hβ⟩ := exists_isBlockList S_L
  by_cases hR_empty : R = ∅
  · subst hR_empty
    have hS_empty : S_L = ∅ := Finset.subset_empty.mp hS_sub
    have hβ_nil : β = [] := List.eq_nil_iff_forall_not_mem.mpr fun p hp =>
      Finset.notMem_empty p (hS_empty ▸ (hβ.mem_iff p).mp hp)
    have hcap0 : ∀ o ∈ L, cap o = 0 := fun o hoL => by
      have h0 := hL o hoL; simp at h0; exact h0.symm
    obtain ⟨γ, hγQ, q₀, hq₀, q₁, hq₁, hqne, ht₀, ht₁⟩ :=
      abstract_lemma66_solo_deciding_pair (multiAssignToAbstract M hM) hQ2 hC hbivQ
    simp only [multiAssignToAbstract_exec] at ht₀ ht₁
    rcases ht₀ with ⟨t₀, ht₀⟩
    rcases ht₁ with ⟨t₁, ht₁⟩
    let D := M.exec C γ
    have hD_reach : M.Reachable D := multiAssign_reachable_exec hC γ
    have h_exists_out : ∃ k < t₀, ∃ o ∉ L,
        MultiCovers M (M.exec D (List.replicate k q₀)) q₀ o := by
      by_contra hnone
      push Not at hnone
      have hbuf_eq : (M.exec D (List.replicate t₀ q₀)).bufVal = D.bufVal := by
        funext o
        by_cases hoL : o ∈ L
        · have h0 : cap o = 0 := hcap0 o hoL
          have hl1 := multiAssign_bufVal_length_le M (multiAssign_reachable_exec hD_reach (List.replicate t₀ q₀)) o
          have hl2 := multiAssign_bufVal_length_le M hD_reach o
          rw [List.eq_nil_of_length_eq_zero (by omega : ((M.exec D (List.replicate t₀ q₀)).bufVal o).length = 0),
              List.eq_nil_of_length_eq_zero (by omega : (D.bufVal o).length = 0)]
        · exact no_write_outside_exec M L t₀ hnone o hoL
      have hq1_eq : (M.exec D (List.replicate t₀ q₀)).procState q₁ = D.procState q₁ :=
        multiAssign_exec_procState_of_not_mem M D _ (fun h => hqne.symm (List.mem_replicate.mp h).2)
      have hind := multiAssign_exec_indist_all_obj M (P := {q₁})
        (M.exec D (List.replicate t₀ q₀)) D (List.replicate t₁ q₁)
        (fun r hr => by rw [Finset.mem_singleton.mp hr]; exact hq1_eq) hbuf_eq
        (fun r hr => by rw [(List.mem_replicate.mp hr).2]; exact Finset.mem_singleton.mpr rfl)
      have hq1_dec : M.decided ((M.exec D (List.replicate t₀ q₀ ++ List.replicate t₁ q₁)).procState q₁) =
          some true := by
        rw [M.exec_append, hind.1 q₁ (Finset.mem_singleton.mpr rfl)]; exact ht₁
      have hq0_dec : M.decided ((M.exec D (List.replicate t₀ q₀ ++ List.replicate t₁ q₁)).procState q₀) =
          some false := by
        rw [M.exec_append]; exact multiAssign_exec_decided_mono M _ _ ht₀
      exact Bool.false_ne_true (hM.agreement _ (multiAssign_reachable_exec hD_reach _) q₀ q₁ false true
        hq0_dec hq1_dec)
    let k := Nat.find h_exists_out
    have hk_spec : k < t₀ ∧ ∃ o ∉ L, MultiCovers M (M.exec D (List.replicate k q₀)) q₀ o :=
      Nat.find_spec h_exists_out
    have hk_min : ∀ m < k, ∀ o ∉ L, ¬ MultiCovers M (M.exec D (List.replicate m q₀)) q₀ o :=
      fun m hm => by
        by_contra hbad
        push Not at hbad
        exact Nat.find_min h_exists_out hm ⟨lt_trans hm hk_spec.1, hbad⟩
    let ξ := γ ++ List.replicate k q₀
    have hξQ : ScheduleOnly Q ξ := (scheduleOnly_append Q γ _).2 ⟨hγQ, fun r hr => by
      rw [(List.mem_replicate.mp hr).2]; exact hq₀⟩
    have hbuf_ξ : (M.exec D (List.replicate k q₀)).bufVal = D.bufVal := by
      funext o
      by_cases hoL : o ∈ L
      · have h0 : cap o = 0 := hcap0 o hoL
        have hl1 := multiAssign_bufVal_length_le M (multiAssign_reachable_exec hD_reach (List.replicate k q₀)) o
        have hl2 := multiAssign_bufVal_length_le M hD_reach o
        rw [List.eq_nil_of_length_eq_zero (by omega : ((M.exec D (List.replicate k q₀)).bufVal o).length = 0),
            List.eq_nil_of_length_eq_zero (by omega : (D.bufVal o).length = 0)]
      · exact no_write_outside_exec M L k hk_min o hoL
    have hq1_ξ : (M.exec D (List.replicate k q₀)).procState q₁ = D.procState q₁ :=
      multiAssign_exec_procState_of_not_mem M D _ (fun h => hqne.symm (List.mem_replicate.mp h).2)
    have hind1 := multiAssign_exec_indist_all_obj M (P := {q₁})
      (M.exec D (List.replicate k q₀)) D (List.replicate t₁ q₁)
      (fun r hr => by rw [Finset.mem_singleton.mp hr]; exact hq1_ξ) hbuf_ξ
      (fun r hr => by rw [(List.mem_replicate.mp hr).2]; exact Finset.mem_singleton.mpr rfl)
    have hcan1 : SysCanDecide (multiAssignToAbstract M hM) (∅ ∪ Q) (M.exec (M.exec C ξ) β) true := by
      rw [hβ_nil, M.exec_nil, Finset.empty_union]
      refine ⟨List.replicate t₁ q₁, fun r hr => by
        rw [(List.mem_replicate.mp hr).2]; exact hq₁, q₁, hq₁, ?_⟩
      rw [multiAssignToAbstract_exec, M.exec_append]
      change M.decided ((M.exec (M.exec D (List.replicate k q₀)) (List.replicate t₁ q₁)).procState q₁) =
        some true
      rw [hind1.1 q₁ (Finset.mem_singleton.mpr rfl)]
      exact ht₁
    have hcan0 : SysCanDecide (multiAssignToAbstract M hM) (∅ ∪ Q) (M.exec (M.exec C ξ) β) false := by
      rw [hβ_nil, M.exec_nil, Finset.empty_union]
      refine ⟨List.replicate (t₀ - k) q₀, fun r hr => by
        rw [(List.mem_replicate.mp hr).2]; exact hq₀, q₀, hq₀, ?_⟩
      rw [multiAssignToAbstract_exec, M.exec_append, ← M.exec_append, ← List.replicate_add,
        Nat.add_sub_cancel' (le_of_lt hk_spec.1)]
      exact ht₀
    refine ⟨S_L, β, ξ, hβ, hS_sub, hblk, hnoOut, hcap_S, hξQ, ⟨hcan0, hcan1⟩, ?_⟩
    obtain ⟨o, hoL, hmc⟩ := hk_spec.2
    exact ⟨q₀, hq₀, o, hoL, by simpa [ξ, D, M.exec_append] using hmc⟩
  · obtain ⟨p, hpR⟩ := Finset.nonempty_iff_ne_empty.mpr hR_empty
    have hpQ : p ∉ Q := Finset.disjoint_left.mp hRQ hpR
    have hCβ_reach : M.Reachable (M.exec C β) := multiAssign_reachable_exec hC β
    obtain ⟨t_p, ht_p⟩ := hM.obstructionFree (M.exec C β) hCβ_reach p
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ht_p
    have hcan_nv : SysCanDecide (multiAssignToAbstract M hM) Q C (!v) := by
      cases v <;> [exact hbivQ.2; exact hbivQ.1]
    rcases hcan_nv with ⟨ζ, hζQ, q_end, hq_end, hdec_end⟩
    rw [multiAssignToAbstract_exec] at hdec_end
    let P : ℕ → Prop := fun m =>
      ∃ t : ℕ, M.decided ((M.exec (M.exec (M.exec C (ζ.take m)) β) (List.replicate t p)).procState p) =
        some v
    have hP0 : P 0 := ⟨t_p, by simpa using hv⟩
    have hPend : ¬ P ζ.length := by
      rintro ⟨t, ht⟩
      have hCζ_reach : M.Reachable (M.exec C ζ) := multiAssign_reachable_exec hC ζ
      have hCζβt_reach : M.Reachable (M.exec (M.exec C ζ) (β ++ List.replicate t p)) :=
        multiAssign_reachable_exec hCζ_reach (β ++ List.replicate t p)
      have hq_not_S : q_end ∉ S_L := fun h =>
        (Finset.disjoint_right.mp hRQ hq_end) (hS_sub h)
      have hq_not_p : q_end ≠ p := fun h => hpQ (h ▸ hq_end)
      have hq_dec_fin : M.decided ((M.exec (M.exec C ζ) (β ++ List.replicate t p)).procState q_end) =
          some (!v) := by
        rw [M.exec_append, multiAssign_exec_procState_of_not_mem M _ _
            (fun h => hq_not_p (List.mem_replicate.mp h).2),
          multiAssign_exec_procState_of_not_mem M _ β
            (fun h => hq_not_S ((hβ.mem_iff q_end).mp h))]
        exact hdec_end
      rw [List.take_length, ← M.exec_append] at ht
      have hvv := hM.agreement _ hCζβt_reach p q_end v (!v) ht hq_dec_fin
      cases v <;> cases hvv
    obtain ⟨m, hm_lt, hm_good, hm_bad⟩ := exists_last_pred_before P ζ.length hP0 hPend
    let ξ := ζ.take m
    let q := ζ[m]'hm_lt
    have hqQ : q ∈ Q := hζQ q (List.getElem_mem hm_lt)
    have hξQ : ScheduleOnly Q ξ := fun r hr => hζQ r (List.mem_of_mem_take hr)
    let C₁ := M.exec C ξ
    have hC₁_reach : M.Reachable C₁ := multiAssign_reachable_exec hC ξ
    have htake_succ : ζ.take (m + 1) = ξ ++ [q] := list_take_succ_getElem ζ m hm_lt
    have hS_C₁ : ∀ r ∈ S_L, C₁.procState r = C.procState r := fun r hr =>
      multiAssign_exec_procState_of_not_mem M C ξ (fun h =>
        Finset.disjoint_left.mp hRQ (hS_sub hr) (hξQ r h))
    have hblk_C₁ : MultiBlockWrites M C₁ S_L (multiWriteOf M C) := fun r hr => by
      rw [hS_C₁ r hr]; exact hblk r hr
    have hS_C₁q : ∀ r ∈ S_L, (M.step C₁ q).procState r = C₁.procState r := fun r hr =>
      multiAssign_step_procState_ne M C₁ q (fun h =>
        Finset.disjoint_left.mp hRQ (hS_sub hr) (h ▸ hqQ))
    have hpq : p ≠ q := fun h => hpQ (h ▸ hqQ)
    have h_q_cov_out : ∃ o ∉ L, MultiCovers M C₁ q o := by
      by_contra hno
      push Not at hno
      have hout_eq : ∀ o ∉ L, (M.step C₁ q).bufVal o = C₁.bufVal o := fun o hoL => by
        simpa using no_write_outside_exec M L 1 (fun k hk o' ho' => by
          have hk0 : k = 0 := by omega
          subst hk0; simpa using hno o' ho') o hoL
      have hbuf_eq : (M.exec (M.step C₁ q) β).bufVal = (M.exec C₁ β).bufVal :=
        blockMultiWrite_eq_bufVal M (multiAssign_reachable_step hC₁_reach q) hC₁_reach
          S_L β (multiWriteOf M C) hβ
          (fun r hr => by rw [hS_C₁q r hr]; exact hblk_C₁ r hr)
          (fun r hr => hS_C₁q r hr) L hnoOut hcap_S hout_eq
      have hbm₁ := multiAssign_exec_blockMultiWrite M C₁ S_L β (multiWriteOf M C) hβ hblk_C₁
      have hbm₂ := multiAssign_exec_blockMultiWrite M (M.step C₁ q) S_L β (multiWriteOf M C) hβ
        (fun r hr => by rw [hS_C₁q r hr]; exact hblk_C₁ r hr)
      have hp_eq : (M.exec (M.step C₁ q) β).procState p = (M.exec C₁ β).procState p := by
        by_cases hpS : p ∈ S_L
        · rw [hbm₂.2.1 p hpS, hbm₁.2.1 p hpS, hS_C₁q p hpS]
        · rw [hbm₂.1 p hpS, hbm₁.1 p hpS, multiAssign_step_procState_ne M C₁ q hpq]
      have hP1 : P (m + 1) := by
        dsimp only [P]
        rw [htake_succ, M.exec_append, M.exec_cons, M.exec_nil]
        exact (solo_decides_eq_of_indist M hp_eq hbuf_eq v).mpr hm_good
      exact hm_bad hP1
    obtain ⟨o₀, ho₀L, hdecq, w, hactq, hwo₀⟩ := h_q_cov_out
    have hqS : q ∉ S_L := fun h => (Finset.disjoint_right.mp hRQ hqQ) (hS_sub h)
    have hcomm : M.exec (M.step C₁ q) β = M.step (M.exec C₁ β) q :=
      singleLoc_step_commute_block M hsl hC₁_reach (multiWriteOf M C) hβ hblk_C₁ hnoOut hcap_S hqS
        hdecq hactq ⟨o₀, ho₀L, hwo₀⟩
    have hC₁qβ_reach : M.Reachable (M.exec (M.step C₁ q) β) :=
      multiAssign_reachable_exec (multiAssign_reachable_step hC₁_reach q) β
    obtain ⟨t', ht'⟩ := hM.obstructionFree (M.exec (M.step C₁ q) β) hC₁qβ_reach p
    obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.mp ht'
    have hv'_ne : v' = !v := by
      by_contra hne
      have heqv : v' = v := by cases v <;> cases v' <;> simp_all
      apply hm_bad
      refine ⟨t', ?_⟩
      rw [htake_succ, M.exec_append, M.exec_cons, M.exec_nil, ← heqv]
      exact hv'
    obtain ⟨t0, ht0⟩ := hm_good
    have hcan_v : SysCanDecide (multiAssignToAbstract M hM) (R ∪ Q) (M.exec C₁ β) v :=
      ⟨List.replicate t0 p, fun r hr => by
        rw [(List.mem_replicate.mp hr).2]; exact Finset.mem_union_left Q hpR,
        p, Finset.mem_union_left Q hpR, by rw [multiAssignToAbstract_exec]; exact ht0⟩
    have hcan_nv_fin : SysCanDecide (multiAssignToAbstract M hM) (R ∪ Q) (M.exec C₁ β) (!v) := by
      refine ⟨q :: List.replicate t' p, fun r hr => ?_, p, Finset.mem_union_left Q hpR, ?_⟩
      · rcases List.mem_cons.mp hr with rfl | hr'
        · exact Finset.mem_union_right R hqQ
        · rw [(List.mem_replicate.mp hr').2]; exact Finset.mem_union_left Q hpR
      · rw [multiAssignToAbstract_exec, M.exec_cons, ← hcomm, hv'_ne.symm]
        exact hv'
    have hbiv_fin : SysBivalent (multiAssignToAbstract M hM) (R ∪ Q) (M.exec C₁ β) := by
      cases v <;> [exact ⟨hcan_v, hcan_nv_fin⟩; exact ⟨hcan_nv_fin, hcan_v⟩]
    exact ⟨S_L, β, ξ, hβ, hS_sub, hblk, hnoOut, hcap_S, hξQ, hbiv_fin,
      q, hqQ, o₀, ho₀L, hdecq, w, hactq, hwo₀⟩

private structure CoverNode67 {n numObj : ℕ} {cap : Fin numObj → ℕ} {Val : Type}
    (M : MultiAssignAlgo n numObj cap Val Bool Bool) (hM : M.SolvesOFBinaryConsensus)
    (P' : Finset (Fin n)) where
  D : MultiAssignConfig M
  hD : M.Reachable D
  Q : Finset (Fin n)
  hQ_sub : Q ⊆ P'
  hQ_card : Q.card = 2
  hbiv : SysBivalent (multiAssignToAbstract M hM) Q D
  hcov : SingleLocCovered cap M D (P' \ Q)

private structure CoverEdge67 {n numObj : ℕ} {cap : Fin numObj → ℕ} {Val : Type}
    (M : MultiAssignAlgo n numObj cap Val Bool Bool) (hM : M.SolvesOFBinaryConsensus)
    (P' : Finset (Fin n)) (u : CoverNode67 M hM P') where
  L : Finset (Fin numObj)
  hL : ∀ o ∈ L, (by classical exact ((P' \ u.Q).filter (fun p => MultiCovers M u.D p o)).card) = cap o
  hL_full : ∀ o, o ∈ L ↔
    (by classical exact ((P' \ u.Q).filter (fun p => MultiCovers M u.D p o)).card) = cap o
  S_L : Finset (Fin n)
  β : List (Fin n)
  ξ : List (Fin n)
  ψ : List (Fin n)
  hβ : IsBlockList S_L β
  hS_sub : S_L ⊆ P' \ u.Q
  hblk : MultiBlockWrites M u.D S_L (multiWriteOf M u.D)
  hnoOut : ∀ p ∈ S_L, ∀ o ∉ L, multiWriteOf M u.D p o = none
  hcap : ∀ o ∈ L, cap o ≤ (S_L.filter (fun p => (multiWriteOf M u.D p o).isSome)).card
  hξQ : ScheduleOnly u.Q ξ
  hbiv_mid : SysBivalent (multiAssignToAbstract M hM) P' (M.exec (M.exec u.D ξ) β)
  hψ : ScheduleOnly P' ψ
  next : CoverNode67 M hM P'
  hnext_D : next.D = M.exec (M.exec (M.exec u.D ξ) β) ψ

private noncomputable def makeStep67 {n numObj : ℕ} {cap : Fin numObj → ℕ} {Val : Type}
    (M : MultiAssignAlgo n numObj cap Val Bool Bool) (hM : M.SolvesOFBinaryConsensus)
    (hsl : IsSingleLocMultiAssign M) (P' : Finset (Fin n))
    (hIH : ∀ D', M.Reachable D' → SysBivalent (multiAssignToAbstract M hM) P' D' →
      ∃ ψ Q', ScheduleOnly P' ψ ∧ Q' ⊆ P' ∧ Q'.card = 2 ∧
        SysBivalent (multiAssignToAbstract M hM) Q' (M.exec D' ψ) ∧
        SingleLocCovered cap M (M.exec D' ψ) (P' \ Q'))
    (u : CoverNode67 M hM P') : CoverEdge67 M hM P' u := by
  classical
  let L : Finset (Fin numObj) := Finset.univ.filter (fun o =>
    ((P' \ u.Q).filter (fun p => MultiCovers M u.D p o)).card = cap o)
  have hL_full : ∀ o, o ∈ L ↔ ((P' \ u.Q).filter (fun p => MultiCovers M u.D p o)).card = cap o :=
    fun o => by simp [L]
  have hL : ∀ o ∈ L, ((P' \ u.Q).filter (fun p => MultiCovers M u.D p o)).card = cap o :=
    fun o ho => (hL_full o).mp ho
  have hRQ : Disjoint (P' \ u.Q) u.Q := disjoint_sdiff_self_left
  have hex := lemma65_singleLoc_block_extend M hM hsl u.hD (u.hQ_card ▸ le_rfl) hRQ
    u.hbiv u.hcov L hL
  let S_L := Classical.choose hex
  have hex1 := Classical.choose_spec hex
  let β := Classical.choose hex1
  have hex2 := Classical.choose_spec hex1
  let ξ := Classical.choose hex2
  have hex3 := Classical.choose_spec hex2
  rcases hex3 with ⟨hβ, hS_sub, hblk, hnoOut, hcap_S, hξQ, hbiv_un, _⟩
  have hunion : (P' \ u.Q) ∪ u.Q = P' := by
    rw [Finset.sdiff_union_self_eq_union, Finset.union_eq_left.mpr u.hQ_sub]
  have hbiv_mid : SysBivalent (multiAssignToAbstract M hM) P' (M.exec (M.exec u.D ξ) β) := by
    exact sysBivalent_mono (multiAssignToAbstract M hM)
      (Finset.union_subset Finset.sdiff_subset u.hQ_sub) hbiv_un
  have hmid_reach : M.Reachable (M.exec (M.exec u.D ξ) β) :=
    multiAssign_reachable_exec (multiAssign_reachable_exec u.hD ξ) β
  have hih := hIH (M.exec (M.exec u.D ξ) β) hmid_reach hbiv_mid
  let ψ := Classical.choose hih
  have hih1 := Classical.choose_spec hih
  let Q' := Classical.choose hih1
  have hih2 := Classical.choose_spec hih1
  rcases hih2 with ⟨hψ, hQ'sub, hQ'card, hbiv', hcov'⟩
  exact
    { L := L
      hL := hL
      hL_full := hL_full
      S_L := S_L
      β := β
      ξ := ξ
      ψ := ψ
      hβ := hβ
      hS_sub := hS_sub
      hblk := hblk
      hnoOut := hnoOut
      hcap := hcap_S
      hξQ := hξQ
      hbiv_mid := hbiv_mid
      hψ := hψ
      next :=
        { D := M.exec (M.exec (M.exec u.D ξ) β) ψ
          hD := multiAssign_reachable_exec hmid_reach ψ
          Q := Q'
          hQ_sub := hQ'sub
          hQ_card := hQ'card
          hbiv := hbiv'
          hcov := hcov' }
      hnext_D := rfl }

private lemma lemma67_aux {n numObj : ℕ} {cap : Fin numObj → ℕ} {Val : Type}
    (M : MultiAssignAlgo n numObj cap Val Bool Bool) (hM : M.SolvesOFBinaryConsensus)
    (hsl : IsSingleLocMultiAssign M) :
    ∀ (k : ℕ) (P : Finset (Fin n)), 2 ≤ k → P.card = k →
      ∀ C : MultiAssignConfig M, M.Reachable C →
        SysBivalent (multiAssignToAbstract M hM) P C →
        ∃ (α : List (Fin n)) (Q : Finset (Fin n)),
          ScheduleOnly P α ∧ Q ⊆ P ∧ Q.card = 2 ∧
          SysBivalent (multiAssignToAbstract M hM) Q (M.exec C α) ∧
          SingleLocCovered cap M (M.exec C α) (P \ Q) := by
  intro k
  induction k with
  | zero => intro _ hk; omega
  | succ k ih =>
    intro P hk hPcard C hC hbivP
    classical
    by_cases hk1 : k + 1 = 2
    · exact ⟨[], P, scheduleOnly_nil P, le_rfl, hPcard.trans hk1, hbivP,
        by rw [Finset.sdiff_self]; exact singleLocCovered_empty cap M C⟩
    · have hk_ge2 : 2 ≤ k := by omega
      have hP_ge3 : 3 ≤ P.card := by omega
      obtain ⟨γ, hγP, q₀, hq₀, q₁, hq₁, hqne, ht₀, ht₁⟩ :=
        abstract_lemma66_solo_deciding_pair (multiAssignToAbstract M hM) (by omega : 2 ≤ P.card)
          hC hbivP
      let Q_pair : Finset (Fin n) := {q₀, q₁}
      have hQp_sub : Q_pair ⊆ P := fun r hr => by
        rcases Finset.mem_insert.mp hr with rfl | hr'
        · exact hq₀
        · rw [Finset.mem_singleton.mp hr']; exact hq₁
      have hQp_card : Q_pair.card = 2 := Finset.card_pair hqne
      have hPz_ne : (P \ Q_pair).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hmt
        have hsub : P ⊆ Q_pair := Finset.sdiff_eq_empty_iff_subset.mp hmt
        have := Finset.card_le_card hsub
        omega
      obtain ⟨z, hz_diff⟩ := hPz_ne
      have hzP : z ∈ P := (Finset.mem_sdiff.mp hz_diff).1
      have hzQp : z ∉ Q_pair := (Finset.mem_sdiff.mp hz_diff).2
      let P' := P.erase z
      have hP'sub : P' ⊆ P := Finset.erase_subset z P
      have hP'card : P'.card = k := by rw [Finset.card_erase_of_mem hzP, hPcard]; omega
      have hQp_sub' : Q_pair ⊆ P' := fun r hr =>
        Finset.mem_erase.mpr ⟨fun h => hzQp (h ▸ hr), hQp_sub hr⟩
      let D_base := M.exec C γ
      have hD_base_reach : M.Reachable D_base := multiAssign_reachable_exec hC γ
      have hdec_q0 : (multiAssignToAbstract M hM).decided
          ((multiAssignToAbstract M hM).procState
            (M.exec D_base (List.replicate (Classical.choose ht₀) q₀)) q₀) = some false := by
        have hsp : (multiAssignToAbstract M hM).decided
            ((multiAssignToAbstract M hM).procState
              ((multiAssignToAbstract M hM).exec ((multiAssignToAbstract M hM).exec C γ)
                (List.replicate (Classical.choose ht₀) q₀)) q₀) = some false :=
          Classical.choose_spec ht₀
        simpa [multiAssignToAbstract_exec, D_base] using hsp
      have hdec_q1 : (multiAssignToAbstract M hM).decided
          ((multiAssignToAbstract M hM).procState
            (M.exec D_base (List.replicate (Classical.choose ht₁) q₁)) q₁) = some true := by
        have hsp : (multiAssignToAbstract M hM).decided
            ((multiAssignToAbstract M hM).procState
              ((multiAssignToAbstract M hM).exec ((multiAssignToAbstract M hM).exec C γ)
                (List.replicate (Classical.choose ht₁) q₁)) q₁) = some true :=
          Classical.choose_spec ht₁
        simpa [multiAssignToAbstract_exec, D_base] using hsp
      have hbivQp : SysBivalent (multiAssignToAbstract M hM) Q_pair D_base := by
        refine ⟨⟨List.replicate (Classical.choose ht₀) q₀, ?_, q₀, Finset.mem_insert_self _ _, ?_⟩,
                ⟨List.replicate (Classical.choose ht₁) q₁, ?_, q₁,
                  Finset.mem_insert_of_mem (Finset.mem_singleton_self _), ?_⟩⟩
        · intro r hr; rw [(List.mem_replicate.mp hr).2]; exact Finset.mem_insert_self _ _
        · rw [multiAssignToAbstract_exec]; exact hdec_q0
        · intro r hr; rw [(List.mem_replicate.mp hr).2]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · rw [multiAssignToAbstract_exec]; exact hdec_q1
      have hbivP' : SysBivalent (multiAssignToAbstract M hM) P' D_base :=
        sysBivalent_mono (multiAssignToAbstract M hM) hQp_sub' hbivQp
      have hIH : ∀ D', M.Reachable D' → SysBivalent (multiAssignToAbstract M hM) P' D' →
          ∃ ψ Q', ScheduleOnly P' ψ ∧ Q' ⊆ P' ∧ Q'.card = 2 ∧
            SysBivalent (multiAssignToAbstract M hM) Q' (M.exec D' ψ) ∧
            SingleLocCovered cap M (M.exec D' ψ) (P' \ Q') :=
        fun D' hD' hb' => ih P' hk_ge2 hP'card D' hD' hb'
      obtain ⟨η, Q₀, hηP', hQ₀sub, hQ₀card, hbiv₀, hcov₀⟩ := hIH D_base hD_base_reach hbivP'
      let u₀ : CoverNode67 M hM P' :=
        { D := M.exec D_base η
          hD := multiAssign_reachable_exec hD_base_reach η
          Q := Q₀
          hQ_sub := hQ₀sub
          hQ_card := hQ₀card
          hbiv := hbiv₀
          hcov := hcov₀ }
      let stepSeq : (Σ u : CoverNode67 M hM P', CoverEdge67 M hM P' u) →
          (Σ u : CoverNode67 M hM P', CoverEdge67 M hM P' u) := fun s =>
        ⟨s.2.next, makeStep67 M hM hsl P' hIH s.2.next⟩
      let seq : ℕ → Σ u : CoverNode67 M hM P', CoverEdge67 M hM P' u := fun m =>
        Nat.iterate stepSeq m ⟨u₀, makeStep67 M hM hsl P' hIH u₀⟩
      have hseq_next : ∀ m, (seq (m + 1)).1 = (seq m).2.next := fun m => by
        dsimp only [seq]
        rw [Function.iterate_succ_apply']
      let nodeSched : ℕ → List (Fin n) := fun m =>
        (seq m).2.ξ ++ (seq m).2.β ++ (seq m).2.ψ
      have hnodeSched_only : ∀ m, ScheduleOnly P' (nodeSched m) := fun m => by
        refine (scheduleOnly_append P' _ _).2 ⟨(scheduleOnly_append P' _ _).2 ⟨?_, ?_⟩, (seq m).2.hψ⟩
        · exact scheduleOnly_mono (seq m).1.hQ_sub (seq m).2.hξQ
        · exact scheduleOnly_mono ((seq m).2.hS_sub.trans Finset.sdiff_subset)
            (fun r hr => ((seq m).2.hβ.mem_iff r).mp hr)
      let runFrom : ℕ → ℕ → List (Fin n) := fun a d =>
        Nat.rec [] (fun d' acc => acc ++ nodeSched (a + d')) d
      have hrunFrom_only : ∀ a d, ScheduleOnly P' (runFrom a d) := by
        intro a d
        induction d with
        | zero => exact scheduleOnly_nil P'
        | succ d ih_d =>
          change ScheduleOnly P' (runFrom a d ++ nodeSched (a + d))
          exact (scheduleOnly_append P' _ _).2 ⟨ih_d, hnodeSched_only (a + d)⟩
      have hrunFrom_exec : ∀ a d, (seq (a + d)).1.D = M.exec (seq a).1.D (runFrom a d) := by
        intro a d
        induction d with
        | zero => simp [runFrom]
        | succ d ih_d =>
          rw [← Nat.add_assoc, hseq_next (a + d), (seq (a + d)).2.hnext_D]
          change M.exec (M.exec (M.exec (seq (a + d)).1.D (seq (a + d)).2.ξ) (seq (a + d)).2.β)
              (seq (a + d)).2.ψ =
            M.exec (seq a).1.D (runFrom a d ++ nodeSched (a + d))
          rw [M.exec_append, ← ih_d]
          simp [nodeSched, M.exec_append]
      have hcard_lt : Fintype.card (Finset (Fin numObj)) < Fintype.card (Fin (2 ^ numObj + 1)) := by
        rw [Fintype.card_finset, Fintype.card_fin, Fintype.card_fin]
        exact Nat.lt_succ_self _
      obtain ⟨iF, jF, hij_ne, hL_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
        (fun x : Fin (2 ^ numObj + 1) => (seq x.val).2.L) hcard_lt
      have hij_val : iF.val ≠ jF.val := fun h => hij_ne (Fin.ext h)
      have h_ordered : ∃ i j : ℕ, i < j ∧ (seq i).2.L = (seq j).2.L := by
        rcases lt_or_gt_of_ne hij_val with hlt | hlt
        · exact ⟨iF.val, jF.val, hlt, hL_eq⟩
        · exact ⟨jF.val, iF.val, hlt, hL_eq.symm⟩
      rcases h_ordered with ⟨i, j, hij, hLij⟩
      let len := j - i - 1
      have hj_eq : j = i + 1 + len := by omega
      let ei := (seq i).2
      let ui := (seq i).1
      let uj := (seq j).1
      let Diξ := M.exec ui.D ei.ξ
      have hDiξ_reach : M.Reachable Diξ :=
        multiAssign_reachable_exec ui.hD ei.ξ
      have hS_Diξ : ∀ r ∈ ei.S_L, Diξ.procState r = ui.D.procState r := fun r hr =>
        multiAssign_exec_procState_of_not_mem M ui.D ei.ξ (fun h =>
          (Finset.disjoint_left.mp disjoint_sdiff_self_left (ei.hS_sub hr)) (ei.hξQ r h))
      have hblk_Diξ : MultiBlockWrites M Diξ ei.S_L (multiWriteOf M ui.D) := fun r hr => by
        rw [hS_Diξ r hr]; exact ei.hblk r hr
      obtain ⟨t_z_w, ht_z_w⟩ := hM.obstructionFree Diξ hDiξ_reach z
      obtain ⟨v_z, hv_z⟩ := Option.isSome_iff_exists.mp ht_z_w
      have h_exists_z : ∃ k_z < t_z_w, ∃ o ∉ ei.L,
          MultiCovers M (M.exec Diξ (List.replicate k_z z)) z o := by
        by_contra hnone
        push Not at hnone
        let Dz := M.exec Diξ (List.replicate t_z_w z)
        have hDz_reach : M.Reachable Dz := multiAssign_reachable_exec hDiξ_reach _
        have hout_eq : ∀ o ∉ ei.L, Dz.bufVal o = Diξ.bufVal o :=
          no_write_outside_exec M ei.L t_z_w hnone
        have hz_not_P' : z ∉ P' := Finset.notMem_erase z P
        have hS_Dz : ∀ r ∈ ei.S_L, Dz.procState r = Diξ.procState r := fun r hr =>
          multiAssign_exec_procState_of_not_mem M Diξ _ (fun h =>
            hz_not_P' ((ei.hS_sub.trans Finset.sdiff_subset) hr |> fun hr' =>
              (List.mem_replicate.mp h).2 ▸ hr'))
        have hbuf_eq : (M.exec Dz ei.β).bufVal = (M.exec Diξ ei.β).bufVal :=
          blockMultiWrite_eq_bufVal M hDz_reach hDiξ_reach ei.S_L ei.β (multiWriteOf M ui.D)
            ei.hβ (fun r hr => by rw [hS_Dz r hr]; exact hblk_Diξ r hr) hS_Dz
            ei.L ei.hnoOut ei.hcap hout_eq
        have hbm₁ := multiAssign_exec_blockMultiWrite M Diξ ei.S_L ei.β (multiWriteOf M ui.D)
          ei.hβ hblk_Diξ
        have hbm₂ := multiAssign_exec_blockMultiWrite M Dz ei.S_L ei.β (multiWriteOf M ui.D)
          ei.hβ (fun r hr => by rw [hS_Dz r hr]; exact hblk_Diξ r hr)
        have hP'_eq : ∀ r ∈ P', (M.exec Dz ei.β).procState r = (M.exec Diξ ei.β).procState r := by
          intro r hrP'
          have hrz : r ≠ z := fun h => hz_not_P' (h ▸ hrP')
          have hDz_r : Dz.procState r = Diξ.procState r :=
            multiAssign_exec_procState_of_not_mem M Diξ _ (fun h => hrz (List.mem_replicate.mp h).2)
          by_cases hrS : r ∈ ei.S_L
          · rw [hbm₂.2.1 r hrS, hbm₁.2.1 r hrS, hDz_r]
          · rw [hbm₂.1 r hrS, hbm₁.1 r hrS, hDz_r]
        have hcan_nv : SysCanDecide (multiAssignToAbstract M hM) P' (M.exec Diξ ei.β) (!v_z) := by
          cases v_z <;> [exact ei.hbiv_mid.2; exact ei.hbiv_mid.1]
        have hcan_nv' := (sysCanDecide_eq_of_indist M hM hP'_eq hbuf_eq le_rfl (!v_z)).mpr hcan_nv
        rcases hcan_nv' with ⟨δ, hδP', r_end, hr_end, hdec_end⟩
        rw [multiAssignToAbstract_exec] at hdec_end
        have hz_not_β : z ∉ ei.β := fun h =>
          hz_not_P' ((ei.hS_sub.trans Finset.sdiff_subset) ((ei.hβ.mem_iff z).mp h))
        have hz_not_δ : z ∉ δ := fun h => hz_not_P' (hδP' z h)
        have hz_fin : M.decided ((M.exec (M.exec Dz ei.β) δ).procState z) = some v_z := by
          rw [multiAssign_exec_procState_of_not_mem M _ δ hz_not_δ,
              multiAssign_exec_procState_of_not_mem M Dz ei.β hz_not_β]
          exact hv_z
        exact Bool.false_ne_true (by
          have hvv := hM.agreement _ (multiAssign_reachable_exec (multiAssign_reachable_exec hDz_reach ei.β) δ)
            z r_end v_z (!v_z) hz_fin hdec_end
          cases v_z <;> cases hvv)
      let k_z := Nat.find h_exists_z
      have hkz_spec : k_z < t_z_w ∧ ∃ o ∉ ei.L,
          MultiCovers M (M.exec Diξ (List.replicate k_z z)) z o :=
        Nat.find_spec h_exists_z
      have hkz_min : ∀ m < k_z, ∀ o ∉ ei.L,
          ¬ MultiCovers M (M.exec Diξ (List.replicate m z)) z o := fun m hm => by
        by_contra hbad
        push Not at hbad
        exact Nat.find_min h_exists_z hm ⟨lt_trans hm hkz_spec.1, hbad⟩
      let ζ' := List.replicate k_z z
      let Dz' := M.exec Diξ ζ'
      have hDz'_reach : M.Reachable Dz' := multiAssign_reachable_exec hDiξ_reach ζ'
      have hz_not_P' : z ∉ P' := Finset.notMem_erase z P
      have hS_Dz' : ∀ r ∈ ei.S_L, Dz'.procState r = Diξ.procState r := fun r hr =>
        multiAssign_exec_procState_of_not_mem M Diξ ζ' (fun h =>
          hz_not_P' ((ei.hS_sub.trans Finset.sdiff_subset) hr |> fun hr' =>
            (List.mem_replicate.mp h).2 ▸ hr'))
      have hout'_eq : ∀ o ∉ ei.L, Dz'.bufVal o = Diξ.bufVal o :=
        no_write_outside_exec M ei.L k_z hkz_min
      have hbuf'_eq : (M.exec Dz' ei.β).bufVal = (M.exec Diξ ei.β).bufVal :=
        blockMultiWrite_eq_bufVal M hDz'_reach hDiξ_reach ei.S_L ei.β (multiWriteOf M ui.D)
          ei.hβ (fun r hr => by rw [hS_Dz' r hr]; exact hblk_Diξ r hr) hS_Dz'
          ei.L ei.hnoOut ei.hcap hout'_eq
      have hbm₁ := multiAssign_exec_blockMultiWrite M Diξ ei.S_L ei.β (multiWriteOf M ui.D)
        ei.hβ hblk_Diξ
      have hbm₂ := multiAssign_exec_blockMultiWrite M Dz' ei.S_L ei.β (multiWriteOf M ui.D)
        ei.hβ (fun r hr => by rw [hS_Dz' r hr]; exact hblk_Diξ r hr)
      have hP'_eq : ∀ r ∈ P', (M.exec Dz' ei.β).procState r = (M.exec Diξ ei.β).procState r := by
        intro r hrP'
        have hrz : r ≠ z := fun h => hz_not_P' (h ▸ hrP')
        have hDz'_r : Dz'.procState r = Diξ.procState r :=
          multiAssign_exec_procState_of_not_mem M Diξ ζ' (fun h => hrz (List.mem_replicate.mp h).2)
        by_cases hrS : r ∈ ei.S_L
        · rw [hbm₂.2.1 r hrS, hbm₁.2.1 r hrS, hDz'_r]
        · rw [hbm₂.1 r hrS, hbm₁.1 r hrS, hDz'_r]
      let tail := ei.ψ ++ runFrom (i + 1) len
      have htail_only : ScheduleOnly P' tail :=
        (scheduleOnly_append P' _ _).2 ⟨ei.hψ, hrunFrom_only (i + 1) len⟩
      have hind_tail := multiAssign_exec_indist_all_obj M (M.exec Dz' ei.β) (M.exec Diξ ei.β)
        tail hP'_eq hbuf'_eq htail_only
      have huj_eq : uj.D = M.exec (M.exec Diξ ei.β) tail := by
        dsimp only [uj]
        rw [hj_eq, hrunFrom_exec (i + 1) len, hseq_next i, ei.hnext_D]
        dsimp only [tail]
        rw [M.exec_append]
      let α_pre := γ ++ η ++ runFrom 0 i ++ ei.ξ
      have hα_pre_only : ScheduleOnly P α_pre := by
        refine (scheduleOnly_append P _ _).2 ⟨(scheduleOnly_append P _ _).2
          ⟨(scheduleOnly_append P _ _).2 ⟨hγP, scheduleOnly_mono hP'sub hηP'⟩,
           scheduleOnly_mono hP'sub (hrunFrom_only 0 i)⟩,
          scheduleOnly_mono (ui.hQ_sub.trans hP'sub) ei.hξQ⟩
      have hDiξ_eq_pre : Diξ = M.exec C α_pre := by
        dsimp only [Diξ, ui, α_pre, D_base]
        have h0i := hrunFrom_exec 0 i
        rw [Nat.zero_add] at h0i
        change (seq i).1.D = M.exec (M.exec (M.exec C γ) η) (runFrom 0 i) at h0i
        rw [h0i]
        simp only [M.exec_append]
      let α := α_pre ++ ζ' ++ ei.β ++ tail
      have hα_only : ScheduleOnly P α := by
        refine (scheduleOnly_append P _ _).2 ⟨(scheduleOnly_append P _ _).2
          ⟨(scheduleOnly_append P _ _).2 ⟨hα_pre_only, fun r hr => by
            rw [(List.mem_replicate.mp hr).2]; exact hzP⟩,
           scheduleOnly_mono (ei.hS_sub.trans (Finset.sdiff_subset.trans hP'sub))
             (fun r hr => (ei.hβ.mem_iff r).mp hr)⟩,
          scheduleOnly_mono hP'sub htail_only⟩
      let C_fin := M.exec C α
      have hC_fin_eq : C_fin = M.exec (M.exec Dz' ei.β) tail := by
        dsimp only [C_fin, α, Dz']
        simp only [M.exec_append, hDiξ_eq_pre]
      have hP'_fin : ∀ r ∈ P', C_fin.procState r = uj.D.procState r := fun r hr => by
        rw [hC_fin_eq, huj_eq]; exact hind_tail.1 r hr
      have hbuf_fin : C_fin.bufVal = uj.D.bufVal := by
        rw [hC_fin_eq, huj_eq]; exact hind_tail.2
      have hbiv_fin : SysBivalent (multiAssignToAbstract M hM) uj.Q C_fin :=
        (sysBivalent_eq_of_indist M hM hP'_fin hbuf_fin uj.hQ_sub).mpr uj.hbiv
      have hcov_P' : SingleLocCovered cap M C_fin (P' \ uj.Q) :=
        singleLocCovered_of_procState_eq M (fun r hr => (hP'_fin r (Finset.sdiff_subset hr)).symm)
          uj.hcov
      have hz_not_β : z ∉ ei.β := fun h =>
        hz_not_P' ((ei.hS_sub.trans Finset.sdiff_subset) ((ei.hβ.mem_iff z).mp h))
      have hz_not_tail : z ∉ tail := fun h => hz_not_P' (htail_only z h)
      have hz_fin_state : C_fin.procState z = Dz'.procState z := by
        rw [hC_fin_eq, multiAssign_exec_procState_of_not_mem M _ tail hz_not_tail,
          multiAssign_exec_procState_of_not_mem M Dz' ei.β hz_not_β]
      obtain ⟨o_z, hoz_nL, hmc_z⟩ := hkz_spec.2
      have hmc_z_fin : MultiCovers M C_fin z o_z := by
        unfold MultiCovers at hmc_z ⊢; rwa [hz_fin_state]
      have hoz_nLj : o_z ∉ (seq j).2.L := hLij ▸ hoz_nL
      have hcount_lt : ((P' \ uj.Q).filter (fun r => MultiCovers M C_fin r o_z)).card < cap o_z := by
        have hle := hcov_P'.2 o_z
        have hne_cap : ((P' \ uj.Q).filter (fun r => MultiCovers M C_fin r o_z)).card ≠ cap o_z := by
          intro heq
          apply hoz_nLj
          rw [(seq j).2.hL_full]
          have hfilt_eq : (P' \ uj.Q).filter (fun r => MultiCovers M uj.D r o_z) =
              (P' \ uj.Q).filter (fun r => MultiCovers M C_fin r o_z) := by
            ext r; simp only [Finset.mem_filter]
            exact ⟨fun ⟨hr, hm⟩ => ⟨hr, by unfold MultiCovers at hm ⊢; rwa [hP'_fin r (Finset.sdiff_subset hr)]⟩,
                   fun ⟨hr, hm⟩ => ⟨hr, by unfold MultiCovers at hm ⊢; rwa [← hP'_fin r (Finset.sdiff_subset hr)]⟩⟩
          rw [hfilt_eq]
          exact heq
        exact Nat.lt_of_le_of_ne hle hne_cap
      have hsdiff_eq : P \ uj.Q = insert z (P' \ uj.Q) := by
        ext r
        simp only [Finset.mem_sdiff, Finset.mem_insert, P', Finset.mem_erase]
        constructor
        · rintro ⟨hrP, hrQ⟩
          by_cases hrz : r = z
          · exact Or.inl hrz
          · exact Or.inr ⟨⟨hrz, hrP⟩, hrQ⟩
        · rintro (rfl | ⟨⟨_, hrP⟩, hrQ⟩)
          · exact ⟨hzP, fun h => hz_not_P' (uj.hQ_sub h)⟩
          · exact ⟨hrP, hrQ⟩
      have hcov_fin : SingleLocCovered cap M C_fin (P \ uj.Q) := by
        rw [hsdiff_eq]
        refine ⟨fun r hr => ?_, fun o => ?_⟩
        · rcases Finset.mem_insert.mp hr with rfl | hr'
          · exact ⟨o_z, hmc_z_fin⟩
          · exact hcov_P'.1 r hr'
        · by_cases hoo : o = o_z
          · subst hoo
            have hsub : (insert z (P' \ uj.Q)).filter (fun r => MultiCovers M C_fin r o) ⊆
                insert z ((P' \ uj.Q).filter (fun r => MultiCovers M C_fin r o)) := by
              intro r hr
              simp only [Finset.mem_filter, Finset.mem_insert] at hr ⊢
              rcases hr with ⟨rfl | hr', hm⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hr', hm⟩
            have hcard_ins : (insert z ((P' \ uj.Q).filter (fun r => MultiCovers M C_fin r o))).card ≤
                ((P' \ uj.Q).filter (fun r => MultiCovers M C_fin r o)).card + 1 :=
              Finset.card_insert_le _ _
            exact le_trans (Finset.card_le_card hsub) (le_trans hcard_ins hcount_lt)
          · have hnotz : ¬ MultiCovers M C_fin z o := by
              rintro ⟨hdecz, w, hactz, hsome⟩
              obtain ⟨o_u, hou⟩ := hsl z (C_fin.procState z) w hdecz hactz
              have h1 : o = o_u := hou o hsome
              have hmwo : multiWriteOf M C_fin z o_z = w o_z := by
                unfold multiWriteOf; rw [hactz]
              have h2 : o_z = o_u :=
                hou o_z (hmwo ▸ ((multiCovers_iff_multiWriteOf M C_fin z o_z).mp hmc_z_fin).2)
              exact hoo (h1.trans h2.symm)
            have hfilt : (insert z (P' \ uj.Q)).filter (fun r => MultiCovers M C_fin r o) =
                (P' \ uj.Q).filter (fun r => MultiCovers M C_fin r o) := by
              ext r
              simp only [Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hr', hm⟩
                · exact False.elim (hnotz hm)
                · exact ⟨hr', hm⟩
              · rintro ⟨hr', hm⟩; exact ⟨Or.inr hr', hm⟩
            rw [hfilt]
            exact hcov_P'.2 o
      exact ⟨α, uj.Q, hα_only, uj.hQ_sub.trans hP'sub, uj.hQ_card, hbiv_fin, hcov_fin⟩

/-- **Lemma 6.7 (Covering Reduction):** For `n ≥ 2` and any bivalent set `P` (`|P| ≥ 2`) in a
single-location `MultiAssignAlgo`, there is a `P`-only execution reaching a configuration where
a `2`-process subset `Q ⊆ P` is bivalent and `SingleLocCovered cap M _ (P \ Q)` holds. -/
theorem lemma67_singleLoc_covering_bivalent {n numObj : ℕ} {cap : Fin numObj → ℕ} {Val : Type}
    (M : MultiAssignAlgo n numObj cap Val Bool Bool) (hM : M.SolvesOFBinaryConsensus)
    (hsl : IsSingleLocMultiAssign M) {P : Finset (Fin n)} (hP : 2 ≤ P.card)
    {C : MultiAssignConfig M} (hC : M.Reachable C)
    (hbiv : SysBivalent (multiAssignToAbstract M hM) P C) :
    ∃ (α : List (Fin n)) (Q : Finset (Fin n)),
      ScheduleOnly P α ∧ Q ⊆ P ∧ Q.card = 2 ∧
      SysBivalent (multiAssignToAbstract M hM) Q (M.exec C α) ∧
      SingleLocCovered cap M (M.exec C α) (P \ Q) :=
  lemma67_aux M hM hsl P.card P hP rfl C hC hbiv

/-- **Theorem 6.8 (Heterogeneous Single-Location `MultiAssign` Lower Bound):** Every `n`-process
(`n ≥ 2`) single-location `MultiAssignAlgo` solving obstruction-free binary consensus satisfies
`n - 1 ≤ ∑ o : Fin numObj, cap o`. -/
theorem theorem68_heterogeneous_singleLoc_lb {n numObj : ℕ} {cap : Fin numObj → ℕ} {Val : Type}
    (hn : 2 ≤ n) (M : MultiAssignAlgo n numObj cap Val Bool Bool) (hM : M.SolvesOFBinaryConsensus)
    (hsl : IsSingleLocMultiAssign M) :
    n - 1 ≤ ∑ o : Fin numObj, cap o := by
  classical
  obtain ⟨inp, hbiv_init⟩ := abstract_lemma64_init_bivalent (multiAssignToAbstract M hM) hn
  have hP_card : 2 ≤ (Finset.univ : Finset (Fin n)).card := by simpa using hn
  obtain ⟨α, Q, _, _, hQ_card, hbivQ, hcov⟩ :=
    lemma67_singleLoc_covering_bivalent M hM hsl hP_card ⟨inp, [], rfl⟩ hbiv_init
  let C := M.exec (M.initConfig inp) α
  have hC_reach : M.Reachable C := ⟨inp, α, rfl⟩
  let R := (Finset.univ : Finset (Fin n)) \ Q
  have hR_card : R.card = n - 2 := by
    rw [Finset.card_sdiff]
    simp [hQ_card]
  have hR_le_sum_cov : R.card ≤ ∑ o : Fin numObj, (R.filter (fun p => MultiCovers M C p o)).card := by
    have hsum_part : ∑ o : Fin numObj, (R.filter (fun p => MultiCovers M C p o)).card =
        ∑ p ∈ R, (Finset.univ.filter (fun o => MultiCovers M C p o)).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
    rw [hsum_part]
    calc R.card = ∑ _p ∈ R, 1 := by simp
      _ ≤ ∑ p ∈ R, (Finset.univ.filter (fun o => MultiCovers M C p o)).card := by
        refine Finset.sum_le_sum fun p hp => Finset.card_pos.mpr ?_
        obtain ⟨o, ho⟩ := hcov.1 p hp
        exact ⟨o, Finset.mem_filter.mpr ⟨Finset.mem_univ o, ho⟩⟩
  have hcov_le_cap : (∑ o : Fin numObj, (R.filter (fun p => MultiCovers M C p o)).card) ≤
      ∑ o : Fin numObj, cap o :=
    Finset.sum_le_sum fun o _ => hcov.2 o
  by_contra hlt
  have hle : ∑ o : Fin numObj, cap o ≤ n - 2 := by omega
  have hall_eq : ∀ o : Fin numObj, (R.filter (fun p => MultiCovers M C p o)).card = cap o := by
    intro o
    by_contra hne
    have hlt_o : (R.filter (fun p => MultiCovers M C p o)).card < cap o :=
      Nat.lt_of_le_of_ne (hcov.2 o) hne
    have hsum_lt : (∑ o' : Fin numObj, (R.filter (fun p => MultiCovers M C p o')).card) <
        ∑ o' : Fin numObj, cap o' :=
      Finset.sum_lt_sum (fun o' _ => hcov.2 o') ⟨o, Finset.mem_univ o, hlt_o⟩
    omega
  have hRQ : Disjoint R Q := disjoint_sdiff_self_left
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, o_out, ho_out, _⟩ :=
    lemma65_singleLoc_block_extend M hM hsl hC_reach (by omega : 2 ≤ Q.card) hRQ hbivQ hcov
      Finset.univ (fun o _ => hall_eq o)
  exact ho_out (Finset.mem_univ o_out)

/-- **Theorem 6.8 (Heterogeneous `ℓ`-Buffers Lower Bound):** For `n ≥ 2`, any obstruction-free
binary consensus `DetAlgo` over `numObj` heterogeneous-capacity `ℓ`-buffers satisfies
`n - 1 ≤ ∑ o : Fin numObj, cap o`. -/
theorem theorem68_heterogeneous_buffers_lb {n numObj : ℕ} (hn : 2 ≤ n)
    (cap : Fin numObj → ℕ) {Val : Type}
    (A : DetAlgo n numObj (fun o => lBufferObjSpec (cap o) Val) Bool Bool)
    (hA : A.SolvesOFBinaryConsensus) :
    n - 1 ≤ ∑ o : Fin numObj, cap o :=
  theorem68_heterogeneous_singleLoc_lb hn
    (detLBufferToMultiAssign cap Val Bool Bool A)
    (detLBufferToMultiAssign_solvesOFBinaryConsensus cap Val A hA)
    (detLBufferToMultiAssign_isSingleLoc cap Val Bool Bool A)

/-- **Theorem 6.8 (Uniform `ℓ`-Buffer Lower Bound):** For `n ≥ 2` and `ℓ ≥ 1`, any
obstruction-free binary consensus `DetAlgo` using `numObj` uniform `ℓ`-buffers uses at least
`ceilDiv (n - 1) ℓ` locations. -/
theorem theorem68_lbuffer_lower_bound {n ℓ numObj : ℕ} (hn : 2 ≤ n) (hℓ : 1 ≤ ℓ)
    {Val : Type} (A : DetAlgo n numObj (fun _ => lBufferObjSpec ℓ Val) Bool Bool)
    (hA : A.SolvesOFBinaryConsensus) :
    ceilDiv (n - 1) ℓ ≤ numObj := by
  have hsum := theorem68_heterogeneous_buffers_lb hn (fun _ => ℓ) A hA
  simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul] at hsum
  rw [ceilDiv_le_iff hℓ]
  simpa [Nat.mul_comm] using hsum

/-- History-bounded instruction set specification (`EllenGS16` Section 6.2): non-trivial
operations return responses independent of memory state and append to an `ℓ`-length log; trivial
operations leave memory unchanged and return a deterministic function of the last `ℓ` non-trivial
operations. -/
structure HistoryBoundedSpec (ℓ : ℕ) where
  -- Non-trivial operation type.
  NonTrivOp : Type
  -- Trivial (read-only) operation type.
  TrivOp : Type
  -- Response type for non-trivial operations (state-independent).
  NonTrivResp : Type
  -- Response type for trivial operations.
  TrivResp : Type
  -- Fixed response of each non-trivial operation regardless of history.
  nonTrivResp : NonTrivOp → NonTrivResp
  -- Response of each trivial operation from the padded `ℓ`-window of recent non-trivial ops.
  trivResp : TrivOp → List (Option NonTrivOp) → TrivResp

/-- Convert a `HistoryBoundedSpec ℓ` to an `ObjSpec` over `List NonTrivOp`. -/
def HistoryBoundedSpec.toObjSpec {ℓ : ℕ} (H : HistoryBoundedSpec ℓ) : ObjSpec where
  Dom := List H.NonTrivOp
  init := []
  Op := Sum H.TrivOp H.NonTrivOp
  Resp := Sum H.TrivResp H.NonTrivResp
  spec := fun old op =>
    match op with
    | .inl tOp => (old, .inl (H.trivResp tOp (lBufferView ℓ old)))
    | .inr nOp => (lBufferPush ℓ old nOp, .inr (H.nonTrivResp nOp))

/-- Inline `0`-BB simulation of `numObj` `HistoryBoundedSpec ℓ` objects by `numObj` `ℓ`-buffers. -/
def simHistoryBoundedByLBuffer {n numObj ℓ : ℕ} (H : Fin numObj → HistoryBoundedSpec ℓ)
    (A : DetAlgo n numObj (fun o => (H o).toObjSpec) Bool Bool) :
    DetAlgo n numObj (fun _ => lBufferObjSpec ℓ (Σ o : Fin numObj, (H o).NonTrivOp)) Bool Bool where
  State := A.State
  initState := A.initState
  decided := A.decided
  nextAct := fun p s =>
    match A.nextAct p s with
    | none => none
    | some ⟨o, .inl _⟩ => some ⟨o, .read⟩
    | some ⟨o, .inr nOp⟩ => some ⟨o, .write ⟨o, nOp⟩⟩
  stepLocal := A.stepLocal
  stepObj := fun p s o resp =>
    let projOpt : (Σ o' : Fin numObj, (H o').NonTrivOp) → Option (H o).NonTrivOp :=
      fun ⟨o', op⟩ => if h : o' = o then some (h ▸ op) else none
    match A.nextAct p s with
    | some ⟨o', .inl tOp⟩ =>
      if h : o' = o then
        A.stepObj p s o (.inl ((H o).trivResp (h ▸ tOp) (resp.map (fun opt => opt.bind projOpt))))
      else s
    | some ⟨o', .inr nOp⟩ =>
      if h : o' = o then
        A.stepObj p s o (.inr ((H o).nonTrivResp (h ▸ nOp)))
      else s
    | none => s
  stepLocal_decided_mono := A.stepLocal_decided_mono
  stepObj_decided_mono := fun p s o resp v hdec => by
    cases hact : A.nextAct p s with
    | none => exact hdec
    | some act =>
      rcases act with ⟨o', op⟩
      cases op with
      | inl tOp =>
        dsimp only
        by_cases h : o' = o
        · subst h; simp only [↓reduceDIte]; exact A.stepObj_decided_mono p s _ _ v hdec
        · simp [h, hdec]
      | inr nOp =>
        dsimp only
        by_cases h : o' = o
        · subst h; simp only [↓reduceDIte]; exact A.stepObj_decided_mono p s _ _ v hdec
        · simp [h, hdec]

private lemma lBufferView_map_bind {α β : Type} (ℓ : ℕ) (f : α → β) (g : β → Option α)
    (hgf : ∀ a, g (f a) = some a) (l : List α) :
    (lBufferView ℓ (l.map f)).map (fun opt => opt.bind g) = lBufferView ℓ l := by
  simp only [lBufferView, List.map_append, List.map_replicate, List.length_map,
    List.map_take, List.map_map]
  congr 1
  simp only [Function.comp_def, Option.bind_some, hgf]

private lemma simHistoryBounded_exec {n numObj ℓ : ℕ} (H : Fin numObj → HistoryBoundedSpec ℓ)
    (A : DetAlgo n numObj (fun o => (H o).toObjSpec) Bool Bool)
    (inp : Fin n → Bool) (α : List (Fin n)) :
    let S := simHistoryBoundedByLBuffer H A
    (S.exec (S.initConfig inp) α).procState = (A.exec (A.initConfig inp) α).procState ∧
    ∀ o, (S.exec (S.initConfig inp) α).objVal o =
      ((A.exec (A.initConfig inp) α).objVal o).map (fun op => ⟨o, op⟩) := by
  intro S
  have hgen : ∀ (CS : DetConfig S) (CA : DetConfig A),
      CS.procState = CA.procState →
      (∀ o, CS.objVal o = (CA.objVal o).map (fun op => ⟨o, op⟩)) →
      (S.exec CS α).procState = (A.exec CA α).procState ∧
      ∀ o, (S.exec CS α).objVal o = ((A.exec CA α).objVal o).map (fun op => ⟨o, op⟩) := by
    induction α with
    | nil => intro CS CA hp ho; exact ⟨hp, ho⟩
    | cons p α ih =>
      intro CS CA hp ho
      have hstep_p : (S.step CS p).procState = (A.step CA p).procState := by
        unfold DetAlgo.step
        dsimp only [S, simHistoryBoundedByLBuffer]
        rw [hp]
        cases hdec : A.decided (CA.procState p) with
        | some _ => exact hp
        | none =>
          dsimp only
          cases hact : A.nextAct p (CA.procState p) with
          | none => rfl
          | some act =>
            rcases act with ⟨o, op⟩
            cases op with
            | inl tOp =>
              dsimp only [lBufferObjSpec, HistoryBoundedSpec.toObjSpec]
              simp only [↓reduceDIte]
              congr 3
              have hview := lBufferView_map_bind ℓ (fun op : (H o).NonTrivOp => (⟨o, op⟩ : Σ x, (H x).NonTrivOp))
                (fun x => if h : x.fst = o then some (h ▸ x.snd) else none) (fun _ => by simp) (CA.objVal o)
              rw [ho o]
              exact congrArg ((H o).trivResp tOp) hview
            | inr nOp =>
              dsimp only [lBufferObjSpec, HistoryBoundedSpec.toObjSpec]
              simp only [↓reduceDIte]
      have hstep_o : ∀ o', (S.step CS p).objVal o' =
          ((A.step CA p).objVal o').map (fun op => ⟨o', op⟩) := by
        intro o'
        unfold DetAlgo.step
        dsimp only [S, simHistoryBoundedByLBuffer]
        rw [hp]
        cases hdec : A.decided (CA.procState p) with
        | some _ => exact ho o'
        | none =>
          dsimp only
          cases hact : A.nextAct p (CA.procState p) with
          | none => exact ho o'
          | some act =>
            rcases act with ⟨o, op⟩
            cases op with
            | inl tOp =>
              dsimp only [HistoryBoundedSpec.toObjSpec, lBufferObjSpec]
              by_cases hoo : o' = o
              · subst hoo; simp [ho o']
              · simp [hoo, ho o']
            | inr nOp =>
              dsimp only [lBufferObjSpec, HistoryBoundedSpec.toObjSpec]
              by_cases hoo : o' = o
              · subst hoo
                simp only [↓reduceDIte, lBufferPush]
                let ca' : List (H o').NonTrivOp := CA.objVal o'
                have ho' : CS.objVal o' = List.map (fun op => ⟨o', op⟩) ca' := ho o'
                have hap : CS.objVal o' ++ [⟨o', nOp⟩] =
                    (ca' ++ [nOp]).map (fun op => ⟨o', op⟩) := by
                  simp [ho']
                rw [hap, ← List.map_drop, List.length_map]
              · simp [hoo]; exact ho o'
      exact ih (S.step CS p) (A.step CA p) hstep_p hstep_o
  exact hgen (S.initConfig inp) (A.initConfig inp) rfl (fun _ => rfl)

/-- **Theorem 6.8 Extension (History-Bounded Instruction Sets):** Any `n`-process (`n ≥ 2`)
obstruction-free binary consensus algorithm over `numObj` `ℓ`-history-bounded objects (`ℓ ≥ 1`) uses
at least `ceilDiv (n - 1) ℓ` locations. -/
theorem theorem68_historyBounded_lb {n numObj ℓ : ℕ} (hn : 2 ≤ n) (hℓ : 1 ≤ ℓ)
    (H : Fin numObj → HistoryBoundedSpec ℓ)
    (A : DetAlgo n numObj (fun o => (H o).toObjSpec) Bool Bool)
    (hA : A.SolvesOFBinaryConsensus) :
    ceilDiv (n - 1) ℓ ≤ numObj := by
  let S := simHistoryBoundedByLBuffer H A
  have hS : S.SolvesOFBinaryConsensus :=
    { agreement := fun C hC p q u v hp hq => by
        rcases hC with ⟨inp, α, rfl⟩
        have heq := (simHistoryBounded_exec H A inp α).1
        change A.decided ((S.exec (S.initConfig inp) α).procState p) = some u at hp
        change A.decided ((S.exec (S.initConfig inp) α).procState q) = some v at hq
        rw [heq] at hp hq
        exact hA.agreement (A.exec (A.initConfig inp) α) ⟨inp, α, rfl⟩ p q u v hp hq
      validity := fun inp α p v hv => by
        have heq := (simHistoryBounded_exec H A inp α).1
        change A.decided ((S.exec (S.initConfig inp) α).procState p) = some v at hv
        rw [heq] at hv
        exact hA.validity inp α p v hv
      obstructionFree := fun C hC p => by
        rcases hC with ⟨inp, α, rfl⟩
        obtain ⟨t, ht⟩ := hA.obstructionFree (A.exec (A.initConfig inp) α) ⟨inp, α, rfl⟩ p
        refine ⟨t, ?_⟩
        have heq := (simHistoryBounded_exec H A inp (α ++ List.replicate t p)).1
        rw [S.exec_append, A.exec_append] at heq
        change (A.decided ((S.exec (S.exec (S.initConfig inp) α)
          (List.replicate t p)).procState p)).isSome = true
        rwa [heq] }
  exact theorem68_lbuffer_lower_bound hn hℓ S hS

end BufferLowerBound

section MultiAssignPackingBounds

/-! ## Section 7: Multi-Assignment Packing Lower Bounds

Formalizes Section 7 of Ellen, Gelashvili, and Shvartsman (`Theorem 7.5`), proving that any
`n`-process (`n ≥ 2`) obstruction-free binary consensus algorithm using `ℓ`-bounded buffers
(`ℓ ≥ 1`) with simultaneous multi-assignments requires at least `ceilDiv (n - 1) (2 * ℓ)`
locations, together with the repaired trail-minimization proof of `Lemma 7.1` (`[EllenGS16-E5]`),
its `4`-process `3`-location counterexample, and the `[EllenGS16-E4]` `⌈n/(2ℓ)⌉` refutation. -/

/-- Number of processes in `R` assigned to location `o` under `owner`. -/
def packingLoad {n numObj : ℕ} (R : Finset (Fin n)) (owner : Fin n → Fin numObj)
    (o : Fin numObj) : ℕ :=
  (R.filter (fun p => owner p = o)).card

/-- A `k`-packing of covered processes `R` under `owner`: every process in `R` covers its
assigned location and every location holds at most `k` assigned processes. -/
structure IsKPacking {n numObj : ℕ} {cap : Fin numObj → ℕ} {Val InVal OutVal : Type}
    (M : MultiAssignAlgo n numObj cap Val InVal OutVal) (C : MultiAssignConfig M)
    (R : Finset (Fin n)) (k : ℕ) (owner : Fin n → Fin numObj) : Prop where
  -- Every process in `R` covers its assigned location.
  covers : ∀ p ∈ R, MultiCovers M C p (owner p)
  -- Every location receives at most `k` assigned processes from `R`.
  load_le : ∀ o : Fin numObj, packingLoad R owner o ≤ k

/-- Directed reassignment chain in a covering assignment: `ps` lists the processes shifted and
`vs` lists the visited locations from `u` to `t`, where each `p ∈ ps` sits at `owner p = u'`
and also covers `v'`. -/
inductive PackingChain {n numObj : ℕ} {cap : Fin numObj → ℕ} {Val InVal OutVal : Type}
    (M : MultiAssignAlgo n numObj cap Val InVal OutVal) (C : MultiAssignConfig M)
    (R : Finset (Fin n)) (owner : Fin n → Fin numObj) :
    List (Fin n) → List (Fin numObj) → Fin numObj → Fin numObj → Prop
  | nil (r : Fin numObj) : PackingChain M C R owner [] [r] r r
  | cons {p : Fin n} {ps : List (Fin n)} {vs : List (Fin numObj)} {u v t : Fin numObj} :
      p ∈ R → owner p = u → MultiCovers M C p v →
      PackingChain M C R owner ps vs v t →
      PackingChain M C R owner (p :: ps) (u :: vs) u t

/-- Location `u` reaches location `t` along covered reassignment steps in `R`. -/
def PackingReach {n numObj : ℕ} {cap : Fin numObj → ℕ} {Val InVal OutVal : Type}
    (M : MultiAssignAlgo n numObj cap Val InVal OutVal) (C : MultiAssignConfig M)
    (R : Finset (Fin n)) (owner : Fin n → Fin numObj) (u t : Fin numObj) : Prop :=
  ∃ ps vs, PackingChain M C R owner ps vs u t

/-- Location `o` is fully `k`-packed under `(R, owner)` when no location with strictly fewer
than `k` assigned processes is reachable from `o`. -/
def FullyKPacked {n numObj : ℕ} {cap : Fin numObj → ℕ} {Val InVal OutVal : Type}
    (M : MultiAssignAlgo n numObj cap Val InVal OutVal) (C : MultiAssignConfig M)
    (R : Finset (Fin n)) (k : ℕ) (owner : Fin n → Fin numObj) (o : Fin numObj) : Prop :=
  ∀ u : Fin numObj, PackingReach M C R owner o u → k ≤ packingLoad R owner u

/-- Finite set of all fully `k`-packed locations under `(R, owner)`. -/
noncomputable def fullyPackedLocs {n numObj : ℕ} {cap : Fin numObj → ℕ} {Val InVal OutVal : Type}
    (M : MultiAssignAlgo n numObj cap Val InVal OutVal) (C : MultiAssignConfig M)
    (R : Finset (Fin n)) (k : ℕ) (owner : Fin n → Fin numObj) : Finset (Fin numObj) :=
  by classical exact Finset.univ.filter (fun o => FullyKPacked M C R k owner o)

/-- Reassign every process along a paired trail `(ps, vs)` to the next visited location. -/
def shiftPacking {n numObj : ℕ} (owner : Fin n → Fin numObj) :
    List (Fin n) → List (Fin numObj) → Fin n → Fin numObj
  | p :: ps, _ :: v :: vs =>
    fun q => if q = p then v else shiftPacking owner ps (v :: vs) q
  | _, _ => owner

private lemma packingChain_head_mem {n numObj : ℕ} {cap : Fin numObj → ℕ}
    {Val InVal OutVal : Type} (M : MultiAssignAlgo n numObj cap Val InVal OutVal)
    (C : MultiAssignConfig M) (R : Finset (Fin n)) (owner : Fin n → Fin numObj)
    {ps : List (Fin n)} {vs : List (Fin numObj)} {u t : Fin numObj}
    (hch : PackingChain M C R owner ps vs u t) : u ∈ vs := by
  cases hch with
  | nil => exact List.mem_singleton_self _
  | cons => exact List.mem_cons_self

private lemma packingChain_last_mem {n numObj : ℕ} {cap : Fin numObj → ℕ}
    {Val InVal OutVal : Type} (M : MultiAssignAlgo n numObj cap Val InVal OutVal)
    (C : MultiAssignConfig M) (R : Finset (Fin n)) (owner : Fin n → Fin numObj)
    {ps : List (Fin n)} {vs : List (Fin numObj)} {u t : Fin numObj}
    (hch : PackingChain M C R owner ps vs u t) : t ∈ vs := by
  induction hch with
  | nil => exact List.mem_singleton_self _
  | cons _ _ _ _ ih => exact List.mem_cons_of_mem _ ih

private lemma packingChain_suffix_of_mem {n numObj : ℕ} {cap : Fin numObj → ℕ}
    {Val InVal OutVal : Type} (M : MultiAssignAlgo n numObj cap Val InVal OutVal)
    (C : MultiAssignConfig M) (R : Finset (Fin n)) (owner : Fin n → Fin numObj)
    {ps : List (Fin n)} {vs : List (Fin numObj)} {u t x : Fin numObj}
    (hch : PackingChain M C R owner ps vs u t) (hx : x ∈ vs) :
    ∃ ps' vs', vs'.length ≤ vs.length ∧ PackingChain M C R owner ps' vs' x t ∧
      (vs.Nodup → vs'.Nodup) := by
  induction hch with
  | nil r => simp only [List.mem_singleton] at hx; subst hx; exact ⟨[], [x], le_rfl, PackingChain.nil x, id⟩
  | @cons p ps vs' u' _ _ hp hown hcov hch' ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨p :: ps, x :: vs', le_rfl, PackingChain.cons hp hown hcov hch', id⟩
    · obtain ⟨ps'', vs'', hlen, hch'', hnd⟩ := ih hx'
      exact ⟨ps'', vs'', Nat.le_trans hlen (Nat.le_succ _), hch'', fun hnod => hnd (List.nodup_cons.mp hnod).2⟩

private lemma packingChain_exists_nodup {n numObj : ℕ} {cap : Fin numObj → ℕ}
    {Val InVal OutVal : Type} (M : MultiAssignAlgo n numObj cap Val InVal OutVal)
    (C : MultiAssignConfig M) (R : Finset (Fin n)) (owner : Fin n → Fin numObj)
    {ps : List (Fin n)} {vs : List (Fin numObj)} {u t : Fin numObj}
    (hch : PackingChain M C R owner ps vs u t) :
    ∃ ps' vs', PackingChain M C R owner ps' vs' u t ∧ vs'.Nodup := by
  induction hch with
  | nil r => exact ⟨[], [r], PackingChain.nil r, List.nodup_singleton r⟩
  | @cons p _ _ u' _ _ hp hown hcov _ ih =>
    obtain ⟨ps₁, vs₁, hch₁, hnd₁⟩ := ih
    by_cases hu : u' ∈ vs₁
    · obtain ⟨ps₂, vs₂, _, hch₂, hnd₂⟩ := packingChain_suffix_of_mem M C R owner hch₁ hu
      exact ⟨ps₂, vs₂, hch₂, hnd₂ hnd₁⟩
    · exact ⟨p :: ps₁, u' :: vs₁, PackingChain.cons hp hown hcov hch₁, List.nodup_cons.mpr ⟨hu, hnd₁⟩⟩

private lemma mem_vs_of_mem_ps {n numObj : ℕ} {cap : Fin numObj → ℕ}
    {Val InVal OutVal : Type} (M : MultiAssignAlgo n numObj cap Val InVal OutVal)
    (C : MultiAssignConfig M) (R : Finset (Fin n)) (owner : Fin n → Fin numObj)
    {ps : List (Fin n)} {vs : List (Fin numObj)} {q t : Fin numObj} {p : Fin n}
    (hch : PackingChain M C R owner ps vs q t) (hp : p ∈ ps) : owner p ∈ vs := by
  induction hch with
  | nil => simp at hp
  | @cons p' _ _ _ _ _ _ hown _ _ ih =>
    rcases List.mem_cons.mp hp with rfl | hp'
    · rw [hown]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hp')

private lemma shiftPacking_eq_of_not_mem {n numObj : ℕ} (owner : Fin n → Fin numObj)
    {ps : List (Fin n)} {vs : List (Fin numObj)} {p : Fin n}
    (hp : p ∉ ps) : shiftPacking owner ps vs p = owner p := by
  induction ps generalizing vs with
  | nil => cases vs <;> rfl
  | cons p' ps' ih =>
    cases vs with
    | nil => rfl
    | cons _ vs_t => cases vs_t with
      | nil => rfl
      | cons v vs_tt =>
        have hne : p ≠ p' := fun h => hp (h ▸ List.mem_cons_self)
        change (if p = p' then v else shiftPacking owner ps' (v :: vs_tt) p) = owner p
        simp only [hne, ↓reduceIte]; exact ih (fun h => hp (List.mem_cons_of_mem _ h))

private lemma shiftPacking_covers {n numObj : ℕ} {cap : Fin numObj → ℕ}
    {Val InVal OutVal : Type} (M : MultiAssignAlgo n numObj cap Val InVal OutVal)
    (C : MultiAssignConfig M) (R : Finset (Fin n)) (owner : Fin n → Fin numObj)
    (hcov_all : ∀ q ∈ R, MultiCovers M C q (owner q))
    {ps : List (Fin n)} {vs : List (Fin numObj)} {u t : Fin numObj}
    (hch : PackingChain M C R owner ps vs u t) :
    ∀ q ∈ R, MultiCovers M C q (shiftPacking owner ps vs q) := by
  induction hch with
  | nil _ => exact hcov_all
  | @cons p _ _ _ v' _ _ _ hcov hch' ih =>
    cases hch' with
    | nil =>
      intro q hq; change MultiCovers M C q (if q = p then v' else owner q)
      by_cases hqp : q = p <;> [subst hqp; skip] <;> simp_all
    | @cons p₂ ps₂ vs₂ _ _ _ _ _ _ _ =>
      intro q hq
      change MultiCovers M C q (if q = p then v' else shiftPacking owner (p₂ :: ps₂) (v' :: vs₂) q)
      by_cases hqp : q = p
      · subst hqp; simp only [↓reduceIte]; exact hcov
      · simp only [hqp, ↓reduceIte]; exact ih q hq

private lemma shiftPacking_load_nodup {n numObj : ℕ} {cap : Fin numObj → ℕ}
    {Val InVal OutVal : Type} (M : MultiAssignAlgo n numObj cap Val InVal OutVal)
    (C : MultiAssignConfig M) (R : Finset (Fin n)) (owner : Fin n → Fin numObj)
    {ps : List (Fin n)} {vs : List (Fin numObj)} {u t : Fin numObj}
    (hch : PackingChain M C R owner ps vs u t) (hnd : vs.Nodup) :
    (u = t → ∀ o, packingLoad R (shiftPacking owner ps vs) o = packingLoad R owner o) ∧
    (u ≠ t →
      1 ≤ packingLoad R owner u ∧
      packingLoad R (shiftPacking owner ps vs) u + 1 = packingLoad R owner u ∧
      packingLoad R (shiftPacking owner ps vs) t = packingLoad R owner t + 1 ∧
      ∀ o, o ≠ u → o ≠ t →
        packingLoad R (shiftPacking owner ps vs) o = packingLoad R owner o) := by
  induction hch with
  | nil _ => exact ⟨fun _ _ => rfl, fun hne => False.elim (hne rfl)⟩
  | @cons p ps vs' u' v' t' hp hown _ hch' ih =>
    have hv_mem : v' ∈ vs' := packingChain_head_mem M C R owner hch'
    have ht_mem : t' ∈ vs' := packingChain_last_mem M C R owner hch'
    have hu_not_vs : u' ∉ vs' := (List.nodup_cons.mp hnd).1
    have hnd' : vs'.Nodup := (List.nodup_cons.mp hnd).2
    have huv : u' ≠ v' := fun h => hu_not_vs (h ▸ hv_mem)
    have hut : u' ≠ t' := fun h => hu_not_vs (h ▸ ht_mem)
    have hp_not_ps : p ∉ ps := fun h => hu_not_vs (hown ▸ mem_vs_of_mem_ps M C R owner hch' h)
    let owner₁ := shiftPacking owner ps vs'
    have hown₁_p : owner₁ p = u' := (shiftPacking_eq_of_not_mem owner hp_not_ps).trans hown
    have howner_eq : shiftPacking owner (p :: ps) (u' :: vs') =
        fun q => if q = p then v' else owner₁ q := by cases hch' <;> rfl
    have hp_in_u₁ : p ∈ R.filter (fun q => owner₁ q = u') := Finset.mem_filter.mpr ⟨hp, hown₁_p⟩
    have hp_not_v₁ : p ∉ R.filter (fun q => owner₁ q = v') := fun hmem =>
      huv (hown₁_p.symm.trans (Finset.mem_filter.mp hmem).2)
    have hload_u : packingLoad R (shiftPacking owner (p :: ps) (u' :: vs')) u' + 1 =
        packingLoad R owner₁ u' := by
      rw [howner_eq]; unfold packingLoad
      have hfu : R.filter (fun q => (if q = p then v' else owner₁ q) = u') =
          (R.filter (fun q => owner₁ q = u')).erase p := by
        ext q; simp only [Finset.mem_filter, Finset.mem_erase]
        by_cases hqp : q = p <;> simp [hqp, huv.symm]
      rw [hfu, Finset.card_erase_of_mem hp_in_u₁]
      exact Nat.sub_add_cancel (Finset.card_pos.mpr ⟨p, hp_in_u₁⟩)
    have hload_v : packingLoad R (shiftPacking owner (p :: ps) (u' :: vs')) v' =
        packingLoad R owner₁ v' + 1 := by
      rw [howner_eq]; unfold packingLoad
      have hfv : R.filter (fun q => (if q = p then v' else owner₁ q) = v') =
          insert p (R.filter (fun q => owner₁ q = v')) := by
        ext q; simp only [Finset.mem_filter, Finset.mem_insert]
        by_cases hqp : q = p <;> simp [hqp, hp]
      rw [hfv, Finset.card_insert_of_notMem hp_not_v₁]
    have hload_other : ∀ o, o ≠ u' → o ≠ v' →
        packingLoad R (shiftPacking owner (p :: ps) (u' :: vs')) o = packingLoad R owner₁ o := by
      intro o hou hov; rw [howner_eq]; unfold packingLoad; congr 1
      ext q; simp only [Finset.mem_filter]
      by_cases hqp : q = p <;> simp [hqp, hown₁_p, hov.symm, hou.symm]
    have ih' := ih hnd'
    refine ⟨fun h => False.elim (hut h), fun _ => ?_⟩
    by_cases hvt : v' = t'
    · have ih_eq := ih'.1 hvt
      exact ⟨by rw [← ih_eq u']; exact Finset.card_pos.mpr ⟨p, hp_in_u₁⟩,
        by rw [hload_u, ih_eq u'], by rw [← hvt, hload_v, ih_eq v'],
        fun o hou hot => (hload_other o hou (hvt ▸ hot)).trans (ih_eq o)⟩
    · obtain ⟨_, h1u, h1t, h1o⟩ := ih'.2 hvt
      refine ⟨by rw [← h1o u' huv hut]; exact Finset.card_pos.mpr ⟨p, hp_in_u₁⟩,
        by rw [hload_u, h1o u' huv hut],
        by rw [hload_other t' hut.symm (Ne.symm hvt), h1t], fun o hou hot => ?_⟩
      by_cases hov : o = v'
      · subst hov; rw [hload_v]; exact h1u
      · exact (hload_other o hou hov).trans (h1o o hov hot)

private def e5Algo : MultiAssignAlgo 4 3 (fun _ => 2) Unit Bool Bool where
  State := Unit
  initState := fun _ _ => ()
  decided := fun _ => none
  nextAct := fun p _ =>
    match p with
    | 0 => .multiWrite ![some (), none, some ()]
    | 1 => .multiWrite ![some (), none, none]
    | 2 => .multiWrite ![none, some (), some ()]
    | 3 => .multiWrite ![none, some (), some ()]
  stepState := fun _ s _ => s
  stepState_decided_mono := fun _ _ _ _ h => h

/-- **Erratum `[EllenGS16-E5]` Refutation:** An arbitrary edge-simple trail visiting `4`
processes across `3` locations (`0 -> 2 -> 1 -> 2`) revisits `r_t = 2` at `j = 2`, so shifting
its suffix `ps.drop 1` produces zero net load change at `r_2 = 2` (`1 = 1`), falsifying the
paper's `Lemma 7.1` claim for non-vertex-simple trails. -/
theorem erratum_E5_arbitrary_maximal_trail_refuted :
    ∃ (owner : Fin 4 → Fin 3) (ps : List (Fin 4)) (vs : List (Fin 3)),
      let C := e5Algo.initConfig (fun _ => false)
      PackingChain e5Algo C Finset.univ owner ps vs 0 2 ∧ ¬ vs.Nodup ∧
      (vs.drop 1).head? = some 2 ∧ (vs.drop 1).getLast? = some 2 ∧
      packingLoad Finset.univ (shiftPacking owner (ps.drop 1) (vs.drop 1)) 2 =
        packingLoad Finset.univ owner 2 := by
  let C := e5Algo.initConfig (fun _ => false)
  have hch : PackingChain e5Algo C Finset.univ ![0, 0, 2, 1] [0, 2, 3] [0, 2, 1, 2] 0 2 :=
    PackingChain.cons (Finset.mem_univ 0) rfl ⟨rfl, _, rfl, rfl⟩
      (PackingChain.cons (Finset.mem_univ 2) rfl ⟨rfl, _, rfl, rfl⟩
        (PackingChain.cons (Finset.mem_univ 3) rfl ⟨rfl, _, rfl, rfl⟩ (PackingChain.nil 2)))
  exact ⟨![0, 0, 2, 1], [0, 2, 3], [0, 2, 1, 2], hch, by decide, rfl, rfl, by decide⟩

/-- **Repaired Lemma 7.1 (`[EllenGS16-E5]`):** Along any vertex-simple (`Nodup`) reassignment
chain `PackingChain M C R owner ps vs r₁ r_t`, for every `j < ps.length`, shifting the suffix
`ps.drop j` produces a valid covering assignment whose load decreases by `1` at `r_j`, increases
by `1` at `r_t`, and is unchanged elsewhere; furthermore any reachable underfull target allows
inserting a fresh covered process `z ∉ R` while maintaining `IsKPacking`. -/
theorem lemma71_repaired_kpacking_shift {n numObj : ℕ} {cap : Fin numObj → ℕ}
    {Val InVal OutVal : Type} (M : MultiAssignAlgo n numObj cap Val InVal OutVal)
    (C : MultiAssignConfig M) (R : Finset (Fin n)) (k : ℕ) (owner : Fin n → Fin numObj)
    (hpack : IsKPacking M C R k owner) {ps : List (Fin n)} {vs : List (Fin numObj)}
    {r₁ r_t : Fin numObj} (hch : PackingChain M C R owner ps vs r₁ r_t) (hnd : vs.Nodup) :
    ∀ j < ps.length,
      ∃ r_j : Fin numObj,
        (vs.drop j).head? = some r_j ∧ r_j ≠ r_t ∧
        (∀ q ∈ R, MultiCovers M C q (shiftPacking owner (ps.drop j) (vs.drop j) q)) ∧
        packingLoad R (shiftPacking owner (ps.drop j) (vs.drop j)) r_j + 1 = packingLoad R owner r_j ∧
        packingLoad R (shiftPacking owner (ps.drop j) (vs.drop j)) r_t = packingLoad R owner r_t + 1 ∧
        (∀ o, o ≠ r_j → o ≠ r_t →
          packingLoad R (shiftPacking owner (ps.drop j) (vs.drop j)) o = packingLoad R owner o) := by
  intro j hj
  induction hch generalizing j with
  | nil => simp at hj
  | @cons p ps' vs' u' _ _ hp hown hcov hch' ih =>
    cases j with
    | zero =>
      have hut : u' ≠ _ := fun h => (List.nodup_cons.mp hnd).1 (h ▸ packingChain_last_mem M C R owner hch')
      have hfull := PackingChain.cons hp hown hcov hch'
      have hload := (shiftPacking_load_nodup M C R owner hfull hnd).2 hut
      exact ⟨u', rfl, hut, shiftPacking_covers M C R owner hpack.covers hfull,
        hload.2.1, hload.2.2.1, hload.2.2.2⟩
    | succ j' => exact ih (List.nodup_cons.mp hnd).2 j' (Nat.lt_of_succ_lt_succ hj)

/-- **Lemma 7.1 (Insertion Corollary):** Given a `k`-packing `(R, owner)`, a fresh process
`z ∉ R` covering `o_z`, and a reachable location `r_t` with `packingLoad R owner r_t < k`, there
is a reassigned `k`-packing for `insert z R`. -/
theorem lemma71_insert_to_kpacking {n numObj : ℕ} {cap : Fin numObj → ℕ}
    {Val InVal OutVal : Type} (M : MultiAssignAlgo n numObj cap Val InVal OutVal)
    (C : MultiAssignConfig M) {R : Finset (Fin n)} {k : ℕ} {owner : Fin n → Fin numObj}
    (hpack : IsKPacking M C R k owner) {z : Fin n} (hz : z ∉ R) {o_z r_t : Fin numObj}
    (hcz : MultiCovers M C z o_z) (hrt : packingLoad R owner r_t < k)
    (hreach : PackingReach M C R owner o_z r_t) :
    ∃ owner' : Fin n → Fin numObj, IsKPacking M C (insert z R) k owner' := by
  rcases hreach with ⟨ps0, vs0, hch0⟩
  obtain ⟨ps, vs, hch, hnd⟩ := packingChain_exists_nodup M C R owner hch0
  let base := shiftPacking owner ps vs
  let owner' : Fin n → Fin numObj := fun q => if q = z then o_z else base q
  have hcov_base : ∀ q ∈ R, MultiCovers M C q (base q) :=
    shiftPacking_covers M C R owner hpack.covers hch
  have hload_base := shiftPacking_load_nodup M C R owner hch hnd
  have hload_le_base : ∀ o : Fin numObj,
      packingLoad R base o + (if o = o_z then 1 else 0) ≤ k := by
    intro o
    by_cases heq : o_z = r_t
    · subst heq
      have hb := hload_base.1 rfl o
      by_cases hoo : o = o_z
      · subst hoo; simp only [↓reduceIte]; dsimp only [base]; rw [hb]; exact hrt
      · simp only [hoo, ↓reduceIte, Nat.add_zero]; dsimp only [base]; rw [hb]; exact hpack.load_le o
    · obtain ⟨_, hdrop, hinc, hother⟩ := hload_base.2 heq
      by_cases hoz : o = o_z
      · subst hoz; simp only [↓reduceIte]; have hle := hpack.load_le o; dsimp only [base]; omega
      · simp only [hoz, ↓reduceIte, Nat.add_zero]
        by_cases hot : o = r_t
        · subst hot; dsimp only [base]; omega
        · dsimp only [base]; rw [hother o hoz hot]; exact hpack.load_le o
  refine ⟨owner', ⟨fun q hq => ?_, fun o => ?_⟩⟩
  · rcases Finset.mem_insert.mp hq with rfl | hqR
    · simpa [owner'] using hcz
    · have hqz : q ≠ z := fun h => hz (h ▸ hqR)
      simpa [owner', hqz] using hcov_base q hqR
  · have hfilt : (insert z R).filter (fun q => owner' q = o) =
        (if o = o_z then insert z (R.filter (fun q => base q = o))
         else R.filter (fun q => base q = o)) := by
      ext q
      by_cases hoz : o = o_z
      · subst hoz
        simp only [↓reduceIte, Finset.mem_filter, Finset.mem_insert, owner']
        constructor
        · rintro ⟨rfl | hqR, hif⟩
          · exact Or.inl rfl
          · have hqz : q ≠ z := fun h => hz (h ▸ hqR)
            simp only [hqz, ↓reduceIte] at hif; exact Or.inr ⟨hqR, hif⟩
        · rintro (rfl | ⟨hqR, hb⟩)
          · exact ⟨Or.inl rfl, by simp⟩
          · have hqz : q ≠ z := fun h => hz (h ▸ hqR)
            exact ⟨Or.inr hqR, by simpa [hqz] using hb⟩
      · simp only [hoz, ↓reduceIte, Finset.mem_filter, Finset.mem_insert, owner']
        constructor
        · rintro ⟨rfl | hqR, hif⟩
          · simp at hif; exact False.elim (hoz hif.symm)
          · have hqz : q ≠ z := fun h => hz (h ▸ hqR)
            simp only [hqz, ↓reduceIte] at hif; exact ⟨hqR, hif⟩
        · rintro ⟨hqR, hb⟩
          have hqz : q ≠ z := fun h => hz (h ▸ hqR)
          exact ⟨Or.inr hqR, by simpa [hqz] using hb⟩
    unfold packingLoad
    rw [hfilt]
    by_cases hoz : o = o_z
    · subst hoz
      have hz_nf : z ∉ R.filter (fun q => base q = o) := fun h => hz (Finset.mem_filter.mp h).1
      simp only [↓reduceIte, Finset.card_insert_of_notMem hz_nf]
      simpa [packingLoad] using hload_le_base o
    · simp only [hoz, ↓reduceIte]
      simpa [packingLoad, hoz] using hload_le_base o

private lemma mem_fullyPackedLocs {n numObj : ℕ} {cap : Fin numObj → ℕ}
    {Val InVal OutVal : Type} (M : MultiAssignAlgo n numObj cap Val InVal OutVal)
    (C : MultiAssignConfig M) (R : Finset (Fin n)) (k : ℕ) (owner : Fin n → Fin numObj)
    {o : Fin numObj} :
    o ∈ fullyPackedLocs M C R k owner ↔ FullyKPacked M C R k owner o := by
  unfold fullyPackedLocs; simp

/-- **Lemma 7.2 (Closedness of Fully Packed Locations):** Any process in `R` assigned inside
`L = fullyPackedLocs M C R k owner` covers only locations inside `L`. -/
theorem lemma72_fully_packed_only_in_L {n numObj : ℕ} {cap : Fin numObj → ℕ}
    {Val InVal OutVal : Type} (M : MultiAssignAlgo n numObj cap Val InVal OutVal)
    (C : MultiAssignConfig M) (R : Finset (Fin n)) (k : ℕ) (owner : Fin n → Fin numObj)
    (hpack : IsKPacking M C R k owner) :
    let L := fullyPackedLocs M C R k owner
    ∀ p ∈ R, owner p ∈ L → ∀ o ∉ L, multiWriteOf M C p o = none := by
  intro L p hp hoL o ho_notL
  have hfp : FullyKPacked M C R k owner (owner p) := (mem_fullyPackedLocs M C R k owner).mp hoL
  cases hval : multiWriteOf M C p o with
  | none => rfl
  | some _ =>
    exfalso; apply ho_notL; rw [mem_fullyPackedLocs]
    intro u ⟨ps, vs, hch⟩
    apply hfp u
    have hcov : MultiCovers M C p o :=
      (multiCovers_iff_multiWriteOf M C p o).mpr ⟨(hpack.covers p hp).1, by simp [hval]⟩
    exact ⟨p :: ps, owner p :: vs, PackingChain.cons hp rfl hcov hch⟩

private lemma fullyPackedLocs_load_eq {n numObj : ℕ} {cap : Fin numObj → ℕ}
    {Val InVal OutVal : Type} (M : MultiAssignAlgo n numObj cap Val InVal OutVal)
    (C : MultiAssignConfig M) (R : Finset (Fin n)) (k : ℕ) (owner : Fin n → Fin numObj)
    (hpack : IsKPacking M C R k owner) {o : Fin numObj}
    (ho : o ∈ fullyPackedLocs M C R k owner) :
    packingLoad R owner o = k :=
  le_antisymm (hpack.load_le o)
    (((mem_fullyPackedLocs M C R k owner).mp ho) o ⟨[], [o], PackingChain.nil o⟩)

private lemma partition_fully_packed_halves {n numObj ℓ : ℕ}
    {Val InVal OutVal : Type} (M : MultiAssignAlgo n numObj (fun _ => ℓ) Val InVal OutVal)
    (C : MultiAssignConfig M) (R : Finset (Fin n)) (owner : Fin n → Fin numObj)
    (hpack : IsKPacking M C R (2 * ℓ) owner) :
    let L := fullyPackedLocs M C R (2 * ℓ) owner
    ∃ R₁ R₂ : Finset (Fin n),
      R₁ ⊆ R ∧ R₂ ⊆ R ∧ Disjoint R₁ R₂ ∧
      (∀ p ∈ R₁, (∃ o, MultiCovers M C p o) ∧ ∀ o ∉ L, multiWriteOf M C p o = none) ∧
      (∀ p ∈ R₂, (∃ o, MultiCovers M C p o) ∧ ∀ o ∉ L, multiWriteOf M C p o = none) ∧
      (∀ o ∈ L, ℓ ≤ (R₁.filter (fun p => (multiWriteOf M C p o).isSome)).card) ∧
      (∀ o ∈ L, ℓ ≤ (R₂.filter (fun p => (multiWriteOf M C p o).isSome)).card) := by
  classical
  intro L
  let fib : Fin numObj → Finset (Fin n) := fun o => R.filter (fun p => owner p = o)
  let half1 : Fin numObj → Finset (Fin n) := fun o => ((fib o).toList.take ℓ).toFinset
  let half2 : Fin numObj → Finset (Fin n) := fun o => fib o \ half1 o
  let R₁ := L.biUnion half1
  let R₂ := L.biUnion half2
  have hh1_sub : ∀ o, half1 o ⊆ fib o := fun o p hp =>
    Finset.mem_toList.mp (List.mem_of_mem_take (List.mem_toFinset.mp hp))
  have hh2_sub : ∀ o, half2 o ⊆ fib o := fun _ => Finset.sdiff_subset
  have hcard1 : ∀ o ∈ L, (half1 o).card = ℓ := fun o hoL => by
    have hnd : ((fib o).toList.take ℓ).Nodup := (Finset.nodup_toList (fib o)).take
    have hlen : (fib o).toList.length = 2 * ℓ := by
      rw [Finset.length_toList]; exact fullyPackedLocs_load_eq M C R (2 * ℓ) owner hpack hoL
    have hℓ_le : ℓ ≤ (fib o).toList.length := by rw [hlen]; omega
    rw [List.toFinset_card_of_nodup hnd, List.length_take_of_le hℓ_le]
  have hcard2 : ∀ o ∈ L, (half2 o).card = ℓ := fun o hoL => by
    have hload : (fib o).card = 2 * ℓ := fullyPackedLocs_load_eq M C R (2 * ℓ) owner hpack hoL
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hh1_sub o), hcard1 o hoL, hload]; omega
  have hh_props : ∀ (half : Fin numObj → Finset (Fin n)), (∀ o, half o ⊆ fib o) →
      (∀ o ∈ L, (half o).card = ℓ) →
      (L.biUnion half ⊆ R) ∧
      (∀ p ∈ L.biUnion half, (∃ o, MultiCovers M C p o) ∧ ∀ o ∉ L, multiWriteOf M C p o = none) ∧
      (∀ o ∈ L, ℓ ≤ ((L.biUnion half).filter (fun p => (multiWriteOf M C p o).isSome)).card) :=
    fun half hh_sub hh_card =>
    ⟨fun p hp => by obtain ⟨o, _, hpo⟩ := Finset.mem_biUnion.mp hp; exact (Finset.mem_filter.mp (hh_sub o hpo)).1,
     fun p hp => by
       obtain ⟨o, hoL, hpo⟩ := Finset.mem_biUnion.mp hp
       have hpf := Finset.mem_filter.mp (hh_sub o hpo)
       exact ⟨⟨owner p, hpack.covers p hpf.1⟩,
         lemma72_fully_packed_only_in_L M C R (2 * ℓ) owner hpack p hpf.1 (hpf.2.symm ▸ hoL)⟩,
     fun o hoL => calc ℓ = (half o).card := (hh_card o hoL).symm
       _ ≤ ((L.biUnion half).filter (fun p => (multiWriteOf M C p o).isSome)).card :=
         Finset.card_le_card fun p hp => by
           have hpf := Finset.mem_filter.mp (hh_sub o hp)
           exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨o, hoL, hp⟩,
             ((multiCovers_iff_multiWriteOf M C p o).mp (hpf.2 ▸ hpack.covers p hpf.1)).2⟩⟩
  have hp1 := hh_props half1 hh1_sub hcard1
  have hp2 := hh_props half2 hh2_sub hcard2
  exact ⟨R₁, R₂, hp1.1, hp2.1,
    Finset.disjoint_left.mpr fun p hp1' hp2' => by
      obtain ⟨o₁, _, ho₁⟩ := Finset.mem_biUnion.mp hp1'
      obtain ⟨o₂, _, ho₂⟩ := Finset.mem_biUnion.mp hp2'
      have hoeq : o₁ = o₂ :=
        (Finset.mem_filter.mp (hh1_sub o₁ ho₁)).2.symm.trans (Finset.mem_filter.mp (hh2_sub o₂ ho₂)).2
      subst hoeq; exact (Finset.mem_sdiff.mp ho₂).2 ho₁,
    hp1.2.1, hp2.2.1, hp1.2.2, hp2.2.2⟩

private lemma multiAssign_exec_bufVal_eq_of_noOut {n numObj : ℕ} {cap : Fin numObj → ℕ}
    {Val InVal OutVal : Type} (M : MultiAssignAlgo n numObj cap Val InVal OutVal)
    (C : MultiAssignConfig M) (S : Finset (Fin n)) (β : List (Fin n))
    (f : Fin n → Fin numObj → Option Val) (hβ : IsBlockList S β)
    (hblk : MultiBlockWrites M C S f) (L : Finset (Fin numObj))
    (hnoOut : ∀ p ∈ S, ∀ o ∉ L, f p o = none) {o : Fin numObj} (ho : o ∉ L) :
    (M.exec C β).bufVal o = C.bufVal o := by
  have hbm := (multiAssign_exec_blockMultiWrite M C S β f hβ hblk).2.2 o
  rw [hbm]
  have hnil : β.filterMap (fun p => f p o) = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro p hp
    exact hnoOut p ((hβ.mem_iff p).mp hp) o ho
  rw [hnil]; rfl

private lemma multiAssign_commute_multiWrite_after_block {n numObj : ℕ} {cap : Fin numObj → ℕ}
    {Val InVal OutVal : Type} (M : MultiAssignAlgo n numObj cap Val InVal OutVal)
    {C : MultiAssignConfig M} (hC : M.Reachable C)
    (R₁ R₂ : Finset (Fin n)) (hdisj : Disjoint R₁ R₂) {q : Fin n} (hq₁ : q ∉ R₁) (hq₂ : q ∉ R₂)
    {w : Fin numObj → Option Val}
    (hq_dec : M.decided (C.procState q) = none)
    (hq_act : M.nextAct q (C.procState q) = .multiWrite w)
    (β₁ β₂ : List (Fin n)) (hβ₁ : IsBlockList R₁ β₁) (hβ₂ : IsBlockList R₂ β₂)
    (hblk₁ : MultiBlockWrites M C R₁ (multiWriteOf M C))
    (hblk₂ : MultiBlockWrites M C R₂ (multiWriteOf M C))
    (L : Finset (Fin numObj))
    (hinL₁ : ∀ p ∈ R₁, ∀ o ∉ L, multiWriteOf M C p o = none)
    (hinL₂ : ∀ p ∈ R₂, ∀ o ∉ L, multiWriteOf M C p o = none)
    (hcap₂ : ∀ o ∈ L, cap o ≤ (R₂.filter (fun p => (multiWriteOf M C p o).isSome)).card) :
    M.exec (M.step C q) (β₁ ++ β₂) = M.exec (M.step (M.exec C β₁) q) β₂ := by
  rw [M.exec_append]
  let C_step := M.step C q
  let C_mid₁ := M.exec C_step β₁
  let C_β₁ := M.exec C β₁
  let C_mid₂ := M.step C_β₁ q
  have hC_step_reach : M.Reachable C_step := multiAssign_reachable_exec hC [q]
  have hC_β₁_reach : M.Reachable C_β₁ := multiAssign_reachable_exec hC β₁
  have hC_mid₁_reach : M.Reachable C_mid₁ := multiAssign_reachable_exec hC_step_reach β₁
  have hC_mid₂_reach : M.Reachable C_mid₂ := multiAssign_reachable_exec hC_β₁_reach [q]
  have hq_not_β₁ : q ∉ β₁ := fun h => hq₁ ((hβ₁.mem_iff q).mp h)
  have hCβ₁_q : C_β₁.procState q = C.procState q :=
    multiAssign_exec_procState_of_not_mem M C β₁ hq_not_β₁
  have hstep_other : ∀ r, r ≠ q → C_step.procState r = C.procState r := fun r hr =>
    multiAssign_exec_procState_of_not_mem M C [q] (by simpa using hr)
  have hstep₂_other : ∀ r, r ≠ q → C_mid₂.procState r = C_β₁.procState r := fun r hr =>
    multiAssign_exec_procState_of_not_mem M C_β₁ [q] (by simpa using hr)
  have hblk₁_step : MultiBlockWrites M C_step R₁ (multiWriteOf M C) := fun p hp => by
    have hpq : p ≠ q := fun h => hq₁ (h ▸ hp)
    rw [hstep_other p hpq]
    exact hblk₁ p hp
  have hproc_mid : ∀ p : Fin n, C_mid₁.procState p = C_mid₂.procState p := by
    intro p
    by_cases hpq : p = q
    · subst hpq
      rw [multiAssign_exec_procState_of_not_mem M C_step β₁ hq_not_β₁]
      dsimp only [C_step, C_mid₂]; unfold MultiAssignAlgo.step
      rw [hCβ₁_q, hq_dec, hq_act]; dsimp only; simp only [Function.update_self]
    · rw [hstep₂_other p hpq]
      by_cases hp1 : p ∈ R₁
      · rw [(multiAssign_exec_blockMultiWrite M C_step R₁ β₁ (multiWriteOf M C)
              hβ₁ hblk₁_step).2.1 p hp1,
            (multiAssign_exec_blockMultiWrite M C R₁ β₁ (multiWriteOf M C)
              hβ₁ hblk₁).2.1 p hp1, hstep_other p hpq]
      · have hp_nβ₁ : p ∉ β₁ := fun h => hp1 ((hβ₁.mem_iff p).mp h)
        rw [multiAssign_exec_procState_of_not_mem M C_step β₁ hp_nβ₁,
            multiAssign_exec_procState_of_not_mem M C β₁ hp_nβ₁, hstep_other p hpq]
  have hbuf_mid_out : ∀ o ∉ L, C_mid₁.bufVal o = C_mid₂.bufVal o := fun o hoL => by
    rw [multiAssign_exec_bufVal_eq_of_noOut M C_step R₁ β₁ (multiWriteOf M C) hβ₁ hblk₁_step L hinL₁ hoL]
    have hβ₁_out := multiAssign_exec_bufVal_eq_of_noOut M C R₁ β₁ (multiWriteOf M C) hβ₁ hblk₁ L hinL₁ hoL
    dsimp only [C_step, C_mid₂]; unfold MultiAssignAlgo.step
    rw [hCβ₁_q, hq_dec, hq_act]; dsimp only; rw [hβ₁_out]
  have hblk₂_mid₁ : MultiBlockWrites M C_mid₁ R₂ (multiWriteOf M C) := fun p hp => by
    have hp1 : p ∉ R₁ := Finset.disjoint_right.mp hdisj hp
    have hp_not_β₁ : p ∉ β₁ := fun h => hp1 ((hβ₁.mem_iff p).mp h)
    have hpq : p ≠ q := fun h => hq₂ (h ▸ hp)
    have hst : C_mid₁.procState p = C.procState p := by
      rw [multiAssign_exec_procState_of_not_mem M C_step β₁ hp_not_β₁, hstep_other p hpq]
    rw [hst]
    exact hblk₂ p hp
  have hblk₂_mid₂ : MultiBlockWrites M C_mid₂ R₂ (multiWriteOf M C) := fun p hp => by
    rw [← hproc_mid p]; exact hblk₂_mid₁ p hp
  have hbuf_fin : (M.exec C_mid₁ β₂).bufVal = (M.exec C_mid₂ β₂).bufVal :=
    blockMultiWrite_eq_bufVal M hC_mid₁_reach hC_mid₂_reach R₂ β₂ (multiWriteOf M C) hβ₂
      hblk₂_mid₁ (fun p _ => hproc_mid p) L hinL₂ hcap₂ hbuf_mid_out
  have hproc_fin : (M.exec C_mid₁ β₂).procState = (M.exec C_mid₂ β₂).procState := by
    funext p
    by_cases hp2 : p ∈ R₂
    · have h1 := (multiAssign_exec_blockMultiWrite M C_mid₁ R₂ β₂ (multiWriteOf M C)
        hβ₂ hblk₂_mid₁).2.1 p hp2
      have h2 := (multiAssign_exec_blockMultiWrite M C_mid₂ R₂ β₂ (multiWriteOf M C)
        hβ₂ hblk₂_mid₂).2.1 p hp2
      rw [h1, h2, hproc_mid p]
    · have hp_not_β₂ : p ∉ β₂ := fun h => hp2 ((hβ₂.mem_iff p).mp h)
      rw [multiAssign_exec_procState_of_not_mem M C_mid₁ β₂ hp_not_β₂,
          multiAssign_exec_procState_of_not_mem M C_mid₂ β₂ hp_not_β₂, hproc_mid p]
  cases hL_cfg : M.exec C_mid₁ β₂ with
  | mk _ _ =>
    cases hR_cfg : M.exec C_mid₂ β₂ with
    | mk _ _ =>
      simp only [hL_cfg, hR_cfg] at hproc_fin hbuf_fin
      subst hproc_fin hbuf_fin
      rfl

private lemma exists_last_true_lt (t : ℕ) (P : ℕ → Prop) (h0 : P 0) (ht : ¬ P t) :
    ∃ i < t, P i ∧ ¬ P (i + 1) := by
  induction t with
  | zero => exact False.elim (ht h0)
  | succ m ih =>
    by_cases hm : P m
    · exact ⟨m, Nat.lt_succ_self m, hm, ht⟩
    · obtain ⟨i, hi, hPi, hPni⟩ := ih hm
      exact ⟨i, Nat.lt_trans hi (Nat.lt_succ_self m), hPi, hPni⟩

/-- **Lemma 7.3 (Multi-Assign Block Extension):** Given a bivalent `Q` (`|Q| ≥ 2`), disjoint
`R` (`Disjoint R Q`), fully packed `L`, and two disjoint `ℓ`-blocks `R₁, R₂ ⊆ R` covering `L`
with zero writes outside `L`, there exists a `Q`-only prefix `ξ` such that `M.exec (M.exec C ξ) β₁`
is `(R ∪ Q)`-bivalent and some `q ∈ Q` covers a location outside `L` at `M.exec C ξ`. -/
theorem lemma73_multiAssign_block_extend {n numObj ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {Val : Type} (M : MultiAssignAlgo n numObj (fun _ => ℓ) Val Bool Bool)
    (hM : M.SolvesOFBinaryConsensus) {C : MultiAssignConfig M} (hC : M.Reachable C)
    {Q R : Finset (Fin n)} (hQ2 : 2 ≤ Q.card) (hRQ : Disjoint R Q)
    (hbivQ : SysBivalent (multiAssignToAbstract M hM) Q C)
    (L : Finset (Fin numObj)) (R₁ R₂ : Finset (Fin n)) (β₁ β₂ : List (Fin n))
    (hR₁_sub : R₁ ⊆ R) (hR₂_sub : R₂ ⊆ R) (hdisj₁₂ : Disjoint R₁ R₂)
    (hR₁_cov : ∀ p ∈ R₁, ∃ o, MultiCovers M C p o)
    (hR₂_cov : ∀ p ∈ R₂, ∃ o, MultiCovers M C p o)
    (hR₁_inL : ∀ p ∈ R₁, ∀ o ∉ L, multiWriteOf M C p o = none)
    (hR₂_inL : ∀ p ∈ R₂, ∀ o ∉ L, multiWriteOf M C p o = none)
    (hR₁_cap : ∀ o ∈ L, ℓ ≤ (R₁.filter (fun p => (multiWriteOf M C p o).isSome)).card)
    (hR₂_cap : ∀ o ∈ L, ℓ ≤ (R₂.filter (fun p => (multiWriteOf M C p o).isSome)).card)
    (hβ₁ : IsBlockList R₁ β₁) (hβ₂ : IsBlockList R₂ β₂) :
    ∃ ξ : List (Fin n),
      ScheduleOnly Q ξ ∧
      SysBivalent (multiAssignToAbstract M hM) (R ∪ Q) (M.exec (M.exec C ξ) β₁) ∧
      ∃ q ∈ Q, ∃ o ∉ L, MultiCovers M (M.exec C ξ) q o := by
  classical
  obtain ⟨γ, hγQ, q₀, hq₀, q₁, hq₁, hqne, ht₀, ht₁⟩ :=
    abstract_lemma66_solo_deciding_pair (multiAssignToAbstract M hM) hQ2 hC hbivQ
  simp only [multiAssignToAbstract_exec] at ht₀ ht₁
  rcases ht₀ with ⟨t₀, ht₀⟩
  rcases ht₁ with ⟨t₁, ht₁⟩
  let C_γ := M.exec C γ
  have hC_γ_reach : M.Reachable C_γ := multiAssign_reachable_exec hC γ
  by_cases hL_empty : L = ∅
  · subst hL_empty
    have hR₁_empty : R₁ = ∅ := Finset.eq_empty_of_forall_notMem fun p hp => by
      obtain ⟨o, hco⟩ := hR₁_cov p hp
      have hmwo := ((multiCovers_iff_multiWriteOf M C p o).mp hco).2
      rw [hR₁_inL p hp o (Finset.notMem_empty o)] at hmwo; simp at hmwo
    have hβ₁_nil : β₁ = [] := by
      cases hβ₁_eq : β₁ with
      | nil => rfl
      | cons p _ => exact False.elim (Finset.notMem_empty p
          (hR₁_empty ▸ (hβ₁.mem_iff p).mp (hβ₁_eq ▸ List.mem_cons_self)))
    have hexists_w : ∃ k < t₀, ∃ o ∉ (∅ : Finset (Fin numObj)),
        MultiCovers M (M.exec C_γ (List.replicate k q₀)) q₀ o := by
      by_contra hnone; push Not at hnone
      have hbuf : (M.exec C_γ (List.replicate t₀ q₀)).bufVal = C_γ.bufVal := funext fun o =>
        no_write_outside_exec M ∅ t₀ (fun k hk o' _ => hnone k hk o' (Finset.notMem_empty o'))
          o (Finset.notMem_empty o)
      have hp1 : (M.exec C_γ (List.replicate t₀ q₀)).procState q₁ = C_γ.procState q₁ :=
        multiAssign_exec_procState_of_not_mem M C_γ (List.replicate t₀ q₀)
          (fun h => hqne.symm (List.mem_replicate.mp h).2)
      obtain ⟨s, hs⟩ := (solo_decides_eq_of_indist M hp1.symm hbuf.symm true).mp ⟨t₁, ht₁⟩
      have hq₀_after : M.decided ((M.exec (M.exec C_γ (List.replicate t₀ q₀))
          (List.replicate s q₁)).procState q₀) = some false := by
        rw [multiAssign_exec_procState_of_not_mem M _ (List.replicate s q₁)
          (fun h => hqne (List.mem_replicate.mp h).2)]; exact ht₀
      cases hM.agreement _ (multiAssign_reachable_exec
        (multiAssign_reachable_exec hC_γ_reach _) _) q₀ q₁ false true hq₀_after hs
    let k_min := Nat.find hexists_w; have hk_spec := Nat.find_spec hexists_w
    have hk_min : ∀ m < k_min, ∀ o ∉ (∅ : Finset (Fin numObj)),
        ¬ MultiCovers M (M.exec C_γ (List.replicate m q₀)) q₀ o := fun m hm => by
      by_contra hbad; push Not at hbad; exact Nat.find_min hexists_w hm ⟨lt_trans hm hk_spec.1, hbad⟩
    let ξ := γ ++ List.replicate k_min q₀
    have hξQ : ScheduleOnly Q ξ := (scheduleOnly_append Q _ _).2 ⟨hγQ, fun r hr => by
      rw [(List.mem_replicate.mp hr).2]; exact hq₀⟩
    have hbuf_k : (M.exec C ξ).bufVal = C_γ.bufVal := funext fun o => by
      dsimp only [ξ]; rw [M.exec_append]; exact no_write_outside_exec M ∅ k_min hk_min o (Finset.notMem_empty o)
    have hq₁_k : (M.exec C ξ).procState q₁ = C_γ.procState q₁ := by
      dsimp only [ξ]; rw [M.exec_append]
      exact multiAssign_exec_procState_of_not_mem M C_γ _ (fun h => hqne.symm (List.mem_replicate.mp h).2)
    have hbivQ_k : SysBivalent (multiAssignToAbstract M hM) Q (M.exec (M.exec C ξ) β₁) := by
      rw [hβ₁_nil]; dsimp only [MultiAssignAlgo.exec]
      refine ⟨⟨List.replicate (t₀ - k_min) q₀, fun r hr => by rw [(List.mem_replicate.mp hr).2]; exact hq₀,
          q₀, hq₀, ?_⟩, ?_⟩
      · rw [multiAssignToAbstract_exec]; dsimp only [multiAssignToAbstract, ξ]
        rw [M.exec_append, ← M.exec_append (M.exec C γ), ← List.replicate_add,
            Nat.add_sub_of_le (Nat.le_of_lt hk_spec.1)]
        exact ht₀
      · obtain ⟨s₁, hs₁⟩ := (solo_decides_eq_of_indist M hq₁_k.symm hbuf_k.symm true).mp ⟨t₁, ht₁⟩
        exact ⟨List.replicate s₁ q₁, fun r hr => by rw [(List.mem_replicate.mp hr).2]; exact hq₁,
          q₁, hq₁, by rw [multiAssignToAbstract_exec]; exact hs₁⟩
    exact ⟨ξ, hξQ, sysBivalent_mono (multiAssignToAbstract M hM) Finset.subset_union_right hbivQ_k,
      q₀, hq₀, by dsimp only [ξ]; rw [M.exec_append]; exact hk_spec.2⟩
  · obtain ⟨o₀, ho₀L⟩ := Finset.nonempty_iff_ne_empty.mpr hL_empty
    obtain ⟨r₀, hr₀_f⟩ := Finset.card_pos.mp (lt_of_lt_of_le hℓ (hR₁_cap o₀ ho₀L))
    have hr₀_R₁ : r₀ ∈ R₁ := (Finset.mem_filter.mp hr₀_f).1
    have hr₀_R : r₀ ∈ R := hR₁_sub hr₀_R₁
    have hr₀_nQ : r₀ ∉ Q := Finset.disjoint_left.mp hRQ hr₀_R
    have hblk₁_C := multiBlockWrites_of_covers M C R₁ hR₁_cov
    have hblk₂_C := multiBlockWrites_of_covers M C R₂ hR₂_cov
    have hblk₁_γ : MultiBlockWrites M C_γ R₁ (multiWriteOf M C) := fun p hp => by
      rw [multiAssign_exec_procState_of_not_mem M C γ (fun h =>
        Finset.disjoint_left.mp hRQ (hR₁_sub hp) (hγQ p h))]; exact hblk₁_C p hp
    have hblk₂_γ : MultiBlockWrites M C_γ R₂ (multiWriteOf M C) := fun p hp => by
      rw [multiAssign_exec_procState_of_not_mem M C γ (fun h =>
        Finset.disjoint_left.mp hRQ (hR₂_sub hp) (hγQ p h))]; exact hblk₂_C p hp
    obtain ⟨t_base, ht_base⟩ := hM.obstructionFree _
      (multiAssign_reachable_exec hC_γ_reach (β₁ ++ β₂)) r₀
    obtain ⟨v_base, hv_base⟩ := Option.isSome_iff_exists.mp ht_base
    let q_opp : Fin n := if v_base then q₀ else q₁
    let v_opp : Bool := !v_base
    let t_opp : ℕ := if v_base then t₀ else t₁
    have hq_opp_Q : q_opp ∈ Q := by cases hv : v_base <;> simp [q_opp, hv, hq₀, hq₁]
    have hq_opp_dec : M.decided ((M.exec C_γ (List.replicate t_opp q_opp)).procState q_opp) =
        some v_opp := by
      cases hv : v_base <;> simp only [q_opp, v_opp, t_opp, hv, Bool.not_false, Bool.not_true,
        ↓reduceIte]
      · exact ht₁
      · exact ht₀
    let P_solo : ℕ → Prop := fun i => ∃ s : ℕ,
      M.decided ((M.exec (M.exec (M.exec C_γ (List.replicate i q_opp)) (β₁ ++ β₂))
        (List.replicate s r₀)).procState r₀) = some v_base
    have hP0 : P_solo 0 := ⟨t_base, by simpa using hv_base⟩
    have hPt : ¬ P_solo t_opp := by
      rintro ⟨s, hs⟩
      let C_end := M.exec (M.exec (M.exec C_γ (List.replicate t_opp q_opp)) (β₁ ++ β₂))
        (List.replicate s r₀)
      have hq_not_β : q_opp ∉ β₁ ++ β₂ := fun h => by
        rcases List.mem_append.mp h with h1 | h2
        · exact Finset.disjoint_left.mp hRQ (hR₁_sub ((hβ₁.mem_iff q_opp).mp h1)) hq_opp_Q
        · exact Finset.disjoint_left.mp hRQ (hR₂_sub ((hβ₂.mem_iff q_opp).mp h2)) hq_opp_Q
      have hq_end : M.decided (C_end.procState q_opp) = some v_opp := by
        dsimp only [C_end]
        rw [multiAssign_exec_procState_of_not_mem M _ (List.replicate s r₀)
            (fun h => hr₀_nQ ((List.mem_replicate.mp h).2 ▸ hq_opp_Q)),
          multiAssign_exec_procState_of_not_mem M _ (β₁ ++ β₂) hq_not_β]
        exact hq_opp_dec
      have hag := hM.agreement C_end (multiAssign_reachable_exec
        (multiAssign_reachable_exec (multiAssign_reachable_exec hC_γ_reach _) _) _)
        q_opp r₀ v_opp v_base hq_end hs
      have hne : v_opp ≠ v_base := by cases v_base <;> decide
      exact hne hag
    obtain ⟨i_last, _, hi_true, hi_false⟩ := exists_last_true_lt t_opp P_solo hP0 hPt
    let D_i := M.exec C_γ (List.replicate i_last q_opp)
    let D_next := M.step D_i q_opp
    have hD_i_reach : M.Reachable D_i := multiAssign_reachable_exec hC_γ_reach _
    have hD_next_eq : D_next = M.exec C_γ (List.replicate (i_last + 1) q_opp) := by
      dsimp only [D_next, D_i]; rw [List.replicate_succ', M.exec_append]; rfl
    have hD_next_reach : M.Reachable D_next := hD_next_eq ▸ multiAssign_reachable_exec hC_γ_reach _
    obtain ⟨s_next, hs_next⟩ := hM.obstructionFree _
      (multiAssign_reachable_exec hD_next_reach (β₁ ++ β₂)) r₀
    obtain ⟨v_next, hv_next⟩ := Option.isSome_iff_exists.mp hs_next
    have hv_next_opp : v_next = v_opp := by
      by_cases hvb : v_next = v_base
      · subst hvb; exact False.elim (hi_false ⟨s_next, by rwa [← hD_next_eq]⟩)
      · cases v_base <;> cases v_next <;> first | rfl | exact False.elim (hvb rfl)
    have hmc_q : ∃ o ∉ L, MultiCovers M D_i q_opp o := by
      by_contra hno_out; push Not at hno_out
      have hbuf_step_out : ∀ o ∉ L, D_next.bufVal o = D_i.bufVal o := fun o hoL => by
        dsimp only [D_next]; unfold MultiAssignAlgo.step
        cases hdec : M.decided (D_i.procState q_opp) with
        | some _ => rfl
        | none =>
          cases hact : M.nextAct q_opp (D_i.procState q_opp) with
          | localStep | readBuf _ => rfl
          | multiWrite w =>
            have hwnone : w o = none := by
              cases hw : w o with
              | none => rfl
              | some _ => exact False.elim (hno_out o hoL ⟨hdec, w, hact, by simp [hw]⟩)
            dsimp only; rw [hwnone]
      have hproc_step : ∀ p, p ≠ q_opp → D_next.procState p = D_i.procState p := fun p hp =>
        multiAssign_exec_procState_of_not_mem M D_i [q_opp] (by simpa using hp)
      have hD_i_state : ∀ p ∈ R₁ ∪ R₂, D_i.procState p = C_γ.procState p := fun p hp => by
        have hpQ : p ∉ Q := by
          rcases Finset.mem_union.mp hp with hp1 | hp2
          · exact Finset.disjoint_left.mp hRQ (hR₁_sub hp1)
          · exact Finset.disjoint_left.mp hRQ (hR₂_sub hp2)
        exact multiAssign_exec_procState_of_not_mem M C_γ _
          (fun h => by apply hpQ; rw [(List.mem_replicate.mp h).2]; exact hq_opp_Q)
      have hblk₁_Di : MultiBlockWrites M D_i R₁ (multiWriteOf M C) := fun p hp => by
        rw [hD_i_state p (Finset.mem_union_left R₂ hp)]; exact hblk₁_γ p hp
      have hblk₂_Di : MultiBlockWrites M D_i R₂ (multiWriteOf M C) := fun p hp => by
        rw [hD_i_state p (Finset.mem_union_right R₁ hp)]; exact hblk₂_γ p hp
      have hR₁_proc : ∀ p ∈ R₁, D_i.procState p = D_next.procState p := fun p hp =>
        (hproc_step p (fun h => Finset.disjoint_left.mp hRQ (hR₁_sub hp) (h ▸ hq_opp_Q))).symm
      have hbuf_β₁ := blockMultiWrite_eq_bufVal M hD_i_reach hD_next_reach R₁ β₁ (multiWriteOf M C)
        hβ₁ hblk₁_Di hR₁_proc L hR₁_inL hR₁_cap (fun o ho => (hbuf_step_out o ho).symm)
      have hR₂_proc_β₁ : ∀ p ∈ R₂, (M.exec D_i β₁).procState p = (M.exec D_next β₁).procState p :=
        fun p hp => by
        have hp_nβ : p ∉ β₁ := fun h => Finset.disjoint_right.mp hdisj₁₂ hp ((hβ₁.mem_iff p).mp h)
        rw [multiAssign_exec_procState_of_not_mem M D_i β₁ hp_nβ,
            multiAssign_exec_procState_of_not_mem M D_next β₁ hp_nβ,
            hproc_step p (fun h => Finset.disjoint_left.mp hRQ (hR₂_sub hp) (h ▸ hq_opp_Q))]
      have hblk₂_Di_β₁ : MultiBlockWrites M (M.exec D_i β₁) R₂ (multiWriteOf M C) := fun p hp => by
        rw [multiAssign_exec_procState_of_not_mem M D_i β₁
          (fun h => Finset.disjoint_right.mp hdisj₁₂ hp ((hβ₁.mem_iff p).mp h))]
        exact hblk₂_Di p hp
      have hbuf_β₁₂ : (M.exec D_i (β₁ ++ β₂)).bufVal = (M.exec D_next (β₁ ++ β₂)).bufVal := by
        rw [M.exec_append, M.exec_append]
        exact blockMultiWrite_eq_bufVal M (multiAssign_reachable_exec hD_i_reach β₁)
          (multiAssign_reachable_exec hD_next_reach β₁) R₂ β₂ (multiWriteOf M C) hβ₂
          hblk₂_Di_β₁ hR₂_proc_β₁ L hR₂_inL hR₂_cap (fun _ _ => by rw [hbuf_β₁])
      have hr₀_eq : (M.exec D_i (β₁ ++ β₂)).procState r₀ =
          (M.exec D_next (β₁ ++ β₂)).procState r₀ := by
        have hr_nβ₂ : r₀ ∉ β₂ := fun h =>
          Finset.disjoint_left.mp hdisj₁₂ hr₀_R₁ ((hβ₂.mem_iff r₀).mp h)
        rw [M.exec_append, M.exec_append,
            multiAssign_exec_procState_of_not_mem M (M.exec D_i β₁) β₂ hr_nβ₂,
            multiAssign_exec_procState_of_not_mem M (M.exec D_next β₁) β₂ hr_nβ₂,
            (multiAssign_exec_blockMultiWrite M D_i R₁ β₁ (multiWriteOf M C) hβ₁ hblk₁_Di).2.1
              r₀ hr₀_R₁,
            (multiAssign_exec_blockMultiWrite M D_next R₁ β₁ (multiWriteOf M C) hβ₁
              (fun p hp => by rw [← hR₁_proc p hp]; exact hblk₁_Di p hp)).2.1 r₀ hr₀_R₁,
            hproc_step r₀ (fun h => hr₀_nQ (h ▸ hq_opp_Q))]
      obtain ⟨si, hsi⟩ := hi_true
      obtain ⟨si', hsi'⟩ := (solo_decides_eq_of_indist M hr₀_eq hbuf_β₁₂ v_base).mp ⟨si, hsi⟩
      rw [hD_next_eq] at hsi'; exact hi_false ⟨si', hsi'⟩
    rcases hmc_q with ⟨o_out, ho_outL, hmc_out⟩
    have ⟨hq_dec_i, w_i, hq_act_i, _⟩ := hmc_out
    have hD_i_state : ∀ p ∈ R₁ ∪ R₂, D_i.procState p = C.procState p := fun p hp => by
      have hpQ : p ∉ Q := by
        rcases Finset.mem_union.mp hp with hp1 | hp2
        · exact Finset.disjoint_left.mp hRQ (hR₁_sub hp1)
        · exact Finset.disjoint_left.mp hRQ (hR₂_sub hp2)
      rw [multiAssign_exec_procState_of_not_mem M C_γ _
            (fun h => by apply hpQ; rw [(List.mem_replicate.mp h).2]; exact hq_opp_Q),
          multiAssign_exec_procState_of_not_mem M C γ (fun h => hpQ (hγQ p h))]
    have hmultiWrite_eq : ∀ p ∈ R₁ ∪ R₂, multiWriteOf M D_i p = multiWriteOf M C p := fun p hp => by
      unfold multiWriteOf; rw [hD_i_state p hp]
    have hblk₁_Di : MultiBlockWrites M D_i R₁ (multiWriteOf M D_i) := fun p hp => by
      have hst := hD_i_state p (Finset.mem_union_left R₂ hp)
      obtain ⟨h1, h2⟩ := hblk₁_C p hp
      refine ⟨hst ▸ h1, ?_⟩; rw [hst, hmultiWrite_eq p (Finset.mem_union_left R₂ hp)]; exact h2
    have hblk₂_Di : MultiBlockWrites M D_i R₂ (multiWriteOf M D_i) := fun p hp => by
      have hst := hD_i_state p (Finset.mem_union_right R₁ hp)
      obtain ⟨h1, h2⟩ := hblk₂_C p hp
      refine ⟨hst ▸ h1, ?_⟩; rw [hst, hmultiWrite_eq p (Finset.mem_union_right R₁ hp)]; exact h2
    have hcomm := multiAssign_commute_multiWrite_after_block M hD_i_reach R₁ R₂ hdisj₁₂
      (fun h => Finset.disjoint_left.mp hRQ (hR₁_sub h) hq_opp_Q)
      (fun h => Finset.disjoint_left.mp hRQ (hR₂_sub h) hq_opp_Q)
      hq_dec_i hq_act_i β₁ β₂ hβ₁ hβ₂ hblk₁_Di hblk₂_Di L
      (fun p hp => by rw [hmultiWrite_eq p (Finset.mem_union_left R₂ hp)]; exact hR₁_inL p hp)
      (fun p hp => by rw [hmultiWrite_eq p (Finset.mem_union_right R₁ hp)]; exact hR₂_inL p hp)
      (fun o ho => by
        have hfe : R₂.filter (fun p => (multiWriteOf M D_i p o).isSome) =
            R₂.filter (fun p => (multiWriteOf M C p o).isSome) :=
          Finset.filter_congr fun p hp => by
            rw [hmultiWrite_eq p (Finset.mem_union_right R₁ hp)]
        rw [hfe]; exact hR₂_cap o ho)
    let ξ := γ ++ List.replicate i_last q_opp
    have hξQ : ScheduleOnly Q ξ := (scheduleOnly_append Q _ _).2 ⟨hγQ, fun r hr => by
      rw [(List.mem_replicate.mp hr).2]; exact hq_opp_Q⟩
    have hDi_eq : D_i = M.exec C ξ := by dsimp only [D_i, C_γ, ξ]; rw [M.exec_append]
    have hβ₂_only : ScheduleOnly (R ∪ Q) β₂ := fun p hp =>
      Finset.mem_union_left Q (hR₂_sub ((hβ₂.mem_iff p).mp hp))
    have hr₀_mem : r₀ ∈ R ∪ Q := Finset.mem_union_left Q hr₀_R
    have hq_mem : q_opp ∈ R ∪ Q := Finset.mem_union_right R hq_opp_Q
    have hcan_base : SysCanDecide (multiAssignToAbstract M hM) (R ∪ Q) (M.exec D_i β₁) v_base := by
      obtain ⟨si, hsi⟩ := hi_true
      refine ⟨β₂ ++ List.replicate si r₀, (scheduleOnly_append (R ∪ Q) _ _).2 ⟨hβ₂_only,
        fun p hp => by rw [(List.mem_replicate.mp hp).2]; exact hr₀_mem⟩, r₀, hr₀_mem, ?_⟩
      rw [multiAssignToAbstract_exec, M.exec_append, ← M.exec_append D_i β₁ β₂]; exact hsi
    have hcan_opp : SysCanDecide (multiAssignToAbstract M hM) (R ∪ Q) (M.exec D_i β₁) v_opp := by
      refine ⟨[q_opp] ++ β₂ ++ List.replicate s_next r₀,
        (scheduleOnly_append (R ∪ Q) _ _).2 ⟨(scheduleOnly_append (R ∪ Q) _ _).2
          ⟨fun p hp => by simp only [List.mem_singleton] at hp; rw [hp]; exact hq_mem, hβ₂_only⟩,
          fun p hp => by rw [(List.mem_replicate.mp hp).2]; exact hr₀_mem⟩,
        r₀, hr₀_mem, ?_⟩
      rw [multiAssignToAbstract_exec, M.exec_append, M.exec_append]
      change M.decided ((M.exec (M.exec (M.step (M.exec D_i β₁) q_opp) β₂)
        (List.replicate s_next r₀)).procState r₀) = some v_opp
      rw [← hcomm, ← hv_next_opp]; exact hv_next
    have hbiv_fin : SysBivalent (multiAssignToAbstract M hM) (R ∪ Q) (M.exec (M.exec C ξ) β₁) := by
      rw [← hDi_eq]
      cases hv : v_base
      · rw [hv] at hcan_base; simp [v_opp, hv] at hcan_opp; exact ⟨hcan_base, hcan_opp⟩
      · rw [hv] at hcan_base; simp [v_opp, hv] at hcan_opp; exact ⟨hcan_opp, hcan_base⟩
    exact ⟨ξ, hξQ, hbiv_fin, q_opp, hq_opp_Q, o_out, ho_outL, hDi_eq ▸ hmc_out⟩

private structure PackingBivState {n numObj ℓ : ℕ} {Val : Type}
    (M : MultiAssignAlgo n numObj (fun _ => ℓ) Val Bool Bool)
    (hM : M.SolvesOFBinaryConsensus) (P' : Finset (Fin n)) where
  Q : Finset (Fin n)
  D : MultiAssignConfig M
  hQ_sub : Q ⊆ P'
  hQ_card : Q.card = 2
  hD_reach : M.Reachable D
  hbiv : SysBivalent (multiAssignToAbstract M hM) Q D
  owner : Fin n → Fin numObj
  hpack : IsKPacking M D (P' \ Q) (2 * ℓ) owner

private structure PackingBivStep {n numObj ℓ : ℕ} {Val : Type}
    (M : MultiAssignAlgo n numObj (fun _ => ℓ) Val Bool Bool)
    (hM : M.SolvesOFBinaryConsensus) (P' : Finset (Fin n))
    (u u_next : PackingBivState M hM P') where
  S_β : Finset (Fin n)
  β : List (Fin n)
  ξ : List (Fin n)
  ψ : List (Fin n)
  hS_sub : S_β ⊆ P' \ u.Q
  hβ : IsBlockList S_β β
  hblk : MultiBlockWrites M (M.exec u.D ξ) S_β (multiWriteOf M (M.exec u.D ξ))
  hinL : ∀ p ∈ S_β, ∀ o ∉ fullyPackedLocs M u.D (P' \ u.Q) (2 * ℓ) u.owner,
    multiWriteOf M (M.exec u.D ξ) p o = none
  hcap : ∀ o ∈ fullyPackedLocs M u.D (P' \ u.Q) (2 * ℓ) u.owner,
    ℓ ≤ (S_β.filter (fun p => (multiWriteOf M (M.exec u.D ξ) p o).isSome)).card
  hξQ : ScheduleOnly u.Q ξ
  hψ : ScheduleOnly P' ψ
  hbiv_mid : SysBivalent (multiAssignToAbstract M hM) P' (M.exec (M.exec u.D ξ) β)
  hnext_D : u_next.D = M.exec (M.exec (M.exec u.D ξ) β) ψ

private lemma isKPacking_of_procState_eq {n numObj : ℕ} {cap : Fin numObj → ℕ}
    {Val InVal OutVal : Type} (M : MultiAssignAlgo n numObj cap Val InVal OutVal)
    {C₁ C₂ : MultiAssignConfig M} {R : Finset (Fin n)} {k : ℕ} {owner : Fin n → Fin numObj}
    (hR : ∀ p ∈ R, C₁.procState p = C₂.procState p)
    (hp : IsKPacking M C₁ R k owner) : IsKPacking M C₂ R k owner :=
  ⟨fun p h => by
    have hmc := hp.covers p h
    unfold MultiCovers at hmc ⊢; rwa [← hR p h], hp.load_le⟩

private lemma packingChain_of_procState_eq {n numObj : ℕ} {cap : Fin numObj → ℕ}
    {Val InVal OutVal : Type} (M : MultiAssignAlgo n numObj cap Val InVal OutVal)
    {C₁ C₂ : MultiAssignConfig M} {R : Finset (Fin n)} {owner : Fin n → Fin numObj}
    (hR : ∀ p ∈ R, C₁.procState p = C₂.procState p)
    {ps : List (Fin n)} {vs : List (Fin numObj)} {u t : Fin numObj}
    (hch : PackingChain M C₁ R owner ps vs u t) :
    PackingChain M C₂ R owner ps vs u t := by
  induction hch with
  | nil r => exact PackingChain.nil r
  | @cons p' _ _ _ v' _ hp hown hcov _ ih =>
    have hcov' : MultiCovers M C₂ p' v' := by unfold MultiCovers at hcov ⊢; rwa [← hR p' hp]
    exact PackingChain.cons hp hown hcov' ih

private lemma fullyPackedLocs_of_procState_eq {n numObj : ℕ} {cap : Fin numObj → ℕ}
    {Val InVal OutVal : Type} (M : MultiAssignAlgo n numObj cap Val InVal OutVal)
    {C₁ C₂ : MultiAssignConfig M} {R : Finset (Fin n)} {k : ℕ} {owner : Fin n → Fin numObj}
    (hR : ∀ p ∈ R, C₁.procState p = C₂.procState p) :
    fullyPackedLocs M C₁ R k owner = fullyPackedLocs M C₂ R k owner := by
  ext o; simp only [mem_fullyPackedLocs, FullyKPacked]
  constructor <;> intro h u ⟨ps, vs, hch⟩
  · exact h u ⟨ps, vs, packingChain_of_procState_eq M (fun p hp => (hR p hp).symm) hch⟩
  · exact h u ⟨ps, vs, packingChain_of_procState_eq M hR hch⟩

private lemma block_preserve_procState_buf {n numObj ℓ : ℕ} {Val : Type}
    (M : MultiAssignAlgo n numObj (fun _ => ℓ) Val Bool Bool)
    {P' S : Finset (Fin n)} {z : Fin n} (hz : z ∉ P') (hS : S ⊆ P')
    {C : MultiAssignConfig M} (hC : M.Reachable C)
    (β : List (Fin n)) (hβ : IsBlockList S β)
    (hblk : MultiBlockWrites M C S (multiWriteOf M C))
    (L : Finset (Fin numObj)) (hinL : ∀ p ∈ S, ∀ o ∉ L, multiWriteOf M C p o = none)
    (hcap : ∀ o ∈ L, ℓ ≤ (S.filter (fun p => (multiWriteOf M C p o).isSome)).card)
    (m : ℕ) (hnow : ∀ j < m, ∀ o ∉ L, ¬ MultiCovers M (M.exec C (List.replicate j z)) z o) :
    (M.exec (M.exec C (List.replicate m z)) β).bufVal = (M.exec C β).bufVal ∧
    ∀ r ∈ P', (M.exec (M.exec C (List.replicate m z)) β).procState r =
      (M.exec C β).procState r := by
  let Dz := M.exec C (List.replicate m z)
  have hDz_reach : M.Reachable Dz := multiAssign_reachable_exec hC _
  have hDz_S : ∀ r ∈ S, Dz.procState r = C.procState r := fun r hr =>
    multiAssign_exec_procState_of_not_mem M C _ (fun h => hz ((List.mem_replicate.mp h).2 ▸ hS hr))
  have hbuf := blockMultiWrite_eq_bufVal M hDz_reach hC S β (multiWriteOf M C) hβ
    (fun r hr => by rw [hDz_S r hr]; exact hblk r hr) hDz_S L hinL hcap
    (no_write_outside_exec M L m hnow)
  refine ⟨hbuf, fun r hrP' => ?_⟩
  have hrz : r ≠ z := fun h => hz (h ▸ hrP')
  have hDzr : Dz.procState r = C.procState r :=
    multiAssign_exec_procState_of_not_mem M C _ (fun h => hrz (List.mem_replicate.mp h).2)
  by_cases hrS : r ∈ S
  · rw [(multiAssign_exec_blockMultiWrite M Dz S β (multiWriteOf M C) hβ
          (fun p hp => by rw [hDz_S p hp]; exact hblk p hp)).2.1 r hrS,
        (multiAssign_exec_blockMultiWrite M C S β (multiWriteOf M C) hβ hblk).2.1 r hrS, hDzr]
  · have hrβ : r ∉ β := fun h => hrS ((hβ.mem_iff r).mp h)
    rw [multiAssign_exec_procState_of_not_mem M Dz β hrβ,
        multiAssign_exec_procState_of_not_mem M C β hrβ, hDzr]

private lemma lemma74_aux {n numObj ℓ : ℕ} (hℓ : 1 ≤ ℓ) {Val : Type}
    (M : MultiAssignAlgo n numObj (fun _ => ℓ) Val Bool Bool) (hM : M.SolvesOFBinaryConsensus) :
    ∀ (k : ℕ) (P : Finset (Fin n)), 2 ≤ P.card → P.card = k →
      ∀ (C : MultiAssignConfig M), M.Reachable C →
        SysBivalent (multiAssignToAbstract M hM) P C →
        ∃ (α : List (Fin n)) (Q : Finset (Fin n)) (owner : Fin n → Fin numObj),
          ScheduleOnly P α ∧ Q ⊆ P ∧ Q.card = 2 ∧
          SysBivalent (multiAssignToAbstract M hM) Q (M.exec C α) ∧
          IsKPacking M (M.exec C α) (P \ Q) (2 * ℓ) owner := by
  classical
  intro k
  induction k with
  | zero => intro P hP hk; omega
  | succ k ih =>
    intro P hP hk C hC hbiv
    by_cases h2 : P.card = 2
    · refine ⟨[], P, fun _ => ⟨0, by
        by_contra h0
        have h0' : numObj = 0 := by omega
        subst h0'
        obtain ⟨γ, _, q₀, _, q₁, _, hqne, ht₀, ht₁⟩ :=
          abstract_lemma66_solo_deciding_pair (multiAssignToAbstract M hM) hP hC hbiv
        simp only [multiAssignToAbstract_exec] at ht₀ ht₁
        rcases ht₀ with ⟨t₀, ht₀⟩; rcases ht₁ with ⟨t₁, ht₁⟩
        let C_γ := M.exec C γ
        have hbuf_eq : (M.exec C_γ (List.replicate t₀ q₀)).bufVal = C_γ.bufVal := by
          ext o; exact o.elim0
        have hp_eq : (M.exec C_γ (List.replicate t₀ q₀)).procState q₁ = C_γ.procState q₁ :=
          multiAssign_exec_procState_of_not_mem M C_γ (List.replicate t₀ q₀)
            (fun h => hqne.symm (List.mem_replicate.mp h).2)
        obtain ⟨s₁, hs₁⟩ := (solo_decides_eq_of_indist M hp_eq.symm hbuf_eq.symm true).mp ⟨t₁, ht₁⟩
        have hq₀' : M.decided ((M.exec (M.exec C_γ (List.replicate t₀ q₀))
            (List.replicate s₁ q₁)).procState q₀) = some false := by
          rw [multiAssign_exec_procState_of_not_mem M _ (List.replicate s₁ q₁)
            (fun h => hqne (List.mem_replicate.mp h).2)]; exact ht₀
        exact Bool.false_ne_true (hM.agreement _ (multiAssign_reachable_exec
          (multiAssign_reachable_exec (multiAssign_reachable_exec hC γ) _) _)
          q₀ q₁ false true hq₀' hs₁)⟩,
        fun _ h => False.elim (List.not_mem_nil h), Finset.Subset.refl _, h2, hbiv,
        fun p hp => False.elim (by simp at hp), fun _ => by unfold packingLoad; simp⟩
    · have h3 : 3 ≤ P.card := by omega
      obtain ⟨γ, hγP, q₀, hq₀, q₁, hq₁, hqne, ht₀, ht₁⟩ :=
        abstract_lemma66_solo_deciding_pair (multiAssignToAbstract M hM) hP hC hbiv
      simp only [multiAssignToAbstract_exec] at ht₀ ht₁
      have hP_erase : (P \ {q₀, q₁}).Nonempty := by
        rw [← Finset.card_pos]
        have hsub : ({q₀, q₁} : Finset (Fin n)) ⊆ P := fun r hr => by
          rcases Finset.mem_insert.mp hr with rfl | hr1
          · exact hq₀
          · rw [Finset.mem_singleton.mp hr1]; exact hq₁
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair hqne]; omega
      obtain ⟨z, hz_diff⟩ := hP_erase
      have hzP : z ∈ P := (Finset.mem_sdiff.mp hz_diff).1
      have hz_n01 : z ∉ ({q₀, q₁} : Finset (Fin n)) := (Finset.mem_sdiff.mp hz_diff).2
      have hzq₀ : z ≠ q₀ := fun h => hz_n01 (h ▸ Finset.mem_insert_self _ _)
      have hzq₁ : z ≠ q₁ := fun h => hz_n01 (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h))
      let P' := P.erase z
      have hz_not_P' : z ∉ P' := Finset.notMem_erase z P
      have hP'sub : P' ⊆ P := Finset.erase_subset z P
      have hP'card : P'.card = k := by rw [Finset.card_erase_of_mem hzP, hk]; omega
      have hP'2 : 2 ≤ P'.card := by omega
      let C_γ := M.exec C γ
      have hC_γ_reach : M.Reachable C_γ := multiAssign_reachable_exec hC γ
      have hbivP'_γ : SysBivalent (multiAssignToAbstract M hM) P' C_γ := by
        rcases ht₀ with ⟨t₀, ht₀'⟩; rcases ht₁ with ⟨t₁, ht₁'⟩
        have hq₀P' : q₀ ∈ P' := Finset.mem_erase.mpr ⟨hzq₀.symm, hq₀⟩
        have hq₁P' : q₁ ∈ P' := Finset.mem_erase.mpr ⟨hzq₁.symm, hq₁⟩
        exact ⟨⟨List.replicate t₀ q₀, fun r hr => by rw [(List.mem_replicate.mp hr).2]; exact hq₀P',
            q₀, hq₀P', by rw [multiAssignToAbstract_exec]; exact ht₀'⟩,
          ⟨List.replicate t₁ q₁, fun r hr => by rw [(List.mem_replicate.mp hr).2]; exact hq₁P',
            q₁, hq₁P', by rw [multiAssignToAbstract_exec]; exact ht₁'⟩⟩
      obtain ⟨η, Q₀, owner₀, hηP', hQ₀sub, hQ₀card, hbiv₀, hpack₀⟩ :=
        ih P' hP'2 hP'card C_γ hC_γ_reach hbivP'_γ
      let u₀ : PackingBivState M hM P' :=
        ⟨Q₀, M.exec C_γ η, hQ₀sub, hQ₀card, multiAssign_reachable_exec hC_γ_reach η, hbiv₀,
         owner₀, hpack₀⟩
      have hstep_all : ∀ u : PackingBivState M hM P',
          ∃ u' : PackingBivState M hM P', Nonempty (PackingBivStep M hM P' u u') := by
        intro u
        let Lu := fullyPackedLocs M u.D (P' \ u.Q) (2 * ℓ) u.owner
        obtain ⟨R₁, R₂, hR₁, hR₂, hdisj, hcov₁, hcov₂, hcap₁, hcap₂⟩ :=
          partition_fully_packed_halves M u.D (P' \ u.Q) u.owner u.hpack
        obtain ⟨β₁, hβ₁⟩ := exists_isBlockList R₁
        obtain ⟨β₂, hβ₂⟩ := exists_isBlockList R₂
        obtain ⟨ξ, hξQ, hbiv_mid, _⟩ := lemma73_multiAssign_block_extend hℓ M hM u.hD_reach
          (by rw [u.hQ_card]) disjoint_sdiff_self_left u.hbiv Lu R₁ R₂ β₁ β₂
          hR₁ hR₂ hdisj (fun p hp => (hcov₁ p hp).1) (fun p hp => (hcov₂ p hp).1)
          (fun p hp => (hcov₁ p hp).2) (fun p hp => (hcov₂ p hp).2) hcap₁ hcap₂ hβ₁ hβ₂
        rw [Finset.sdiff_union_self_eq_union, Finset.union_eq_left.mpr u.hQ_sub] at hbiv_mid
        let D_mid := M.exec (M.exec u.D ξ) β₁
        have hD_mid_reach : M.Reachable D_mid :=
          multiAssign_reachable_exec (multiAssign_reachable_exec u.hD_reach ξ) β₁
        obtain ⟨ψ, Q', owner', hψ, hQ'sub, hQ'card, hbiv', hpack'⟩ :=
          ih P' hP'2 hP'card D_mid hD_mid_reach hbiv_mid
        have hR₁_st : ∀ p ∈ R₁, (M.exec u.D ξ).procState p = u.D.procState p := fun p hp =>
          multiAssign_exec_procState_of_not_mem M u.D ξ (fun h =>
            (Finset.mem_sdiff.mp (hR₁ hp)).2 (hξQ p h))
        have hblk : MultiBlockWrites M (M.exec u.D ξ) R₁ (multiWriteOf M (M.exec u.D ξ)) :=
          multiBlockWrites_of_covers M (M.exec u.D ξ) R₁ fun p hp => by
            obtain ⟨o, hmc⟩ := (hcov₁ p hp).1
            exact ⟨o, by unfold MultiCovers at hmc ⊢; rwa [hR₁_st p hp]⟩
        refine ⟨⟨Q', M.exec D_mid ψ, hQ'sub, hQ'card, multiAssign_reachable_exec hD_mid_reach ψ,
            hbiv', owner', hpack'⟩, ⟨{
          S_β := R₁, β := β₁, ξ := ξ, ψ := ψ, hS_sub := hR₁, hβ := hβ₁, hblk := hblk,
          hinL := fun p hp o ho => by
            have heq : multiWriteOf M (M.exec u.D ξ) p = multiWriteOf M u.D p := by
              unfold multiWriteOf; rw [hR₁_st p hp]
            rw [heq]; exact (hcov₁ p hp).2 o ho,
          hcap := fun o ho => by
            have hfe : R₁.filter (fun p => (multiWriteOf M (M.exec u.D ξ) p o).isSome) =
                R₁.filter (fun p => (multiWriteOf M u.D p o).isSome) :=
              Finset.filter_congr fun p hp => by unfold multiWriteOf; rw [hR₁_st p hp]
            rw [hfe]; exact hcap₁ o ho,
          hξQ := hξQ, hψ := hψ, hbiv_mid := hbiv_mid, hnext_D := rfl }⟩⟩
      let seq : ℕ → PackingBivState M hM P' :=
        Nat.rec u₀ (fun _ u => Classical.choose (hstep_all u))
      let seqStep (i : ℕ) : PackingBivStep M hM P' (seq i) (seq (i + 1)) :=
        Classical.choice (Classical.choose_spec (hstep_all (seq i)))
      let runStep (s : ℕ) : List (Fin n) := (seqStep s).ξ ++ (seqStep s).β ++ (seqStep s).ψ
      let runFrom (s len : ℕ) : List (Fin n) :=
        (List.range len).flatMap (fun m => runStep (s + m))
      have hrunStep_only : ∀ s, ScheduleOnly P' (runStep s) := fun s =>
        (scheduleOnly_append P' _ _).2 ⟨(scheduleOnly_append P' _ _).2
          ⟨scheduleOnly_mono (seq s).hQ_sub (seqStep s).hξQ,
           scheduleOnly_mono ((seqStep s).hS_sub.trans Finset.sdiff_subset)
             (fun p hp => ((seqStep s).hβ.mem_iff p).mp hp)⟩,
          (seqStep s).hψ⟩
      have hrunFrom_only : ∀ s len, ScheduleOnly P' (runFrom s len) := fun s len => by
        induction len with
        | zero => exact fun _ h => False.elim (List.not_mem_nil h)
        | succ m ih_r =>
          simp only [runFrom, List.range_succ, List.flatMap_append, List.flatMap_singleton]
          exact (scheduleOnly_append P' _ _).2 ⟨ih_r, hrunStep_only (s + m)⟩
      have hrunFrom_exec : ∀ s len, M.exec (seq s).D (runFrom s len) = (seq (s + len)).D := by
        intro s len; induction len with
        | zero => rfl
        | succ m ih_r =>
          simp only [runFrom, List.range_succ, List.flatMap_append, List.flatMap_singleton]
          rw [M.exec_append, ih_r]; dsimp only [runStep]
          rw [M.exec_append, M.exec_append, ← (seqStep (s + m)).hnext_D, Nat.add_assoc]
      let fL : Fin (2 ^ numObj + 1) → Finset (Fin numObj) := fun m =>
        fullyPackedLocs M (seq m).D (P' \ (seq m).Q) (2 * ℓ) (seq m).owner
      have hcard_lt : Fintype.card (Finset (Fin numObj)) < Fintype.card (Fin (2 ^ numObj + 1)) := by
        simp [Fintype.card_finset]
      obtain ⟨m₁, m₂, hm_ne, hm_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt fL hcard_lt
      obtain ⟨i, j, hij, hLij⟩ : ∃ i j : ℕ, i < j ∧
          fullyPackedLocs M (seq j).D (P' \ (seq j).Q) (2 * ℓ) (seq j).owner =
          fullyPackedLocs M (seq i).D (P' \ (seq i).Q) (2 * ℓ) (seq i).owner := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hm_ne) with h | h
        · exact ⟨m₁.1, m₂.1, h, hm_eq.symm⟩
        · exact ⟨m₂.1, m₁.1, h, hm_eq⟩
      let ui := seq i; let uj := seq j; let ei := seqStep i
      let Li := fullyPackedLocs M ui.D (P' \ ui.Q) (2 * ℓ) ui.owner
      let Diξ := M.exec ui.D ei.ξ
      have hDiξ_reach : M.Reachable Diξ := multiAssign_reachable_exec ui.hD_reach ei.ξ
      have hS_P' : ei.S_β ⊆ P' := ei.hS_sub.trans Finset.sdiff_subset
      obtain ⟨t_z, ht_z⟩ := hM.obstructionFree Diξ hDiξ_reach z
      obtain ⟨v_z, hv_z⟩ := Option.isSome_iff_exists.mp ht_z
      have h_exists_z : ∃ k_w < t_z, ∃ o ∉ Li,
          MultiCovers M (M.exec Diξ (List.replicate k_w z)) z o := by
        by_contra hnone; push Not at hnone
        have hpres := block_preserve_procState_buf M hz_not_P' hS_P' hDiξ_reach ei.β ei.hβ
          ei.hblk Li ei.hinL ei.hcap t_z hnone
        have hcan_opp : SysCanDecide (multiAssignToAbstract M hM) P' (M.exec Diξ ei.β) (!v_z) := by
          cases v_z <;> [exact ei.hbiv_mid.2; exact ei.hbiv_mid.1]
        rcases (sysCanDecide_eq_of_indist M hM hpres.2 hpres.1 (Finset.Subset.refl _) (!v_z)).mpr
            hcan_opp with ⟨δ, hδP', r_end, _, hdec_end⟩
        rw [multiAssignToAbstract_exec] at hdec_end
        have hzf : M.decided ((M.exec (M.exec (M.exec Diξ (List.replicate t_z z)) ei.β) δ).procState z) =
            some v_z := by
          rw [multiAssign_exec_procState_of_not_mem M _ δ (fun h => hz_not_P' (hδP' z h)),
              multiAssign_exec_procState_of_not_mem M _ ei.β
                (fun h => hz_not_P' (hS_P' ((ei.hβ.mem_iff z).mp h)))]
          exact hv_z
        have hvv := hM.agreement _ (multiAssign_reachable_exec
          (multiAssign_reachable_exec (multiAssign_reachable_exec hDiξ_reach _) ei.β) δ)
          z r_end v_z (!v_z) hzf hdec_end
        cases v_z <;> cases hvv
      let k_z := Nat.find h_exists_z
      have hkz_spec := Nat.find_spec h_exists_z
      have hkz_min : ∀ m < k_z, ∀ o ∉ Li,
          ¬ MultiCovers M (M.exec Diξ (List.replicate m z)) z o := fun m hm => by
        by_contra hbad; push Not at hbad
        exact Nat.find_min h_exists_z hm ⟨lt_trans hm hkz_spec.1, hbad⟩
      let ζ' := List.replicate k_z z; let Dz' := M.exec Diξ ζ'
      have hpres' := block_preserve_procState_buf M hz_not_P' hS_P' hDiξ_reach ei.β ei.hβ
        ei.hblk Li ei.hinL ei.hcap k_z hkz_min
      let len := j - (i + 1)
      have hj_eq : uj.D = M.exec (seq (i + 1)).D (runFrom (i + 1) len) := by
        dsimp only [uj, len]; rw [hrunFrom_exec (i + 1) (j - (i + 1)), Nat.add_sub_of_le hij]
      let tail := ei.ψ ++ runFrom (i + 1) len
      have htail_only : ScheduleOnly P' tail :=
        (scheduleOnly_append P' _ _).2 ⟨ei.hψ, hrunFrom_only (i + 1) len⟩
      have hind_tail := multiAssign_exec_indist_all_obj M (M.exec Dz' ei.β) (M.exec Diξ ei.β)
        tail hpres'.2 hpres'.1 htail_only
      have huj_eq : uj.D = M.exec (M.exec Diξ ei.β) tail := by
        dsimp only [tail]; rw [hj_eq, ei.hnext_D, M.exec_append]
      let α_pre := γ ++ η ++ runFrom 0 i ++ ei.ξ
      have hα_pre_only : ScheduleOnly P α_pre :=
        (scheduleOnly_append P _ _).2 ⟨(scheduleOnly_append P _ _).2
          ⟨(scheduleOnly_append P _ _).2 ⟨hγP, scheduleOnly_mono hP'sub hηP'⟩,
           scheduleOnly_mono hP'sub (hrunFrom_only 0 i)⟩,
          scheduleOnly_mono (ui.hQ_sub.trans hP'sub) ei.hξQ⟩
      have hDiξ_eq_pre : Diξ = M.exec C α_pre := by
        have h0 := hrunFrom_exec 0 i; rw [Nat.zero_add] at h0
        dsimp only [Diξ, ui, α_pre]; rw [← h0]; simp only [M.exec_append]; rfl
      let α := α_pre ++ ζ' ++ ei.β ++ tail
      have hα_only : ScheduleOnly P α :=
        (scheduleOnly_append P _ _).2 ⟨(scheduleOnly_append P _ _).2
          ⟨(scheduleOnly_append P _ _).2 ⟨hα_pre_only, fun r hr => by
            rw [(List.mem_replicate.mp hr).2]; exact hzP⟩,
           scheduleOnly_mono (hS_P'.trans hP'sub) (fun r hr => (ei.hβ.mem_iff r).mp hr)⟩,
          scheduleOnly_mono hP'sub htail_only⟩
      let C_fin := M.exec C α
      have hC_fin_eq : C_fin = M.exec (M.exec Dz' ei.β) tail := by
        dsimp only [C_fin, α, Dz']; simp only [M.exec_append, hDiξ_eq_pre]
      have hP'_fin : ∀ r ∈ P', C_fin.procState r = uj.D.procState r := fun r hr => by
        rw [hC_fin_eq, huj_eq]; exact hind_tail.1 r hr
      have hbuf_fin : C_fin.bufVal = uj.D.bufVal := by rw [hC_fin_eq, huj_eq]; exact hind_tail.2
      have hbiv_fin : SysBivalent (multiAssignToAbstract M hM) uj.Q C_fin :=
        (sysBivalent_eq_of_indist M hM hP'_fin hbuf_fin uj.hQ_sub).mpr uj.hbiv
      have hz_fin_state : C_fin.procState z = Dz'.procState z := by
        rw [hC_fin_eq, multiAssign_exec_procState_of_not_mem M _ tail (fun h => hz_not_P' (htail_only z h)),
            multiAssign_exec_procState_of_not_mem M Dz' ei.β (fun h => hz_not_P' (hS_P' ((ei.hβ.mem_iff z).mp h)))]
      obtain ⟨o_z, hoz_nLi, hmc_z⟩ := hkz_spec.2
      have hmc_z_fin : MultiCovers M C_fin z o_z := by unfold MultiCovers at hmc_z ⊢; rwa [hz_fin_state]
      have hoz_nLj : o_z ∉ fullyPackedLocs M C_fin (P' \ uj.Q) (2 * ℓ) uj.owner := by
        rw [fullyPackedLocs_of_procState_eq M (fun r hr => hP'_fin r (Finset.sdiff_subset hr)), hLij]; exact hoz_nLi
      rw [mem_fullyPackedLocs] at hoz_nLj; unfold FullyKPacked at hoz_nLj; push Not at hoz_nLj
      obtain ⟨r_t, hreach_rt, hlt_rt⟩ := hoz_nLj
      obtain ⟨owner', hpack'⟩ := lemma71_insert_to_kpacking M C_fin
        (isKPacking_of_procState_eq M (fun r hr => (hP'_fin r (Finset.sdiff_subset hr)).symm) uj.hpack)
        (fun h => hz_not_P' (Finset.sdiff_subset h)) hmc_z_fin hlt_rt hreach_rt
      have hsdiff_eq : P \ uj.Q = insert z (P' \ uj.Q) := by
        ext r; simp only [Finset.mem_sdiff, Finset.mem_insert, P', Finset.mem_erase]
        constructor
        · rintro ⟨hrP, hrQ⟩; by_cases hrz : r = z <;> [exact Or.inl hrz; exact Or.inr ⟨⟨hrz, hrP⟩, hrQ⟩]
        · rintro (rfl | ⟨⟨_, hrP⟩, hrQ⟩) <;> [exact ⟨hzP, fun h => hz_not_P' (uj.hQ_sub h)⟩; exact ⟨hrP, hrQ⟩]
      rw [← hsdiff_eq] at hpack'
      exact ⟨α, uj.Q, owner', hα_only, uj.hQ_sub.trans hP'sub, uj.hQ_card, hbiv_fin, hpack'⟩

/-- **Lemma 7.4 (Multi-Assign Packing Bivalence):** For any `n ≥ 2` and `ℓ ≥ 1`, any bivalent
initial configuration of an obstruction-free `MultiAssignAlgo` over `ℓ`-buffers reaches a
configuration where a `2`-process subset `Q` is bivalent and `Finset.univ \ Q` admits a
`(2 * ℓ)`-packing. -/
theorem lemma74_packing_bivalent {n numObj ℓ : ℕ} (hn : 2 ≤ n) (hℓ : 1 ≤ ℓ) {Val : Type}
    (M : MultiAssignAlgo n numObj (fun _ => ℓ) Val Bool Bool) (hM : M.SolvesOFBinaryConsensus)
    {C : MultiAssignConfig M} (hC : M.Reachable C)
    (hbiv : SysBivalent (multiAssignToAbstract M hM) Finset.univ C) :
    ∃ (α : List (Fin n)) (Q : Finset (Fin n)) (owner : Fin n → Fin numObj),
      Q.card = 2 ∧ SysBivalent (multiAssignToAbstract M hM) Q (M.exec C α) ∧
      IsKPacking M (M.exec C α) (Finset.univ \ Q) (2 * ℓ) owner := by
  obtain ⟨α, Q, owner, _, _, hQ_card, hbivQ, hpack⟩ :=
    lemma74_aux hℓ M hM n Finset.univ (by simpa using hn) (by simp) C hC hbiv
  exact ⟨α, Q, owner, hQ_card, hbivQ, hpack⟩

/-- **Theorem 7.5 (Multi-Assign `ℓ`-Buffer Lower Bound):** Any `n`-process (`n ≥ 2`)
obstruction-free binary consensus algorithm over `numObj` `ℓ`-bounded buffers (`ℓ ≥ 1`) with
simultaneous multi-assignments requires at least `ceilDiv (n - 1) (2 * ℓ)` locations. -/
theorem theorem75_multiAssign_lower_bound {n numObj ℓ : ℕ} (hn : 2 ≤ n) (hℓ : 1 ≤ ℓ)
    {Val : Type} (M : MultiAssignAlgo n numObj (fun _ => ℓ) Val Bool Bool)
    (hM : M.SolvesOFBinaryConsensus) :
    ceilDiv (n - 1) (2 * ℓ) ≤ numObj := by
  classical
  obtain ⟨inp, hbiv_init⟩ := abstract_lemma64_init_bivalent (multiAssignToAbstract M hM) hn
  obtain ⟨α, Q, owner, hQ_card, hbivQ, hpack⟩ :=
    lemma74_packing_bivalent hn hℓ M hM ⟨inp, [], rfl⟩ hbiv_init
  let C := M.exec (M.initConfig inp) α; let R := (Finset.univ : Finset (Fin n)) \ Q
  have hC_reach : M.Reachable C := ⟨inp, α, rfl⟩
  have hR_card : R.card = n - 2 := by rw [Finset.card_sdiff]; simp [hQ_card]
  have hsum_eq : ∑ o : Fin numObj, packingLoad R owner o = R.card := by
    unfold packingLoad; simp only [Finset.card_filter]; rw [Finset.sum_comm]
    have h1 : ∀ p ∈ R, (∑ o : Fin numObj, if owner p = o then 1 else 0) = 1 := fun p _ => by
      simp [Finset.sum_ite_eq]
    rw [Finset.sum_congr rfl h1]; simp
  by_contra hlt
  have h2ℓ_pos : 1 ≤ 2 * ℓ := by omega
  have hnot_le : ¬ (n - 1 ≤ numObj * (2 * ℓ)) := fun h =>
    hlt ((ceilDiv_le_iff h2ℓ_pos).mpr (by simpa [Nat.mul_comm] using h))
  have hle : numObj * (2 * ℓ) ≤ n - 2 := by omega
  have hall_eq : ∀ o : Fin numObj, packingLoad R owner o = 2 * ℓ := fun o => by
    by_contra hne
    have hsum_lt : (∑ o' : Fin numObj, packingLoad R owner o') < ∑ _o' : Fin numObj, 2 * ℓ :=
      Finset.sum_lt_sum (fun o' _ => hpack.load_le o')
        ⟨o, Finset.mem_univ o, Nat.lt_of_le_of_ne (hpack.load_le o) hne⟩
    simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul] at hsum_lt; omega
  have hL_univ : fullyPackedLocs M C R (2 * ℓ) owner = Finset.univ := by
    ext o; simp only [mem_fullyPackedLocs, Finset.mem_univ, iff_true, FullyKPacked]
    intro u _; rw [hall_eq u]
  obtain ⟨R₁, R₂, hR₁, hR₂, hdisj, hcov₁, hcov₂, hcap₁, hcap₂⟩ :=
    partition_fully_packed_halves M C R owner hpack
  obtain ⟨β₁, hβ₁⟩ := exists_isBlockList R₁; obtain ⟨β₂, hβ₂⟩ := exists_isBlockList R₂
  rw [hL_univ] at hcov₁ hcov₂ hcap₁ hcap₂
  obtain ⟨_, _, _, _, _, o_out, ho_out, _⟩ := lemma73_multiAssign_block_extend hℓ M hM hC_reach
    (by rw [hQ_card]) disjoint_sdiff_self_left hbivQ Finset.univ R₁ R₂ β₁ β₂ hR₁ hR₂ hdisj
    (fun p hp => (hcov₁ p hp).1) (fun p hp => (hcov₂ p hp).1)
    (fun p hp => (hcov₁ p hp).2) (fun p hp => (hcov₂ p hp).2) hcap₁ hcap₂ hβ₁ hβ₂
  exact ho_out (Finset.mem_univ o_out)

/-- **Erratum `[EllenGS16-E4]` Refutation:** At `n = 3` and `ℓ = 1` (and generally for
`n = 2 * ℓ + 1`), the exact lower bound proved by `Theorem 7.5` is `ceilDiv (n - 1) (2 * ℓ) = 1`,
strictly smaller than the paper's stated `ceilDiv n (2 * ℓ) = 2`. -/
theorem erratum_E4_div_2l_counterexample (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ceilDiv (3 - 1) (2 * 1) = 1 ∧ ceilDiv 3 (2 * 1) = 2 ∧
    ceilDiv ((2 * ℓ + 1) - 1) (2 * ℓ) = 1 ∧ ceilDiv (2 * ℓ + 1) (2 * ℓ) = 2 := by
  have h2ℓ_pos : 1 ≤ 2 * ℓ := by omega
  refine ⟨by decide, by decide, le_antisymm ((ceilDiv_le_iff h2ℓ_pos).mpr (by omega))
    (Nat.one_le_iff_ne_zero.mpr fun h0 => by
      have hle : ceilDiv ((2 * ℓ + 1) - 1) (2 * ℓ) ≤ 0 := by omega
      rw [ceilDiv_le_iff h2ℓ_pos] at hle; omega),
    le_antisymm ((ceilDiv_le_iff h2ℓ_pos).mpr (by omega)) (by
      by_contra hlt; have hle : ceilDiv (2 * ℓ + 1) (2 * ℓ) ≤ 1 := by omega
      rw [ceilDiv_le_iff h2ℓ_pos] at hle; omega)⟩

end MultiAssignPackingBounds

end PNP.EllenGS16BufferPackingBoundsTheorem
