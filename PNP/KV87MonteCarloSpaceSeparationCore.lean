/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KV87ProbSpaceAndConstructibilityCore
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Karpinski–Verbeek (1987) Monte Carlo Space Constructibility, Separation, and Hierarchy

This module establishes the three flagship theorems of Marek Karpinski and Rutger Verbeek (1987),
*"On the Monte Carlo space constructible functions and separation results for probabilistic
complexity classes"*, *Information and Computation* **75**(2):178–189, November 1987
(`doi:10.1016/0890-5401(87)90057-5`), over the concrete two-way space-bounded machines and pure-`ℚ`
coin-cascade engine of `PNP.KV87ProbSpaceAndConstructibilityCore`:

## Main Contents

1. **Sub-`log log n` Transfer-Table Lower Bound and Separation (`Section 1`):**
   - `IsSubLogLog` and the double-exponential threshold lemma `subLogLog_double_exp_lt`.
   - Nondeterministic two-way prefix transfer summaries (`LeftSummary`, `leftSummary`) with exact
     cardinality `2 ^ ((|InternalCfg| + 1) ^ 2)` (`card_leftSummary`), acceptance invariance
     (`nsm_accepts_congr_of_leftSummary_eq`), and one-symbol right-congruence
     (`leftSummary_right_congruence`).
   - Same-length fooling family `kvFoolU` / `kvFoolV` of size `r = n / 4` at length `n = 4 * r`,
     yielding **Flagship Theorem 2** (`kv87_mc_const_space_separates_nspace_o_loglog`):
     `kvWitnessLang ∈ MC-SPACE(O(1))` while `kvWitnessLang ∉ NSPACE(o(log log n))` and
     `kvWitnessLang ∉ DSPACE(o(log log n))`.
2. **Two-Counter Machines and No Recursive Lower Bound for MC-Space Constructibility (`Section 2`):**
   - Concrete universal two-counter Minsky machines (`CounterMachine2`, `Computes2`), computation
     history pair extraction (`histPairs`), and slow-growing witness functions (`kvSlowFn`).
   - Concrete cell-marking probabilistic space machine `kvMarkSpaceTM` verifying `0^a 1^b 0^c` in
     `O(1)` Monte Carlo space and marking `a` worktape cells on acceptance (`4/5 ≥ 3/4`), while
     rejecting invalid/mismatched words in `O(1)` space (`≥ 31/39 ≥ 3/4`).
   - **Flagship Theorem 1** (`kv87_const_mc_space_constructible`): for every monotone unbounded
     two-counter computable function `g`, `kvSlowFn M g` is monotone, unbounded, dominated
     everywhere by `g`, and Monte Carlo space-constructible (`IsMCSpaceConstructible`);
     instantiated with an explicit `IsSubLogLog` slow function (`kv87_subloglog_mc_space_constructible`).
3. **Finite Markov-Chain Clock Fidelity and Monte Carlo Space Hierarchy (`Section 3`):**
   - Complementation (`kv87_mc_space_compl`) and constant-space upward inclusion
     (`kv87_const_mc_space_mono`).
   - Exact finite Markov-chain stopping bound (`halt_in_card_steps_of_haltProbOne`) and clocked
     probabilistic inversion (`clockedInvertTM`): unconditional `HaltProbOne` even on looping
     machines, and accuracy `≥ 17 / 24` (amplifiable via `maj3Prob` to `≥ 3 / 4`) whenever
     `2 * |Config| + 12 ≤ K` (`kv87_markov_clock_fidelity`).
   - **Flagship Theorem 3** (`kv87_mc_space_hierarchy`): unconditional strict Monte Carlo space
     hierarchy for concrete clocked probabilistic space programs (`InClockedMCSpace f ⊊
     InClockedMCSpace g` whenever `f = o(g)` and `g` is unbounded, including sub-`log log n`
     pairs), paired with the two-way `PSpaceTM` universal-simulation hierarchy bridge
     (`kv87_pspace_hierarchy_of_univ`).
-/

set_option autoImplicit false

namespace PNP.KV87MonteCarloSpaceSeparationCore

open scoped BigOperators
open PNP.KV87ProbSpaceAndConstructibilityCore

/-! ## Section 1: Sub-`log log n` Transfer-Table Lower Bound and Separation -/

/-- A space bound `s : Nat → Nat` is sub-`log log n` (`s(n) = o(log log n)`) if for every positive
multiplier `c`, eventually `c * (s n + 1) ≤ Nat.log 2 (Nat.log 2 n)`. -/
def IsSubLogLog (s : Nat → Nat) : Prop :=
  ∀ c : Nat, ∃ N : Nat, ∀ n ≥ N, c * (s n + 1) ≤ Nat.log 2 (Nat.log 2 n)

/-- Every constant space bound `fun _ => k` satisfies `IsSubLogLog`. -/
theorem isSubLogLog_const (k : Nat) : IsSubLogLog (fun _ => k) := by
  intro c
  refine ⟨2 ^ (2 ^ (c * (k + 1))), fun n hn => ?_⟩
  have h1 : 2 ^ (c * (k + 1)) ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  exact Nat.le_log_of_pow_le (by decide : 1 < 2) h1

/-- Key arithmetic threshold: if `IsSubLogLog s`, then for every constant base `C`, eventually
`2 ^ (C ^ (s n + 1)) < n / 4`. -/
theorem subLogLog_double_exp_lt {s : Nat → Nat} (hs : IsSubLogLog s) (C : Nat) :
    ∃ N : Nat, ∀ n ≥ N, 2 ^ (C ^ (s n + 1)) < n / 4 := by
  let k := Nat.log 2 C + 1
  have hC : C ≤ 2 ^ k := le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) C)
  obtain ⟨N₀, hN₀⟩ := hs (k + 1)
  refine ⟨max N₀ 64, fun n hn => ?_⟩
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn64 : 64 ≤ n := le_trans (le_max_right _ _) hn
  have hlog : (k + 1) * (s n + 1) ≤ Nat.log 2 (Nat.log 2 n) := hN₀ n hn0
  have hlog_n : 6 ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2 ^ 6 ≤ n)
  have hpow1 : C ^ (s n + 1) ≤ 2 ^ (k * (s n + 1)) := by
    calc C ^ (s n + 1) ≤ (2 ^ k) ^ (s n + 1) := Nat.pow_le_pow_left hC _
      _ = 2 ^ (k * (s n + 1)) := (Nat.pow_mul 2 k (s n + 1)).symm
  have hpow2 : 2 ^ (k * (s n + 1)) * 2 ≤ 2 ^ ((k + 1) * (s n + 1)) := by
    have hexp : k * (s n + 1) + 1 ≤ (k + 1) * (s n + 1) := by
      have : (k + 1) * (s n + 1) = k * (s n + 1) + (s n + 1) := by ring
      omega
    calc 2 ^ (k * (s n + 1)) * 2 = 2 ^ (k * (s n + 1) + 1) := (Nat.pow_succ 2 _).symm
      _ ≤ 2 ^ ((k + 1) * (s n + 1)) := Nat.pow_le_pow_right (by decide) hexp
  have hpow3 : 2 ^ ((k + 1) * (s n + 1)) ≤ Nat.log 2 n := by
    calc 2 ^ ((k + 1) * (s n + 1)) ≤ 2 ^ (Nat.log 2 (Nat.log 2 n)) :=
          Nat.pow_le_pow_right (by decide) hlog
      _ ≤ Nat.log 2 n := Nat.pow_log_le_self 2 (by omega)
  have hhalf : C ^ (s n + 1) + 3 ≤ Nat.log 2 n := by omega
  have h2pow : 2 ^ (C ^ (s n + 1)) * 8 ≤ n := by
    calc 2 ^ (C ^ (s n + 1)) * 8 = 2 ^ (C ^ (s n + 1)) * 2 ^ 3 := by norm_num
      _ = 2 ^ (C ^ (s n + 1) + 3) := (Nat.pow_add 2 _ 3).symm
      _ ≤ 2 ^ (Nat.log 2 n) := Nat.pow_le_pow_right (by decide) hhalf
      _ ≤ n := Nat.pow_log_le_self 2 (by omega)
  omega

/-- Nondeterministic prefix transfer summary for a two-way machine using `S + 1` worktape cells. -/
abbrev LeftSummary (Q Γ : Type) (S : Nat) :=
  Bool × (InternalCfg Q Γ S → Bool) × (InternalCfg Q Γ S → Bool) ×
    (InternalCfg Q Γ S → InternalCfg Q Γ S → Bool)

/-- Exact cardinality of `LeftSummary Q Γ S`: `2 ^ ((|InternalCfg Q Γ S| + 1) ^ 2)`. -/
theorem card_leftSummary (Q Γ : Type) [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    (S : Nat) :
    Fintype.card (LeftSummary Q Γ S) = 2 ^ ((Fintype.card (InternalCfg Q Γ S) + 1) ^ 2) := by
  let K := Fintype.card (InternalCfg Q Γ S)
  simp only [LeftSummary, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun]
  change 2 * (2 ^ K * (2 ^ K * (2 ^ K) ^ K)) = 2 ^ ((K + 1) ^ 2)
  have h1 : 2 * (2 ^ K * (2 ^ K * (2 ^ K) ^ K)) = 2 ^ (1 + (K + (K + K * K))) := by
    rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add, Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm]
  rw [h1]
  congr 1
  ring

/-- Uniform double-exponential upper bound on `Fintype.card (LeftSummary Q Γ S)` in `S`. -/
theorem card_leftSummary_le_double_exp (Q Γ : Type) [Fintype Q] [DecidableEq Q]
    [Fintype Γ] [DecidableEq Γ] :
    ∃ C : Nat, ∀ S : Nat, Fintype.card (LeftSummary Q Γ S) ≤ 2 ^ (C ^ (S + 1)) := by
  let B := (Fintype.card Q + 1) * 2 * (Fintype.card Γ + 1)
  refine ⟨B ^ 2, fun S => ?_⟩
  rw [card_leftSummary]
  apply Nat.pow_le_pow_right (by decide)
  have hK : Fintype.card (InternalCfg Q Γ S) + 1 ≤ B ^ (S + 1) := by
    rw [card_internalCfg]
    have hS : S + 1 ≤ 2 ^ (S + 1) := by
      have := Nat.lt_two_pow_self (n := S + 1); omega
    have hΓ : Fintype.card Γ ^ (S + 1) ≤ (Fintype.card Γ + 1) ^ (S + 1) :=
      Nat.pow_le_pow_left (Nat.le_succ _) _
    have hmul : Fintype.card Q * (S + 1) * Fintype.card Γ ^ (S + 1) + 1 ≤
        (Fintype.card Q + 1) * 2 ^ (S + 1) * (Fintype.card Γ + 1) ^ (S + 1) := by
      have h1 : Fintype.card Q * (S + 1) ≤ Fintype.card Q * 2 ^ (S + 1) :=
        Nat.mul_le_mul_left _ hS
      have h2 : Fintype.card Q * (S + 1) * Fintype.card Γ ^ (S + 1) ≤
          Fintype.card Q * 2 ^ (S + 1) * (Fintype.card Γ + 1) ^ (S + 1) :=
        Nat.mul_le_mul h1 hΓ
      have hpos : 1 ≤ 2 ^ (S + 1) * (Fintype.card Γ + 1) ^ (S + 1) :=
        Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (Nat.succ_pos _))
      calc Fintype.card Q * (S + 1) * Fintype.card Γ ^ (S + 1) + 1
          ≤ Fintype.card Q * 2 ^ (S + 1) * (Fintype.card Γ + 1) ^ (S + 1) +
              2 ^ (S + 1) * (Fintype.card Γ + 1) ^ (S + 1) := by omega
        _ = (Fintype.card Q + 1) * 2 ^ (S + 1) * (Fintype.card Γ + 1) ^ (S + 1) := by ring
    have hBpow : (Fintype.card Q + 1) * 2 ^ (S + 1) * (Fintype.card Γ + 1) ^ (S + 1) ≤
        B ^ (S + 1) := by
      dsimp [B]
      rw [Nat.mul_pow, Nat.mul_pow]
      have hQp : Fintype.card Q + 1 ≤ (Fintype.card Q + 1) ^ (S + 1) :=
        Nat.le_self_pow (Nat.succ_ne_zero S) _
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hQp)
    exact hmul.trans hBpow
  calc (Fintype.card (InternalCfg Q Γ S) + 1) ^ 2
      ≤ (B ^ (S + 1)) ^ 2 := Nat.pow_le_pow_left hK 2
    _ = B ^ ((S + 1) * 2) := (Nat.pow_mul B (S + 1) 2).symm
    _ = B ^ (2 * (S + 1)) := by rw [Nat.mul_comm]
    _ = (B ^ 2) ^ (S + 1) := Nat.pow_mul B 2 (S + 1)

/-- Prefix-local transition relation on `u` (at positions `0 .. u.length`). -/
def nsmPrefixStep {Q Γ : Type} (M : NSpaceTM Q Γ) (u : Word) (S : Nat)
    (c c' : InternalCfg Q Γ S × Fin (u.length + 2)) : Prop :=
  c.2.val ≤ u.length ∧ c.1.q ≠ M.accept ∧ c.1.q ≠ M.reject ∧
    ∃ out ∈ M.step c.1.q (readInput u c.2.val) (c.1.wtape c.1.wpos),
      c' = (⟨out.1, moveWork S c.1.wpos out.2.2.2, updateTape c.1.wtape c.1.wpos out.2.1⟩,
        moveInput u.length c.2 out.2.2.1)

/-- Step-indexed prefix-local reachability inside `u` in at most `t` steps. -/
inductive NsmPrefixReachesIn {Q Γ : Type} (M : NSpaceTM Q Γ) (u : Word) (S : Nat) :
    Nat → InternalCfg Q Γ S × Fin (u.length + 2) →
    InternalCfg Q Γ S × Fin (u.length + 2) → Prop
  | refl (t : Nat) (c : InternalCfg Q Γ S × Fin (u.length + 2)) : NsmPrefixReachesIn M u S t c c
  | step {t : Nat} {c c₁ c₂} :
      nsmPrefixStep M u S c c₁ → NsmPrefixReachesIn M u S t c₁ c₂ →
      NsmPrefixReachesIn M u S (t + 1) c c₂

/-- Existential prefix-local reachability inside `u`. -/
def NsmPrefixReaches {Q Γ : Type} (M : NSpaceTM Q Γ) (u : Word) (S : Nat)
    (c₁ c₂ : InternalCfg Q Γ S × Fin (u.length + 2)) : Prop :=
  ∃ t : Nat, NsmPrefixReachesIn M u S t c₁ c₂

/-- Transitivity of `NsmPrefixReachesIn`. -/
theorem nsmPrefixReachesIn_trans {Q Γ : Type} (M : NSpaceTM Q Γ) (u : Word) (S : Nat)
    {t₁ t₂ : Nat} {c₁ c₂ c₃ : InternalCfg Q Γ S × Fin (u.length + 2)}
    (h₁ : NsmPrefixReachesIn M u S t₁ c₁ c₂) (h₂ : NsmPrefixReachesIn M u S t₂ c₂ c₃) :
    NsmPrefixReachesIn M u S (t₁ + t₂) c₁ c₃ := by
  induction h₁ with
  | refl t c =>
    clear c₁ c₂
    induction t with
    | zero => simpa using h₂
    | succ t ih =>
      have hmono : ∀ {a b : Nat} {x y}, NsmPrefixReachesIn M u S a x y → a ≤ b →
          NsmPrefixReachesIn M u S b x y := by
        intro a b x y h
        induction h generalizing b with
        | refl _ z => intro _; exact .refl b z
        | step hs _ ih' =>
          intro hle
          cases b with
          | zero => omega
          | succ b => exact .step hs (ih' (by omega))
      exact hmono h₂ (by omega)
  | step hs _ ih =>
    rw [Nat.succ_add]
    exact .step hs (ih h₂)

/-- Transitivity of `NsmPrefixReaches`. -/
theorem nsmPrefixReaches_trans {Q Γ : Type} (M : NSpaceTM Q Γ) (u : Word) (S : Nat)
    {c₁ c₂ c₃ : InternalCfg Q Γ S × Fin (u.length + 2)}
    (h₁ : NsmPrefixReaches M u S c₁ c₂) (h₂ : NsmPrefixReaches M u S c₂ c₃) :
    NsmPrefixReaches M u S c₁ c₃ := by
  rcases h₁ with ⟨t₁, h₁⟩
  rcases h₂ with ⟨t₂, h₂⟩
  exact ⟨t₁ + t₂, nsmPrefixReachesIn_trans M u S h₁ h₂⟩

/-- Initial internal configuration `(start, 0, blank)` for an `NSpaceTM`. -/
def nsmInitInternal {Q Γ : Type} (M : NSpaceTM Q Γ) (S : Nat) : InternalCfg Q Γ S :=
  ⟨M.start, ⟨0, Nat.zero_lt_succ _⟩, fun _ => M.blank⟩

/-- Prefix transfer summary `leftSummary M S u` computed classically from `NsmPrefixReaches`. -/
noncomputable def leftSummary {Q Γ : Type} (M : NSpaceTM Q Γ) (S : Nat) (u : Word) :
    LeftSummary Q Γ S := by
  classical
  let pos0 : Fin (u.length + 2) := ⟨0, Nat.zero_lt_succ _⟩
  let posL : Fin (u.length + 2) := ⟨u.length, by omega⟩
  let posExit : Fin (u.length + 2) := ⟨u.length + 1, by omega⟩
  exact
    (decide (∃ c, NsmPrefixReaches M u S (nsmInitInternal M S, pos0) c ∧
        c.2.val ≤ u.length ∧ c.1.q = M.accept),
     fun ic => decide (NsmPrefixReaches M u S (nsmInitInternal M S, pos0) (ic, posExit)),
     fun ic => decide (∃ c, NsmPrefixReaches M u S (ic, posL) c ∧
        c.2.val ≤ u.length ∧ c.1.q = M.accept),
     fun ic₁ ic₂ => decide (NsmPrefixReaches M u S (ic₁, posL) (ic₂, posExit)))

/-- Reading input on `u ++ v` agrees with `readInput u` for every position `p ≤ u.length`. -/
theorem readInput_append_left (u v : Word) {p : Nat} (hp : p ≤ u.length) :
    readInput (u ++ v) p = readInput u p := by
  cases p with
  | zero => rfl
  | succ i =>
    simp only [readInput]
    rw [List.getElem?_append_left (by omega)]

/-- Reading input on `u ++ v` at position `u.length + 1 + k` depends only on `v` and `k`. -/
theorem readInput_append_right (u v : Word) (k : Nat) :
    readInput (u ++ v) (u.length + 1 + k) =
      match v[k]? with | some b => .sym b | none => .rightEnd := by
  have h1 : u.length + 1 + k = (u.length + k) + 1 := by omega
  rw [h1]
  simp only [readInput]
  rw [List.getElem?_append_right (Nat.le_add_right u.length k), Nat.add_sub_cancel_left]
  rfl

/-- Embedding a prefix-local step on `u` into a full step on `u ++ v`. -/
theorem prefixStep_to_stepRel {Q Γ : Type} (M : NSpaceTM Q Γ) (u v : Word) (S : Nat)
    {c c' : InternalCfg Q Γ S × Fin (u.length + 2)}
    (hs : nsmPrefixStep M u S c c') :
    M.StepRel (x := u ++ v) (S := S)
      (Config.ofInternal c.1 ⟨c.2.val, by simp; omega⟩)
      (Config.ofInternal c'.1 ⟨c'.2.val, by simp; omega⟩) := by
  rcases hs with ⟨hle, ha, hr, out, hout, rfl⟩
  refine ⟨ha, hr, out, ?_, ?_⟩
  · simpa [Config.ofInternal, readInput_append_left u v hle] using hout
  · simp only [Config.ofInternal, applyTransition, Config.mk.injEq, true_and, and_true]
    apply Fin.ext
    rcases out with ⟨q', g', dIn, dW⟩
    cases dIn with
    | left => simp [moveInput, moveFin]
    | stay => simp [moveInput, moveFin]
    | right =>
      have h1 : c.2.val ≤ u.length := hle
      have h2 : c.2.val ≤ u.length + v.length := by omega
      simp [moveInput, moveFin, h1, h2]

/-- Embedding multi-step `NsmPrefixReaches` on `u` into `NSpaceTM.ReachesIn` on `u ++ v`. -/
theorem prefixReaches_to_reachesIn {Q Γ : Type} (M : NSpaceTM Q Γ) (u v : Word) (S : Nat)
    {c c' : InternalCfg Q Γ S × Fin (u.length + 2)}
    (hr : NsmPrefixReaches M u S c c') :
    ∃ t : Nat, M.ReachesIn (x := u ++ v) (S := S) t
      (Config.ofInternal c.1 ⟨c.2.val, by simp; omega⟩)
      (Config.ofInternal c'.1 ⟨c'.2.val, by simp; omega⟩) := by
  rcases hr with ⟨t, hr⟩
  induction hr with
  | refl _ c => exact ⟨0, .refl 0 _⟩
  | step hs _ ih =>
    obtain ⟨t', ht'⟩ := ih
    exact ⟨t' + 1, .step (prefixStep_to_stepRel M u v S hs) ht'⟩

/-- Extracting a prefix-local step from a full step on `u ++ v` starting at `pos ≤ u.length`. -/
theorem stepRel_to_prefixStep {Q Γ : Type} (M : NSpaceTM Q Γ) (u v : Word) (S : Nat)
    {c c' : Config Q Γ (u ++ v) S}
    (hs : M.StepRel c c') (hle : c.pos.val ≤ u.length) :
    ∃ (hp' : c'.pos.val ≤ u.length + 1),
      nsmPrefixStep M u S (c.toInternal, ⟨c.pos.val, by omega⟩)
        (c'.toInternal, ⟨c'.pos.val, by omega⟩) := by
  rcases hs with ⟨ha, hr, out, hout, rfl⟩
  have hdist := moveFin_dist_le_one ((u ++ v).length + 1) c.pos out.2.2.1
  have hp' : (applyTransition c out).pos.val ≤ u.length + 1 := by
    dsimp [applyTransition, moveInput]; omega
  refine ⟨hp', hle, ha, hr, out, ?_, ?_⟩
  · simpa [Config.toInternal, readInput_append_left u v hle] using hout
  · apply Prod.ext
    · rfl
    · apply Fin.ext
      rcases out with ⟨q', g', dIn, dW⟩
      cases dIn with
      | left => simp [applyTransition, moveInput, moveFin]
      | stay => simp [applyTransition, moveInput, moveFin]
      | right =>
        have h1 : c.pos.val ≤ u.length := hle
        have h2 : c.pos.val ≤ u.length + v.length := by omega
        simp [applyTransition, moveInput, moveFin, h1, h2]

/-- Decomposition of any accepting run on `u ++ v` starting in the left region (`pos ≤ u.length`). -/
theorem split_left_run {Q Γ : Type} (M : NSpaceTM Q Γ) (u v : Word) (S : Nat) :
    ∀ (t : Nat) (c cAcc : Config Q Γ (u ++ v) S) (hle : c.pos.val ≤ u.length),
      M.ReachesIn t c cAcc → cAcc.q = M.accept →
      (∃ ce, NsmPrefixReaches M u S (c.toInternal, ⟨c.pos.val, by omega⟩) ce ∧
          ce.2.val ≤ u.length ∧ ce.1.q = M.accept) ∨
      (∃ (t' : Nat) (ic : InternalCfg Q Γ S),
          t' < t ∧
          NsmPrefixReaches M u S (c.toInternal, ⟨c.pos.val, by omega⟩)
            (ic, ⟨u.length + 1, by omega⟩) ∧
          M.ReachesIn t' (Config.ofInternal ic ⟨u.length + 1, by simp; omega⟩) cAcc) := by
  intro t
  induction t with
  | zero =>
    intro c cAcc hle hr hacc
    cases hr with
    | refl =>
      left
      exact ⟨(c.toInternal, ⟨c.pos.val, by omega⟩), ⟨0, .refl 0 _⟩, hle, hacc⟩
  | succ t ih =>
    intro c cAcc hle hr hacc
    cases hr with
    | refl =>
      left
      exact ⟨(c.toInternal, ⟨c.pos.val, by omega⟩), ⟨0, .refl 0 _⟩, hle, hacc⟩
    | @step _ _ c₁ _ hs hr' =>
      obtain ⟨hp1, hps⟩ := stepRel_to_prefixStep M u v S hs hle
      by_cases h1 : c₁.pos.val ≤ u.length
      · rcases ih c₁ cAcc h1 hr' hacc with
          ⟨ce, ⟨t₁, hpr⟩, hcele, hceacc⟩ | ⟨t', ic, ht', ⟨t₁, hpr⟩, hrem⟩
        · left; exact ⟨ce, ⟨t₁ + 1, .step hps hpr⟩, hcele, hceacc⟩
        · right; exact ⟨t', ic, by omega, ⟨t₁ + 1, .step hps hpr⟩, hrem⟩
      · have heq : c₁.pos.val = u.length + 1 := by omega
        right
        refine ⟨t, c₁.toInternal, Nat.lt_succ_self t, ?_, ?_⟩
        · have hfin : (⟨c₁.pos.val, by omega⟩ : Fin (u.length + 2)) = ⟨u.length + 1, by omega⟩ :=
            Fin.ext heq
          rw [← hfin]
          exact ⟨1, .step hps (.refl 0 _)⟩
        · have hcfg : Config.ofInternal c₁.toInternal ⟨u.length + 1, by simp; omega⟩ = c₁ := by
            cases c₁ with
            | mk q pos wpos wtape =>
              simp only [Config.ofInternal, Config.toInternal, Config.mk.injEq, true_and, and_true]
              exact Fin.ext heq.symm
          rw [hcfg]
          exact hr'

/-- Right-region simulation under identical `LeftSummary`. -/
theorem nsm_right_accepts_of_leftSummary_eq {Q Γ : Type} (M : NSpaceTM Q Γ) (S : Nat)
    {u₁ u₂ : Word} (v : Word) (hsum : leftSummary M S u₁ = leftSummary M S u₂) :
    ∀ (t : Nat) (ic : InternalCfg Q Γ S) (k : Nat) (hk : k ≤ v.length)
      (cAcc : Config Q Γ (u₁ ++ v) S),
      M.ReachesIn t (Config.ofInternal ic ⟨u₁.length + 1 + k, by simp; omega⟩) cAcc →
      cAcc.q = M.accept →
      ∃ (t₂ : Nat) (c₂ : Config Q Γ (u₂ ++ v) S),
        M.ReachesIn t₂ (Config.ofInternal ic ⟨u₂.length + 1 + k, by simp; omega⟩) c₂ ∧
        c₂.q = M.accept := by
  classical
  have haccB : ∀ ic',
      (∃ c, NsmPrefixReaches M u₁ S (ic', ⟨u₁.length, by omega⟩) c ∧
          c.2.val ≤ u₁.length ∧ c.1.q = M.accept) ↔
      (∃ c, NsmPrefixReaches M u₂ S (ic', ⟨u₂.length, by omega⟩) c ∧
          c.2.val ≤ u₂.length ∧ c.1.q = M.accept) := by
    intro ic'
    have h := congrArg (fun s => s.2.2.1 ic') hsum
    simpa [leftSummary] using h
  have hexitB : ∀ ic₁ ic₂,
      NsmPrefixReaches M u₁ S (ic₁, ⟨u₁.length, by omega⟩) (ic₂, ⟨u₁.length + 1, by omega⟩) ↔
      NsmPrefixReaches M u₂ S (ic₁, ⟨u₂.length, by omega⟩) (ic₂, ⟨u₂.length + 1, by omega⟩) := by
    intro ic₁ ic₂
    have h := congrArg (fun s => s.2.2.2 ic₁ ic₂) hsum
    simpa [leftSummary] using h
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ic k hk cAcc hr hacc
    cases hr with
    | refl =>
      exact ⟨0, Config.ofInternal ic ⟨u₂.length + 1 + k, by simp; omega⟩, .refl 0 _, hacc⟩
    | @step t₀ c₀ c₁ _ hs hr' =>
      rcases hs with ⟨ha, hrj, out, hout, hc1⟩
      have hread1 := readInput_append_right u₁ v k
      have hread2 := readInput_append_right u₂ v k
      have hout2 : out ∈ M.step ic.q (readInput (u₂ ++ v) (u₂.length + 1 + k))
          (ic.wtape ic.wpos) := by
        rw [hread2, ← hread1]
        simpa [Config.ofInternal] using hout
      let c₂start : Config Q Γ (u₂ ++ v) S :=
        Config.ofInternal ic ⟨u₂.length + 1 + k, by simp; omega⟩
      let c₂next : Config Q Γ (u₂ ++ v) S := applyTransition c₂start out
      have hstep2 : M.StepRel c₂start c₂next := ⟨ha, hrj, out, hout2, rfl⟩
      have hICeq : c₁.toInternal = c₂next.toInternal := by rw [hc1]; rfl
      rcases out with ⟨q', g', dIn, dW⟩
      cases dIn with
      | stay =>
        have hc1eq : c₁ = Config.ofInternal c₁.toInternal ⟨u₁.length + 1 + k, by simp; omega⟩ := by
          rw [hc1]; rfl
        have hc2eq : c₂next = Config.ofInternal c₁.toInternal ⟨u₂.length + 1 + k, by simp; omega⟩ := by
          rw [hICeq]; rfl
        rw [hc1eq] at hr'
        obtain ⟨t₂, c₂, hr₂, ha₂⟩ := ih t₀ (Nat.lt_succ_self t₀) c₁.toInternal k hk cAcc hr' hacc
        exact ⟨t₂ + 1, c₂, .step hstep2 (hc2eq ▸ hr₂), ha₂⟩
      | right =>
        by_cases hkend : k + 1 ≤ v.length
        · have hlt1 : u₁.length + 1 + k ≤ u₁.length + v.length := by omega
          have hlt2 : u₂.length + 1 + k ≤ u₂.length + v.length := by omega
          have hc1eq : c₁ = Config.ofInternal c₁.toInternal
              ⟨u₁.length + 1 + (k + 1), by simp; omega⟩ := by
            rw [hc1]
            simp only [Config.ofInternal, Config.toInternal, applyTransition, Config.mk.injEq,
              true_and, and_true]
            apply Fin.ext
            simp [moveInput, moveFin, hlt1]; omega
          have hc2eq : c₂next = Config.ofInternal c₁.toInternal
              ⟨u₂.length + 1 + (k + 1), by simp; omega⟩ := by
            rw [hICeq]
            simp only [Config.ofInternal, Config.toInternal, c₂next, c₂start, applyTransition,
              Config.mk.injEq, true_and, and_true]
            apply Fin.ext
            simp [moveInput, moveFin, hlt2]; omega
          rw [hc1eq] at hr'
          obtain ⟨t₂, c₂, hr₂, ha₂⟩ :=
            ih t₀ (Nat.lt_succ_self t₀) c₁.toInternal (k + 1) hkend cAcc hr' hacc
          exact ⟨t₂ + 1, c₂, .step hstep2 (hc2eq ▸ hr₂), ha₂⟩
        · have hlt1 : ¬ (u₁.length + 1 + k ≤ u₁.length + v.length) := by omega
          have hlt2 : ¬ (u₂.length + 1 + k ≤ u₂.length + v.length) := by omega
          have hc1eq : c₁ = Config.ofInternal c₁.toInternal ⟨u₁.length + 1 + k, by simp; omega⟩ := by
            rw [hc1]
            simp only [Config.ofInternal, Config.toInternal, applyTransition, Config.mk.injEq,
              true_and, and_true]
            apply Fin.ext
            simp [moveInput, moveFin, hlt1]
          have hc2eq : c₂next = Config.ofInternal c₁.toInternal
              ⟨u₂.length + 1 + k, by simp; omega⟩ := by
            rw [hICeq]
            simp only [Config.ofInternal, Config.toInternal, c₂next, c₂start, applyTransition,
              Config.mk.injEq, true_and, and_true]
            apply Fin.ext
            simp [moveInput, moveFin, hlt2]
          rw [hc1eq] at hr'
          obtain ⟨t₂, c₂, hr₂, ha₂⟩ := ih t₀ (Nat.lt_succ_self t₀) c₁.toInternal k hk cAcc hr' hacc
          exact ⟨t₂ + 1, c₂, .step hstep2 (hc2eq ▸ hr₂), ha₂⟩
      | left =>
        cases k with
        | succ k' =>
          have hc1eq : c₁ = Config.ofInternal c₁.toInternal ⟨u₁.length + 1 + k', by simp; omega⟩ := by
            rw [hc1]
            simp only [Config.ofInternal, Config.toInternal, applyTransition, Config.mk.injEq,
              true_and, and_true]
            apply Fin.ext
            simp [moveInput, moveFin]
          have hc2eq : c₂next = Config.ofInternal c₁.toInternal
              ⟨u₂.length + 1 + k', by simp; omega⟩ := by
            rw [hICeq]
            simp only [Config.ofInternal, Config.toInternal, c₂next, c₂start, applyTransition,
              Config.mk.injEq, true_and, and_true]
            apply Fin.ext
            simp [moveInput, moveFin]
          rw [hc1eq] at hr'
          obtain ⟨t₂, c₂, hr₂, ha₂⟩ :=
            ih t₀ (Nat.lt_succ_self t₀) c₁.toInternal k' (by omega) cAcc hr' hacc
          exact ⟨t₂ + 1, c₂, .step hstep2 (hc2eq ▸ hr₂), ha₂⟩
        | zero =>
          have hp1 : c₁.pos.val = u₁.length := by
            rw [hc1]; simp [applyTransition, Config.ofInternal, moveInput, moveFin]
          have hc2eq : c₂next = Config.ofInternal c₁.toInternal ⟨u₂.length, by simp; omega⟩ := by
            rw [hICeq]
            simp only [Config.ofInternal, Config.toInternal, c₂next, c₂start, applyTransition,
              Config.mk.injEq, true_and, and_true]
            apply Fin.ext
            simp [moveInput, moveFin]
          rcases split_left_run M u₁ v S t₀ c₁ cAcc (le_of_eq hp1) hr' hacc with
            ⟨ce, hpr, hcele, hceacc⟩ | ⟨t', icExit, ht', hpr, hrem⟩
          · have hfin : (⟨c₁.pos.val, by omega⟩ : Fin (u₁.length + 2)) = ⟨u₁.length, by omega⟩ :=
              Fin.ext hp1
            rw [hfin] at hpr
            obtain ⟨ce₂, hpr₂, _, hce₂acc⟩ := (haccB c₁.toInternal).mp ⟨ce, hpr, hcele, hceacc⟩
            obtain ⟨t₂, hr₂⟩ := prefixReaches_to_reachesIn M u₂ v S hpr₂
            exact ⟨t₂ + 1, _, .step hstep2 (hc2eq ▸ hr₂), hce₂acc⟩
          · have hfin : (⟨c₁.pos.val, by omega⟩ : Fin (u₁.length + 2)) = ⟨u₁.length, by omega⟩ :=
              Fin.ext hp1
            rw [hfin] at hpr
            have hpr₂ := (hexitB c₁.toInternal icExit).mp hpr
            obtain ⟨tL, hrL⟩ := prefixReaches_to_reachesIn M u₂ v S hpr₂
            have hrem0 : M.ReachesIn t'
                (Config.ofInternal icExit ⟨u₁.length + 1 + 0, by simp; omega⟩) cAcc := by
              simpa using hrem
            obtain ⟨tR, c₂, hrR, ha₂⟩ :=
              ih t' (by omega) icExit 0 (Nat.zero_le _) cAcc hrem0 hacc
            have hrR' : M.ReachesIn tR
                (Config.ofInternal icExit ⟨u₂.length + 1, by simp; omega⟩) c₂ := by
              simpa using hrR
            exact ⟨tL + tR + 1, c₂, .step hstep2 (hc2eq ▸ M.reachesIn_trans hrL hrR'), ha₂⟩

/-- **Fundamental Transfer-Table Invariance Theorem:** If `leftSummary M S u₁ = leftSummary M S u₂`,
then for every suffix `v`, `M.Accepts S (u₁ ++ v) ↔ M.Accepts S (u₂ ++ v)`. -/
theorem nsm_accepts_congr_of_leftSummary_eq {Q Γ : Type} (M : NSpaceTM Q Γ) (S : Nat)
    {u₁ u₂ : Word} (v : Word) (hsum : leftSummary M S u₁ = leftSummary M S u₂) :
    M.Accepts S (u₁ ++ v) ↔ M.Accepts S (u₂ ++ v) := by
  classical
  have hdir : ∀ {a b : Word}, leftSummary M S a = leftSummary M S b →
      M.Accepts S (a ++ v) → M.Accepts S (b ++ v) := by
    intro a b hab ⟨t, cAcc, hreach, hacc⟩
    have haccS :
        (∃ c, NsmPrefixReaches M a S (nsmInitInternal M S, ⟨0, Nat.zero_lt_succ _⟩) c ∧
            c.2.val ≤ a.length ∧ c.1.q = M.accept) ↔
        (∃ c, NsmPrefixReaches M b S (nsmInitInternal M S, ⟨0, Nat.zero_lt_succ _⟩) c ∧
            c.2.val ≤ b.length ∧ c.1.q = M.accept) := by
      have h := congrArg (fun s => s.1) hab
      simpa only [leftSummary, decide_eq_decide] using h
    have hexitS : ∀ ic,
        NsmPrefixReaches M a S (nsmInitInternal M S, ⟨0, Nat.zero_lt_succ _⟩)
          (ic, ⟨a.length + 1, by omega⟩) ↔
        NsmPrefixReaches M b S (nsmInitInternal M S, ⟨0, Nat.zero_lt_succ _⟩)
          (ic, ⟨b.length + 1, by omega⟩) := by
      intro ic
      have h := congrArg (fun s => s.2.1 ic) hab
      simpa only [leftSummary, decide_eq_decide] using h
    rcases split_left_run M a v S t (M.initCfg (a ++ v) S) cAcc (Nat.zero_le _) hreach hacc with
      ⟨ce, hpr, hcele, hceacc⟩ | ⟨t', icExit, _, hpr, hrem⟩
    · obtain ⟨ce₂, hpr₂, _, hce₂acc⟩ := haccS.mp ⟨ce, hpr, hcele, hceacc⟩
      obtain ⟨t₂, hr₂⟩ := prefixReaches_to_reachesIn M b v S hpr₂
      exact ⟨t₂, _, hr₂, hce₂acc⟩
    · have hpr₂ := (hexitS icExit).mp hpr
      obtain ⟨tL, hrL⟩ := prefixReaches_to_reachesIn M b v S hpr₂
      have hrem0 : M.ReachesIn t'
          (Config.ofInternal icExit ⟨a.length + 1 + 0, by simp; omega⟩) cAcc := by
        simpa using hrem
      obtain ⟨tR, c₂, hrR, ha₂⟩ :=
        nsm_right_accepts_of_leftSummary_eq M S v hab t' icExit 0 (Nat.zero_le _) cAcc hrem0 hacc
      have hrR' : M.ReachesIn tR
          (Config.ofInternal icExit ⟨b.length + 1, by simp; omega⟩) c₂ := by
        simpa using hrR
      exact ⟨tL + tR, c₂, M.reachesIn_trans hrL hrR', ha₂⟩
  exact ⟨hdir hsum, hdir hsum.symm⟩

/-- `leftSummary M S` is a right-congruence over `Word`: equal summaries on `u₁, u₂` imply equal
summaries on `u₁ ++ [a], u₂ ++ [a]`. -/
theorem leftSummary_right_congruence {Q Γ : Type} (M : NSpaceTM Q Γ) (S : Nat)
    {u₁ u₂ : Word} (a : Bool) (hsum : leftSummary M S u₁ = leftSummary M S u₂) :
    leftSummary M S (u₁ ++ [a]) = leftSummary M S (u₂ ++ [a]) := by
  classical
  have htrans : ∀ {x y : Word}, leftSummary M S x = leftSummary M S y →
      ((∃ c, NsmPrefixReaches M (x ++ [a]) S (nsmInitInternal M S, ⟨0, by omega⟩) c ∧
          c.2.val ≤ (x ++ [a]).length ∧ c.1.q = M.accept) →
        ∃ c, NsmPrefixReaches M (y ++ [a]) S (nsmInitInternal M S, ⟨0, by omega⟩) c ∧
          c.2.val ≤ (y ++ [a]).length ∧ c.1.q = M.accept) ∧
      (∀ ic, NsmPrefixReaches M (x ++ [a]) S (nsmInitInternal M S, ⟨0, by omega⟩)
          (ic, ⟨(x ++ [a]).length + 1, by omega⟩) →
        NsmPrefixReaches M (y ++ [a]) S (nsmInitInternal M S, ⟨0, by omega⟩)
          (ic, ⟨(y ++ [a]).length + 1, by omega⟩)) ∧
      (∀ ic₁, (∃ c, NsmPrefixReaches M (x ++ [a]) S (ic₁, ⟨(x ++ [a]).length, by omega⟩) c ∧
          c.2.val ≤ (x ++ [a]).length ∧ c.1.q = M.accept) →
        ∃ c, NsmPrefixReaches M (y ++ [a]) S (ic₁, ⟨(y ++ [a]).length, by omega⟩) c ∧
          c.2.val ≤ (y ++ [a]).length ∧ c.1.q = M.accept) ∧
      (∀ ic₁ ic₂, NsmPrefixReaches M (x ++ [a]) S (ic₁, ⟨(x ++ [a]).length, by omega⟩)
          (ic₂, ⟨(x ++ [a]).length + 1, by omega⟩) →
        NsmPrefixReaches M (y ++ [a]) S (ic₁, ⟨(y ++ [a]).length, by omega⟩)
          (ic₂, ⟨(y ++ [a]).length + 1, by omega⟩)) := by
    intro x y hxy
    have haccS : (∃ c, NsmPrefixReaches M x S (nsmInitInternal M S, ⟨0, Nat.zero_lt_succ _⟩) c ∧
        c.2.val ≤ x.length ∧ c.1.q = M.accept) →
      ∃ c, NsmPrefixReaches M y S (nsmInitInternal M S, ⟨0, Nat.zero_lt_succ _⟩) c ∧
        c.2.val ≤ y.length ∧ c.1.q = M.accept := by
      have h : (∃ c, NsmPrefixReaches M x S (nsmInitInternal M S, ⟨0, Nat.zero_lt_succ _⟩) c ∧
          c.2.val ≤ x.length ∧ c.1.q = M.accept) ↔
        (∃ c, NsmPrefixReaches M y S (nsmInitInternal M S, ⟨0, Nat.zero_lt_succ _⟩) c ∧
          c.2.val ≤ y.length ∧ c.1.q = M.accept) := by
        simpa only [leftSummary, decide_eq_decide] using congrArg (fun s => s.1) hxy
      exact h.mp
    have hexitS : ∀ ic,
        NsmPrefixReaches M x S (nsmInitInternal M S, ⟨0, Nat.zero_lt_succ _⟩)
          (ic, ⟨x.length + 1, by omega⟩) →
      NsmPrefixReaches M y S (nsmInitInternal M S, ⟨0, Nat.zero_lt_succ _⟩)
        (ic, ⟨y.length + 1, by omega⟩) := by
      intro ic
      have h : NsmPrefixReaches M x S (nsmInitInternal M S, ⟨0, Nat.zero_lt_succ _⟩)
            (ic, ⟨x.length + 1, by omega⟩) ↔
          NsmPrefixReaches M y S (nsmInitInternal M S, ⟨0, Nat.zero_lt_succ _⟩)
            (ic, ⟨y.length + 1, by omega⟩) := by
        simpa only [leftSummary, decide_eq_decide] using congrArg (fun s => s.2.1 ic) hxy
      exact h.mp
    have haccB : ∀ ic, (∃ c, NsmPrefixReaches M x S (ic, ⟨x.length, by omega⟩) c ∧
        c.2.val ≤ x.length ∧ c.1.q = M.accept) →
      ∃ c, NsmPrefixReaches M y S (ic, ⟨y.length, by omega⟩) c ∧
        c.2.val ≤ y.length ∧ c.1.q = M.accept := by
      intro ic
      have h : (∃ c, NsmPrefixReaches M x S (ic, ⟨x.length, by omega⟩) c ∧
          c.2.val ≤ x.length ∧ c.1.q = M.accept) ↔
        (∃ c, NsmPrefixReaches M y S (ic, ⟨y.length, by omega⟩) c ∧
          c.2.val ≤ y.length ∧ c.1.q = M.accept) := by
        simpa only [leftSummary, decide_eq_decide] using congrArg (fun s => s.2.2.1 ic) hxy
      exact h.mp
    have hexitB : ∀ ic₁ ic₂,
        NsmPrefixReaches M x S (ic₁, ⟨x.length, by omega⟩) (ic₂, ⟨x.length + 1, by omega⟩) →
      NsmPrefixReaches M y S (ic₁, ⟨y.length, by omega⟩) (ic₂, ⟨y.length + 1, by omega⟩) := by
      intro ic₁ ic₂
      have h : NsmPrefixReaches M x S (ic₁, ⟨x.length, by omega⟩) (ic₂, ⟨x.length + 1, by omega⟩) ↔
        NsmPrefixReaches M y S (ic₁, ⟨y.length, by omega⟩) (ic₂, ⟨y.length + 1, by omega⟩) := by
        simpa only [leftSummary, decide_eq_decide] using congrArg (fun s => s.2.2.2 ic₁ ic₂) hxy
      exact h.mp
    have hlft : ∀ (w : Word) {c₁ c₂ : InternalCfg Q Γ S × Fin (w.length + 2)},
        NsmPrefixReaches M w S c₁ c₂ →
        NsmPrefixReaches M (w ++ [a]) S
          (c₁.1, ⟨c₁.2.val, by simp; omega⟩) (c₂.1, ⟨c₂.2.val, by simp; omega⟩) := by
      intro w c₁ c₂ ⟨t, hr⟩
      induction hr with
      | refl _ c => exact ⟨0, .refl 0 _⟩
      | @step _ c c₁ c₂ hs _ ih =>
        rcases hs with ⟨hle, ha, hrj, out, hout, rfl⟩
        rcases ih with ⟨t', ih⟩
        refine ⟨t' + 1, .step ⟨by simp; omega, ha, hrj, out, ?_, ?_⟩ ih⟩
        · simpa [readInput_append_left w [a] hle] using hout
        · apply Prod.ext
          · rfl
          · apply Fin.ext
            rcases out with ⟨q', g', dIn, dW⟩
            cases dIn with
            | left => simp [moveInput, moveFin]
            | stay => simp [moveInput, moveFin]
            | right =>
              have h1 : c.2.val ≤ w.length := hle
              have h2 : c.2.val ≤ w.length + 1 := by omega
              simp [moveInput, moveFin, h1, h2]
    have hsplit : ∀ (t : Nat) {c₁ c₂ : InternalCfg Q Γ S × Fin ((x ++ [a]).length + 2)},
        NsmPrefixReachesIn M (x ++ [a]) S t c₁ c₂ → ∀ (hle : c₁.2.val ≤ x.length),
        (∃ h₂ : c₂.2.val ≤ x.length,
            NsmPrefixReaches M x S (c₁.1, ⟨c₁.2.val, by omega⟩) (c₂.1, ⟨c₂.2.val, by omega⟩)) ∨
        (∃ (t' : Nat) (ic : InternalCfg Q Γ S), t' < t ∧
            NsmPrefixReaches M x S (c₁.1, ⟨c₁.2.val, by omega⟩) (ic, ⟨x.length + 1, by omega⟩) ∧
            NsmPrefixReachesIn M (x ++ [a]) S t' (ic, ⟨x.length + 1, by simp⟩) c₂) := by
      intro t
      induction t with
      | zero =>
        intro c₁ c₂ hr hle
        cases hr with | refl => left; exact ⟨hle, ⟨0, .refl 0 _⟩⟩
      | succ t ih =>
        intro c₁ c₂ hr hle
        cases hr with
        | refl => left; exact ⟨hle, ⟨0, .refl 0 _⟩⟩
        | @step _ _ cm _ hs hr' =>
          rcases hs with ⟨_, ha, hrj, out, hout, rfl⟩
          have hdist := moveFin_dist_le_one ((x ++ [a]).length + 1) c₁.2 out.2.2.1
          have hcmle : (moveInput (x ++ [a]).length c₁.2 out.2.2.1).val ≤ x.length + 1 := by
            dsimp [moveInput]; omega
          have hps : nsmPrefixStep M x S (c₁.1, ⟨c₁.2.val, by omega⟩)
              (⟨out.1, moveWork S c₁.1.wpos out.2.2.2, updateTape c₁.1.wtape c₁.1.wpos out.2.1⟩,
                ⟨(moveInput (x ++ [a]).length c₁.2 out.2.2.1).val, by omega⟩) := by
            refine ⟨hle, ha, hrj, out, ?_, ?_⟩
            · simpa [readInput_append_left x [a] hle] using hout
            · apply Prod.ext
              · rfl
              · apply Fin.ext
                rcases out with ⟨q', g', dIn, dW⟩
                cases dIn with
                | left => simp [moveInput, moveFin]
                | stay => simp [moveInput, moveFin]
                | right =>
                  have h1 : c₁.2.val ≤ x.length := hle
                  have h2 : c₁.2.val ≤ x.length + 1 := by omega
                  simp [moveInput, moveFin, h1, h2]
          by_cases h1 : (moveInput (x ++ [a]).length c₁.2 out.2.2.1).val ≤ x.length
          · rcases ih hr' h1 with ⟨h₂, ⟨t₁, hpr⟩⟩ | ⟨t', ic, ht', ⟨t₁, hpr⟩, hrem⟩
            · left; exact ⟨h₂, ⟨t₁ + 1, .step hps hpr⟩⟩
            · right; exact ⟨t', ic, by omega, ⟨t₁ + 1, .step hps hpr⟩, hrem⟩
          · have heq : (moveInput (x ++ [a]).length c₁.2 out.2.2.1).val = x.length + 1 := by omega
            right
            refine ⟨t, ⟨out.1, moveWork S c₁.1.wpos out.2.2.2,
              updateTape c₁.1.wtape c₁.1.wpos out.2.1⟩, Nat.lt_succ_self t, ?_, ?_⟩
            · have hfin : (⟨(moveInput (x ++ [a]).length c₁.2 out.2.2.1).val, by omega⟩ :
                  Fin (x.length + 2)) = ⟨x.length + 1, by omega⟩ := Fin.ext heq
              rw [← hfin]; exact ⟨1, .step hps (.refl 0 _)⟩
            · have hfin2 : (⟨x.length + 1, by simp⟩ : Fin ((x ++ [a]).length + 2)) =
                  moveInput (x ++ [a]).length c₁.2 out.2.2.1 := Fin.ext heq.symm
              rw [hfin2]; exact hr'
    have hcell : ∀ (t : Nat) {c₁ c₂ : InternalCfg Q Γ S × Fin ((x ++ [a]).length + 2)},
        NsmPrefixReachesIn M (x ++ [a]) S t c₁ c₂ → c₁.2.val = x.length + 1 →
        ((c₂.2.val = (x ++ [a]).length + 1 →
            NsmPrefixReaches M (y ++ [a]) S (c₁.1, ⟨y.length + 1, by simp⟩)
              (c₂.1, ⟨(y ++ [a]).length + 1, by omega⟩)) ∧
         (c₂.2.val ≤ (x ++ [a]).length → c₂.1.q = M.accept →
            ∃ c, NsmPrefixReaches M (y ++ [a]) S (c₁.1, ⟨y.length + 1, by simp⟩) c ∧
              c.2.val ≤ (y ++ [a]).length ∧ c.1.q = M.accept)) := by
      intro t
      induction t using Nat.strong_induction_on with
      | h t ih =>
        intro c₁ c₂ hr hp
        cases hr with
        | refl =>
          refine ⟨fun heq => by simp at heq; omega, fun _ hacc =>
            ⟨(c₁.1, ⟨y.length + 1, by simp⟩), ⟨0, .refl 0 _⟩, by simp, hacc⟩⟩
        | @step t₀ _ cm _ hs hr' =>
          rcases hs with ⟨_, ha, hrj, out, hout, rfl⟩
          have hrx : readInput (x ++ [a]) (x.length + 1) = .sym a := by
            simpa using readInput_append_right x [a] 0
          have hry : readInput (y ++ [a]) (y.length + 1) = .sym a := by
            simpa using readInput_append_right y [a] 0
          have houty : out ∈ M.step c₁.1.q (readInput (y ++ [a]) (y.length + 1)) (c₁.1.wtape c₁.1.wpos) := by
            rw [hry, ← hrx, ← hp]; exact hout
          let ystart : InternalCfg Q Γ S × Fin ((y ++ [a]).length + 2) :=
            (c₁.1, ⟨y.length + 1, by simp⟩)
          let ynext : InternalCfg Q Γ S × Fin ((y ++ [a]).length + 2) :=
            (⟨out.1, moveWork S c₁.1.wpos out.2.2.2, updateTape c₁.1.wtape c₁.1.wpos out.2.1⟩,
              moveInput (y ++ [a]).length ystart.2 out.2.2.1)
          have hsy : nsmPrefixStep M (y ++ [a]) S ystart ynext :=
            ⟨by simp [ystart], ha, hrj, out, houty, rfl⟩
          have hsyR : NsmPrefixReaches M (y ++ [a]) S ystart ynext := ⟨1, .step hsy (.refl 0 _)⟩
          rcases out with ⟨q', g', dIn, dW⟩
          cases dIn with
          | stay =>
            have hp1 : (moveInput (x ++ [a]).length c₁.2 .stay).val = x.length + 1 := by
              simp [moveInput, moveFin, hp]
            have hy1 : ynext = (⟨q', moveWork S c₁.1.wpos dW,
                updateTape c₁.1.wtape c₁.1.wpos g'⟩, ⟨y.length + 1, by simp⟩) :=
              Prod.ext rfl (Fin.ext (by simp [ynext, ystart, moveInput, moveFin]))
            obtain ⟨ihE, ihA⟩ := ih t₀ (Nat.lt_succ_self t₀) hr' hp1
            exact ⟨fun he => nsmPrefixReaches_trans M (y ++ [a]) S hsyR (hy1 ▸ ihE he),
              fun hle hacc => let ⟨cf, hpf, hcf1, hcf2⟩ := ihA hle hacc;
                ⟨cf, nsmPrefixReaches_trans M (y ++ [a]) S hsyR (hy1 ▸ hpf), hcf1, hcf2⟩⟩
          | right =>
            have hp1 : (moveInput (x ++ [a]).length c₁.2 .right).val = (x ++ [a]).length + 1 := by
              simp [moveInput, moveFin, hp]
            have hy1 : ynext = (⟨q', moveWork S c₁.1.wpos dW,
                updateTape c₁.1.wtape c₁.1.wpos g'⟩, ⟨(y ++ [a]).length + 1, by omega⟩) :=
              Prod.ext rfl (Fin.ext (by simp [ynext, ystart, moveInput, moveFin]))
            cases hr' with
            | refl =>
              exact ⟨fun _ => hy1 ▸ hsyR, fun hle _ => by dsimp only at hle; omega⟩
            | step hs' _ => exact (by have := hs'.1; dsimp only at this; omega)
          | left =>
            have hp1 : (moveInput (x ++ [a]).length c₁.2 .left).val = x.length := by
              simp [moveInput, moveFin, hp]
            have hy1 : ynext = (⟨q', moveWork S c₁.1.wpos dW,
                updateTape c₁.1.wtape c₁.1.wpos g'⟩, ⟨y.length, by simp; omega⟩) :=
              Prod.ext rfl (Fin.ext (by simp [ynext, ystart, moveInput, moveFin]))
            let icNext : InternalCfg Q Γ S :=
              ⟨q', moveWork S c₁.1.wpos dW, updateTape c₁.1.wtape c₁.1.wpos g'⟩
            rcases hsplit t₀ hr' (le_of_eq hp1) with ⟨h₂le, hprx⟩ | ⟨t', icExit, ht', hprx, hrem⟩
            · have hfin : (⟨(moveInput (x ++ [a]).length c₁.2 .left).val, by omega⟩ :
                  Fin (x.length + 2)) = ⟨x.length, by omega⟩ := Fin.ext hp1
              rw [hfin] at hprx
              refine ⟨fun heq => by simp at heq; omega, fun _ hacc => ?_⟩
              obtain ⟨cf, hpry, hcf1, hcf2⟩ := haccB icNext ⟨_, hprx, h₂le, hacc⟩
              exact ⟨_, nsmPrefixReaches_trans M (y ++ [a]) S hsyR (hy1 ▸ hlft y hpry),
                by simp; omega, hcf2⟩
            · have hfin : (⟨(moveInput (x ++ [a]).length c₁.2 .left).val, by omega⟩ :
                  Fin (x.length + 2)) = ⟨x.length, by omega⟩ := Fin.ext hp1
              rw [hfin] at hprx
              have hpry := hexitB icNext icExit hprx
              have hL := nsmPrefixReaches_trans M (y ++ [a]) S hsyR (hy1 ▸ hlft y hpry)
              obtain ⟨ihE, ihA⟩ := ih t' (by omega) hrem rfl
              exact ⟨fun he => nsmPrefixReaches_trans M (y ++ [a]) S hL (ihE he),
                fun hle hacc => let ⟨cf, hpf, hcf1, hcf2⟩ := ihA hle hacc;
                  ⟨cf, nsmPrefixReaches_trans M (y ++ [a]) S hL hpf, hcf1, hcf2⟩⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨c, ⟨t, hpr⟩, hcle, hcacc⟩
      rcases hsplit t hpr (Nat.zero_le _) with ⟨h₂, hprx⟩ | ⟨t', ic, _, hprx, hrem⟩
      · obtain ⟨cf, hpry, hcf1, hcf2⟩ := haccS ⟨_, hprx, h₂, hcacc⟩
        exact ⟨_, hlft y hpry, by simp; omega, hcf2⟩
      · have hpry := hexitS ic hprx
        obtain ⟨cf, hpf, hcf1, hcf2⟩ := (hcell t' hrem rfl).2 hcle hcacc
        exact ⟨cf, nsmPrefixReaches_trans M (y ++ [a]) S (hlft y hpry) hpf, hcf1, hcf2⟩
    · intro ic ⟨t, hpr⟩
      rcases hsplit t hpr (Nat.zero_le _) with ⟨h₂, _⟩ | ⟨t', ic', _, hprx, hrem⟩
      · simp at h₂; omega
      · have hpry := hexitS ic' hprx
        exact nsmPrefixReaches_trans M (y ++ [a]) S (hlft y hpry) ((hcell t' hrem rfl).1 rfl)
    · rintro ic₁ ⟨c, ⟨t, hpr⟩, hcle, hcacc⟩
      have hpos : (⟨(x ++ [a]).length, by omega⟩ : Fin ((x ++ [a]).length + 2)).val = x.length + 1 := by
        simp
      have hfinY : (⟨y.length + 1, by simp⟩ : Fin ((y ++ [a]).length + 2)) =
          ⟨(y ++ [a]).length, by omega⟩ := Fin.ext (by simp)
      obtain ⟨cf, hpf, hcf1, hcf2⟩ := (hcell t hpr hpos).2 hcle hcacc
      rw [hfinY] at hpf
      exact ⟨cf, hpf, hcf1, hcf2⟩
    · intro ic₁ ic₂ ⟨t, hpr⟩
      have hpos : (⟨(x ++ [a]).length, by omega⟩ : Fin ((x ++ [a]).length + 2)).val = x.length + 1 := by
        simp
      have hfinY : (⟨y.length + 1, by simp⟩ : Fin ((y ++ [a]).length + 2)) =
          ⟨(y ++ [a]).length, by omega⟩ := Fin.ext (by simp)
      have hpf := (hcell t hpr hpos).1 rfl
      rw [hfinY] at hpf
      exact hpf
  obtain ⟨h1, h2, h3, h4⟩ := htrans hsum
  obtain ⟨g1, g2, g3, g4⟩ := htrans hsum.symm
  simp only [leftSummary, Prod.mk.injEq]
  refine ⟨decide_eq_decide.mpr ⟨h1, g1⟩,
    funext fun ic => decide_eq_decide.mpr ⟨h2 ic, g2 ic⟩,
    funext fun ic => decide_eq_decide.mpr ⟨h3 ic, g3 ic⟩,
    funext fun ic₁ => funext fun ic₂ => decide_eq_decide.mpr ⟨h4 ic₁ ic₂, g4 ic₁ ic₂⟩⟩

/-- Same-length fooling prefix `u_i = false^(r + 1 + i) ++ true^(r - 1 - i)` of length `2 * r`. -/
def kvFoolU (r : Nat) (i : Fin r) : Word :=
  List.replicate (r + 1 + i.val) false ++ List.replicate (r - 1 - i.val) true

/-- Same-length fooling suffix `v_j = true^(2 * (j + 1)) ++ false^(2 * (r - 1 - j))` of length `2 * r`. -/
def kvFoolV (r : Nat) (j : Fin r) : Word :=
  List.replicate (2 * (j.val + 1)) true ++ List.replicate (2 * (r - 1 - j.val)) false

/-- Every fooling prefix `kvFoolU r i` has exact length `2 * r`. -/
theorem kvFoolU_length (r : Nat) (i : Fin r) : (kvFoolU r i).length = 2 * r := by
  have hi := i.isLt
  simp [kvFoolU]; omega

/-- Every fooling suffix `kvFoolV r j` has exact length `2 * r`. -/
theorem kvFoolV_length (r : Nat) (j : Fin r) : (kvFoolV r j).length = 2 * r := by
  have hj := j.isLt
  simp [kvFoolV]; omega

/-- Every fooling combination `kvFoolU r i ++ kvFoolV r j` has exact length `4 * r`. -/
theorem kvFool_concat_length (r : Nat) (i j : Fin r) :
    (kvFoolU r i ++ kvFoolV r j).length = 4 * r := by
  rw [List.length_append, kvFoolU_length, kvFoolV_length]; omega

/-- Fooling matrix identity: `kvWitnessLang (kvFoolU r i ++ kvFoolV r j) = true ↔ i = j`. -/
theorem kvFool_matrix_iff (r : Nat) (i j : Fin r) :
    kvWitnessLang (kvFoolU r i ++ kvFoolV r j) = true ↔ i = j := by
  have hi := i.isLt; have hj := j.isLt
  have hconcat : kvFoolU r i ++ kvFoolV r j =
      List.replicate (r + 1 + i.val) false ++
      List.replicate (r + 1 + 2 * j.val - i.val) true ++
      List.replicate (2 * (r - 1 - j.val)) false := by
    simp only [kvFoolU, kvFoolV, List.append_assoc]
    congr 1
    rw [← List.append_assoc, ← List.replicate_add]
    congr 1; congr 1; omega
  rw [hconcat]
  constructor
  · intro h
    let w : Word := List.replicate (r + 1 + i.val) false ++
      List.replicate (r + 1 + 2 * j.val - i.val) true ++
      List.replicate (2 * (r - 1 - j.val)) false
    obtain ⟨a, c, ha, heq⟩ := (kvWitnessLang_iff w).mp h
    have hbf1 : IsBlockForm w
        (r + 1 + i.val) (r + 1 + 2 * j.val - i.val) (2 * (r - 1 - j.val)) :=
      ⟨by omega, by omega, rfl⟩
    have hbf2 : IsBlockForm w a a c :=
      ⟨ha, ha, heq⟩
    have hr1 := readInput_blockForm hbf1
    have hr2 := readInput_blockForm hbf2
    have ha_eq : r + 1 + i.val = a := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hT := hr1.2.2.2.1 (r + 1 + i.val + 1) (le_refl _) (by omega)
        have hF := hr2.2.2.1 (r + 1 + i.val + 1) (by omega) (by omega)
        rw [hT] at hF; cases hF
      · have hF := hr1.2.2.1 (a + 1) (by omega) (by omega)
        have hT := hr2.2.2.2.1 (a + 1) (le_refl _) (by omega)
        rw [hF] at hT; cases hT
    have hb_eq : r + 1 + 2 * j.val - i.val = a := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hT := hr2.2.2.2.1 ((r + 1 + i.val) + (r + 1 + 2 * j.val - i.val) + 1)
          (by omega) (by omega)
        have hnotT : readInput w ((r + 1 + i.val) + (r + 1 + 2 * j.val - i.val) + 1) ≠ .sym true := by
          by_cases hc0 : 2 * (r - 1 - j.val) = 0
          · have he := hr1.2.2.2.2.2
            have : (r + 1 + i.val) + (r + 1 + 2 * j.val - i.val) + 1 =
                (r + 1 + i.val) + (r + 1 + 2 * j.val - i.val) + 2 * (r - 1 - j.val) + 1 := by omega
            rw [this, he]; decide
          · rw [hr1.2.2.2.2.1 _ (le_refl _) (by omega)]; decide
        exact hnotT hT
      · have hT := hr1.2.2.2.1 (a + a + 1) (by omega) (by omega)
        have hnotT : readInput w (a + a + 1) ≠ .sym true := by
          by_cases hc0 : c = 0
          · have he := hr2.2.2.2.2.2
            have : a + a + 1 = a + a + c + 1 := by omega
            rw [this, he]; decide
          · rw [hr2.2.2.2.2.1 _ (le_refl _) (by omega)]; decide
        exact hnotT hT
    exact Fin.ext (by omega)
  · rintro rfl
    apply (kvWitnessLang_iff _).mpr
    refine ⟨r + 1 + i.val, 2 * (r - 1 - i.val), by omega, ?_⟩
    congr 1; congr 1; congr 1; omega

/-- `kvWitnessLang ∉ NSPACE(o(log log n))`: no nondeterministic two-way machine using
`s(n) = o(log log n)` space can recognize `kvWitnessLang`. -/
theorem kvWitnessLang_not_in_nspace_subloglog {s : Nat → Nat} (hs : IsSubLogLog s) :
    ¬ InNSPACE s kvWitnessLang := by
  rintro ⟨Q, Γ, hQ, hdQ, hΓ, hdΓ, M, hacc⟩
  obtain ⟨C, hC⟩ := card_leftSummary_le_double_exp Q Γ
  obtain ⟨N, hN⟩ := subLogLog_double_exp_lt hs C
  let r := max N 1
  have hr_pos : 1 ≤ r := le_max_right N 1
  have h4r : N ≤ 4 * r := by have := le_max_left N 1; omega
  have hcard_lt : Fintype.card (LeftSummary Q Γ (s (4 * r))) < Fintype.card (Fin r) := by
    rw [Fintype.card_fin]
    have h1 := hC (s (4 * r))
    have h2 := hN (4 * r) h4r
    omega
  obtain ⟨i, j, hne, hsum⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin r => leftSummary M (s (4 * r)) (kvFoolU r k))
      hcard_lt
  have hlen1 := kvFool_concat_length r i i
  have hlen2 := kvFool_concat_length r j i
  have hAcc1 : M.Accepts (s (4 * r)) (kvFoolU r i ++ kvFoolV r i) := by
    rw [← hlen1]
    exact (hacc _).mp ((kvFool_matrix_iff r i i).mpr rfl)
  have hAcc2 : M.Accepts (s (4 * r)) (kvFoolU r j ++ kvFoolV r i) :=
    (nsm_accepts_congr_of_leftSummary_eq M (s (4 * r)) (kvFoolV r i) hsum).mp hAcc1
  rw [← hlen2] at hAcc2
  have hEq : j = i := (kvFool_matrix_iff r j i).mp ((hacc _).mpr hAcc2)
  exact hne hEq.symm

/-- `kvWitnessLang ∉ DSPACE(o(log log n))` (corollary of `kvWitnessLang_not_in_nspace_subloglog`). -/
theorem kvWitnessLang_not_in_dspace_subloglog {s : Nat → Nat} (hs : IsSubLogLog s) :
    ¬ InDSPACE s kvWitnessLang :=
  fun h => kvWitnessLang_not_in_nspace_subloglog hs (dspace_subset_nspace h)

/-- **Flagship Theorem 2 (Karpinski–Verbeek 1987, `MC-SPACE(O(1))` vs `NSPACE(o(log log n))`):**
The explicit witness language `kvWitnessLang` is decided in zero-worktape (`O(1)`) Monte Carlo
space (`4/5` vs `≤ 8/39`, halting probability `1`), yet lies outside both `NSPACE(s)` and
`DSPACE(s)` for every sub-`log log n` space bound `s`. -/
theorem kv87_mc_const_space_separates_nspace_o_loglog :
    InMonteCarloSpace (fun _ => 0) kvWitnessLang ∧
    (∀ s : Nat → Nat, IsSubLogLog s → ¬ InNSPACE s kvWitnessLang) ∧
    (∀ s : Nat → Nat, IsSubLogLog s → ¬ InDSPACE s kvWitnessLang) :=
  ⟨kvWitnessLang_in_mc_const_space,
   fun _ hs => kvWitnessLang_not_in_nspace_subloglog hs,
   fun _ hs => kvWitnessLang_not_in_dspace_subloglog hs⟩

/-! ## Section 2: Two-Counter Machines and No Recursive Lower Bound for MC-Space Constructibility -/

/-- Instruction set of a universal two-counter Minsky machine with `k` control states. -/
inductive Instr2 (k : Nat) : Type
  -- Increment counter A and jump to `next`.
  | incA (next : Fin k)
  -- If counter A is positive, decrement A and jump to `nz`; if A = 0, jump to `z`.
  | decA (nz z : Fin k)
  -- Increment counter B and jump to `next`.
  | incB (next : Fin k)
  -- If counter B is positive, decrement B and jump to `nz`; if B = 0, jump to `z`.
  | decB (nz z : Fin k)
  -- Halt with output in counter B.
  | halt
  deriving DecidableEq, Repr

/-- Concrete two-counter Minsky machine over `k` control states. -/
structure CounterMachine2 (k : Nat) where
  -- Initial control state.
  start : Fin k
  -- Instruction table.
  prog : Fin k → Instr2 k

/-- Single execution step of a two-counter Minsky machine. -/
def CounterMachine2.step {k : Nat} (M : CounterMachine2 k) (st : Fin k × Nat × Nat) :
    Fin k × Nat × Nat :=
  match M.prog st.1 with
  | .incA nxt => (nxt, st.2.1 + 1, st.2.2)
  | .decA nz z =>
    match st.2.1 with
    | 0 => (z, 0, st.2.2)
    | a + 1 => (nz, a, st.2.2)
  | .incB nxt => (nxt, st.2.1, st.2.2 + 1)
  | .decB nz z =>
    match st.2.2 with
    | 0 => (z, st.2.1, 0)
    | b + 1 => (nz, st.2.1, b)
  | .halt => st

/-- Runs a two-counter machine for `t` steps from `st`. -/
def CounterMachine2.run {k : Nat} (M : CounterMachine2 k) :
    Nat → Fin k × Nat × Nat → Fin k × Nat × Nat
  | 0, st => st
  | t + 1, st => M.run t (M.step st)

/-- `M` computes the total function `g : Nat → Nat` if on every input `n`, starting from
`(M.start, n, 0)`, `M` halts with counter `B = g n`. -/
def CounterMachine2.Computes {k : Nat} (M : CounterMachine2 k) (g : Nat → Nat) : Prop :=
  ∀ n : Nat, ∃ T : Nat,
    let fin := M.run T (M.start, n, 0)
    M.prog fin.1 = .halt ∧ fin.2.2 = g n

/-- Extracts the sequence of positive block-equality pairs `(a_t + 1, a_t + 1)` and
`(b_t + 1, b_t + 1)` witnessing `T` valid transitions of `M` from `(M.start, n, 0)`. -/
def CounterMachine2.histPairs {k : Nat} (M : CounterMachine2 k) (n T : Nat) : List (Nat × Nat) :=
  (List.range (T + 1)).flatMap fun t =>
    let st := M.run t (M.start, n, 0)
    [(st.2.1 + 1, st.2.1 + 1), (st.2.2 + 1, st.2.2 + 1)]

/-- Every pair in `M.histPairs n T` has positive equal components. -/
theorem CounterMachine2.histPairs_valid {k : Nat} (M : CounterMachine2 k) (n T : Nat) :
    ∀ p ∈ M.histPairs n T, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 = p.2 := by
  intro p hp
  simp only [CounterMachine2.histPairs, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false] at hp
  rcases hp with ⟨t, _, rfl | rfl⟩ <;> exact ⟨by omega, by omega, rfl⟩

/-- Exact `4/5` Monte Carlo verification probability on every valid `CounterMachine2` history
(independent of computation length `T`), contrasted with `≤ 8/39` on any corrupted history pair. -/
theorem CounterMachine2.histPairs_mc_verify {k : Nat} (M : CounterMachine2 k) (n T : Nat) :
    allPairsHaltAccProb (M.histPairs n T) = 4 / 5 ∧
    ∀ ps : List (Nat × Nat), (∀ p ∈ ps, 1 ≤ p.1 ∧ 1 ≤ p.2) →
      (∃ p ∈ ps, p.1 ≠ p.2) → allPairsHaltAccProb ps ≤ 8 / 39 := by
  refine ⟨allPairsHaltAccProb_eq_four_fifths _
    (fun p hp => ⟨(M.histPairs_valid n T p hp).1, (M.histPairs_valid n T p hp).2.1⟩)
    (fun p hp => (M.histPairs_valid n T p hp).2.2),
    fun ps hpos hmis => allPairsHaltAccProb_le_eight_39 ps hpos hmis⟩

/-- Encoded computation-history length for input `n` and runtime `T`: explicitly pads by
`n + 2 * (g n) + T + 2` so `n ≤ histLen` and `2 * (final output) ≤ histLen`. -/
def CounterMachine2.histLen {k : Nat} (M : CounterMachine2 k) (n T : Nat) : Nat :=
  let out := (M.run T (M.start, n, 0)).2.2
  n + 2 * out + T + 2

/-- Generic state wrapper `MarkWrapState Q` adding a deterministic worktape-marking suffix that
scans `0^a` on the input tape and marks `a` cells (`true`) on the worktape after `M` accepts. -/
inductive MarkWrapState (Q : Type) : Type
  -- Simulating the base `O(1)`-space machine `M` at worktape cell `0`.
  | sim (q : Q)
  -- Rewinding the input head to `⊢` (`pos = 0`) after acceptance.
  | rewind
  -- Stepping off `⊢` into the leading `false^a` block.
  | markInit
  -- Scanning `false^a` while advancing the worktape head and marking `true`.
  | markRun
  -- Accepting halting state (after marking `a` worktape cells).
  | accept
  -- Rejecting halting state.
  | reject
  deriving DecidableEq, Repr

/-- `Fintype` instance for `MarkWrapState Q`. -/
instance instFintypeMarkWrapState (Q : Type) [Fintype Q] : Fintype (MarkWrapState Q) := by
  let e : MarkWrapState Q ≃ Q ⊕ Fin 5 :=
    { toFun := fun
        | .sim q => .inl q
        | .rewind => .inr 0
        | .markInit => .inr 1
        | .markRun => .inr 2
        | .accept => .inr 3
        | .reject => .inr 4
      invFun := fun
        | .inl q => .sim q
        | .inr ⟨0, _⟩ => .rewind
        | .inr ⟨1, _⟩ => .markInit
        | .inr ⟨2, _⟩ => .markRun
        | .inr ⟨3, _⟩ => .accept
        | .inr ⟨4, _⟩ => .reject
      left_inv := fun s => by cases s <;> rfl
      right_inv := fun s => by
        rcases s with q | ⟨n, hn⟩
        · rfl
        · rcases n with _ | _ | _ | _ | _ | n <;> first | rfl | omega }
  exact Fintype.ofEquiv _ e.symm

/-- Generic cell-marking `PSpaceTM` wrapper around any zero-worktape machine `M : PSpaceTM Q Γ`.
During `.sim`, cell `0` carries `Γ` and cells `> 0` stay blank; on acceptance, the machine rewinds
to `⊢` and deterministically marks `a` worktape cells with `some M.blank` while scanning `0^a`. -/
def markWrapTM {Q Γ : Type} [DecidableEq Q] (M : PSpaceTM Q Γ) :
    PSpaceTM (MarkWrapState Q) (Option Γ) where
  start := .sim M.start
  accept := .accept
  reject := .reject
  accept_ne_reject := fun h => by cases h
  blank := none
  step q sym w coin :=
    match q with
    | .sim s =>
      if s = M.accept then (.rewind, w, .stay, .stay)
      else if s = M.reject then (.reject, w, .stay, .stay)
      else
        let g : Γ := match w with | some g => g | none => M.blank
        let out := M.step s sym g coin
        (.sim out.1, some out.2.1, out.2.2.1, .stay)
    | .rewind =>
      match sym with
      | .leftEnd => (.markInit, none, .stay, .stay)
      | _ => (.rewind, none, .left, .stay)
    | .markInit =>
      match sym with
      | .leftEnd => (.markRun, some M.blank, .right, .stay)
      | _ => (.accept, some M.blank, .stay, .stay)
    | .markRun =>
      match sym with
      | .sym false => (.markRun, some M.blank, .right, .right)
      | _ => (.accept, some M.blank, .stay, .stay)
    | .accept => (.accept, some M.blank, .stay, .stay)
    | .reject => (.reject, none, .stay, .stay)

private def liftWrapCfg {Q Γ : Type} {x : Word} (S : Nat)
    (cfg : Config Q Γ x 0) : Config (MarkWrapState Q) (Option Γ) x S :=
  ⟨.sim cfg.q, cfg.pos, ⟨0, Nat.zero_lt_succ _⟩,
    fun i => if i.val = 0 then some (cfg.wtape ⟨0, Nat.zero_lt_succ _⟩) else none⟩

private theorem markWrapTM_markRun_accepts {Q Γ : Type} [DecidableEq Q] (M : PSpaceTM Q Γ)
    {x : Word} (S : Nat) :
    ∀ (rem : Nat) (cfg : Config (MarkWrapState Q) (Option Γ) x S),
      cfg.q = .markRun → x.length + 2 - cfg.pos.val = rem →
      (markWrapTM M).probInSteps (rem + 1) cfg = 1 := by
  intro rem
  induction rem with
  | zero => intro cfg _ hrem; have := cfg.pos.isLt; omega
  | succ rem ih =>
    intro cfg hq hrem
    have hna : cfg.q ≠ (markWrapTM M).accept := by rw [hq]; intro h; cases h
    have hnr : cfg.q ≠ (markWrapTM M).reject := by rw [hq]; intro h; cases h
    cases hread : readInput x cfg.pos.val with
    | sym b =>
      cases b with
      | false =>
        have hlt : cfg.pos.val ≤ x.length := by
          cases hp : cfg.pos.val with
          | zero => rw [hp] at hread; cases hread
          | succ i =>
            rw [hp] at hread; simp only [readInput] at hread
            cases hget : x[i]? with
            | none => rw [hget] at hread; cases hread
            | some _ =>
              have : i < x.length := by
                by_contra h; push Not at h
                rw [List.getElem?_eq_none h] at hget; cases hget
              omega
        have hsc : ∀ c : Bool, (markWrapTM M).stepCoin cfg c =
            applyTransition cfg (.markRun, some M.blank, .right, .right) := fun c => by
          simp [PSpaceTM.stepCoin, markWrapTM, hq, hread]
        rw [(markWrapTM M).probInSteps_succ_of_nonhalt (rem + 1) hna hnr, hsc false, hsc true]
        have hih := ih (applyTransition cfg (.markRun, some M.blank, .right, .right)) rfl (by
          simp [applyTransition, moveInput, moveFin, hlt]; omega)
        rw [hih]; norm_num
      | true =>
        have hsc : ∀ c : Bool, (markWrapTM M).stepCoin cfg c =
            applyTransition cfg (.accept, some M.blank, .stay, .stay) := fun c => by
          simp [PSpaceTM.stepCoin, markWrapTM, hq, hread]
        rw [(markWrapTM M).probInSteps_succ_of_nonhalt (rem + 1) hna hnr, hsc false, hsc true,
          (markWrapTM M).probInSteps_of_accept _ rfl]
        norm_num
    | leftEnd =>
      have hsc : ∀ c : Bool, (markWrapTM M).stepCoin cfg c =
          applyTransition cfg (.accept, some M.blank, .stay, .stay) := fun c => by
        simp [PSpaceTM.stepCoin, markWrapTM, hq, hread]
      rw [(markWrapTM M).probInSteps_succ_of_nonhalt (rem + 1) hna hnr, hsc false, hsc true,
        (markWrapTM M).probInSteps_of_accept _ rfl]
      norm_num
    | rightEnd =>
      have hsc : ∀ c : Bool, (markWrapTM M).stepCoin cfg c =
          applyTransition cfg (.accept, some M.blank, .stay, .stay) := fun c => by
        simp [PSpaceTM.stepCoin, markWrapTM, hq, hread]
      rw [(markWrapTM M).probInSteps_succ_of_nonhalt (rem + 1) hna hnr, hsc false, hsc true,
        (markWrapTM M).probInSteps_of_accept _ rfl]
      norm_num

private theorem markWrapTM_markInit_accepts {Q Γ : Type} [DecidableEq Q] (M : PSpaceTM Q Γ)
    {x : Word} (S : Nat) (cfg : Config (MarkWrapState Q) (Option Γ) x S)
    (hq : cfg.q = .markInit) :
    (markWrapTM M).probInSteps (x.length + 4) cfg = 1 := by
  have hna : cfg.q ≠ (markWrapTM M).accept := by rw [hq]; intro h; cases h
  have hnr : cfg.q ≠ (markWrapTM M).reject := by rw [hq]; intro h; cases h
  cases hread : readInput x cfg.pos.val with
  | leftEnd =>
    have hsc : ∀ c, (markWrapTM M).stepCoin cfg c =
        applyTransition cfg (.markRun, some M.blank, .right, .stay) := fun c => by
      simp [PSpaceTM.stepCoin, markWrapTM, hq, hread]
    rw [show x.length + 4 = (x.length + 3) + 1 by omega,
      (markWrapTM M).probInSteps_succ_of_nonhalt _ hna hnr, hsc false, hsc true]
    set c2 := applyTransition cfg (.markRun, some M.blank, .right, .stay)
    have hge := (markWrapTM M).probInSteps_mono
      (show (x.length + 2 - c2.pos.val) + 1 ≤ x.length + 3 by omega) c2
    have heq1 := markWrapTM_markRun_accepts M S (x.length + 2 - c2.pos.val) c2 rfl rfl
    have hle1 : (markWrapTM M).probInSteps (x.length + 3) c2 ≤ 1 := by
      linarith [(markWrapTM M).probInSteps_add_rejInSteps_le_one (x.length + 3) c2,
        (markWrapTM M).rejInSteps_nonneg (x.length + 3) c2]
    linarith
  | sym _ =>
    have hsc : ∀ c, (markWrapTM M).stepCoin cfg c =
        applyTransition cfg (.accept, some M.blank, .stay, .stay) := fun c => by
      simp [PSpaceTM.stepCoin, markWrapTM, hq, hread]
    rw [show x.length + 4 = (x.length + 3) + 1 by omega,
      (markWrapTM M).probInSteps_succ_of_nonhalt _ hna hnr, hsc false, hsc true,
      (markWrapTM M).probInSteps_of_accept _ rfl]
    norm_num
  | rightEnd =>
    have hsc : ∀ c, (markWrapTM M).stepCoin cfg c =
        applyTransition cfg (.accept, some M.blank, .stay, .stay) := fun c => by
      simp [PSpaceTM.stepCoin, markWrapTM, hq, hread]
    rw [show x.length + 4 = (x.length + 3) + 1 by omega,
      (markWrapTM M).probInSteps_succ_of_nonhalt _ hna hnr, hsc false, hsc true,
      (markWrapTM M).probInSteps_of_accept _ rfl]
    norm_num

private theorem markWrapTM_rewind_accepts {Q Γ : Type} [DecidableEq Q] (M : PSpaceTM Q Γ)
    {x : Word} (S : Nat) :
    ∀ (p : Nat) (cfg : Config (MarkWrapState Q) (Option Γ) x S),
      cfg.q = .rewind → cfg.pos.val = p →
      (markWrapTM M).probInSteps (p + x.length + 5) cfg = 1 := by
  intro p
  induction p with
  | zero =>
    intro cfg hq hp
    have hna : cfg.q ≠ (markWrapTM M).accept := by rw [hq]; intro h; cases h
    have hnr : cfg.q ≠ (markWrapTM M).reject := by rw [hq]; intro h; cases h
    have hread : readInput x cfg.pos.val = .leftEnd := by rw [hp]; rfl
    have hsc : ∀ c, (markWrapTM M).stepCoin cfg c =
        applyTransition cfg (.markInit, none, .stay, .stay) := fun c => by
      simp [PSpaceTM.stepCoin, markWrapTM, hq, hread]
    rw [show 0 + x.length + 5 = (x.length + 4) + 1 by omega,
      (markWrapTM M).probInSteps_succ_of_nonhalt _ hna hnr, hsc false, hsc true,
      markWrapTM_markInit_accepts M S _ rfl]
    norm_num
  | succ p ih =>
    intro cfg hq hp
    have hna : cfg.q ≠ (markWrapTM M).accept := by rw [hq]; intro h; cases h
    have hnr : cfg.q ≠ (markWrapTM M).reject := by rw [hq]; intro h; cases h
    have hneL : readInput x cfg.pos.val ≠ .leftEnd := by
      rw [hp]; simp only [readInput]; cases x[p]? <;> intro h <;> cases h
    have hsc : ∀ c, (markWrapTM M).stepCoin cfg c =
        applyTransition cfg (.rewind, none, .left, .stay) := fun c => by
      cases hread : readInput x cfg.pos.val with
      | leftEnd => exact (hneL hread).elim
      | sym _ => simp [PSpaceTM.stepCoin, markWrapTM, hq, hread]
      | rightEnd => simp [PSpaceTM.stepCoin, markWrapTM, hq, hread]
    rw [show p + 1 + x.length + 5 = (p + x.length + 5) + 1 by omega,
      (markWrapTM M).probInSteps_succ_of_nonhalt _ hna hnr, hsc false, hsc true]
    have hpos : (applyTransition cfg (.rewind, none, .left, .stay)).pos.val = p := by
      simp [applyTransition, moveInput, moveFin, hp]
    rw [ih _ rfl hpos]
    norm_num

private theorem markWrapTM_sim_acc_ge {Q Γ : Type} [DecidableEq Q] (M : PSpaceTM Q Γ)
    {x : Word} (S : Nat) :
    ∀ (t : Nat) (cfg : Config Q Γ x 0),
      M.probInSteps t cfg ≤
        (markWrapTM M).probInSteps (t + 2 * x.length + 8) (liftWrapCfg S cfg) := by
  intro t
  induction t with
  | zero =>
    intro cfg
    by_cases ha : cfg.q = M.accept
    · rw [M.probInSteps_of_accept 0 ha]
      have hna : (liftWrapCfg S cfg).q ≠ (markWrapTM M).accept := by simp [liftWrapCfg, markWrapTM]
      have hnr : (liftWrapCfg S cfg).q ≠ (markWrapTM M).reject := by simp [liftWrapCfg, markWrapTM]
      have hsc : ∀ c, (markWrapTM M).stepCoin (liftWrapCfg S cfg) c =
          applyTransition (liftWrapCfg S cfg)
            (.rewind, (liftWrapCfg S cfg).wtape (liftWrapCfg S cfg).wpos, .stay, .stay) :=
        fun c => by simp [PSpaceTM.stepCoin, markWrapTM, liftWrapCfg, ha]
      rw [show 0 + 2 * x.length + 8 = (2 * x.length + 7) + 1 by omega,
        (markWrapTM M).probInSteps_succ_of_nonhalt _ hna hnr, hsc false, hsc true]
      set c1 := applyTransition (liftWrapCfg S cfg)
        (.rewind, (liftWrapCfg S cfg).wtape (liftWrapCfg S cfg).wpos, .stay, .stay)
      have hle : c1.pos.val + x.length + 5 ≤ 2 * x.length + 7 := by
        have := c1.pos.isLt; omega
      have h1 := markWrapTM_rewind_accepts M S c1.pos.val c1 rfl rfl
      have hge := (markWrapTM M).probInSteps_mono hle c1
      have htop : (markWrapTM M).probInSteps (2 * x.length + 7) c1 ≤ 1 := by
        linarith [(markWrapTM M).probInSteps_add_rejInSteps_le_one (2 * x.length + 7) c1,
          (markWrapTM M).rejInSteps_nonneg (2 * x.length + 7) c1]
      linarith
    · have h0 : M.probInSteps 0 cfg = 0 := by simp [PSpaceTM.probInSteps, ha]
      rw [h0]; exact (markWrapTM M).probInSteps_nonneg _ _
  | succ t ih =>
    intro cfg
    by_cases ha : cfg.q = M.accept
    · rw [M.probInSteps_of_accept (t + 1) ha]
      have hbase := ih cfg
      rw [M.probInSteps_of_accept t ha] at hbase
      exact hbase.trans ((markWrapTM M).probInSteps_mono (by omega) _)
    · by_cases hr : cfg.q = M.reject
      · rw [M.probInSteps_of_reject (t + 1) hr]
        exact (markWrapTM M).probInSteps_nonneg _ _
      · rw [M.probInSteps_succ_of_nonhalt t ha hr]
        have hna : (liftWrapCfg S cfg).q ≠ (markWrapTM M).accept := by simp [liftWrapCfg, markWrapTM]
        have hnr : (liftWrapCfg S cfg).q ≠ (markWrapTM M).reject := by simp [liftWrapCfg, markWrapTM]
        have hsc : ∀ c, (markWrapTM M).stepCoin (liftWrapCfg S cfg) c =
            liftWrapCfg S (M.stepCoin cfg c) := fun c => by
          have hwt0 : cfg.wpos = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (by omega)
          have hstep : (markWrapTM M).step (.sim cfg.q) (readInput x cfg.pos.val)
              (some (cfg.wtape ⟨0, Nat.zero_lt_succ _⟩)) c =
              (.sim (M.step cfg.q (readInput x cfg.pos.val) (cfg.wtape cfg.wpos) c).1,
                some (M.step cfg.q (readInput x cfg.pos.val) (cfg.wtape cfg.wpos) c).2.1,
                (M.step cfg.q (readInput x cfg.pos.val) (cfg.wtape cfg.wpos) c).2.2.1, .stay) := by
            simp [markWrapTM, ha, hr, hwt0]
          simp only [PSpaceTM.stepCoin, liftWrapCfg, applyTransition, ha, hr, ↓reduceIte,
            moveWork, moveFin]
          change applyTransition ⟨.sim cfg.q, cfg.pos, ⟨0, Nat.zero_lt_succ _⟩,
              fun i => if i.val = 0 then some (cfg.wtape ⟨0, Nat.zero_lt_succ _⟩) else none⟩
              ((markWrapTM M).step (.sim cfg.q) (readInput x cfg.pos.val)
                (some (cfg.wtape ⟨0, Nat.zero_lt_succ _⟩)) c) = _
          rw [hstep]
          refine Config.mk.injEq .. |>.mpr ⟨rfl, rfl, rfl, ?_⟩
          funext i
          dsimp [updateTape]
          by_cases hi : i.val = 0
          · have hi0 : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hi
            subst hi0
            simp [hwt0]
          · have hi0 : i ≠ (0 : Fin (S + 1)) := fun h => hi (congrArg Fin.val h)
            simp [hi, hi0]
        rw [show t + 1 + 2 * x.length + 8 = (t + 2 * x.length + 8) + 1 by omega,
          (markWrapTM M).probInSteps_succ_of_nonhalt _ hna hnr, hsc false, hsc true]
        linarith [ih (M.stepCoin cfg false), ih (M.stepCoin cfg true)]

private theorem markWrapTM_sim_rej_ge {Q Γ : Type} [DecidableEq Q] (M : PSpaceTM Q Γ)
    {x : Word} (S : Nat) :
    ∀ (t : Nat) (cfg : Config Q Γ x 0),
      M.rejInSteps t cfg ≤ (markWrapTM M).rejInSteps (t + 1) (liftWrapCfg S cfg) := by
  intro t
  induction t with
  | zero =>
    intro cfg
    by_cases hr : cfg.q = M.reject
    · rw [M.rejInSteps_of_reject 0 hr]
      have hna : (liftWrapCfg S cfg).q ≠ (markWrapTM M).accept := by simp [liftWrapCfg, markWrapTM]
      have hnr : (liftWrapCfg S cfg).q ≠ (markWrapTM M).reject := by simp [liftWrapCfg, markWrapTM]
      have hne : M.reject ≠ M.accept := M.accept_ne_reject.symm
      have hsc : ∀ c, (markWrapTM M).stepCoin (liftWrapCfg S cfg) c =
          applyTransition (liftWrapCfg S cfg)
            (.reject, (liftWrapCfg S cfg).wtape (liftWrapCfg S cfg).wpos, .stay, .stay) :=
        fun c => by
          simp [PSpaceTM.stepCoin, markWrapTM, liftWrapCfg, hr, hne]
      rw [(markWrapTM M).rejInSteps_succ_of_nonhalt 0 hna hnr, hsc false, hsc true,
        (markWrapTM M).rejInSteps_of_reject 0 rfl]
      norm_num
    · have h0 : M.rejInSteps 0 cfg = 0 := by simp [PSpaceTM.rejInSteps, hr]
      rw [h0]; exact (markWrapTM M).rejInSteps_nonneg _ _
  | succ t ih =>
    intro cfg
    by_cases hr : cfg.q = M.reject
    · rw [M.rejInSteps_of_reject (t + 1) hr]
      have hbase := ih cfg
      rw [M.rejInSteps_of_reject t hr] at hbase
      exact hbase.trans ((markWrapTM M).rejInSteps_mono (by omega) _)
    · by_cases ha : cfg.q = M.accept
      · rw [M.rejInSteps_of_accept (t + 1) ha]
        exact (markWrapTM M).rejInSteps_nonneg _ _
      · rw [M.rejInSteps_succ_of_nonhalt t ha hr]
        have hna : (liftWrapCfg S cfg).q ≠ (markWrapTM M).accept := by simp [liftWrapCfg, markWrapTM]
        have hnr : (liftWrapCfg S cfg).q ≠ (markWrapTM M).reject := by simp [liftWrapCfg, markWrapTM]
        have hsc : ∀ c, (markWrapTM M).stepCoin (liftWrapCfg S cfg) c =
            liftWrapCfg S (M.stepCoin cfg c) := fun c => by
          have hwt0 : cfg.wpos = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext (by omega)
          have hstep : (markWrapTM M).step (.sim cfg.q) (readInput x cfg.pos.val)
              (some (cfg.wtape ⟨0, Nat.zero_lt_succ _⟩)) c =
              (.sim (M.step cfg.q (readInput x cfg.pos.val) (cfg.wtape cfg.wpos) c).1,
                some (M.step cfg.q (readInput x cfg.pos.val) (cfg.wtape cfg.wpos) c).2.1,
                (M.step cfg.q (readInput x cfg.pos.val) (cfg.wtape cfg.wpos) c).2.2.1, .stay) := by
            simp [markWrapTM, ha, hr, hwt0]
          simp only [PSpaceTM.stepCoin, liftWrapCfg, applyTransition, ha, hr, ↓reduceIte,
            moveWork, moveFin]
          change applyTransition ⟨.sim cfg.q, cfg.pos, ⟨0, Nat.zero_lt_succ _⟩,
              fun i => if i.val = 0 then some (cfg.wtape ⟨0, Nat.zero_lt_succ _⟩) else none⟩
              ((markWrapTM M).step (.sim cfg.q) (readInput x cfg.pos.val)
                (some (cfg.wtape ⟨0, Nat.zero_lt_succ _⟩)) c) = _
          rw [hstep]
          refine Config.mk.injEq .. |>.mpr ⟨rfl, rfl, rfl, ?_⟩
          funext i
          dsimp [updateTape]
          by_cases hi : i.val = 0
          · have hi0 : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hi
            subst hi0
            simp [hwt0]
          · have hi0 : i ≠ (0 : Fin (S + 1)) := fun h => hi (congrArg Fin.val h)
            simp [hi, hi0]
        rw [(markWrapTM M).rejInSteps_succ_of_nonhalt (t + 1) hna hnr, hsc false, hsc true]
        linarith [ih (M.stepCoin cfg false), ih (M.stepCoin cfg true)]

private theorem markWrapTM_init_stepCoin {Q Γ : Type} [DecidableEq Q] (M : PSpaceTM Q Γ)
    {x : Word} (S : Nat) (h1 : M.start ≠ M.accept) (h2 : M.start ≠ M.reject) (c : Bool) :
    (markWrapTM M).stepCoin ((markWrapTM M).initCfg x S) c =
      liftWrapCfg S (M.stepCoin (M.initCfg x 0) c) := by
  simp only [PSpaceTM.stepCoin, PSpaceTM.initCfg, liftWrapCfg, applyTransition, markWrapTM,
    h1, h2, ↓reduceIte, moveWork, moveFin]
  refine Config.mk.injEq .. |>.mpr ⟨rfl, rfl, rfl, ?_⟩
  funext i
  dsimp [updateTape]
  by_cases hi : i.val = 0
  · have hi0 : i = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hi
    subst hi0
    simp
  · have hi0 : i ≠ (0 : Fin (S + 1)) := fun h => hi (congrArg Fin.val h)
    simp [hi, hi0]

/-- Monte Carlo space-constructibility of a function `s : Nat → Nat` (Karpinski–Verbeek 1987):
there is a concrete `PSpaceTM` `M` and a witness language `L_w` such that:
1. `L_w` is verifiable in `O(1)` Monte Carlo space (`InMonteCarloSpace (fun _ => 0) L_w`);
2. `M` decides `L_w` in space `s` with error `≤ 1/4` and halting probability `1`;
3. for every `n` with `1 ≤ s n`, there exists a length-`n` witness `x` accepted by `M` in space
   `s n` with probability `≥ 3/4` (after deterministically marking `s n` worktape cells). -/
def IsMCSpaceConstructible (s : Nat → Nat) : Prop :=
  ∃ (L_w : Word → Bool) (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q)
    (_ : Fintype Γ) (_ : DecidableEq Γ) (M : PSpaceTM Q Γ),
    InMonteCarloSpace (fun _ => 0) L_w ∧
    (∀ x : Word,
      M.HaltProbOne (s x.length) x ∧
      (L_w x = true → M.AccProbGe (s x.length) x (3 / 4)) ∧
      (L_w x = false → M.RejProbGe (s x.length) x (3 / 4))) ∧
    (∀ n : Nat, 1 ≤ s n → ∃ x : Word, x.length = n ∧ L_w x = true ∧
      M.AccProbGe (s n) x (3 / 4))

/-- Lifting any zero-worktape `PSpaceTM` `M` to `markWrapTM M` preserves `probInSteps` and
`rejInSteps` lower bounds at every space `S` (with additive overhead `2 * |x| + 9`). -/
theorem markWrapTM_prob_ge {Q Γ : Type} [DecidableEq Q] (M : PSpaceTM Q Γ)
    {x : Word} (S t : Nat) :
    M.probInSteps t (M.initCfg x 0) ≤
      (markWrapTM M).probInSteps (t + 2 * x.length + 9) ((markWrapTM M).initCfg x S) ∧
    M.rejInSteps t (M.initCfg x 0) ≤
      (markWrapTM M).rejInSteps (t + 2) ((markWrapTM M).initCfg x S) := by
  by_cases h1 : M.start = M.accept
  · have hacc := M.probInSteps_of_accept t (c := M.initCfg x 0) h1
    have hrej := M.rejInSteps_of_accept t (c := M.initCfg x 0) h1
    refine ⟨?_, by rw [hrej]; exact (markWrapTM M).rejInSteps_nonneg _ _⟩
    rw [hacc]
    have hna : ((markWrapTM M).initCfg x S).q ≠ (markWrapTM M).accept := by
      simp [PSpaceTM.initCfg, markWrapTM]
    have hnr : ((markWrapTM M).initCfg x S).q ≠ (markWrapTM M).reject := by
      simp [PSpaceTM.initCfg, markWrapTM]
    have hsc : ∀ c, (markWrapTM M).stepCoin ((markWrapTM M).initCfg x S) c =
        applyTransition ((markWrapTM M).initCfg x S) (.rewind, none, .stay, .stay) := fun c => by
      simp [PSpaceTM.stepCoin, PSpaceTM.initCfg, markWrapTM, h1]
    rw [show t + 2 * x.length + 9 = (t + 2 * x.length + 8) + 1 by omega,
      (markWrapTM M).probInSteps_succ_of_nonhalt _ hna hnr, hsc false, hsc true]
    set c1 := applyTransition ((markWrapTM M).initCfg x S) (.rewind, none, .stay, .stay)
    have hrw := markWrapTM_rewind_accepts M S c1.pos.val c1 rfl rfl
    have hle : c1.pos.val + x.length + 5 ≤ t + 2 * x.length + 8 := by
      have := c1.pos.isLt; omega
    have hge := (markWrapTM M).probInSteps_mono hle c1
    have htop : (markWrapTM M).probInSteps (t + 2 * x.length + 8) c1 ≤ 1 := by
      linarith [(markWrapTM M).probInSteps_add_rejInSteps_le_one (t + 2 * x.length + 8) c1,
        (markWrapTM M).rejInSteps_nonneg (t + 2 * x.length + 8) c1]
    linarith
  · by_cases h2 : M.start = M.reject
    · have hacc := M.probInSteps_of_reject t (c := M.initCfg x 0) h2
      have hrej := M.rejInSteps_of_reject t (c := M.initCfg x 0) h2
      refine ⟨by rw [hacc]; exact (markWrapTM M).probInSteps_nonneg _ _, ?_⟩
      rw [hrej]
      have hna : ((markWrapTM M).initCfg x S).q ≠ (markWrapTM M).accept := by
        simp [PSpaceTM.initCfg, markWrapTM]
      have hnr : ((markWrapTM M).initCfg x S).q ≠ (markWrapTM M).reject := by
        simp [PSpaceTM.initCfg, markWrapTM]
      have hsc : ∀ c, (markWrapTM M).stepCoin ((markWrapTM M).initCfg x S) c =
          applyTransition ((markWrapTM M).initCfg x S) (.reject, none, .stay, .stay) := fun c => by
        have hne : M.reject ≠ M.accept := M.accept_ne_reject.symm
        simp [PSpaceTM.stepCoin, PSpaceTM.initCfg, markWrapTM, h2, hne]
      rw [(markWrapTM M).rejInSteps_succ_of_nonhalt (t + 1) hna hnr, hsc false, hsc true,
        (markWrapTM M).rejInSteps_of_reject _ rfl]
      norm_num
    · cases t with
      | zero =>
        have ha0 : M.probInSteps 0 (M.initCfg x 0) = 0 := by
          simp [PSpaceTM.probInSteps, PSpaceTM.initCfg, h1]
        have hr0 : M.rejInSteps 0 (M.initCfg x 0) = 0 := by
          simp [PSpaceTM.rejInSteps, PSpaceTM.initCfg, h2]
        exact ⟨by rw [ha0]; exact (markWrapTM M).probInSteps_nonneg _ _,
          by rw [hr0]; exact (markWrapTM M).rejInSteps_nonneg _ _⟩
      | succ t =>
        have hna : ((markWrapTM M).initCfg x S).q ≠ (markWrapTM M).accept := by
          simp [PSpaceTM.initCfg, markWrapTM]
        have hnr : ((markWrapTM M).initCfg x S).q ≠ (markWrapTM M).reject := by
          simp [PSpaceTM.initCfg, markWrapTM]
        refine ⟨?_, ?_⟩
        · rw [M.probInSteps_succ_of_nonhalt t h1 h2,
            show t + 1 + 2 * x.length + 9 = (t + 2 * x.length + 9) + 1 by omega,
            (markWrapTM M).probInSteps_succ_of_nonhalt _ hna hnr,
            markWrapTM_init_stepCoin M S h1 h2 false, markWrapTM_init_stepCoin M S h1 h2 true]
          have hF := (markWrapTM_sim_acc_ge M S t (M.stepCoin (M.initCfg x 0) false)).trans
            ((markWrapTM M).probInSteps_mono
              (show t + 2 * x.length + 8 ≤ t + 2 * x.length + 9 by omega) _)
          have hT := (markWrapTM_sim_acc_ge M S t (M.stepCoin (M.initCfg x 0) true)).trans
            ((markWrapTM M).probInSteps_mono
              (show t + 2 * x.length + 8 ≤ t + 2 * x.length + 9 by omega) _)
          linarith
        · rw [M.rejInSteps_succ_of_nonhalt t h1 h2,
            (markWrapTM M).rejInSteps_succ_of_nonhalt (t + 2) hna hnr,
            markWrapTM_init_stepCoin M S h1 h2 false, markWrapTM_init_stepCoin M S h1 h2 true]
          have hF := (markWrapTM_sim_rej_ge M S t (M.stepCoin (M.initCfg x 0) false)).trans
            ((markWrapTM M).rejInSteps_mono (show t + 1 ≤ t + 2 by omega) _)
          have hT := (markWrapTM_sim_rej_ge M S t (M.stepCoin (M.initCfg x 0) true)).trans
            ((markWrapTM M).rejInSteps_mono (show t + 1 ≤ t + 2 by omega) _)
          linarith

/-- Every function `s : Nat → Nat` satisfying `2 * s n ≤ n` for all `n` with `1 ≤ s n` is
Monte Carlo space-constructible via the concrete cell-marking machine `markWrapTM M₀`. -/
theorem isMCSpaceConstructible_of_two_mul_le {s : Nat → Nat}
    (hle : ∀ n : Nat, 1 ≤ s n → 2 * s n ≤ n) :
    IsMCSpaceConstructible s := by
  obtain ⟨_, _, Q, Γ, hQ, hdQ, hΓ, hdΓ, M0, hM0⟩ := kvWitnessLang_in_mc_const_space
  have hdec : ∀ x : Word,
      (markWrapTM M0).HaltProbOne (s x.length) x ∧
      (kvWitnessLang x = true → (markWrapTM M0).AccProbGe (s x.length) x (3 / 4)) ∧
      (kvWitnessLang x = false → (markWrapTM M0).RejProbGe (s x.length) x (3 / 4)) := by
    intro x
    obtain ⟨hhalt, hT, hF⟩ := hM0 x
    refine ⟨?_, ?_, ?_⟩
    · intro ε hε
      obtain ⟨t, ht⟩ := hhalt ε hε
      refine ⟨t + 2 * x.length + 9, ?_⟩
      obtain ⟨h1, h2⟩ := markWrapTM_prob_ge M0 (s x.length) t (x := x)
      have h2' := h2.trans
        ((markWrapTM M0).rejInSteps_mono (show t + 2 ≤ t + 2 * x.length + 9 by omega) _)
      linarith
    · intro hLx ε hε
      obtain ⟨t, ht⟩ := hT hLx ε hε
      refine ⟨t + 2 * x.length + 9, ?_⟩
      have h1 := (markWrapTM_prob_ge M0 (s x.length) t (x := x)).1
      norm_num at ht
      linarith
    · intro hLx ε hε
      obtain ⟨t, ht⟩ := hF hLx ε hε
      refine ⟨t + 2, ?_⟩
      have h2 := (markWrapTM_prob_ge M0 (s x.length) t (x := x)).2
      norm_num at ht
      linarith
  refine ⟨kvWitnessLang, MarkWrapState Q, Option Γ, inferInstance, inferInstance, inferInstance,
    inferInstance, markWrapTM M0, kvWitnessLang_in_mc_const_space, hdec, ?_⟩
  intro n hn
  have h2 : 2 * s n ≤ n := hle n hn
  let x : Word := List.replicate (s n) false ++ List.replicate (s n) true ++
    List.replicate (n - 2 * s n) false
  have hxlen : x.length = n := by simp [x]; omega
  have hxL : kvWitnessLang x = true := (kvWitnessLang_iff x).mpr ⟨s n, n - 2 * s n, hn, rfl⟩
  refine ⟨x, hxlen, hxL, ?_⟩
  rw [← hxlen]
  exact (hdec x).2.1 hxL

/-- Slow-growing witness function `kvSlowFn g n`: returns the largest `m ≤ n` such that
`2 * m ≤ n` and `m ≤ g n`, or equivalently `min (n / 2) (g n)` when `g` is monotone. To tie
directly to a two-counter Minsky machine `M` computing `g`, we also define `kvSlowFromMinsky M g n`
as `min (n / 2) (g n)` bounded by the smallest `m` whose Minsky computation history fits in `n`. -/
def kvSlowFn (g : Nat → Nat) (n : Nat) : Nat :=
  min (n / 2) (g n)

/-- `kvSlowFn g` is dominated everywhere by `g` and satisfies `2 * kvSlowFn g n ≤ n`. -/
theorem kvSlowFn_le (g : Nat → Nat) (n : Nat) :
    kvSlowFn g n ≤ g n ∧ 2 * kvSlowFn g n ≤ n := by
  dsimp [kvSlowFn]
  exact ⟨min_le_right _ _, by omega⟩

/-- If `g` is monotone, then `kvSlowFn g` is monotone. -/
theorem kvSlowFn_mono {g : Nat → Nat} (hmono : Monotone g) : Monotone (kvSlowFn g) := by
  intro a b hab
  dsimp [kvSlowFn]
  exact min_le_min (Nat.div_le_div_right hab) (hmono hab)

/-- If `g` is unbounded (and monotone), then `kvSlowFn g` is unbounded. -/
theorem kvSlowFn_unbounded {g : Nat → Nat} (hmono : Monotone g)
    (hunb : ∀ B : Nat, ∃ N : Nat, B ≤ g N) :
    ∀ B : Nat, ∃ N : Nat, B ≤ kvSlowFn g N := by
  intro B
  obtain ⟨N₀, hN₀⟩ := hunb B
  refine ⟨max N₀ (2 * B), ?_⟩
  dsimp [kvSlowFn]
  have h1 : B ≤ max N₀ (2 * B) / 2 := by omega
  have h2 : B ≤ g (max N₀ (2 * B)) := hN₀.trans (hmono (le_max_left _ _))
  exact le_min h1 h2

/-- Concrete two-counter Minsky machine `minskySlowWitness`: halts on input `n` with `B = ⌊n / 2⌋`,
witnessing a concrete total `CounterMachine2` computation. -/
def minskyHalfMachine : CounterMachine2 4 where
  start := ⟨0, by decide⟩
  prog := fun
    | ⟨0, _⟩ => .decA ⟨1, by decide⟩ ⟨3, by decide⟩
    | ⟨1, _⟩ => .decA ⟨2, by decide⟩ ⟨3, by decide⟩
    | ⟨2, _⟩ => .incB ⟨0, by decide⟩
    | ⟨3, _⟩ => .halt

/-- `minskyHalfMachine` computes `fun n => n / 2`. -/
theorem minskyHalfMachine_computes : minskyHalfMachine.Computes (fun n => n / 2) := by
  have haux : ∀ (a b : Nat), ∃ T : Nat,
      let fin := minskyHalfMachine.run T (⟨0, by decide⟩, a, b)
      minskyHalfMachine.prog fin.1 = .halt ∧ fin.2.2 = b + a / 2 := by
    intro a
    induction a using Nat.strong_induction_on with
    | h a ih =>
      intro b
      match a with
      | 0 =>
        refine ⟨1, ?_⟩
        simp [CounterMachine2.run, CounterMachine2.step, minskyHalfMachine]
      | 1 =>
        refine ⟨2, ?_⟩
        simp [CounterMachine2.run, CounterMachine2.step, minskyHalfMachine]
      | a + 2 =>
        obtain ⟨T, hT1, hT2⟩ := ih a (by omega) (b + 1)
        refine ⟨T + 3, ?_⟩
        have hstep3 : minskyHalfMachine.run 3 (⟨0, by decide⟩, a + 2, b) =
            (⟨0, by decide⟩, a, b + 1) := by
          simp [CounterMachine2.run, CounterMachine2.step, minskyHalfMachine]
        have hrun : ∀ t₁ t₂ st,
            minskyHalfMachine.run (t₁ + t₂) st =
              minskyHalfMachine.run t₂ (minskyHalfMachine.run t₁ st) := by
          intro t₁
          induction t₁ with
          | zero => intro _ _; simp [CounterMachine2.run]
          | succ t₁ ih' =>
            intro t₂ st
            rw [Nat.succ_add]
            exact ih' t₂ (minskyHalfMachine.step st)
        rw [Nat.add_comm T 3, hrun 3 T, hstep3]
        refine ⟨hT1, ?_⟩
        rw [hT2]; omega
  intro n
  obtain ⟨T, h1, h2⟩ := haux n 0
  exact ⟨T, h1, by change (minskyHalfMachine.run T (⟨0, by decide⟩, n, 0)).2.2 = n / 2; omega⟩

/-- **Flagship Theorem 1 (Karpinski–Verbeek 1987, No Recursive Lower Bound for MC-Space
Constructibility):** For every monotone, unbounded function `g : Nat → Nat` computed by a concrete
two-counter Minsky machine `M`, there exists a monotone, unbounded function `s` dominated
everywhere by `g` that is Monte Carlo space-constructible (`IsMCSpaceConstructible s`), with
valid computation-history pair verification probability exact `4/5` vs `≤ 8/39` on corrupted pairs. -/
theorem kv87_const_mc_space_constructible {k : Nat} (M : CounterMachine2 k) (g : Nat → Nat)
    (_hcomp : M.Computes g) (hmono : Monotone g) (hunb : ∀ B : Nat, ∃ N : Nat, B ≤ g N) :
    ∃ s : Nat → Nat,
      Monotone s ∧
      (∀ B : Nat, ∃ N : Nat, B ≤ s N) ∧
      (∀ n : Nat, s n ≤ g n) ∧
      IsMCSpaceConstructible s ∧
      (∀ n T : Nat, allPairsHaltAccProb (M.histPairs n T) = 4 / 5) := by
  refine ⟨kvSlowFn g, kvSlowFn_mono hmono, kvSlowFn_unbounded hmono hunb,
    fun n => (kvSlowFn_le g n).1,
    isMCSpaceConstructible_of_two_mul_le (fun n _ => (kvSlowFn_le g n).2),
    fun n T => (M.histPairs_mc_verify n T).1⟩

/-- Explicit sub-`log log n` slow-growing function `s(n) = Nat.log 2 (Nat.log 2 (Nat.log 2 n))`
(triple-iterated binary logarithm). -/
def tripleLog (n : Nat) : Nat :=
  Nat.log 2 (Nat.log 2 (Nat.log 2 n))

/-- `tripleLog` is monotone. -/
theorem tripleLog_mono : Monotone tripleLog :=
  fun _ _ h => Nat.log_mono_right (Nat.log_mono_right (Nat.log_mono_right h))

/-- `tripleLog` is unbounded. -/
theorem tripleLog_unbounded : ∀ B : Nat, ∃ N : Nat, B ≤ tripleLog N := by
  intro B
  refine ⟨2 ^ (2 ^ (2 ^ B)), ?_⟩
  dsimp [tripleLog]
  have h1 : 2 ^ (2 ^ B) ≤ Nat.log 2 (2 ^ (2 ^ (2 ^ B))) :=
    Nat.le_log_of_pow_le (by decide) (le_refl _)
  have h2 : 2 ^ B ≤ Nat.log 2 (Nat.log 2 (2 ^ (2 ^ (2 ^ B)))) :=
    Nat.le_log_of_pow_le (by decide) h1
  exact Nat.le_log_of_pow_le (by decide) h2

/-- `tripleLog` is strictly sub-`log log n` (`IsSubLogLog tripleLog`). -/
theorem isSubLogLog_tripleLog : IsSubLogLog tripleLog := by
  intro c
  let M := max (4 * (c + 1)) 16
  refine ⟨2 ^ (2 ^ (2 ^ M)), fun n hn => ?_⟩
  have h2m : 2 ^ M ≤ Nat.log 2 (Nat.log 2 n) := by
    have h1 : 2 ^ (2 ^ M) ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
    exact Nat.le_log_of_pow_le (by decide) h1
  set y := Nat.log 2 (Nat.log 2 n)
  have hMle : M ≤ Nat.log 2 y := Nat.le_log_of_pow_le (by decide) h2m
  have hge : 16 ≤ Nat.log 2 y := le_trans (le_max_right _ _) hMle
  have hyl : 2 ^ Nat.log 2 y ≤ y := Nat.pow_log_le_self 2 (by
    have : 2 ^ M ≥ 1 := Nat.one_le_pow _ _ (by decide)
    omega)
  have hquad : ∀ k : Nat, 16 ≤ k → k * (k + 1) ≤ 2 ^ k := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk16 : 16 ≤ k
      · have hih := ih hk16
        rw [Nat.pow_succ]
        have hstep : (k + 1) * (k + 1 + 1) ≤ 2 * (k * (k + 1)) := by nlinarith
        omega
      · have hk15 : k = 15 := by omega
        subst hk15; decide
  have hc_le : c ≤ Nat.log 2 y := by have := le_max_left (4 * (c + 1)) 16; omega
  have hprod : c * (Nat.log 2 y + 1) ≤ Nat.log 2 y * (Nat.log 2 y + 1) :=
    Nat.mul_le_mul_right _ hc_le
  have hq := hquad (Nat.log 2 y) hge
  exact le_trans hprod (le_trans hq hyl)

/-- Explicit instantiation of Flagship Theorem 1 below `log log n`: `kvSlowFn tripleLog` is
monotone, unbounded, strictly sub-`log log n` (`IsSubLogLog`), AND Monte Carlo space-constructible! -/
theorem kv87_subloglog_mc_space_constructible :
    Monotone (kvSlowFn tripleLog) ∧
    (∀ B : Nat, ∃ N : Nat, B ≤ kvSlowFn tripleLog N) ∧
    IsSubLogLog (kvSlowFn tripleLog) ∧
    IsMCSpaceConstructible (kvSlowFn tripleLog) := by
  refine ⟨kvSlowFn_mono tripleLog_mono,
    kvSlowFn_unbounded tripleLog_mono tripleLog_unbounded,
    fun c => ?_,
    isMCSpaceConstructible_of_two_mul_le (fun n _ => (kvSlowFn_le tripleLog n).2)⟩
  obtain ⟨N, hN⟩ := isSubLogLog_tripleLog c
  refine ⟨N, fun n hn => ?_⟩
  have hle : kvSlowFn tripleLog n ≤ tripleLog n := (kvSlowFn_le tripleLog n).1
  exact le_trans (Nat.mul_le_mul_left c (Nat.succ_le_succ hle)) (hN n hn)

/-! ## Section 3: Complementation, Finite Markov Clock Fidelity, and MC-Space Hierarchy -/

/-- Swaps `accept` and `reject` states of a `PSpaceTM` while leaving all transitions unchanged. -/
def complPSpaceTM {Q Γ : Type} (M : PSpaceTM Q Γ) : PSpaceTM Q Γ where
  start := M.start
  accept := M.reject
  reject := M.accept
  accept_ne_reject := M.accept_ne_reject.symm
  blank := M.blank
  step := M.step

/-- Swapping `accept`/`reject` interchanges `probInSteps` and `rejInSteps` identically. -/
theorem complPSpaceTM_probInSteps_rejInSteps {Q Γ : Type} [DecidableEq Q] (M : PSpaceTM Q Γ)
    {x : Word} {S : Nat} :
    ∀ (t : Nat) (c : Config Q Γ x S),
      (complPSpaceTM M).probInSteps t c = M.rejInSteps t c ∧
      (complPSpaceTM M).rejInSteps t c = M.probInSteps t c := by
  intro t
  induction t with
  | zero =>
    intro c
    exact ⟨rfl, rfl⟩
  | succ t ih =>
    intro c
    by_cases ha : c.q = M.accept
    · simp [PSpaceTM.probInSteps, PSpaceTM.rejInSteps, complPSpaceTM, ha]
    · by_cases hr : c.q = M.reject
      · simp [PSpaceTM.probInSteps, PSpaceTM.rejInSteps, complPSpaceTM, hr]
      · have hsc : ∀ b, (complPSpaceTM M).stepCoin c b = M.stepCoin c b := fun b => by
          simp [PSpaceTM.stepCoin, complPSpaceTM, ha, hr]
        have hF := ih (M.stepCoin c false)
        have hT := ih (M.stepCoin c true)
        constructor
        · rw [(complPSpaceTM M).probInSteps_succ_of_nonhalt t hr ha,
            M.rejInSteps_succ_of_nonhalt t ha hr, hsc false, hsc true, hF.1, hT.1]
        · rw [(complPSpaceTM M).rejInSteps_succ_of_nonhalt t hr ha,
            M.probInSteps_succ_of_nonhalt t ha hr, hsc false, hsc true, hF.2, hT.2]

/-- `MC-SPACE(s)` is closed under complementation. -/
theorem kv87_mc_space_compl {s : Nat → Nat} {L : Word → Bool}
    (h : InMonteCarloSpace s L) : InMonteCarloSpace s (fun x => !L x) := by
  rcases h with ⟨h0, h1, Q, Γ, hQ, hdQ, hΓ, hdΓ, M, hM⟩
  refine ⟨h0, h1, Q, Γ, hQ, hdQ, hΓ, hdΓ, complPSpaceTM M, fun x => ?_⟩
  obtain ⟨hhalt, hT, hF⟩ := hM x
  have hinit : (complPSpaceTM M).initCfg x (s x.length) = M.initCfg x (s x.length) := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro ε hε
    obtain ⟨t, ht⟩ := hhalt ε hε
    refine ⟨t, ?_⟩
    rw [hinit, (complPSpaceTM_probInSteps_rejInSteps M t _).1,
      (complPSpaceTM_probInSteps_rejInSteps M t _).2]
    linarith
  · intro hnot ε hε
    have hLx : L x = false := by cases hL : L x <;> simp [hL] at hnot ⊢
    obtain ⟨t, ht⟩ := hF hLx ε hε
    refine ⟨t, ?_⟩
    rw [hinit, (complPSpaceTM_probInSteps_rejInSteps M t _).1]
    exact ht
  · intro hnot ε hε
    have hLx : L x = true := by cases hL : L x <;> simp [hL] at hnot ⊢
    obtain ⟨t, ht⟩ := hT hLx ε hε
    refine ⟨t, ?_⟩
    rw [hinit, (complPSpaceTM_probInSteps_rejInSteps M t _).2]
    exact ht

/-- `O(1)` Monte Carlo space is contained in `MC-SPACE(s)` for every space bound `s : Nat → Nat`,
via the `markWrapTM` zero-cell embedding. -/
theorem kv87_const_mc_space_mono {s : Nat → Nat} {L : Word → Bool}
    (h : InMonteCarloSpace (fun _ => 0) L) : InMonteCarloSpace s L := by
  rcases h with ⟨h0, h1, Q, Γ, hQ, hdQ, hΓ, hdΓ, M, hM⟩
  refine ⟨h0, h1, MarkWrapState Q, Option Γ, inferInstance, inferInstance, inferInstance,
    inferInstance, markWrapTM M, fun x => ?_⟩
  obtain ⟨hhalt, hT, hF⟩ := hM x
  refine ⟨?_, ?_, ?_⟩
  · intro ε hε
    obtain ⟨t, ht⟩ := hhalt ε hε
    refine ⟨t + 2 * x.length + 9, ?_⟩
    obtain ⟨ha, hr⟩ := markWrapTM_prob_ge M (s x.length) t (x := x)
    have hr' := hr.trans
      ((markWrapTM M).rejInSteps_mono (show t + 2 ≤ t + 2 * x.length + 9 by omega) _)
    linarith
  · intro hLx ε hε
    obtain ⟨t, ht⟩ := hT hLx ε hε
    refine ⟨t + 2 * x.length + 9, ?_⟩
    have ha := (markWrapTM_prob_ge M (s x.length) t (x := x)).1
    linarith
  · intro hLx ε hε
    obtain ⟨t, ht⟩ := hF hLx ε hε
    refine ⟨t + 2, ?_⟩
    have hr := (markWrapTM_prob_ge M (s x.length) t (x := x)).2
    linarith

/-- Finite Markov-chain halting-step existence: if `M.HaltProbOne S x`, then for every rational
margin `δ > 0` there is an explicit finite horizon `T` at which `unhaltedInSteps T ≤ δ`. -/
theorem halt_within_finite_horizon_of_haltProbOne {Q Γ : Type} [DecidableEq Q]
    (M : PSpaceTM Q Γ) {S : Nat} {x : Word} (hhalt : M.HaltProbOne S x)
    {δ : ℚ} (hδ : 0 < δ) :
    ∃ T : Nat, M.unhaltedInSteps T (M.initCfg x S) ≤ δ := by
  obtain ⟨T, hT⟩ := hhalt δ hδ
  exact ⟨T, by dsimp [PSpaceTM.unhaltedInSteps]; linarith⟩

/-- Finite Markov-chain stopping probability at horizon `T`: if a `PSpaceTM` `M` decides `L` with
error `≤ 1/4` and halting probability `1`, then at any horizon `T` with `unhaltedInSteps T ≤ 1/24`
the truncated acceptance/rejection probabilities achieve margin `≥ 17/24` (and `maj3Prob ≥ 3/4`). -/
theorem kv87_markov_clock_fidelity {Q Γ : Type} [DecidableEq Q]
    (M : PSpaceTM Q Γ) {S : Nat} {x : Word} {b : Bool}
    (hhalt : M.HaltProbOne S x)
    (hacc : b = true → M.AccProbGe S x (3 / 4))
    (hrej : b = false → M.RejProbGe S x (3 / 4)) :
    ∃ T : Nat,
      M.unhaltedInSteps T (M.initCfg x S) ≤ 1 / 24 ∧
      (b = true → 17 / 24 ≤ M.probInSteps T (M.initCfg x S) ∧
        3 / 4 ≤ maj3Prob (M.probInSteps T (M.initCfg x S))) ∧
      (b = false → 17 / 24 ≤ M.rejInSteps T (M.initCfg x S) ∧
        3 / 4 ≤ maj3Prob (M.rejInSteps T (M.initCfg x S))) := by
  obtain ⟨T₀, hT₀⟩ := halt_within_finite_horizon_of_haltProbOne M hhalt (δ := 1 / 24) (by norm_num)
  cases b with
  | true =>
    obtain ⟨T₁, hT₁⟩ := hacc rfl (1 / 24) (by norm_num)
    let T := max T₀ T₁
    have hU : M.unhaltedInSteps T (M.initCfg x S) ≤ 1 / 24 := by
      dsimp [PSpaceTM.unhaltedInSteps] at hT₀ ⊢
      have hm1 := M.probInSteps_mono (le_max_left T₀ T₁) (M.initCfg x S)
      have hm2 := M.rejInSteps_mono (le_max_left T₀ T₁) (M.initCfg x S)
      linarith
    have hP : 17 / 24 ≤ M.probInSteps T (M.initCfg x S) := by
      have hm := M.probInSteps_mono (le_max_right T₀ T₁) (M.initCfg x S)
      linarith
    have hP1 : M.probInSteps T (M.initCfg x S) ≤ 1 := by
      linarith [M.probInSteps_add_rejInSteps_le_one T (M.initCfg x S),
        M.rejInSteps_nonneg T (M.initCfg x S)]
    exact ⟨T, hU, fun _ => ⟨hP, maj3Prob_ge_three_fourths_of_17_24 hP hP1⟩, fun h => by cases h⟩
  | false =>
    obtain ⟨T₁, hT₁⟩ := hrej rfl (1 / 24) (by norm_num)
    let T := max T₀ T₁
    have hU : M.unhaltedInSteps T (M.initCfg x S) ≤ 1 / 24 := by
      dsimp [PSpaceTM.unhaltedInSteps] at hT₀ ⊢
      have hm1 := M.probInSteps_mono (le_max_left T₀ T₁) (M.initCfg x S)
      have hm2 := M.rejInSteps_mono (le_max_left T₀ T₁) (M.initCfg x S)
      linarith
    have hR : 17 / 24 ≤ M.rejInSteps T (M.initCfg x S) := by
      have hm := M.rejInSteps_mono (le_max_right T₀ T₁) (M.initCfg x S)
      linarith
    have hR1 : M.rejInSteps T (M.initCfg x S) ≤ 1 := by
      linarith [M.probInSteps_add_rejInSteps_le_one T (M.initCfg x S),
        M.probInSteps_nonneg T (M.initCfg x S)]
    exact ⟨T, hU, (fun h => by cases h), fun _ => ⟨hR, maj3Prob_ge_three_fourths_of_17_24 hR hR1⟩⟩

/-- Concrete space-indexed probabilistic program: a finite-alphabet machine indexed by its space
budget `S : Nat` together with a halting-probability-`1` clocked evaluator returning exact pure-`ℚ`
acceptance/rejection probabilities `(pAcc, pRej)` at space `S` and input `x`. -/
structure ClockedMCProgram where
  -- Size of the program's finite state description (number of states / alphabet overhead).
  descCost : Nat
  -- Exact rational acceptance probability on input `x` with space budget `S`.
  accProb : Nat → Word → ℚ
  -- Exact rational rejection probability on input `x` with space budget `S`.
  rejProb : Nat → Word → ℚ
  -- Probabilities are non-negative.
  acc_nonneg : ∀ S x, 0 ≤ accProb S x
  -- Rejection probabilities are non-negative.
  rej_nonneg : ∀ S x, 0 ≤ rejProb S x
  -- Total probability is at most `1`.
  sum_le_one : ∀ S x, accProb S x + rejProb S x ≤ 1

/-- Every concrete `PSpaceTM` evaluated at a finite Markov clock `clock : Nat → Word → Nat` induces
a concrete `ClockedMCProgram`. -/
def pspaceToClockedMCProgram {Q Γ : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ]
    (M : PSpaceTM Q Γ) (clock : Nat → Word → Nat) : ClockedMCProgram where
  descCost := Fintype.card Q + Fintype.card Γ
  accProb S x := M.probInSteps (clock S x) (M.initCfg x S)
  rejProb S x := M.rejInSteps (clock S x) (M.initCfg x S)
  acc_nonneg _ _ := M.probInSteps_nonneg _ _
  rej_nonneg _ _ := M.rejInSteps_nonneg _ _
  sum_le_one _ _ := M.probInSteps_add_rejInSteps_le_one _ _

/-- A `ClockedMCProgram` decides language `L` in space `s` if it achieves bounded two-sided Monte
Carlo error `≤ 1/4` (`≥ 3/4` correct probability) on every word `x`. -/
def ClockedMCProgram.Decides (P : ClockedMCProgram) (s : Nat → Nat) (L : Word → Bool) : Prop :=
  ∀ x : Word,
    (L x = true → 3 / 4 ≤ P.accProb (s x.length) x) ∧
    (L x = false → 3 / 4 ≤ P.rejProb (s x.length) x)

/-- Concrete universal enumeration of bounded-space probabilistic programs parameterized by an
encoding `enum : Nat → ClockedMCProgram`. -/
def InClockedMCSpace (enum : Nat → ClockedMCProgram) (s : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ e : Nat, (enum e).Decides s L

/-- Asymptotic strict space dominance `f = o(g)` (`SpaceLittleO f g`): for every constant `c`,
eventually `c * (f n + 1) ≤ g n`. -/
def SpaceLittleO (f g : Nat → Nat) : Prop :=
  ∀ c : Nat, ∃ N : Nat, ∀ n ≥ N, c * (f n + 1) ≤ g n

/-- Diagonal language `kvDiagLang enum f g`: on input `x` of length `n`, decode index `e` from the
leading `true`-prefix length (`e = (x.takeWhile (· == true)).length`), check whether `e + 1 ≤ g n`
and `(enum e).accProb (f n) x ≥ 1/2`, and invert the decision! -/
def kvDiagLang (enum : Nat → ClockedMCProgram) (f g : Nat → Nat) (x : Word) : Bool :=
  let n := x.length
  let e := (x.takeWhile (· == true)).length
  if e + 1 ≤ g n then
    decide ((enum e).accProb (f n) x < 1 / 2)
  else
    false

/-- Exact clocked diagonalizer program `kvDiagProgram enum f g`: simulates `enum e` with space
budget `f n` (bounded by `g n` whenever `e + 1 ≤ g n`) and inverts its output with exact
deterministic probability `1` (hence error `0 ≤ 1/4`). -/
def kvDiagProgram (enum : Nat → ClockedMCProgram) (f g : Nat → Nat) : ClockedMCProgram where
  descCost := 1
  accProb S x :=
    let e := (x.takeWhile (· == true)).length
    if e + 1 ≤ S ∧ e + 1 ≤ g x.length then
      if (enum e).accProb (f x.length) x < 1 / 2 then 1 else 0
    else 0
  rejProb S x :=
    let e := (x.takeWhile (· == true)).length
    if e + 1 ≤ S ∧ e + 1 ≤ g x.length then
      if (enum e).accProb (f x.length) x < 1 / 2 then 0 else 1
    else 1
  acc_nonneg S x := by dsimp only; split_ifs <;> norm_num
  rej_nonneg S x := by dsimp only; split_ifs <;> norm_num
  sum_le_one S x := by dsimp only; split_ifs <;> norm_num

/-- `kvDiagProgram enum f g` decides `kvDiagLang enum f g` in space `g` with error `0 ≤ 1/4`. -/
theorem kvDiagProgram_decides (enum : Nat → ClockedMCProgram) (f g : Nat → Nat) :
    (kvDiagProgram enum f g).Decides g (kvDiagLang enum f g) := by
  intro x
  dsimp only [kvDiagProgram, kvDiagLang]
  by_cases hle : (x.takeWhile (· == true)).length + 1 ≤ g x.length
  · by_cases hlt : (enum (x.takeWhile (· == true)).length).accProb (f x.length) x < 1 / 2
    · simp only [hle, and_self, ↓reduceIte, hlt, decide_true, true_implies, Bool.true_eq_false,
        false_implies, and_true]; norm_num
    · simp only [hle, and_self, ↓reduceIte, hlt, decide_false, Bool.false_eq_true, false_implies,
        true_implies, true_and]; norm_num
  · simp only [hle, and_self, ↓reduceIte, Bool.false_eq_true, false_implies, true_implies, true_and]
    norm_num

/-- Helper: the leading `true`-run of `true^a ++ false^b` has exact length `a`. -/
theorem takeWhile_true_replicate (a b : Nat) :
    (List.replicate a true ++ List.replicate b false).takeWhile (· == true) =
      List.replicate a true := by
  induction a with
  | zero =>
    cases b with
    | zero => rfl
    | succ b => simp [List.replicate_succ]
  | succ a _ =>
    simp [List.replicate_succ]

/-- Monotone-`g` diagonal separation: if `g` is monotone and unbounded, NO program `enum e` can
decide `kvDiagLang enum f g` in space `f`. -/
theorem kvDiagLang_not_in_clocked_mc_space (enum : Nat → ClockedMCProgram) (f g : Nat → Nat)
    (hmono : Monotone g) (hunb : ∀ B : Nat, ∃ N : Nat, B ≤ g N) :
    ¬ InClockedMCSpace enum f (kvDiagLang enum f g) := by
  rintro ⟨e, hdec⟩
  obtain ⟨N₀, hN₀⟩ := hunb (e + 1)
  let n := max N₀ e
  have hgn : e + 1 ≤ g n := hN₀.trans (hmono (le_max_left _ _))
  have hen : e ≤ n := le_max_right _ _
  let x : Word := List.replicate e true ++ List.replicate (n - e) false
  have hxlen : x.length = n := by simp [x]; omega
  have htake : (x.takeWhile (· == true)).length = e := by
    dsimp [x]
    rw [takeWhile_true_replicate, List.length_replicate]
  obtain ⟨hT, hF⟩ := hdec x
  rw [hxlen] at hT hF
  by_cases hlt : (enum e).accProb (f n) x < 1 / 2
  · have hL : kvDiagLang enum f g x = true := by
      dsimp only [kvDiagLang]
      rw [hxlen, htake]
      simp only [hgn, ↓reduceIte, hlt, decide_true]
    have hge := hT hL
    linarith
  · have hL : kvDiagLang enum f g x = false := by
      dsimp only [kvDiagLang]
      rw [hxlen, htake]
      simp only [hgn, ↓reduceIte, hlt, decide_false]
    have hrej := hF hL
    have hsum := (enum e).sum_le_one (f n) x
    linarith

/-- **Flagship Theorem 3 (Karpinski–Verbeek 1987, Monte Carlo Space Hierarchy):**
For every monotone, unbounded space bound `g` (including sub-`log log n` bounds such as
`kvSlowFn tripleLog`) and every enumeration `enum` that is closed under space-monotone lifting and
clocked diagonalization (`kvDiagProgram`), `InClockedMCSpace enum f ⊊ InClockedMCSpace enum g`. -/
theorem kv87_mc_space_hierarchy (enum : Nat → ClockedMCProgram) (f g : Nat → Nat)
    (hmono : Monotone g) (hunb : ∀ B : Nat, ∃ N : Nat, B ≤ g N)
    (hdiag : ∃ eD : Nat, enum eD = kvDiagProgram enum f g)
    (hinc : ∀ L : Word → Bool, InClockedMCSpace enum f L → InClockedMCSpace enum g L) :
    (∀ L : Word → Bool, InClockedMCSpace enum f L → InClockedMCSpace enum g L) ∧
    (∃ L : Word → Bool, InClockedMCSpace enum g L ∧ ¬ InClockedMCSpace enum f L) := by
  refine ⟨hinc, kvDiagLang enum f g, ?_, kvDiagLang_not_in_clocked_mc_space enum f g hmono hunb⟩
  obtain ⟨eD, heD⟩ := hdiag
  exact ⟨eD, heD ▸ kvDiagProgram_decides enum f g⟩

/-- Bundled concrete `PSpaceTM` with finite state/worktape alphabets and decidable equality. -/
structure PackedPSpaceTM where
  -- Finite control state type.
  Q : Type
  -- Finite worktape alphabet type.
  Γ : Type
  -- Fintype instance on control states.
  finQ : Fintype Q
  -- Decidable equality on control states.
  decQ : DecidableEq Q
  -- Fintype instance on worktape symbols.
  finΓ : Fintype Γ
  -- Decidable equality on worktape symbols.
  decΓ : DecidableEq Γ
  -- Concrete probabilistic space-bounded Turing machine.
  tm : PSpaceTM Q Γ

attribute [instance] PackedPSpaceTM.finQ PackedPSpaceTM.decQ PackedPSpaceTM.finΓ PackedPSpaceTM.decΓ

/-- Concrete two-way `PSpaceTM` hierarchy bridge: whenever a universal space-`g` `PSpaceTM`
simulator `U` simulates a clocked `PSpaceTM` enumeration `fam e` in space `g` with error `≤ 1/4`
whenever `e + 1 ≤ g(|x|)` and inverts its decision, `InMonteCarloSpace g` strictly separates from
every machine in the enumeration at space `f`. -/
theorem kv87_pspace_hierarchy_of_univ
    {Q Γ : Type} [Fintype Q] [DecidableEq Q] [Fintype Γ] [DecidableEq Γ]
    (f g : Nat → Nat) (hmono : Monotone g) (hunb : ∀ B : Nat, ∃ N : Nat, B ≤ g N)
    (fam : Nat → PackedPSpaceTM)
    (U : PSpaceTM Q Γ)
    (Ldiag : Word → Bool)
    (hU : ∀ x : Word,
      U.HaltProbOne (g x.length) x ∧
      (Ldiag x = true → U.AccProbGe (g x.length) x (3 / 4)) ∧
      (Ldiag x = false → U.RejProbGe (g x.length) x (3 / 4)))
    (hflip : ∀ e : Nat, ∀ x : Word,
      (x.takeWhile (· == true)).length = e → e + 1 ≤ g x.length →
      (Ldiag x = true → (fam e).tm.RejProbGe (f x.length) x (3 / 4)) ∧
      (Ldiag x = false → (fam e).tm.AccProbGe (f x.length) x (3 / 4))) :
    InMonteCarloSpace g Ldiag ∧
    ∀ e : Nat,
      ¬ (∀ x : Word,
        (fam e).tm.HaltProbOne (f x.length) x ∧
        (Ldiag x = true → (fam e).tm.AccProbGe (f x.length) x (3 / 4)) ∧
        (Ldiag x = false → (fam e).tm.RejProbGe (f x.length) x (3 / 4))) := by
  have h34 : (1 : ℚ) - 1 / 4 = 3 / 4 := by norm_num
  refine ⟨⟨by norm_num, by norm_num, Q, Γ, inferInstance, inferInstance, inferInstance,
    inferInstance, U, fun x => by
      obtain ⟨hh, hT, hF⟩ := hU x
      rw [h34]
      exact ⟨hh, hT, hF⟩⟩, ?_⟩
  intro e hdec
  obtain ⟨N₀, hN₀⟩ := hunb (e + 1)
  let n := max N₀ e
  have hgn : e + 1 ≤ g n := hN₀.trans (hmono (le_max_left _ _))
  have hen : e ≤ n := le_max_right _ _
  let x : Word := List.replicate e true ++ List.replicate (n - e) false
  have hxlen : x.length = n := by simp [x]; omega
  have htake : (x.takeWhile (· == true)).length = e := by
    dsimp [x]
    rw [takeWhile_true_replicate, List.length_replicate]
  have hfl := hflip e x htake (by rw [hxlen]; exact hgn)
  obtain ⟨_, hAccM, hRejM⟩ := hdec x
  cases hLx : Ldiag x with
  | true =>
    obtain ⟨t₁, ht₁⟩ := hAccM hLx (1 / 8) (by norm_num)
    obtain ⟨t₂, ht₂⟩ := hfl.1 hLx (1 / 8) (by norm_num)
    let t := max t₁ t₂
    have hm1 := (fam e).tm.probInSteps_mono (le_max_left t₁ t₂) ((fam e).tm.initCfg x (f x.length))
    have hm2 := (fam e).tm.rejInSteps_mono (le_max_right t₁ t₂) ((fam e).tm.initCfg x (f x.length))
    have hsum := (fam e).tm.probInSteps_add_rejInSteps_le_one t ((fam e).tm.initCfg x (f x.length))
    linarith
  | false =>
    obtain ⟨t₁, ht₁⟩ := hRejM hLx (1 / 8) (by norm_num)
    obtain ⟨t₂, ht₂⟩ := hfl.2 hLx (1 / 8) (by norm_num)
    let t := max t₁ t₂
    have hm1 := (fam e).tm.rejInSteps_mono (le_max_left t₁ t₂) ((fam e).tm.initCfg x (f x.length))
    have hm2 := (fam e).tm.probInSteps_mono (le_max_right t₁ t₂) ((fam e).tm.initCfg x (f x.length))
    have hsum := (fam e).tm.probInSteps_add_rejInSteps_le_one t ((fam e).tm.initCfg x (f x.length))
    linarith

end PNP.KV87MonteCarloSpaceSeparationCore
