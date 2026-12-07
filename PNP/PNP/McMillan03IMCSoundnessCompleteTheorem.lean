/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.McMillan03BoundedUnrollCore
import PNP.McMillan03InterpolantOverApproxCore

/-!
# McMillan (2003) IMC Soundness, Reverse-Diameter Completeness, and Spurious-SAT Sharpness

This module proves the three flagship theorem suites for Kenneth L. McMillan's interpolation-based
model checking algorithm (`IMC`), *"Interpolation and SAT-Based Model Checking"* (*Computer Aided
Verification (CAV 2003)*, LNCS 2725, pp. 1–13, 2003, `doi:10.1007/978-3-540-45069-6_1`; expanded
in *Theoretical Computer Science* **345**(1):101–121, 2005):

## Flagship Theorems

1. **Flagship Theorem 1 — Soundness of `imcInner` and Outer `imcDecide`
   (`mcmillan03_imc_soundness`):**
   - For ANY finite transition system `M : FinTS n` and ANY valid state-interpolant oracle
     `O : InterpolatorOracle M`:
     - If `imcDecide M O.interp = .safe inv`, then `inv` is a genuine **Inductive Invariant**
       (`I ⊆ inv ∧ Post T inv ⊆ inv ∧ inv ∩ Bad = ∅`) and `Safe M.toTS` holds unconditionally.
     - If `imcDecide M O.interp = .unsafePath π`, then `π` is a genuine **Concrete Counterexample
       Path** from `I` to `Bad` and `¬ Safe M.toTS` holds unconditionally.
2. **Flagship Theorem 2 — Guaranteed Termination & Bidirectional Completeness via Reverse Diameter
   (`mcmillan03_imc_termination_and_completeness`):**
   - Once the unrolling depth satisfies `k ≥ reverseDiameter M.toTS + 1` (and in particular at
     `k = max 1 n`, since `reverseDiameter M.toTS ≤ n - 1`), `B_k` captures EVERY state that can
     ever reach `Bad`; hence every interpolant `P` is disjoint from `CanReachBad`, so `imcInner`
     NEVER encounters a spurious SAT and MUST terminate at a fixed point `R_{i+1} ⊆ R_i` within at
     most `n` strict expansions.
   - Exact bidirectional safety decision equivalence for EVERY valid interpolator oracle `O`:
     `Safe M.toTS ↔ ∃ inv, imcDecide M O.interp = .safe inv`,
     `¬ Safe M.toTS ↔ ∃ π, imcDecide M O.interp = .unsafePath π`, and
     `imcDecideBool M O.interp = true ↔ Safe M.toTS`.
   - Sharp outer-depth convergence bound: whenever `Safe M.toTS`, `imcOuter` converges at or
     before depth `reverseDiameter M.toTS + 1 ≤ max 1 n`.
3. **Flagship Theorem 3 — Over-Approximation Spurious-SAT & Depth-Increase Sharpness +
   Kernel-Checked `rfl`/`decide` Traces (`mcmillan03_spurious_sat_sharpness_and_traces`):**
   - Explicit safe 5-state system `spurious5TS : FinTS 5` (`0 → 1 → 2 → 0` safe cycle,
     unreachable `3 → 4`, `Bad = {4}`, `reverseDiameter = 1`) where the coarse maximal interpolant
     `maxOracle` triggers a **spurious SAT** at `k = 1` (`imcInner spurious5TS maxOracle.interp 1
     = .spurious`), forcing depth increase to `k = 2`, where `imcInner` and `imcDecide`
     immediately converge to the inductive invariant `{0, 1, 2}`!
   - Kernel-checked `rfl`/`decide` traces demonstrating all three IMC regimes:
     (a) `k = 1` immediate inductive convergence (`spurious5TS` under `minOracle`, and `safeLoop3TS`
         under `maxOracle`);
     (b) `k = 1 → k = 2` spurious-restart convergence (`spurious5TS` under `maxOracle`);
     (c) multi-depth spurious-SAT escalation culminating in real counterexample detection
         (`buggy4TS`, `[0, 1, 2, 3]` caught at `k = 3`).

## Prior-Art Credit

Formalizes Theorems 1–2 and the depth-incrementing algorithm of McMillan (2003 CAV,
`doi:10.1007/978-3-540-45069-6_1`; 2005 TCS), building on Biere et al. (1999 BMC), Craig (1957),
Pudlák (1997), and complementing prior Coq, Isabelle/HOL, and Lean mechanizations of symbolic
model checking.
-/

namespace PNP.McMillan03IMCSoundnessCompleteTheorem

open PNP.McMillan03BoundedUnrollCore
open PNP.McMillan03InterpolantOverApproxCore

/-! ## Section 1: Outer `imcDecide` Loop & Core Invariants -/

/-- Outcome of McMillan's outer interpolation-based model checking loop `imcDecide`. -/
inductive IMCResult (n : ℕ) : Type where
  -- System proved safe with an explicit inductive invariant mask `inv`.
  | safe (inv : StateMask n)
  -- System refuted with an explicit concrete counterexample path `path` from `I` to `Bad`.
  | unsafePath (path : List (Fin n))

/-- Boolean safety projection of `IMCResult`. -/
def IMCResult.isSafe {n : ℕ} : IMCResult n → Bool
  | .safe _ => true
  | .unsafePath _ => false

/-- Outer depth-incrementing loop of McMillan's IMC algorithm (`imcOuter`):
starts at unrolling depth `k` with remaining depth budget `fuel`. If `imcInner` returns
`.spurious`, increments `k := k + 1` and retries. -/
def imcOuter {n : ℕ} (M : FinTS n) (interp : ℕ → StateMask n → StateMask n) :
    ℕ → ℕ → IMCResult n
  | _, 0 => .safe (fun _ => false)
  | k, fuel + 1 =>
    match imcInner M interp k with
    | .safe inv => .safe inv
    | .counterexample π => .unsafePath π
    | .spurious => imcOuter M interp (k + 1) fuel

/-- **McMillan's Full Interpolation-Based Model Checker (`imcDecide`):**
1. Checks `k = 0` (`I ∩ Bad`): if any initial state is bad, immediately returns `.unsafePath [s]`.
2. Otherwise invokes `imcOuter M interp 1 (n + 1)` starting at unrolling depth `k = 1`. -/
def imcDecide {n : ℕ} (M : FinTS n) (interp : ℕ → StateMask n → StateMask n) : IMCResult n :=
  match (List.finRange n).find? (fun s => M.init s && M.bad s) with
  | some s => .unsafePath [s]
  | none => imcOuter M interp 1 (n + 1)

/-- Boolean decision wrapper for `imcDecide`. -/
def imcDecideBool {n : ℕ} (M : FinTS n) (interp : ℕ → StateMask n → StateMask n) : Bool :=
  (imcDecide M interp).isSafe

/-- Helper: `reverseDiameter M.toTS + 1 ≤ max 1 n` for every `FinTS n` (including `n = 0`). -/
theorem reverseDiameter_succ_le_max_one {n : ℕ} (M : FinTS n) :
    reverseDiameter M.toTS + 1 ≤ max 1 n := by
  have hle := reverseDiameter_le_card_sub_one M.toTS
  simp only [Fintype.card_fin] at hle
  omega

/-- Helper: at depth `k = max 1 n`, `imcInner M O.interp k` can NEVER return `.spurious`
(provided `I ∩ Bad = ∅`). -/
theorem imcInner_ne_spurious_at_max_one {n : ℕ} {M : FinTS n} (O : InterpolatorOracle M)
    (h0 : DisjointP M.toTS.init M.toTS.bad) :
    imcInner M O.interp (max 1 n) ≠ .spurious := by
  by_cases hsafe : Safe M.toTS
  · rcases imcInner_converges_of_ge_reverseDiameter O hsafe
      (reverseDiameter_succ_le_max_one M) with ⟨inv, hres, _⟩
    rw [hres]
    intro hc
    cases hc
  · have hbmc : ∃ k < n, BMC M.toTS k := by
      by_contra hno
      have hall : ∀ k < Fintype.card (Fin n), ¬ BMC M.toTS k := by
        intro k hk hb
        simp only [Fintype.card_fin] at hk
        exact hno ⟨k, hk, hb⟩
      exact hsafe ((bmc_sound_and_complete_lt_card M.toTS).mpr hall)
    rcases hbmc with ⟨k, hklt, hbk⟩
    have hsat : unrollSatB M (max 1 n) M.init = true := by
      rw [unrollSatB_eq_true_iff]
      change UnrollSat M.toTS (max 1 n) M.toTS.init
      have hk1 : 1 ≤ max 1 n := le_max_left 1 n
      rw [unrollSat_init_iff_bmcLe M.toTS hk1 h0]
      exact ⟨k, Nat.le_of_lt (Nat.lt_of_lt_of_le hklt (le_max_right 1 n)), hbk⟩
    rcases imcInner_counterexample_of_unrollSatB_init O.interp hsat with ⟨π, hres, _⟩
    rw [hres]
    intro hc
    cases hc

/-- Master structural specification of `imcOuter`: for any valid oracle `O`, whenever
`I ∩ Bad = ∅`, `1 ≤ k ≤ max 1 n`, and `max 1 n < k + fuel`, `imcOuter M O.interp k fuel`
never exhausts fuel and returns either a genuine inductive invariant (if `Safe`) or a genuine
concrete counterexample (if `¬ Safe`). -/
theorem imcOuter_spec {n : ℕ} {M : FinTS n} (O : InterpolatorOracle M)
    (h0 : DisjointP M.toTS.init M.toTS.bad) :
    ∀ {fuel k : ℕ},
      1 ≤ k → k ≤ max 1 n → max 1 n < k + fuel →
      match imcOuter M O.interp k fuel with
      | .safe inv => IsInductiveInvariant M.toTS (maskMem inv) ∧ Safe M.toTS
      | .unsafePath π => IsPathCounterexample M.toTS π ∧ ¬ Safe M.toTS
  | 0, k, _, hk_le, hsum => by omega
  | fuel + 1, k, hk1, hk_le, hsum => by
    simp only [imcOuter]
    cases hinner : imcInner M O.interp k with
    | safe inv =>
      have hinv := imcInner_safe_sound O hk1 h0 hinner
      exact ⟨hinv, safe_of_inductiveInvariant hinv⟩
    | counterexample π =>
      have hce := imcInner_counterexample_sound O.interp hinner
      exact ⟨hce, not_safe_of_isPathCounterexample hce⟩
    | spurious =>
      by_cases hkeq : k = max 1 n
      · subst hkeq
        exact False.elim (imcInner_ne_spurious_at_max_one O h0 hinner)
      · have hk1' : 1 ≤ k + 1 := by omega
        have hk_le' : k + 1 ≤ max 1 n := by omega
        have hsum' : max 1 n < (k + 1) + fuel := by omega
        exact imcOuter_spec O h0 hk1' hk_le' hsum'

/-- Exact soundness specification of `imcDecide` combining `k = 0` check and `imcOuter_spec`. -/
theorem imcDecide_spec {n : ℕ} (M : FinTS n) (O : InterpolatorOracle M) :
    match imcDecide M O.interp with
    | .safe inv => IsInductiveInvariant M.toTS (maskMem inv) ∧ Safe M.toTS
    | .unsafePath π => IsPathCounterexample M.toTS π ∧ ¬ Safe M.toTS := by
  unfold imcDecide
  cases h0 : (List.finRange n).find? (fun s => M.init s && M.bad s) with
  | some s =>
    have hs := List.find?_some h0
    simp only [Bool.and_eq_true] at hs
    have hce : IsPathCounterexample M.toTS [s] :=
      ⟨List.cons_ne_nil s [], hs.1, trivial, hs.2⟩
    exact ⟨hce, not_safe_of_isPathCounterexample hce⟩
  | none =>
    have hdisj : DisjointP M.toTS.init M.toTS.bad := by
      intro s hinit hbad
      have hnone := List.find?_eq_none.mp h0 s (List.mem_finRange s)
      have ht : (M.init s && M.bad s) = true := by
        simp [show M.init s = true from hinit, show M.bad s = true from hbad]
      exact hnone ht
    have hk1 : 1 ≤ 1 := le_rfl
    have hk_le : 1 ≤ max 1 n := le_max_left 1 n
    have hsum : max 1 n < 1 + (n + 1) := by omega
    exact imcOuter_spec O hdisj hk1 hk_le hsum

/-- Depth-tracking specification for safe systems: whenever `Safe M.toTS`, `imcOuter` converges
at or before `reverseDiameter M.toTS + 1` (requiring at most `reverseDiameter M.toTS + 1`
depth steps). -/
theorem imcOuter_terminates_by_reverseDiameter {n : ℕ} {M : FinTS n}
    (O : InterpolatorOracle M) (hsafe : Safe M.toTS) :
    ∀ {fuel k : ℕ},
      1 ≤ k → k ≤ reverseDiameter M.toTS + 1 →
      reverseDiameter M.toTS + 1 < k + fuel →
      ∃ inv, imcOuter M O.interp k fuel = .safe inv ∧
        IsInductiveInvariant M.toTS (maskMem inv)
  | 0, k, _, hk_le, hsum => by omega
  | fuel + 1, k, hk1, hk_le, hsum => by
    have h0 : DisjointP M.toTS.init M.toTS.bad := fun s hi hb => hsafe s ⟨0, hi⟩ hb
    simp only [imcOuter]
    cases hinner : imcInner M O.interp k with
    | safe inv =>
      exact ⟨inv, rfl, imcInner_safe_sound O hk1 h0 hinner⟩
    | counterexample π =>
      exact False.elim (not_safe_of_isPathCounterexample
        (imcInner_counterexample_sound O.interp hinner) hsafe)
    | spurious =>
      by_cases hkeq : k = reverseDiameter M.toTS + 1
      · subst hkeq
        rcases imcInner_converges_of_ge_reverseDiameter O hsafe le_rfl with ⟨inv, hres, _⟩
        rw [hres] at hinner
        cases hinner
      · exact imcOuter_terminates_by_reverseDiameter O hsafe
          (by omega) (by omega) (by omega)

/-! ## Section 2: Flagship Theorems 1 and 2 (Soundness & Reverse-Diameter Completeness) -/

/-- **Flagship Theorem 1 — Soundness of `imcInner` and `imcDecide` (McMillan 2003, CAV):**
For every finite transition system `M : FinTS n` and every valid state-interpolant oracle `O`:
1. If `M.init ∩ M.bad = ∅` and `imcInner M O.interp k = .safe inv` (`k ≥ 1`), then `inv` is an
   inductive invariant and `Safe M.toTS` holds;
2. If `imcInner M O.interp k = .counterexample π`, then `π` is a valid concrete counterexample
   and `¬ Safe M.toTS` holds;
3. If `imcDecide M O.interp = .safe inv`, then `inv` is a genuine inductive invariant
   (`I ⊆ inv ∧ Post T inv ⊆ inv ∧ inv ∩ Bad = ∅`) and `Safe M.toTS` holds unconditionally;
4. If `imcDecide M O.interp = .unsafePath π`, then `π` is a genuine concrete counterexample path
   from `I` to `Bad` and `¬ Safe M.toTS` holds unconditionally. -/
theorem mcmillan03_imc_soundness {n : ℕ} (M : FinTS n) (O : InterpolatorOracle M) :
    (∀ {k : ℕ} {inv : StateMask n}, 1 ≤ k → DisjointP M.toTS.init M.toTS.bad →
      imcInner M O.interp k = .safe inv →
      IsInductiveInvariant M.toTS (maskMem inv) ∧ Safe M.toTS) ∧
    (∀ {k : ℕ} {π : List (Fin n)},
      imcInner M O.interp k = .counterexample π →
      IsPathCounterexample M.toTS π ∧ ¬ Safe M.toTS) ∧
    (∀ {inv : StateMask n},
      imcDecide M O.interp = .safe inv →
      IsInductiveInvariant M.toTS (maskMem inv) ∧ Safe M.toTS) ∧
    (∀ {π : List (Fin n)},
      imcDecide M O.interp = .unsafePath π →
      IsPathCounterexample M.toTS π ∧ ¬ Safe M.toTS) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k inv hk h0 hinner
    have hinv := imcInner_safe_sound O hk h0 hinner
    exact ⟨hinv, safe_of_inductiveInvariant hinv⟩
  · intro k π hinner
    have hce := imcInner_counterexample_sound O.interp hinner
    exact ⟨hce, not_safe_of_isPathCounterexample hce⟩
  · intro inv hdec
    have hspec := imcDecide_spec M O
    rw [hdec] at hspec
    exact hspec
  · intro π hdec
    have hspec := imcDecide_spec M O
    rw [hdec] at hspec
    exact hspec

/-- **Flagship Theorem 2 — Guaranteed Termination & Bidirectional Completeness
(Reverse-Diameter Bound, McMillan 2003, CAV):**
For every finite transition system `M : FinTS n` and every valid state-interpolant oracle `O`:
1. `reverseDiameter M.toTS ≤ n - 1` and `reverseDiameter M.toTS + 1 ≤ max 1 n`;
2. Whenever `Safe M.toTS` and `k ≥ reverseDiameter M.toTS + 1`, `CumSuffix M.toTS k` captures
   all of `CanReachBad M.toTS`, and `imcInner M O.interp k` converges without spurious SAT to
   `.safe inv` with an inductive invariant within at most `n` strict expansions;
3. Whenever `Safe M.toTS`, `imcOuter M O.interp 1 (reverseDiameter M.toTS + 1)` already
   terminates in `.safe inv` with an inductive invariant;
4. **Exact Bidirectional Safety Decision Equivalence:**
   - `Safe M.toTS ↔ ∃ inv, imcDecide M O.interp = .safe inv`,
   - `¬ Safe M.toTS ↔ ∃ π, imcDecide M O.interp = .unsafePath π`,
   - `imcDecideBool M O.interp = true ↔ Safe M.toTS`. -/
theorem mcmillan03_imc_termination_and_completeness {n : ℕ} (M : FinTS n)
    (O : InterpolatorOracle M) :
    (reverseDiameter M.toTS ≤ n - 1 ∧ reverseDiameter M.toTS + 1 ≤ max 1 n) ∧
    (Safe M.toTS → ∀ k ≥ reverseDiameter M.toTS + 1,
      (∀ s, CumSuffix M.toTS k s ↔ CanReachBad M.toTS s) ∧
      ∃ inv, imcInner M O.interp k = .safe inv ∧ IsInductiveInvariant M.toTS (maskMem inv)) ∧
    (Safe M.toTS →
      ∃ inv, imcOuter M O.interp 1 (reverseDiameter M.toTS + 1) = .safe inv ∧
        IsInductiveInvariant M.toTS (maskMem inv)) ∧
    ((Safe M.toTS ↔ ∃ inv, imcDecide M O.interp = .safe inv) ∧
     (¬ Safe M.toTS ↔ ∃ π, imcDecide M O.interp = .unsafePath π) ∧
     (imcDecideBool M O.interp = true ↔ Safe M.toTS)) := by
  have hrev_le : reverseDiameter M.toTS ≤ n - 1 := by
    simpa [Fintype.card_fin] using reverseDiameter_le_card_sub_one M.toTS
  have hspec := imcDecide_spec M O
  have hsafe_iff : Safe M.toTS ↔ ∃ inv, imcDecide M O.interp = .safe inv := by
    constructor
    · intro hsafe
      cases hres : imcDecide M O.interp with
      | safe inv => exact ⟨inv, rfl⟩
      | unsafePath π =>
        rw [hres] at hspec
        exact False.elim (hspec.2 hsafe)
    · rintro ⟨inv, hres⟩
      rw [hres] at hspec
      exact hspec.2
  have hunsafe_iff : ¬ Safe M.toTS ↔ ∃ π, imcDecide M O.interp = .unsafePath π := by
    constructor
    · intro hnsafe
      cases hres : imcDecide M O.interp with
      | safe inv =>
        rw [hres] at hspec
        exact False.elim (hnsafe hspec.2)
      | unsafePath π => exact ⟨π, rfl⟩
    · rintro ⟨π, hres⟩
      rw [hres] at hspec
      exact hspec.2
  have hbool_iff : imcDecideBool M O.interp = true ↔ Safe M.toTS := by
    unfold imcDecideBool
    cases hres : imcDecide M O.interp with
    | safe inv =>
      rw [hres] at hspec
      simp [IMCResult.isSafe, hspec.2]
    | unsafePath π =>
      rw [hres] at hspec
      simp [IMCResult.isSafe, hspec.2]
  refine ⟨⟨hrev_le, reverseDiameter_succ_le_max_one M⟩, ?_, ?_, hsafe_iff, hunsafe_iff, hbool_iff⟩
  · intro hsafe k hk
    exact ⟨cumSuffix_iff_canReachBad_of_ge_reverseDiameter M.toTS hk,
      imcInner_converges_of_ge_reverseDiameter O hsafe hk⟩
  · intro hsafe
    exact imcOuter_terminates_by_reverseDiameter O hsafe le_rfl (by omega) (by omega)

/-! ## Section 3: Flagship Theorem 3 — 5-State Spurious-SAT Sharpness & `rfl`/`decide` Traces -/

/-- **Explicit Safe 5-State Transition System (`spurious5TS`) for Spurious-SAT Sharpness:**
- States `{0, 1, 2, 3, 4} = Fin 5`,
- Initial state `I = {0}`, bad state `Bad = {4}`,
- Transitions: safe reachable 3-cycle `0 → 1 → 2 → 0`, plus unreachable 1-step-to-bad edge
  `3 → 4`.
At `k = 1`, `maxOracle` over-approximates `Post({0}) = {1}` to `¬{4} = {0, 1, 2, 3}`, pulling in
the unreachable predecessor `3` and triggering a **spurious SAT** at `iter = 1` (`3 → 4`).
Incrementing to `k = 2` (`= reverseDiameter + 1`) excludes `3` from `maxOracle`, converging
immediately to the inductive invariant `{0, 1, 2}`! -/
def spurious5TS : FinTS 5 where
  init := fun s => s == 0
  trans := fun s t =>
    (s == 0 && t == 1) ||
    (s == 1 && t == 2) ||
    (s == 2 && t == 0) ||
    (s == 3 && t == 4)
  bad := fun s => s == 4

/-- Target inductive invariant mask `{0, 1, 2}` for `spurious5TS`. -/
def spurious5Inv : StateMask 5 :=
  fun s => s.val < 3

/-- Safe 3-state loop (`0 → 1 → 0`, isolated bad state `2`) where even `maxOracle` converges
immediately at `k = 1`. -/
def safeLoop3TS : FinTS 3 where
  init := fun s => s == 0
  trans := fun s t => (s == 0 && t == 1) || (s == 1 && t == 0)
  bad := fun s => s == 2

/-- Unsafe 4-state linear chain (`0 → 1 → 2 → 3`, `I = {0}`, `Bad = {3}`): shortest bug has
length `3`, so `maxOracle` hits spurious SAT at `k = 1` and `k = 2`, then extracts the concrete
counterexample `[0, 1, 2, 3]` at `k = 3`. -/
def buggy4TS : FinTS 4 where
  init := fun s => s == 0
  trans := fun s t =>
    (s == 0 && t == 1) ||
    (s == 1 && t == 2) ||
    (s == 2 && t == 3)
  bad := fun s => s == 3

/-- Helper to check whether two `StateMask n` functions are pointwise equal (decidable by
`rfl`/`decide`). -/
def maskEqB {n : ℕ} (R₁ R₂ : StateMask n) : Bool :=
  (List.finRange n).all (fun s => R₁ s == R₂ s)

/-- `maskEqB R₁ R₂ = true` implies functional equality `R₁ = R₂`. -/
theorem maskEqB_eq_true_iff {n : ℕ} (R₁ R₂ : StateMask n) :
    maskEqB R₁ R₂ = true ↔ R₁ = R₂ := by
  simp only [maskEqB, List.all_eq_true, List.mem_finRange, true_implies, beq_iff_eq]
  exact ⟨funext, fun h s => congrFun h s⟩

/-- Decidable check for whether an `InnerResult` is `.spurious`. -/
def innerIsSpurious {n : ℕ} : InnerResult n → Bool
  | .spurious => true
  | _ => false

/-- Check whether an `InnerResult` is `.safe inv` with `maskEqB inv target`. -/
def innerIsSafeWith {n : ℕ} (target : StateMask n) : InnerResult n → Bool
  | .safe inv => maskEqB inv target
  | _ => false

/-- Check whether an `InnerResult` is `.counterexample target`. -/
def innerIsCounterexampleWith {n : ℕ} (target : List (Fin n)) : InnerResult n → Bool
  | .counterexample π => π == target
  | _ => false

/-- Check whether an `IMCResult` is `.safe inv` with `maskEqB inv target`. -/
def imcIsSafeWith {n : ℕ} (target : StateMask n) : IMCResult n → Bool
  | .safe inv => maskEqB inv target
  | _ => false

/-- Check whether an `IMCResult` is `.unsafePath target`. -/
def imcIsUnsafeWith {n : ℕ} (target : List (Fin n)) : IMCResult n → Bool
  | .unsafePath π => π == target
  | _ => false

/-- **Trace (a) (`k = 1` Immediate Inductive Convergence, kernel `decide`):**
1. On `spurious5TS`, exact `minOracle` converges immediately at `k = 1` to `{0, 1, 2}`.
2. On `safeLoop3TS`, even the coarse `maxOracle` converges immediately at `k = 1` to `{0, 1}`. -/
theorem trace_a_k1_immediate_convergence :
    innerIsSafeWith spurious5Inv (imcInner spurious5TS (minOracle spurious5TS).interp 1) = true ∧
    imcIsSafeWith spurious5Inv (imcDecide spurious5TS (minOracle spurious5TS).interp) = true ∧
    innerIsSafeWith (fun s => s.val < 2)
      (imcInner safeLoop3TS (maxOracle safeLoop3TS).interp 1) = true ∧
    imcIsSafeWith (fun s => s.val < 2)
      (imcDecide safeLoop3TS (maxOracle safeLoop3TS).interp) = true := by
  decide

/-- **Trace (b) (`k = 1 → k = 2` Spurious-SAT & Depth-Increase Convergence, kernel `decide`):**
On the safe 5-state system `spurious5TS` under the coarse interpolant `maxOracle`:
1. At `k = 1`, `A(I) ∧ B₁` is UNSAT, `maxOracle` returns `{0, 1, 2, 3}` (containing unreachable
   bad-predecessor `3`), triggering a **spurious SAT** at `iter = 1` (`imcInner ... 1 = .spurious`);
2. At `k = 2`, `imcInner ... 2` immediately converges to `.safe {0, 1, 2}`;
3. `imcDecide spurious5TS (maxOracle spurious5TS).interp` increments `k = 1 → 2` and returns
   `.safe {0, 1, 2}`. -/
theorem trace_b_k1_to_k2_spurious_restart :
    unrollSatB spurious5TS 1 spurious5TS.init = false ∧
    (maxOracle spurious5TS).interp 1 spurious5TS.init 3 = true ∧
    innerIsSpurious (imcInner spurious5TS (maxOracle spurious5TS).interp 1) = true ∧
    innerIsSafeWith spurious5Inv (imcInner spurious5TS (maxOracle spurious5TS).interp 2) = true ∧
    imcIsSafeWith spurious5Inv (imcDecide spurious5TS (maxOracle spurious5TS).interp) = true := by
  decide

/-- **Trace (c) (Real Bug Counterexample Detection, kernel `decide`):**
On the unsafe 4-state chain `buggy4TS` under `maxOracle`:
1. `k = 1` and `k = 2` both return `.spurious` (no bug of length `≤ 2`);
2. At `k = 3`, `imcInner` catches the genuine counterexample `[0, 1, 2, 3]` at `iter = 0`;
3. `imcDecide` returns `.unsafePath [0, 1, 2, 3]`. -/
theorem trace_c_real_bug_counterexample :
    innerIsSpurious (imcInner buggy4TS (maxOracle buggy4TS).interp 1) = true ∧
    innerIsSpurious (imcInner buggy4TS (maxOracle buggy4TS).interp 2) = true ∧
    innerIsCounterexampleWith [0, 1, 2, 3]
      (imcInner buggy4TS (maxOracle buggy4TS).interp 3) = true ∧
    imcIsUnsafeWith [0, 1, 2, 3]
      (imcDecide buggy4TS (maxOracle buggy4TS).interp) = true := by
  decide

/-- Exact equality form of the `k = 1` spurious SAT on `spurious5TS`. -/
theorem spurious5TS_k1_eq_spurious :
    imcInner spurious5TS (maxOracle spurious5TS).interp 1 = .spurious := by
  have h := trace_b_k1_to_k2_spurious_restart.2.2.1
  cases hres : imcInner spurious5TS (maxOracle spurious5TS).interp 1 with
  | spurious => rfl
  | safe _ => rw [hres] at h; simp [innerIsSpurious] at h
  | counterexample _ => rw [hres] at h; simp [innerIsSpurious] at h

/-- Exact equality form of `k = 2` inductive convergence on `spurious5TS`. -/
theorem spurious5TS_k2_eq_safe :
    imcInner spurious5TS (maxOracle spurious5TS).interp 2 = .safe spurious5Inv := by
  have h := trace_b_k1_to_k2_spurious_restart.2.2.2.1
  cases hres : imcInner spurious5TS (maxOracle spurious5TS).interp 2 with
  | safe inv =>
    rw [hres] at h
    simp only [innerIsSafeWith] at h
    rw [(maskEqB_eq_true_iff inv spurious5Inv).mp h]
  | counterexample _ => rw [hres] at h; simp [innerIsSafeWith] at h
  | spurious => rw [hres] at h; simp [innerIsSafeWith] at h

/-- Exact equality form of `imcDecide` on `spurious5TS` under `maxOracle`. -/
theorem spurious5TS_decide_eq_safe :
    imcDecide spurious5TS (maxOracle spurious5TS).interp = .safe spurious5Inv := by
  have h := trace_b_k1_to_k2_spurious_restart.2.2.2.2
  cases hres : imcDecide spurious5TS (maxOracle spurious5TS).interp with
  | safe inv =>
    rw [hres] at h
    simp only [imcIsSafeWith] at h
    rw [(maskEqB_eq_true_iff inv spurious5Inv).mp h]
  | unsafePath _ => rw [hres] at h; simp [imcIsSafeWith] at h

/-- Exact equality form of `imcDecide` on `buggy4TS` under `maxOracle`. -/
theorem buggy4TS_decide_eq_unsafe :
    imcDecide buggy4TS (maxOracle buggy4TS).interp = .unsafePath [0, 1, 2, 3] := by
  have h := trace_c_real_bug_counterexample.2.2.2
  cases hres : imcDecide buggy4TS (maxOracle buggy4TS).interp with
  | safe _ => rw [hres] at h; simp [imcIsUnsafeWith] at h
  | unsafePath π =>
    rw [hres] at h
    simp only [imcIsUnsafeWith, beq_iff_eq] at h
    rw [h]

/-- Exact reverse diameter of `spurious5TS` is `1` (`CanReachBad = {3, 4}`, `3 → 4` takes 1 step). -/
theorem spurious5TS_reverseDiameter_eq_one :
    reverseDiameter spurious5TS.toTS = 1 := by
  have hle : reverseDiameter spurious5TS.toTS ≤ 1 := by
    refine reverseDiameter_le_of_spec ?_
    intro s hcan
    have hcard : BackwardBadWithin spurious5TS.toTS 4 s :=
      (canReachBad_iff_backwardBadWithin_card_sub_one spurious5TS.toTS s).mp hcan
    have hcum5 : cumSuffixMask spurious5TS 5 s = true :=
      (cumSuffixMask_eq_true_iff spurious5TS 5 s).mpr hcard
    have hcum2 : cumSuffixMask spurious5TS 2 s = true := by
      have hall : ∀ x : Fin 5, cumSuffixMask spurious5TS 5 x = true →
          cumSuffixMask spurious5TS 2 x = true := by decide
      exact hall s hcum5
    exact (cumSuffixMask_eq_true_iff spurious5TS 2 s).mp hcum2
  have hge : 1 ≤ reverseDiameter spurious5TS.toTS := by
    by_contra hlt
    have h0 : reverseDiameter spurious5TS.toTS = 0 := by omega
    have h34 : spurious5TS.toTS.trans (3 : Fin 5) (4 : Fin 5) :=
      (by decide : spurious5TS.trans 3 4 = true)
    have h4bad : spurious5TS.toTS.bad (4 : Fin 5) :=
      (by decide : spurious5TS.bad 4 = true)
    have h3can : CanReachBad spurious5TS.toTS (3 : Fin 5) :=
      ⟨1, (4 : Fin 5), h34, h4bad⟩
    have h3w := reverseDiameter_spec spurious5TS.toTS (3 : Fin 5) h3can
    rw [h0] at h3w
    rcases h3w with ⟨j, hj, hpre⟩
    have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
    subst hj0
    have hbad3 : spurious5TS.bad (3 : Fin 5) = true := hpre
    have hnotbad3 : spurious5TS.bad (3 : Fin 5) = false := by decide
    rw [hnotbad3] at hbad3
    cases hbad3
  omega

/-- **Flagship Theorem 3 — Spurious-SAT Depth-Increase Sharpness & Complete Executable Witness
Suite (McMillan 2003, CAV):**
Unites:
1. **5-State Spurious-SAT Sharpness (`spurious5TS`):** `spurious5TS` is safe with exact reverse
   diameter `1`, `spurious5Inv = {0, 1, 2}` is a genuine inductive invariant, the coarse valid
   interpolant `maxOracle` triggers a spurious SAT at `k = 1` (`imcInner ... 1 = .spurious`) by
   admitting unreachable predecessor `3`, and depth increase to `k = 2` immediately converges to
   `.safe spurious5Inv` (while exact `minOracle` already converges at `k = 1`);
2. **Real Bug Detection (`buggy4TS`):** `buggy4TS` is unsafe, `maxOracle` detects spurious SAT at
   `k = 1, 2`, and `imcDecide` extracts the genuine counterexample `[0, 1, 2, 3]` at `k = 3`;
3. **All three kernel-checked `decide` trace suites** (`trace_a_k1_immediate_convergence`,
   `trace_b_k1_to_k2_spurious_restart`, `trace_c_real_bug_counterexample`). -/
theorem mcmillan03_spurious_sat_sharpness_and_traces :
    -- 1. 5-State Safe System Spurious-SAT Sharpness
    (Safe spurious5TS.toTS ∧
     IsInductiveInvariant spurious5TS.toTS (maskMem spurious5Inv) ∧
     reverseDiameter spurious5TS.toTS = 1 ∧
     imcInner spurious5TS (maxOracle spurious5TS).interp 1 = .spurious ∧
     imcInner spurious5TS (maxOracle spurious5TS).interp 2 = .safe spurious5Inv ∧
     imcDecide spurious5TS (maxOracle spurious5TS).interp = .safe spurious5Inv) ∧
    -- 2. Unsafe 4-State System Real Counterexample Detection
    (¬ Safe buggy4TS.toTS ∧
     IsPathCounterexample buggy4TS.toTS [0, 1, 2, 3] ∧
     imcDecide buggy4TS (maxOracle buggy4TS).interp = .unsafePath [0, 1, 2, 3]) ∧
    -- 3. Kernel-Checked `decide` Traces (a), (b), (c)
    (innerIsSafeWith spurious5Inv (imcInner spurious5TS (minOracle spurious5TS).interp 1) = true ∧
     innerIsSafeWith (fun s => s.val < 2)
       (imcInner safeLoop3TS (maxOracle safeLoop3TS).interp 1) = true ∧
     innerIsSpurious (imcInner buggy4TS (maxOracle buggy4TS).interp 1) = true ∧
     innerIsSpurious (imcInner buggy4TS (maxOracle buggy4TS).interp 2) = true ∧
     innerIsCounterexampleWith [0, 1, 2, 3]
       (imcInner buggy4TS (maxOracle buggy4TS).interp 3) = true) := by
  have hsp_sound := (mcmillan03_imc_soundness spurious5TS (maxOracle spurious5TS)).2.2.1
    spurious5TS_decide_eq_safe
  have hbug_sound := (mcmillan03_imc_soundness buggy4TS (maxOracle buggy4TS)).2.2.2
    buggy4TS_decide_eq_unsafe
  exact ⟨⟨hsp_sound.2, hsp_sound.1, spurious5TS_reverseDiameter_eq_one,
          spurious5TS_k1_eq_spurious, spurious5TS_k2_eq_safe, spurious5TS_decide_eq_safe⟩,
         ⟨hbug_sound.2, hbug_sound.1, buggy4TS_decide_eq_unsafe⟩,
         ⟨trace_a_k1_immediate_convergence.1,
          trace_a_k1_immediate_convergence.2.2.1,
          trace_c_real_bug_counterexample.1,
          trace_c_real_bug_counterexample.2.1,
          trace_c_real_bug_counterexample.2.2.1⟩⟩

end PNP.McMillan03IMCSoundnessCompleteTheorem
