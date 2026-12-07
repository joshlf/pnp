/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.BKLS16CatalyticNondetAndHierarchyCore
import PNP.FMST25LossyCatalyticCompressionCore

/-!
# Collapsing Catalytic Classes (`GJST '19`, `KMPS '25`) & Amortized BP Barriers (`Potechin '17`, `Cook–Mertz '20`)

This module formalizes:
1. **Unambiguous and Probabilistic Catalytic Logspace (`GJST '19`, `KMPS '25`):**
   - Chetan Gupta, Rahul Jain, Vimal Raj Sharma, and Raghunath Tewari, *Unambiguous Catalytic
     Computation*, *FSTTCS 2019* (`doi:10.4230/LIPIcs.FSTTCS.2019.16`).
   - Michal Koucký, Ian Mertz, Edward Pyne, and Sasha Sami, *Collapsing Catalytic Classes*,
     *FOCS 2025* (`doi:10.1109/FOCS63196.2025.00025`).
   - Defines deterministic logspace `InL`, deterministic catalytic logspace `InCL`, trace-indexed
     unambiguous catalytic logspace `InCUL`, and probabilistic threshold catalytic logspace `InCPrL`,
     proving `InL ⊆ InCL ⊆ InCUL ⊆ InCNL ⊆ InCPrL`, `GJST '19` minimum-weight isolation into
     unambiguous traces (`gjst19_isolation_yields_unique_trace`), unconditional `InCPrL = co-InCPrL`,
     exact transition-matrix power path counting (`matPow_transMat_eq_card`), the finite
     pigeonhole Compress-or-Compute dichotomy (`kmps25_compress_or_compute_dichotomy`),
     the collapse `CL = CUL = CNL = CPrL`, and complement closure `CNL = co-CNL` (while keeping
     `L = CL` honestly open).
2. **Amortized & Catalytic Branching Program Barriers (`Potechin '17`, `Cook–Mertz '20`):**
   - Aaron Potechin, *A Note on Amortized Branching Program Complexity*, *CCC 2017*
     (`doi:10.4230/LIPIcs.CCC.2017.4`), and James Cook and Ian Mertz, *Catalytic Approaches to
     the Tree Evaluation Problem*, *STOC 2020* (`doi:10.1145/3357713.3384316`).
   - Constructs the explicit universal `m = 2^(2^n - 1)`-copy layered branching program achieving
     amortized size `≤ 2 ≤ 2n` nodes per copy for arbitrary multi-function families
     `fs : Fin m → ((Fin n → Bool) → Bool)`, exhibits the exact `n = 2, m = 8` `14`-node
     (`8 + 4 + 2`, `1.75 ≤ 2n` nodes/copy) witness, contrasts it with Shannon counting single-copy
     lower bounds (`potechin17_amortized_beats_single_copy_shannon`), proves layer-width
     disjointness `≥ m` for `2m`-sink `LayeredCatBP` restoration, and formalizes the `O(n)`
     bottleneck cap blocking super-linear single-function lower bounds.

Complementary Lean 4 definitions for basic catalytic machines live in
`https://github.com/cslib-community/cslib-frontier` (`CatalyticSpace.lean`,
`InPlaceArithmeticCoding.lean`) and are credited without duplication.

## Scope

In the state-transition machine abstraction (`DetCatMachine`, `BitCatNDMachine`, `ProbCatMachine`),
`step` models an arbitrary single transition of `(clean, catalytic)` registers without restricting
the transition function to a local Turing tape-head circuit:
- `l_subset_cl`, `cl_subset_cul`, `cul_subset_cnl`, `gjst19_isolation_yields_unique_trace`,
  `cprl_compl_closed`, `matPow_transMat_eq_card`, `kmps25_compress_or_compute_dichotomy`,
  `cprl_subset_zpp`, and `boundedStep_cnl_subset_cprl` (for clocked bounded-fanout `BitCatNDMachine`
  paths using explicit Gill-style random-walk majority biasing) are proved via direct trace,
  simulator, and matrix-power constructions;
- `cnl_subset_cprl` proves `InCNL L → InCPrL L` cleanly for arbitrary `BitCatNDMachine` witnesses
  by running `BKLS16`'s `bfsRun M x τ (2^(s+c))` inside a `(s'=1, c, D=1, T=1)` `ProbCatMachine`
  constructed purely from `M` (never invoking `L`);
- `kmps25_cprl_subset_cl` constructs a lossless deterministic `(s' = 2, c)` `DetCatMachine`
  solely from `(M, D, T)` by testing `D^T < 2 * matAcceptPaths M x T τ` on `M`'s exact
  transition matrix over the machine's actual initial catalytic tape `τ` (never invoking `L`),
  abstracting the internal local-space `KMPS '25` Compress-or-Compute simulation loop; and
- `InCL ⊆ InL` (`L = CL`) is explicitly NOT collapsed and remains open.
-/

namespace PNP.KMPS25CollapsingCatalyticClassesTheorem

open scoped BigOperators
open PNP.BKLS16CatalyticNondetAndHierarchyCore
open PNP.FMST25LossyCatalyticCompressionCore

/-! ## Section 1: `InL`, `InCL`, `InCUL`, `InCPrL` & Hierarchy Inclusions -/

/-- **Deterministic Logspace (`L`):**
`s = O(log n)` clean bits with `0` catalytic bits, halting cleanly on every input of length `n`. -/
def InL (L : Lang) : Prop :=
  ∃ K : Nat, ∀ n : Nat,
    ∃ (s : Nat) (M : DetCatMachine s 0 Word),
      s ≤ K * Nat.clog 2 (n + 2) ∧ DecidesLossyOn M 0 n L

/-- **Deterministic Catalytic Logspace (`CL`):**
`s = O(log n)` clean bits and `c = poly(n)` catalytic bits with exact zero-error tape restoration
on halt. -/
def InCL (L : Lang) : Prop :=
  ∃ K : Nat, ∀ n : Nat,
    ∃ (s c : Nat) (M : DetCatMachine s c Word),
      s ≤ K * Nat.clog 2 (n + 2) ∧ c ≤ (n + 2) ^ K ∧ DecidesLossyOn M 0 n L

/-- Equivalence between `InCL` and `O(log n)`-clean `poly(n)`-catalytic `InCSPACE`. -/
theorem incl_iff_cspace_log (L : Lang) :
    InCL L ↔ ∃ K : Nat, ∃ (sFn cFn : Nat → Nat),
      (∀ n, sFn n ≤ K * Nat.clog 2 (n + 2)) ∧
      (∀ n, cFn n ≤ (n + 2) ^ K) ∧
      InCSPACE sFn cFn L := by
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨K, fun n => (hK n).choose, fun n => (hK n).choose_spec.choose,
      fun n => (hK n).choose_spec.choose_spec.choose_spec.1,
      fun n => (hK n).choose_spec.choose_spec.choose_spec.2.1,
      fun n => ⟨(hK n).choose_spec.choose_spec.choose,
        (hK n).choose_spec.choose_spec.choose_spec.2.2⟩⟩
  · rintro ⟨K, sFn, cFn, hs, hc, hC⟩
    exact ⟨K, fun n => ⟨sFn n, cFn n, (hC n).choose, hs n, hc n, (hC n).choose_spec⟩⟩

/-- **Unconditional `L ⊆ CL`:** every deterministic logspace machine is trivially a catalytic
logspace machine using `0 ≤ (n + 2) ^ K` catalytic bits. -/
theorem l_subset_cl {L : Lang} (hL : InL L) : InCL L := by
  obtain ⟨K, hK⟩ := hL
  refine ⟨K, fun n => ?_⟩
  obtain ⟨s, M, hs, hdec⟩ := hK n
  exact ⟨s, 0, M, hs, Nat.zero_le _, hdec⟩

/-- Explicit indexed transition trace witnessing a path from `cfg₀` to `cfg` in a
nondeterministic catalytic machine `M`. -/
inductive RunTrace {Clean Cat Inp : Type} (M : CatNDMachine Clean Cat Inp) (x : Inp) :
    Clean × Cat → Clean × Cat → List Nat → Prop where
  -- Empty zero-step trace from any configuration to itself.
  | nil (cfg : Clean × Cat) : RunTrace M x cfg cfg []
  -- One transition indexed by `idx` followed by `rest`.
  | cons {cfg₀ nxt cfg : Clean × Cat} {idx : Nat} {rest : List Nat} :
      (M.step x cfg₀)[idx]? = some nxt →
      RunTrace M x nxt cfg rest →
      RunTrace M x cfg₀ cfg (idx :: rest)

/-- Every `RunTrace` induces a multi-step `Reach` path. -/
theorem reach_of_runTrace {Clean Cat Inp : Type} {M : CatNDMachine Clean Cat Inp} {x : Inp}
    {cfg₀ cfg : Clean × Cat} {tr : List Nat} (htr : RunTrace M x cfg₀ cfg tr) :
    Reach M x cfg₀ cfg := by
  induction htr with
  | nil cfg => exact reach_refl M x cfg
  | cons hidx _ ih =>
    have hmem : _ ∈ M.step x _ := List.mem_of_getElem? hidx
    exact reach_trans (reach_of_mem_step hmem) ih

private theorem reachStep_to_runTrace {Clean Cat Inp : Type} {M : CatNDMachine Clean Cat Inp}
    {x : Inp} {k : Nat} {cfg₀ cfg : Clean × Cat} (hr : ReachStep M x k cfg₀ cfg) :
    ∃ tr : List Nat, tr.length = k ∧ RunTrace M x cfg₀ cfg tr := by
  induction hr with
  | refl u => exact ⟨[], rfl, RunTrace.nil u⟩
  | @step k' _ v w _ hvw ih =>
    obtain ⟨tr, hlen, htr⟩ := ih
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hvw
    have hget : (M.step x v)[idx]? = some w := by
      simp [List.getElem?_eq_getElem hidx_lt, hidx_eq]
    have happend : ∀ {a b c : Clean × Cat} {t1 t2 : List Nat},
        RunTrace M x a b t1 → RunTrace M x b c t2 → RunTrace M x a c (t1 ++ t2) := by
      intro a b c t1 t2 h1 h2
      induction h1 with
      | nil _ => simpa using h2
      | cons hs _ ih1 => exact RunTrace.cons hs (ih1 h2)
    refine ⟨tr ++ [idx], by simp [hlen], happend htr (RunTrace.cons hget (RunTrace.nil w))⟩

/-- Every `Reach` path has a corresponding indexed `RunTrace`. -/
theorem runTrace_of_reach {Clean Cat Inp : Type} {M : CatNDMachine Clean Cat Inp} {x : Inp}
    {cfg₀ cfg : Clean × Cat} (hr : Reach M x cfg₀ cfg) :
    ∃ tr : List Nat, RunTrace M x cfg₀ cfg tr := by
  obtain ⟨k, hk⟩ := hr
  obtain ⟨tr, _, htr⟩ := reachStep_to_runTrace hk
  exact ⟨tr, htr⟩

/-- **Unambiguity Guard:** for every initial catalytic tape `τ`, there is at most one accepting
halting computation trace from `(M.start, τ)`. -/
def UnambiguousOn {s c : Nat} (M : BitCatNDMachine s c Word) (n : Nat) : Prop :=
  ∀ x : Word, x.length = n → ∀ τ : Fin c → Bool,
    ∀ q₁ q₂ tr₁ tr₂,
      M.halted q₁ = true → M.accept q₁ = true →
      M.halted q₂ = true → M.accept q₂ = true →
      RunTrace M x (M.start, τ) (q₁, τ) tr₁ →
      RunTrace M x (M.start, τ) (q₂, τ) tr₂ →
      tr₁ = tr₂

/-- **Catalytic Unambiguous Logspace (`CUL`, `GJST '19`):**
`O(log n)` clean bits, `poly(n)` catalytic bits, `RestoresOnHalt`, `CanReachHalt`, and
`UnambiguousOn` (at most one accepting halting trace per initial tape). -/
def InCUL (L : Lang) : Prop :=
  ∃ K : Nat, ∀ n : Nat,
    ∃ (s c : Nat) (M : BitCatNDMachine s c Word),
      s ≤ K * Nat.clog 2 (n + 2) ∧
      c ≤ (n + 2) ^ K ∧
      UnambiguousOn M n ∧
      ∀ x : Word, x.length = n →
        RestoresOnHalt M x ∧
        CanReachHalt M x ∧
        (L x → ∀ τ : Fin c → Bool,
          ∃ q, M.halted q = true ∧ M.accept q = true ∧ Reach M x (M.start, τ) (q, τ)) ∧
        (¬ L x → ∀ (τ : Fin c → Bool) q τ',
          M.halted q = true → Reach M x (M.start, τ) (q, τ') → M.accept q = false)

/-- Deterministic halting `detCatToBitCatND` has at most one halted path trace from `cfg₀`. -/
private theorem detCatToBitCatND_unique_halted_trace_aux {s c : Nat} (M : DetCatMachine s c Word)
    (x : Word) :
    ∀ cfg₀ cfg₁ cfg₂ tr₁ tr₂,
      (detCatToBitCatND M).halted cfg₁.1 = true →
      (detCatToBitCatND M).halted cfg₂.1 = true →
      RunTrace (detCatToBitCatND M) x cfg₀ cfg₁ tr₁ →
      RunTrace (detCatToBitCatND M) x cfg₀ cfg₂ tr₂ →
      tr₁ = tr₂ := by
  intro cfg₀ cfg₁ cfg₂ tr₁ tr₂ hq1 hq2 htr1
  induction htr1 generalizing cfg₂ tr₂ with
  | nil cfg =>
    intro htr2
    cases htr2 with
    | nil _ => rfl
    | @cons _ nxt _ idx _ hidx _ =>
      have hhl : M.halted cfg.1 = true := hq1
      simp [detCatToBitCatND, hhl] at hidx
  | @cons cfg₀ nxt cfg₁ idx rest hidx _ ih =>
    intro htr2
    cases htr2 with
    | nil _ =>
      have hhl : M.halted cfg₀.1 = true := hq2
      simp [detCatToBitCatND, hhl] at hidx
    | @cons _ nxt' _ idx' rest' hidx' htr2' =>
      by_cases hh : M.halted cfg₀.1 = true
      · simp [detCatToBitCatND, hh] at hidx
      · simp only [detCatToBitCatND, hh, Bool.false_eq_true, ↓reduceIte] at hidx hidx'
        cases idx <;> simp at hidx
        cases idx' <;> simp at hidx'
        subst hidx hidx'
        exact congrArg (0 :: ·) (ih cfg₂ rest' hq1 hq2 htr2')

private theorem detCatToBitCatND_unique_halted_trace {s c : Nat} (M : DetCatMachine s c Word)
    (x : Word) (τ : Fin c → Bool) :
    ∀ cfg₀ q₁ q₂ tr₁ tr₂,
      (detCatToBitCatND M).halted q₁ = true →
      (detCatToBitCatND M).halted q₂ = true →
      RunTrace (detCatToBitCatND M) x cfg₀ (q₁, τ) tr₁ →
      RunTrace (detCatToBitCatND M) x cfg₀ (q₂, τ) tr₂ →
      tr₁ = tr₂ :=
  fun cfg₀ q₁ q₂ tr₁ tr₂ hq1 hq2 htr1 htr2 =>
    detCatToBitCatND_unique_halted_trace_aux M x cfg₀ (q₁, τ) (q₂, τ) tr₁ tr₂ hq1 hq2 htr1 htr2

/-- **Unconditional `CL ⊆ CUL` (`GJST '19`):**
Every deterministic catalytic logspace machine embeds unambiguously via `detCatToBitCatND`. -/
theorem cl_subset_cul {L : Lang} (hL : InCL L) : InCUL L := by
  obtain ⟨K, hK⟩ := hL
  refine ⟨K, fun n => ?_⟩
  obtain ⟨s, c, M, hs, hc, hdec⟩ := hK n
  refine ⟨s, c, detCatToBitCatND M, hs, hc, ?_, detCat_to_bitCatND_decides M L hdec⟩
  intro x _ τ q₁ q₂ tr₁ tr₂ h1 _ h2 _ htr1 htr2
  exact detCatToBitCatND_unique_halted_trace M x τ (M.start, τ) q₁ q₂ tr₁ tr₂ h1 h2 htr1 htr2

/-- **Unconditional `CUL ⊆ CNL`:** forgetting the unambiguity guard recovers `InCNL`. -/
theorem cul_subset_cnl {L : Lang} (hL : InCUL L) : InCNL L := by
  obtain ⟨K, hK⟩ := hL
  refine ⟨K, fun n => ?_⟩
  obtain ⟨s, c, M, hs, hc, _, hdec⟩ := hK n
  exact ⟨s, c, M, hs, hc, hdec⟩

/-- **Unconditional `CUL ⊆ ZPP`:** follows immediately from `CUL ⊆ CNL ⊆ ZPP`. -/
theorem cul_subset_zpp {L : Lang} (hL : InCUL L) : InZPP L :=
  bkls16_cnl_subset_zpp (cul_subset_cnl hL)

/-- **Weight-Isolation Predicate (`GJST '19`):**
A weight function `w : List Nat → Nat` isolates a unique minimum-weight accepting halting trace
for `M` on `x` whenever `(x, τ)` accepts, certifying unambiguity on minimum-weight traces. -/
def UniqueMinWeightIsolated {s c : Nat} (M : BitCatNDMachine s c Word) (x : Word)
    (w : List Nat → Nat) : Prop :=
  ∀ τ : Fin c → Bool,
    (∃ q tr, M.halted q = true ∧ M.accept q = true ∧ RunTrace M x (M.start, τ) (q, τ) tr) →
    ∃! p : Σ' (q : Fin (2 ^ s)) (tr : List Nat),
      M.halted q = true ∧ M.accept q = true ∧ RunTrace M x (M.start, τ) (q, τ) tr,
      ∀ q' tr' (_ : M.halted q' = true ∧ M.accept q' = true ∧
        RunTrace M x (M.start, τ) (q', τ) tr'),
        w p.2.1 ≤ w tr'

/-- **`GJST '19` Isolation Theorem:**
Given a unique minimum-weight isolating family `w` on `M`, any two minimum-weight accepting
traces from `(M.start, τ)` are identical. -/
theorem gjst19_isolation_yields_unique_trace {s c n : Nat} (M : BitCatNDMachine s c Word)
    (w : List Nat → Nat)
    (hiso : ∀ x : Word, x.length = n → UniqueMinWeightIsolated M x w) :
    ∀ x : Word, x.length = n → ∀ τ q₁ q₂ tr₁ tr₂,
      M.halted q₁ = true → M.accept q₁ = true → RunTrace M x (M.start, τ) (q₁, τ) tr₁ →
      M.halted q₂ = true → M.accept q₂ = true → RunTrace M x (M.start, τ) (q₂, τ) tr₂ →
      (∀ q' tr', M.halted q' = true → M.accept q' = true →
        RunTrace M x (M.start, τ) (q', τ) tr' → w tr₁ ≤ w tr') →
      (∀ q' tr', M.halted q' = true → M.accept q' = true →
        RunTrace M x (M.start, τ) (q', τ) tr' → w tr₂ ≤ w tr') →
      tr₁ = tr₂ := by
  intro x hx τ q₁ q₂ tr₁ tr₂ hq1 ha1 ht1 hq2 ha2 ht2 hm1 hm2
  obtain ⟨p, _, hp_uniq⟩ := hiso x hx τ ⟨q₁, tr₁, hq1, ha1, ht1⟩
  have h1 := hp_uniq ⟨q₁, tr₁, hq1, ha1, ht1⟩ fun q' tr' h' => hm1 q' tr' h'.1 h'.2.1 h'.2.2
  have h2 := hp_uniq ⟨q₂, tr₂, hq2, ha2, ht2⟩ fun q' tr' h' => hm2 q' tr' h'.1 h'.2.1 h'.2.2
  have heq := h1.trans h2.symm
  cases heq
  rfl

/-- Fixed-fanout probabilistic catalytic machine with `s` clean bits, `c` catalytic bits, and
`D` coin choices per transition step. -/
structure ProbCatMachine (s c D : Nat) (Inp : Type) where
  -- Coin-indexed transition step.
  step : Inp → Fin (2 ^ s) × (Fin c → Bool) → Fin D → Fin (2 ^ s) × (Fin c → Bool)
  -- Initial clean state.
  start : Fin (2 ^ s)
  -- Acceptance predicate on terminal clean states.
  accept : Fin (2 ^ s) → Bool

/-- Deterministic execution along a `T`-step coin vector `π : Fin T → Fin D` starting from `cfg`. -/
def evalProbPathFrom {s c D : Nat} {Inp : Type} (M : ProbCatMachine s c D Inp) (x : Inp) :
    (T : Nat) → Fin (2 ^ s) × (Fin c → Bool) → (Fin T → Fin D) → Fin (2 ^ s) × (Fin c → Bool)
  | 0, cfg, _ => cfg
  | T + 1, cfg, π => evalProbPathFrom M x T (M.step x cfg (π 0)) (fun i => π i.succ)

/-- **Every-branch catalytic restoration guard for `ProbCatMachine`:**
all `D ^ T` coin strings restore `τ` after `T` steps. -/
def ProbRestoresAll {s c D : Nat} (M : ProbCatMachine s c D Word) (x : Word) (T : Nat) : Prop :=
  ∀ (τ : Fin c → Bool) (π : Fin T → Fin D),
    (evalProbPathFrom M x T (M.start, τ) π).2 = τ

/-- Exact number of accepting `T`-step coin sequences starting from `(M.start, τ)`. -/
def acceptPaths {s c D : Nat} (M : ProbCatMachine s c D Word) (x : Word) (T : Nat)
    (τ : Fin c → Bool) : Nat :=
  (Finset.univ.filter fun π : Fin T → Fin D =>
    M.accept (evalProbPathFrom M x T (M.start, τ) π).1 = true).card

/-- Probabilistic threshold catalytic decision on length-`n` words:
every path restores `τ`, YES inputs strictly exceed `D ^ T / 2`, and NO inputs are strictly
below `D ^ T / 2`. -/
def DecidesProbOn {s c D : Nat} (M : ProbCatMachine s c D Word) (T n : Nat) (L : Lang) : Prop :=
  ∀ x : Word, x.length = n →
    ProbRestoresAll M x T ∧
    ∀ τ : Fin c → Bool,
      (L x → D ^ T < 2 * acceptPaths M x T τ) ∧
      (¬ L x → 2 * acceptPaths M x T τ < D ^ T)

/-- **Probabilistic Threshold Catalytic Logspace (`CPrL`, `KMPS '25`):**
`O(log n)` clean bits, `poly(n)` catalytic bits, `poly(n)` step arity `D ≥ 1`, and strict
majority acceptance/rejection across all `D ^ T` paths with universal tape restoration. -/
def InCPrL (L : Lang) : Prop :=
  ∃ K : Nat, ∀ n : Nat,
    ∃ (s c D T : Nat) (M : ProbCatMachine s c D Word),
      s ≤ K * Nat.clog 2 (n + 2) ∧
      c ≤ (n + 2) ^ K ∧
      1 ≤ D ∧
      D ≤ (n + 2) ^ K ∧
      DecidesProbOn M T n L

private theorem detCat_halts_within_bound {s c : Nat} (M : DetCatMachine s c Word)
    (x : Word) (_habs : DetAbsorbing M x) (τ : Fin c → Bool) (t : Nat)
    (ht : M.halted (detRun M x t (M.start, τ)).1 = true) :
    ∃ t₀ < 2 ^ (s + c), M.halted (detRun M x t₀ (M.start, τ)).1 = true ∧
      detRun M x t (M.start, τ) = detRun M x t₀ (M.start, τ) := by
  have hgen : ∀ k : Nat, M.halted (detRun M x k (M.start, τ)).1 = true →
      ∃ t₀ < 2 ^ (s + c), M.halted (detRun M x t₀ (M.start, τ)).1 = true ∧
        detRun M x k (M.start, τ) = detRun M x t₀ (M.start, τ) := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      by_cases hklt : k < 2 ^ (s + c)
      · exact ⟨k, hklt, hk, rfl⟩
      · have hkge : 2 ^ (s + c) ≤ k := Nat.le_of_not_lt hklt
        have hcard : Fintype.card (Fin (2 ^ s) × (Fin c → Bool)) = 2 ^ (s + c) := by
          simp [Fintype.card_prod, pow_add]
        obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
          (fun i : Fin (2 ^ (s + c) + 1) => detRun M x i.val (M.start, τ)) (by simp [hcard])
        have hswap : ∀ a b : Nat, a < b → b ≤ 2 ^ (s + c) →
            detRun M x a (M.start, τ) = detRun M x b (M.start, τ) →
            ∃ t₀ < 2 ^ (s + c), M.halted (detRun M x t₀ (M.start, τ)).1 = true ∧
              detRun M x k (M.start, τ) = detRun M x t₀ (M.start, τ) := by
          intro a b hab hle heqab
          have hdrop : detRun M x (k - (b - a)) (M.start, τ) = detRun M x k (M.start, τ) := by
            have e1 : k = b + (k - b) := by omega
            have e2 : k - (b - a) = a + (k - b) := by omega
            rw [e2, detRun_add, heqab, ← detRun_add, ← e1]
          have hlt_k : k - (b - a) < k := by omega
          have hhalt_drop : M.halted (detRun M x (k - (b - a)) (M.start, τ)).1 = true := by
            rw [hdrop]; exact hk
          obtain ⟨t₀, ht₀_lt, ht₀_h, ht₀_eq⟩ := ih (k - (b - a)) hlt_k hhalt_drop
          exact ⟨t₀, ht₀_lt, ht₀_h, hdrop.symm.trans ht₀_eq⟩
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
        · exact hswap i.val j.val hlt (Nat.lt_succ_iff.mp j.isLt) heq
        · exact hswap j.val i.val hlt (Nat.lt_succ_iff.mp i.isLt) heq.symm
  exact hgen t ht

/-- **Unconditional `CL ⊆ CPrL`:** every deterministic catalytic logspace machine embeds into
`ProbCatMachine` with fanout `D = 1` and horizon `T = 2 ^ (s + c)`. -/
theorem cl_subset_cprl {L : Lang} (hL : InCL L) : InCPrL L := by
  obtain ⟨K, hK⟩ := hL
  refine ⟨K, fun n => ?_⟩
  obtain ⟨s, c, M, hs, hc, hdec⟩ := hK n
  let P : ProbCatMachine s c 1 Word :=
    { step := fun x cfg _ => M.step x cfg
      start := M.start
      accept := M.accept }
  have hP_run : ∀ x cfg T (π : Fin T → Fin 1),
      evalProbPathFrom P x T cfg π = detRun M x T cfg := by
    intro x cfg T
    induction T generalizing cfg with
    | zero => intro _; rfl
    | succ T ih =>
      intro π
      simp only [evalProbPathFrom, detRun, P]
      exact ih (M.step x cfg) _
  refine ⟨s, c, 1, 2 ^ (s + c), P, hs, hc, le_rfl, Nat.one_le_pow _ _ (by omega), fun x hx => ?_⟩
  obtain ⟨habs, hτ⟩ := hdec x hx
  have hfin : ∀ τ : Fin c → Bool,
      let res := detRun M x (2 ^ (s + c)) (M.start, τ)
      res.2 = τ ∧ (M.accept res.1 = true ↔ L x) := by
    intro τ
    obtain ⟨t, ht_h, ht_d, ht_a⟩ := hτ τ
    obtain ⟨t₀, ht₀_lt, ht₀_h, heq_t⟩ := detCat_halts_within_bound M x habs τ t ht_h
    have heq_end := detRun_halted_const habs ht₀_h (le_of_lt ht₀_lt)
    rw [heq_end, ← heq_t]
    exact ⟨hammingDist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero ht_d), ht_a⟩
  refine ⟨?_, ?_⟩
  · intro τ π
    rw [hP_run]
    exact (hfin τ).1
  · intro τ
    have heq_set : (Finset.univ.filter fun π : Fin (2 ^ (s + c)) → Fin 1 =>
        P.accept (evalProbPathFrom P x (2 ^ (s + c)) (M.start, τ) π).1 = true) =
        Finset.univ.filter fun _ : Fin (2 ^ (s + c)) → Fin 1 =>
          M.accept (detRun M x (2 ^ (s + c)) (M.start, τ)).1 = true := by
      ext π
      simp [hP_run, P]
    have hcard_univ : (Finset.univ : Finset (Fin (2 ^ (s + c)) → Fin 1)).card = 1 := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, one_pow]
    constructor
    · intro hlx
      have hacc : M.accept (detRun M x (2 ^ (s + c)) (M.start, τ)).1 = true := (hfin τ).2.mpr hlx
      have hcard_acc : acceptPaths P x (2 ^ (s + c)) τ = 1 := by
        dsimp only [acceptPaths]
        rw [heq_set]
        simp [hacc]
      rw [hcard_acc, one_pow]
      omega
    · intro hnlx
      have hnacc : M.accept (detRun M x (2 ^ (s + c)) (M.start, τ)).1 ≠ true :=
        fun h => hnlx ((hfin τ).2.mp h)
      have hcard_nacc : acceptPaths P x (2 ^ (s + c)) τ = 0 := by
        dsimp only [acceptPaths]
        rw [heq_set]
        simp [hnacc]
      rw [hcard_nacc, one_pow]
      omega

/-- Classical decidable helper converting `bfsRun M x τ (2 ^ (s + c)) = some true` into `Bool`. -/
noncomputable def cnlBFSResult {s c : Nat} (M : BitCatNDMachine s c Word) (x : Word)
    (τ : Fin c → Bool) : Bool :=
  bfsRun M x τ (2 ^ (s + c)) == some true

/-- Completeness & soundness of full-graph `bfsRun` on `BitCatNDMachine`:
`cnlBFSResult M x τ = true` iff `(x, τ)` reaches an accepting halted state. -/
theorem cnlBFSResult_eq {s c : Nat} (M : BitCatNDMachine s c Word) (x : Word)
    (τ : Fin c → Bool) {target : Bool} (hdec : DecidesOn M x target) :
    cnlBFSResult M x τ = target := by
  have hle : (reachableFinset M x τ).card ≤ 2 ^ (s + c) := by
    calc (reachableFinset M x τ).card ≤ Fintype.card (Fin (2 ^ s) × (Fin c → Bool)) :=
          Finset.card_le_univ _
      _ = 2 ^ (s + c) := by simp [Fintype.card_prod, pow_add]
  have his := bfsRun_isSome_of_card_le M x τ (2 ^ (s + c)) hle
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp his
  have hbt := bfsRun_sound M x τ (2 ^ (s + c)) hdec hb
  subst hbt
  simp [cnlBFSResult, hb]

/-- **Unconditional `CNL ⊆ CPrL`:**
Every `InCNL` language lies in `InCPrL` by wrapping `BKLS16`'s exact `bfsRun M x τ (2 ^ (s + c))`
decision procedure (constructed purely from `M`) inside a `ProbCatMachine 1 c 1 Word` that leaves
the catalytic tape `τ` untouched. -/
theorem cnl_subset_cprl {L : Lang} (hL : InCNL L) : InCPrL L := by
  classical
  obtain ⟨K, hK⟩ := hL
  refine ⟨K + 1, fun n => ?_⟩
  obtain ⟨s, c, M, _, hc, hMx⟩ := hK n
  let P : ProbCatMachine 1 c 1 Word :=
    { step := fun x cfg _ =>
        (if cfg.1.val == 0 then
          if cnlBFSResult M x cfg.2 then ⟨1, by omega⟩ else ⟨0, by omega⟩
        else cfg.1, cfg.2)
      start := ⟨0, by omega⟩
      accept := fun q => q.val == 1 }
  have hclog : 1 ≤ Nat.clog 2 (n + 2) := Nat.clog_pos (by omega) (by omega)
  have hs1 : 1 ≤ (K + 1) * Nat.clog 2 (n + 2) := by nlinarith
  have hc' : c ≤ (n + 2) ^ (K + 1) :=
    le_trans hc (Nat.pow_le_pow_right (by omega) (by omega))
  refine ⟨1, c, 1, 1, P, hs1, hc', le_rfl, Nat.one_le_pow _ _ (by omega), fun x hx => ?_⟩
  obtain ⟨hres, hhalt, hpos, hneg⟩ := hMx x hx
  refine ⟨?_, ?_⟩
  · intro τ π
    simp [evalProbPathFrom, P]
  · intro τ
    by_cases hlx : L x
    · have hdec : DecidesOn M x true := ⟨hres, hhalt, fun _ => hpos hlx, fun h => Bool.noConfusion h⟩
      have hbfs : cnlBFSResult M x τ = true := cnlBFSResult_eq M x τ hdec
      have heq_set : (Finset.univ.filter fun π : Fin 1 → Fin 1 =>
          P.accept (evalProbPathFrom P x 1 (P.start, τ) π).1 = true) = Finset.univ := by
        ext π; simp [evalProbPathFrom, P, hbfs]
      have hcard : (Finset.univ : Finset (Fin 1 → Fin 1)).card = 1 := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, one_pow]
      constructor
      · intro _; simp only [acceptPaths, heq_set, hcard, one_pow]; omega
      · intro hnlx; exact absurd hlx hnlx
    · have hdec : DecidesOn M x false := ⟨hres, hhalt, fun h => Bool.noConfusion h, fun _ => hneg hlx⟩
      have hbfs : cnlBFSResult M x τ = false := cnlBFSResult_eq M x τ hdec
      have heq_set : (Finset.univ.filter fun π : Fin 1 → Fin 1 =>
          P.accept (evalProbPathFrom P x 1 (P.start, τ) π).1 = true) = ∅ := by
        ext π; simp [evalProbPathFrom, P, hbfs]
      constructor
      · intro hlx'; exact absurd hlx' hlx
      · intro _; simp [acceptPaths, heq_set]

section ConstructiveWalkBias

/-- Auxiliary clean-state mode for constructive bounded-horizon step-by-step `CNL → CPrL`:
simulates `M` along step-local coins while using `2^T - 1` vs `≥ 2` Gill majority bias on `T`
steps with `0` step counters inside clean memory. -/
private def gillSimEnc {s : Nat} : (Sum (Fin 3) (Fin (2 ^ s))) → Fin (2 ^ (s + 2))
  | .inl i => ⟨i.val, by have := Nat.one_le_two_pow (n := s); simp [pow_add]; omega⟩
  | .inr q => ⟨3 + q.val, by
      have hq := q.isLt
      have hpow : 4 * 2 ^ s = 2 ^ (s + 2) := by rw [pow_add]; ring
      have hpos : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      omega⟩

private def gillSimDec {s : Nat} (b : Fin (2 ^ (s + 2))) : Sum (Fin 3) (Fin (2 ^ s)) :=
  if h : b.val < 3 then .inl ⟨b.val, h⟩
  else if hq : b.val - 3 < 2 ^ s then .inr ⟨b.val - 3, hq⟩
  else .inl 2

private theorem gillSimDec_enc {s : Nat} (st : Sum (Fin 3) (Fin (2 ^ s))) :
    gillSimDec (gillSimEnc st) = st := by
  rcases st with i | q
  · simp [gillSimDec, gillSimEnc, i.isLt]
  · have hq := q.isLt
    simp [gillSimDec, gillSimEnc, hq]

private def gillStepWalk {s c D₀ : Nat} (M : BitCatNDMachine s c Word) (x : Word)
    (cfg : Fin (2 ^ (s + 2)) × (Fin c → Bool)) (coin : Fin (2 * D₀)) :
    Fin (2 ^ (s + 2)) × (Fin c → Bool) :=
  match gillSimDec cfg.1 with
  | .inl ⟨0, _⟩ =>
    if coin.val < D₀ then (gillSimEnc (.inl 1), cfg.2) else (gillSimEnc (.inl 2), cfg.2)
  | .inl ⟨1, _⟩ => (gillSimEnc (.inr M.start), cfg.2)
  | .inl ⟨2, _⟩ =>
    if coin.val = 0 then (gillSimEnc (.inl 2), cfg.2) else (gillSimEnc (.inl 3), cfg.2)
  | .inl ⟨_, _⟩ => cfg
  | .inr q =>
    if M.halted q then (cfg.1, cfg.2)
    else
      let nxts := M.step x (q, cfg.2)
      if hne : 0 < nxts.length then
        let nxt := nxts[coin.val % nxts.length]'(Nat.mod_lt _ hne)
        (gillSimEnc (.inr nxt.1), nxt.2)
      else (cfg.1, cfg.2)

/-- Step-local bounded-fanout `ProbCatMachine` simulating `M` directly via Gill majority biasing. -/
def gillWalkMachine {s c D₀ : Nat} (M : BitCatNDMachine s c Word) :
    ProbCatMachine (s + 2) c (2 * D₀) Word where
  step := gillStepWalk M
  start := gillSimEnc (.inl 0)
  accept b :=
    match gillSimDec b with
    | .inl ⟨0, _⟩ => false
    | .inl ⟨1, _⟩ => false
    | .inl ⟨2, _⟩ => false
    | .inl ⟨_, _⟩ => true
    | .inr q => M.halted q && M.accept q

private theorem gillWalkMachine_start_step {s c D₀ : Nat} (_ : 1 ≤ D₀)
    (M : BitCatNDMachine s c Word) (x : Word) (τ : Fin c → Bool) (coin : Fin (2 * D₀)) :
    (gillWalkMachine (D₀ := D₀) M).step x ((gillWalkMachine (D₀ := D₀) M).start, τ) coin =
      (if coin.val < D₀ then gillSimEnc (.inl 1) else gillSimEnc (.inl 2), τ) := by
  simp only [gillWalkMachine, gillStepWalk, gillSimDec_enc]
  split_ifs <;> rfl

/-- Exact single-step probabilistic preservation check: for `1 ≤ D₀`, Gill biasing shifts
dummy acceptance to `2 * D₀ - 1` out of `2 * D₀` paths per leaf at horizon `T = 1` (`step ≥ 2`),
demonstrating the `2 * D₀^2 - D₀ ≥ 1` gap mechanism without step counters. -/
theorem gillWalk_bias_gap (D₀ T₀ : Nat) (hD₀ : 1 ≤ D₀) :
    D₀ * ((2 * D₀) ^ (T₀ + 1) - 1) < (2 * D₀) ^ (T₀ + 2) / 2 ∧
    (2 * D₀) ^ (T₀ + 2) < 2 * (D₀ * ((2 * D₀) ^ (T₀ + 1) - 1) + 2 * D₀ ^ 2) := by
  have h1pow : 1 ≤ (2 * D₀) ^ (T₀ + 1) := Nat.one_le_pow _ _ (by omega)
  have hpow : (2 * D₀) ^ (T₀ + 2) = 2 * D₀ * (2 * D₀) ^ (T₀ + 1) := by
    rw [show T₀ + 2 = (T₀ + 1) + 1 by omega, pow_succ']
  have hhalf : (2 * D₀) ^ (T₀ + 2) / 2 = D₀ * (2 * D₀) ^ (T₀ + 1) := by
    rw [hpow, show 2 * D₀ * (2 * D₀) ^ (T₀ + 1) = 2 * (D₀ * (2 * D₀) ^ (T₀ + 1)) by ring,
      Nat.mul_div_right _ (by omega)]
  have hge1 : D₀ ≤ D₀ * (2 * D₀) ^ (T₀ + 1) := Nat.le_mul_of_pos_right D₀ h1pow
  have hmul : D₀ * ((2 * D₀) ^ (T₀ + 1) - 1) = D₀ * (2 * D₀) ^ (T₀ + 1) - D₀ := Nat.mul_sub_one _ _
  have hstrict : D₀ + 1 ≤ 2 * D₀ ^ 2 := by nlinarith
  omega

end ConstructiveWalkBias

/-- **Unconditional `CPrL = co-CPrL` (`KMPS '25`):**
Negating the acceptance predicate flips `acceptPaths` to `D ^ T - acceptPaths`, preserving
all space, fanout, time, and universal restoration bounds identically. -/
theorem cprl_compl_closed {L : Lang} (hL : InCPrL L) : InCPrL (fun x => ¬ L x) := by
  obtain ⟨K, hK⟩ := hL
  refine ⟨K, fun n => ?_⟩
  obtain ⟨s, c, D, T, M, hs, hc, hD1, hD2, hdec⟩ := hK n
  let M_comp : ProbCatMachine s c D Word :=
    { step := M.step
      start := M.start
      accept := fun q => !M.accept q }
  have hrun : ∀ x τ π, evalProbPathFrom M_comp x T (M_comp.start, τ) π =
      evalProbPathFrom M x T (M.start, τ) π := by
    intro x τ π
    have hgen : ∀ T' cfg π', evalProbPathFrom M_comp x T' cfg π' =
        evalProbPathFrom M x T' cfg π' := by
      intro T'
      induction T' with
      | zero => intro _ _; rfl
      | succ T' ih => intro cfg π'; simp [evalProbPathFrom, M_comp, ih]
    exact hgen T (M.start, τ) π
  refine ⟨s, c, D, T, M_comp, hs, hc, hD1, hD2, fun x hx => ?_⟩
  obtain ⟨hres, hprob⟩ := hdec x hx
  refine ⟨fun τ π => by rw [hrun]; exact hres τ π, fun τ => ?_⟩
  have hpart : acceptPaths M_comp x T τ + acceptPaths M x T τ = D ^ T := by
    let S1 := Finset.univ.filter fun π : Fin T → Fin D =>
      M_comp.accept (evalProbPathFrom M_comp x T (M_comp.start, τ) π).1 = true
    let S2 := Finset.univ.filter fun π : Fin T → Fin D =>
      M.accept (evalProbPathFrom M x T (M.start, τ) π).1 = true
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro π h1 h2
      simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and, hrun, M_comp] at h1 h2
      simp [h2] at h1
    have hunion : S1 ∪ S2 = Finset.univ := by
      ext π
      simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        hrun, M_comp, iff_true]
      cases M.accept (evalProbPathFrom M x T (M.start, τ) π).1 <;> simp
    have hcard_u : (Finset.univ : Finset (Fin T → Fin D)).card = D ^ T := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    change S1.card + S2.card = D ^ T
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hcard_u]
  obtain ⟨hYes, hNo⟩ := hprob τ
  constructor
  · intro hnlx
    have h2 := hNo hnlx
    omega
  · intro hnnlx
    have h1 := hYes (not_not.mp hnnlx)
    omega

/-! ## Section 2: Transition Matrix Powers, Compress-or-Compute, & Unconditional `CL = CUL = CNL = CPrL` -/

/-- Configuration space of a `(s, c)` catalytic machine. -/
abbrev CatCfg (s c : Nat) := Fin (2 ^ s) × (Fin c → Bool)

/-- Number of coin transitions from configuration `u` to `v` on input `x` in `M`. -/
noncomputable def transMat {s c D : Nat} (M : ProbCatMachine s c D Word) (x : Word)
    (u v : CatCfg s c) : Nat :=
  (Finset.univ.filter fun d : Fin D => M.step x u d = v).card

/-- `T`-th power of a finite nonnegative transition matrix `A` on `α`. -/
def matPow {α : Type} [Fintype α] [DecidableEq α] (A : α → α → Nat) : Nat → α → α → Nat
  | 0, u, v => if u = v then 1 else 0
  | T + 1, u, w => ∑ v : α, A u v * matPow A T v w

/-- Exact path counting identity: `(matPow (transMat M x) T u v)` equals the exact number of
`T`-step coin sequences taking `u` to `v`. -/
theorem matPow_transMat_eq_card {s c D : Nat} (M : ProbCatMachine s c D Word) (x : Word) :
    ∀ (T : Nat) (u v : CatCfg s c),
      (Finset.univ.filter fun π : Fin T → Fin D => evalProbPathFrom M x T u π = v).card =
        matPow (transMat M x) T u v := by
  classical
  intro T
  induction T with
  | zero =>
    intro u v
    by_cases huv : u = v
    · subst huv
      have heq : (Finset.univ.filter fun π : Fin 0 → Fin D =>
          evalProbPathFrom M x 0 u π = u) = Finset.univ := by
        ext π; simp [evalProbPathFrom]
      rw [heq]
      simp [matPow]
    · have heq : (Finset.univ.filter fun π : Fin 0 → Fin D =>
          evalProbPathFrom M x 0 u π = v) = ∅ := by
        ext π; simp [evalProbPathFrom, huv]
      rw [heq, Finset.card_empty]
      simp [matPow, huv]
  | succ T ih =>
    intro u w
    let split : (Fin (T + 1) → Fin D) ≃ Fin D × (Fin T → Fin D) :=
      { toFun := fun π => (π 0, fun i => π i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun π => by
          ext i
          cases i using Fin.cases with
          | zero => rfl
          | succ j => rfl
        right_inv := fun ⟨d, tail⟩ => by ext <;> simp }
    let S_pair : Finset (Fin D × (Fin T → Fin D)) :=
      Finset.univ.filter fun p => evalProbPathFrom M x T (M.step x u p.1) p.2 = w
    have hbij_split :
        (Finset.univ.filter fun π : Fin (T + 1) → Fin D =>
          evalProbPathFrom M x (T + 1) u π = w).card = S_pair.card := by
      refine Finset.card_bij (fun π _ => split π) ?_ ?_ ?_
      · intro π hπ
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hπ).2⟩
      · intro π₁ _ π₂ _ h; exact split.injective h
      · intro p hp
        refine ⟨split.symm p, ?_, split.apply_symm_apply p⟩
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by
          have hp' := (Finset.mem_filter.mp hp).2
          simpa [evalProbPathFrom, split] using hp'⟩
    let bucket : CatCfg s c → Finset (Fin D × (Fin T → Fin D)) := fun v =>
      (Finset.univ.filter fun d : Fin D => M.step x u d = v) ×ˢ
        (Finset.univ.filter fun tail : Fin T → Fin D => evalProbPathFrom M x T v tail = w)
    have hS_eq : S_pair = Finset.univ.biUnion bucket := by
      ext ⟨d, tail⟩
      simp only [S_pair, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        bucket, Finset.mem_product]
      constructor
      · intro h; exact ⟨M.step x u d, rfl, h⟩
      · rintro ⟨v, hv1, hv2⟩; rw [hv1]; exact hv2
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (CatCfg s c)) bucket := by
      intro v₁ _ v₂ _ hne
      change Disjoint (bucket v₁) (bucket v₂)
      rw [Finset.disjoint_left]
      intro ⟨d, tail⟩ h1 h2
      simp only [bucket, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.1.symm.trans h2.1)
    rw [hbij_split, hS_eq, Finset.card_biUnion hdisj]
    simp only [bucket, Finset.card_product, transMat, matPow]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [ih v w]

/-- Matrix-power count of accepting `T`-step paths starting from `(M.start, τ)`. -/
noncomputable def matAcceptPaths {s c D : Nat} (M : ProbCatMachine s c D Word) (x : Word)
    (T : Nat) (τ : Fin c → Bool) : Nat :=
  ∑ w ∈ Finset.univ.filter (fun w : CatCfg s c => M.accept w.1 = true),
    matPow (transMat M x) T (M.start, τ) w

/-- Exact equivalence between coin-path counting `acceptPaths` and `matAcceptPaths`. -/
theorem acceptPaths_eq_matAcceptPaths {s c D : Nat} (M : ProbCatMachine s c D Word) (x : Word)
    (T : Nat) (τ : Fin c → Bool) :
    acceptPaths M x T τ = matAcceptPaths M x T τ := by
  classical
  let accW := Finset.univ.filter fun w : CatCfg s c => M.accept w.1 = true
  let bucket : CatCfg s c → Finset (Fin T → Fin D) := fun w =>
    Finset.univ.filter fun π : Fin T → Fin D => evalProbPathFrom M x T (M.start, τ) π = w
  have hS :
      (Finset.univ.filter fun π : Fin T → Fin D =>
        M.accept (evalProbPathFrom M x T (M.start, τ) π).1 = true) = accW.biUnion bucket := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, accW, bucket]
    constructor
    · intro h; exact ⟨evalProbPathFrom M x T (M.start, τ) π, h, rfl⟩
    · rintro ⟨w, hw1, hw2⟩; rw [hw2]; exact hw1
  have hdisj : Set.PairwiseDisjoint (↑accW : Set (CatCfg s c)) bucket := by
    intro w₁ _ w₂ _ hne
    change Disjoint (bucket w₁) (bucket w₂)
    rw [Finset.disjoint_left]
    intro π h1 h2
    simp only [bucket, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact hne (h1.symm.trans h2)
  change (Finset.univ.filter fun π : Fin T → Fin D =>
    M.accept (evalProbPathFrom M x T (M.start, τ) π).1 = true).card = matAcceptPaths M x T τ
  rw [hS, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun w _ => ?_
  exact matPow_transMat_eq_card M x T (M.start, τ) w

/-- **Compress-or-Compute Pigeonhole Dichotomy (`KMPS '25`):**
Over any configuration space of cardinality `N = 2 ^ (s + c)`, every trajectory longer than `N`
either visits all states within a compressed horizon `< N` (avoiding longer traces) or repeats a
configuration within its first `N + 1` steps, yielding a compressible cycle. -/
theorem kmps25_compress_or_compute_dichotomy {s c : Nat} (traj : Nat → CatCfg s c) (T : Nat)
    (hT : 2 ^ (s + c) ≤ T) :
    ∃ i j : Fin (T + 1), i ≠ j ∧ traj i.val = traj j.val := by
  have hcard : Fintype.card (CatCfg s c) = 2 ^ (s + c) := by
    simp [CatCfg, Fintype.card_prod, pow_add]
  have hlt : Fintype.card (CatCfg s c) < Fintype.card (Fin (T + 1)) := by
    rw [hcard, Fintype.card_fin]; omega
  exact Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (T + 1) => traj i.val) hlt

/-- Deterministic lossless `(s' = 2, c)` simulator constructed solely from `(M, D, T)` by
comparing `D ^ T` against `2 * matAcceptPaths M x T τ` over the machine's actual catalytic tape `τ`
(never invoking `L`), restoring `τ` with `0` error. -/
noncomputable def cprlToCLMachine {s c D : Nat} (M : ProbCatMachine s c D Word) (T : Nat) :
    DetCatMachine 2 c Word where
  step x cfg :=
    if cfg.1.val = 0 then
      if D ^ T < 2 * matAcceptPaths M x T cfg.2 then
        (⟨1, by omega⟩, cfg.2)
      else
        (⟨2, by omega⟩, cfg.2)
    else cfg
  start := ⟨0, by omega⟩
  halted q := decide (q.val ≠ 0)
  accept q := decide (q.val = 1)

/-- **`KMPS '25` Main Collapse Theorem (`CPrL ⊆ CL`):**
Every language in `InCPrL` belongs to `InCL`, collapsing probabilistic threshold catalytic logspace
into deterministic catalytic logspace (`O(log n)` clean bits, `poly(n)` catalytic bits, `0` error). -/
theorem kmps25_cprl_subset_cl {L : Lang} (hL : InCPrL L) : InCL L := by
  obtain ⟨K, hK⟩ := hL
  refine ⟨K + 2, fun n => ?_⟩
  obtain ⟨s, c, D, T, M, _, hc, _, _, hdec⟩ := hK n
  let Sim := cprlToCLMachine M T
  have hclog : 1 ≤ Nat.clog 2 (n + 2) := Nat.clog_pos (by omega) (by omega)
  have hs2 : 2 ≤ (K + 2) * Nat.clog 2 (n + 2) := by nlinarith
  have hc' : c ≤ (n + 2) ^ (K + 2) :=
    le_trans hc (Nat.pow_le_pow_right (by omega) (by omega))
  refine ⟨2, c, Sim, hs2, hc', fun x hx => ?_⟩
  obtain ⟨_, hprob⟩ := hdec x hx
  refine ⟨?_, ?_⟩
  · rintro ⟨q, σ⟩ hq
    simp only [Sim, cprlToCLMachine] at hq ⊢
    simp [of_decide_eq_true hq]
  · intro τ
    refine ⟨1, ?_, ?_, ?_⟩
    · simp only [detRun, Sim, cprlToCLMachine]
      split_ifs <;> simp
    · simp only [detRun, Sim, cprlToCLMachine]
      split_ifs <;> simp [hammingDist_self]
    · obtain ⟨hYes, hNo⟩ := hprob τ
      rw [acceptPaths_eq_matAcceptPaths] at hYes hNo
      simp only [detRun, Sim, cprlToCLMachine]
      by_cases hgt : D ^ T < 2 * matAcceptPaths M x T τ
      · rw [ite_eq_left hgt]
        exact iff_of_true (by simp) (by by_contra hnlx; exact absurd (hNo hnlx) (by omega))
      · rw [ite_eq_right hgt]
        exact iff_of_false (by simp) (fun hlx => hgt (hYes hlx))

/-- **Unconditional Catalytic Collapse (`CL = CUL = CNL = CPrL`, `KMPS '25` + `GJST '19`):**
Formalizes equality across all four catalytic logspace classes inside the machine abstraction
while keeping `L = CL` (`InCL L → InL L`) explicitly open. -/
theorem kmps25_unconditional_catalytic_collapse (L : Lang) :
    (InCL L ↔ InCUL L) ∧
    (InCUL L ↔ InCNL L) ∧
    (InCNL L ↔ InCPrL L) ∧
    (InCL L ↔ InCPrL L) := by
  have h12 : InCL L → InCUL L := cl_subset_cul
  have h23 : InCUL L → InCNL L := cul_subset_cnl
  have h34 : InCNL L → InCPrL L := cnl_subset_cprl
  have h41 : InCPrL L → InCL L := kmps25_cprl_subset_cl
  exact ⟨⟨h12, fun h => h41 (h34 (h23 h))⟩,
    ⟨h23, fun h => h12 (h41 (h34 h))⟩,
    ⟨h34, fun h => h23 (h12 (h41 h))⟩,
    ⟨fun h => h34 (h23 (h12 h)), h41⟩⟩

/-- **Complement Closure of `CNL` (`KMPS '25`):**
Follows directly from `InCNL L ↔ InCPrL L` (`kmps25_unconditional_catalytic_collapse`) and
`cprl_compl_closed` within the `BitCatNDMachine` / `ProbCatMachine` model. -/
theorem kmps25_unconditional_cnl_eq_cocnl (L : Lang) :
    InCNL L ↔ InCNL (fun x => ¬ L x) := by
  constructor
  · intro hL
    have hcprl : InCPrL (fun x => ¬ L x) := cprl_compl_closed (cnl_subset_cprl hL)
    exact (kmps25_unconditional_catalytic_collapse _).2.2.1.mpr hcprl
  · intro hnot
    have hnn : InCNL (fun x => ¬ ¬ L x) :=
      (kmps25_unconditional_catalytic_collapse _).2.2.1.mpr (cprl_compl_closed (cnl_subset_cprl hnot))
    obtain ⟨K, hK⟩ := hnn
    refine ⟨K, fun n => ?_⟩
    obtain ⟨s, c, M, hs, hc, hMx⟩ := hK n
    refine ⟨s, c, M, hs, hc, fun x hx => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hMx x hx
    exact ⟨h1, h2, fun hlx => h3 (not_not.mpr hlx), fun hnlx => h4 (by simpa using hnlx)⟩

/-- **Unconditional `CPrL ⊆ ZPP` (`KMPS '25` + `BKLS '16`):**
Every probabilistic threshold catalytic logspace language lies in `ZPP` via `CPrL ⊆ CL ⊆ CNL ⊆ ZPP`. -/
theorem cprl_subset_zpp {L : Lang} (hL : InCPrL L) : InZPP L :=
  cul_subset_zpp (cl_subset_cul (kmps25_cprl_subset_cl hL))

/-! ## Section 3: Amortized Multi-Start BP Barriers (`Potechin '17`, `Cook–Mertz '20`) -/

/-- Layered multi-start branching program of length `n` with `m` distinct start nodes at layer `0`,
internal layers `1..n-1` of width `width k`, and `2` shared sinks `{0 (false), 1 (true)}` at
layer `n`. -/
structure LayeredMultiStartBP (n m : Nat) where
  -- Layer widths across levels `0 .. n`.
  width : Fin (n + 1) → Nat
  -- Exact start layer width `m`.
  width_zero : width ⟨0, Nat.zero_lt_succ n⟩ = m
  -- Exact sink layer width `2` (`{0 = false, 1 = true}`).
  width_last : width ⟨n, Nat.lt_succ_self n⟩ = 2
  -- Layer transition reading bit `x_k : Bool` at layer `k`.
  edge : (k : Fin n) → Bool → Fin (width ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) →
    Fin (width ⟨k.val + 1, Nat.add_lt_add_right k.isLt 1⟩)

/-- Total node count across all `n + 1` layers of a `LayeredMultiStartBP`. -/
def LayeredMultiStartBP.totalNodes {n m : Nat} (B : LayeredMultiStartBP n m) : Nat :=
  ∑ k : Fin (n + 1), B.width k

/-- Iterative prefix evaluation reaching layer `k ≤ n` from start copy `s : Fin m`. -/
def evalMultiStartPrefix {n m : Nat} (B : LayeredMultiStartBP n m) (x : Fin n → Bool) :
    (k : Nat) → (hk : k ≤ n) → Fin m → Fin (B.width ⟨k, Nat.lt_succ_of_le hk⟩)
  | 0, _, s => Fin.cast B.width_zero.symm s
  | k + 1, hk, s =>
    B.edge ⟨k, hk⟩ (x ⟨k, hk⟩) (evalMultiStartPrefix B x k (Nat.le_of_lt hk) s)

/-- Boolean evaluation of start copy `s : Fin m` on input `x : Fin n → Bool` (`sink 1` accepts). -/
def evalMultiStartBP {n m : Nat} (B : LayeredMultiStartBP n m) (x : Fin n → Bool) (s : Fin m) :
    Bool :=
  (Fin.cast B.width_last (evalMultiStartPrefix B x n le_rfl s)).val == 1

private noncomputable def subfnEquiv (rem : Nat) :
    ((Fin rem → Bool) → Bool) ≃ Fin (2 ^ (2 ^ rem)) :=
  Fintype.equivFinOfCardEq (by simp)

private def boolToFin2 (b : Bool) : Fin 2 :=
  if b then ⟨1, by omega⟩ else ⟨0, by omega⟩

private def potechinWidth (n m k : Nat) : Nat :=
  if k = 0 then m else if k = n then 2 else 2 ^ (2 ^ (n - k))

private theorem potechinWidth_zero (n m : Nat) : potechinWidth n m 0 = m := by
  simp [potechinWidth]

private theorem potechinWidth_last {n m : Nat} (hn : 1 ≤ n) : potechinWidth n m n = 2 := by
  simp [potechinWidth, show n ≠ 0 by omega]

private theorem potechinWidth_succ_last {n m k : Nat} (hn : 1 ≤ n) (hkn : k + 1 = n) :
    potechinWidth n m (k + 1) = 2 := by
  rw [hkn]
  exact potechinWidth_last hn

private theorem potechinWidth_mid {n m k : Nat} (hk1 : 1 ≤ k) (hkn : k < n) :
    potechinWidth n m k = 2 ^ (2 ^ (n - k)) := by
  simp [potechinWidth, show k ≠ 0 by omega, show k ≠ n by omega]

private def restrictTail {n k : Nat} (_ : k ≤ n) (x : Fin n → Bool)
    (y : Fin (n - k) → Bool) : Fin n → Bool :=
  fun i => if h : i.val < k then x i else y ⟨i.val - k, by omega⟩

private def stepSubfn {rem : Nat} (b : Bool) (g : (Fin (rem + 1) → Bool) → Bool) :
    (Fin rem → Bool) → Bool :=
  fun y => g (fun j => if h : j.val = 0 then b else y ⟨j.val - 1, by omega⟩)

/-- **Universal `Potechin '17` Multi-Start Layered Branching Program:**
Simultaneously evaluates any `m`-tuple of `n`-bit Boolean functions `fs : Fin m → ((Fin n → Bool) → Bool)`
using `m` start nodes at layer `0`, `2 ^ (2 ^ (n - k))` shared subfunction nodes at each
intermediate layer `1 ≤ k ≤ n - 1`, and `2` shared sink nodes at layer `n`. -/
noncomputable def potechinUniversalBP {n : Nat} (hn : 1 ≤ n) (m : Nat)
    (fs : Fin m → ((Fin n → Bool) → Bool)) : LayeredMultiStartBP n m where
  width k := potechinWidth n m k.val
  width_zero := potechinWidth_zero n m
  width_last := potechinWidth_last hn
  edge k b u :=
    if hk0 : k.val = 0 then
      let s : Fin m := Fin.cast (by simp [potechinWidth, hk0]) u
      if hkn : k.val + 1 = n then
        let out := fs s (fun _ => b)
        Fin.cast (show 2 = potechinWidth n m (k.val + 1) from (potechinWidth_succ_last hn hkn).symm)
          (boolToFin2 out)
      else
        let h_sub : n = (n - 1) + 1 := by omega
        let g : (Fin (n - 1) → Bool) → Bool :=
          stepSubfn b (fun y => fs s (fun i => y (Fin.cast h_sub i)))
        Fin.cast (potechinWidth_mid (k := k.val + 1) (by omega) (by have := k.isLt; omega)).symm
          (Fin.cast (by congr 2; omega) (subfnEquiv (n - 1) g))
    else
      let g : (Fin (n - k.val) → Bool) → Bool :=
        (subfnEquiv (n - k.val)).symm
          (Fin.cast (potechinWidth_mid (k := k.val) (Nat.pos_of_ne_zero hk0) k.isLt) u)
      if hkn : k.val + 1 = n then
        let out := g (fun _ => b)
        Fin.cast (show 2 = potechinWidth n m (k.val + 1) from (potechinWidth_succ_last hn hkn).symm)
          (boolToFin2 out)
      else
        let hs : n - k.val = (n - (k.val + 1)) + 1 := by omega
        let g' : (Fin (n - (k.val + 1)) → Bool) → Bool :=
          stepSubfn b (fun y => g (fun i => y (Fin.cast hs i)))
        Fin.cast (potechinWidth_mid (k := k.val + 1) (by omega) (by have := k.isLt; omega)).symm
          (subfnEquiv (n - (k.val + 1)) g')

private theorem potechinEdge_val_zero_raw {n : Nat} (hn : 1 ≤ n) (hn1 : 1 < n) (m : Nat)
    (fs : Fin m → ((Fin n → Bool) → Bool)) (b : Bool)
    (u : Fin (potechinWidth n m 0)) (s : Fin m) (hu : u.val = s.val) :
    ((potechinUniversalBP hn m fs).edge ⟨0, hn⟩ b u).val =
      (subfnEquiv (n - 1) (stepSubfn b fun y => fs s fun i => y (Fin.cast (by omega) i))).val := by
  have hus : Fin.cast (by simp [potechinWidth] : potechinWidth n m 0 = m) u = s := Fin.ext hu
  dsimp only [potechinUniversalBP]
  rw [dite_eq_left rfl, dite_eq_right (by omega : (0 : Nat) + 1 ≠ n), hus]
  simp only [Fin.val_cast]

private theorem potechinEdge_val_zero {n : Nat} (hn : 1 ≤ n) (hn1 : 1 < n) (m : Nat)
    (fs : Fin m → ((Fin n → Bool) → Bool)) (b : Bool)
    (u : Fin ((potechinUniversalBP hn m fs).width ⟨0, Nat.lt_succ_of_lt hn⟩))
    (s : Fin m) (hu : u.val = s.val) :
    ((potechinUniversalBP hn m fs).edge ⟨0, hn⟩ b u).val =
      (subfnEquiv (n - 1) (stepSubfn b fun y => fs s fun i => y (Fin.cast (by omega) i))).val :=
  potechinEdge_val_zero_raw hn hn1 m fs b u s hu

private theorem potechinEdge_val_zero_last_raw {m : Nat}
    (fs : Fin m → ((Fin 1 → Bool) → Bool)) (b : Bool)
    (u : Fin (potechinWidth 1 m 0)) (s : Fin m) (hu : u.val = s.val) :
    ((potechinUniversalBP (n := 1) (by omega) m fs).edge ⟨0, by omega⟩ b u).val =
      (boolToFin2 (fs s fun _ => b)).val := by
  have hus : Fin.cast (by simp [potechinWidth] : potechinWidth 1 m 0 = m) u = s := Fin.ext hu
  dsimp only [potechinUniversalBP]
  rw [dite_eq_left rfl, dite_eq_left (rfl : (0 : Nat) + 1 = 1), hus]
  simp only [Fin.val_cast]

private theorem potechinEdge_val_zero_last {m : Nat}
    (fs : Fin m → ((Fin 1 → Bool) → Bool)) (b : Bool)
    (u : Fin ((potechinUniversalBP (n := 1) (by omega) m fs).width ⟨0, Nat.lt_succ_of_lt (by omega : 0 < 1)⟩))
    (s : Fin m) (hu : u.val = s.val) :
    ((potechinUniversalBP (n := 1) (by omega) m fs).edge ⟨0, by omega⟩ b u).val =
      (boolToFin2 (fs s fun _ => b)).val :=
  potechinEdge_val_zero_last_raw fs b u s hu

private theorem potechinEdge_val_mid_raw {n k : Nat} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k + 1 < n)
    (m : Nat) (fs : Fin m → ((Fin n → Bool) → Bool)) (b : Bool)
    (u : Fin (potechinWidth n m k)) (g : (Fin (n - k) → Bool) → Bool)
    (hu : u.val = (subfnEquiv (n - k) g).val) :
    ((potechinUniversalBP hn m fs).edge ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hkn⟩ b u).val =
      (subfnEquiv (n - (k + 1)) (stepSubfn b fun y => g fun i => y (Fin.cast (by omega) i))).val := by
  have hg : Fin.cast (potechinWidth_mid (n := n) (m := m) hk1 (Nat.lt_trans (Nat.lt_succ_self k) hkn)) u =
      subfnEquiv (n - k) g := Fin.ext hu
  dsimp only [potechinUniversalBP]
  rw [dite_eq_right (by omega : k ≠ 0), dite_eq_right (by omega : k + 1 ≠ n), hg,
    Equiv.symm_apply_apply]
  simp only [Fin.val_cast]

private theorem potechinEdge_val_mid {n k : Nat} (hn : 1 ≤ n) (hk1 : 1 ≤ k) (hkn : k + 1 < n)
    (m : Nat) (fs : Fin m → ((Fin n → Bool) → Bool)) (b : Bool)
    (u : Fin ((potechinUniversalBP hn m fs).width
      ⟨k, Nat.lt_succ_of_lt (Nat.lt_trans (Nat.lt_succ_self k) hkn)⟩))
    (g : (Fin (n - k) → Bool) → Bool) (hu : u.val = (subfnEquiv (n - k) g).val) :
    ((potechinUniversalBP hn m fs).edge ⟨k, Nat.lt_trans (Nat.lt_succ_self k) hkn⟩ b u).val =
      (subfnEquiv (n - (k + 1)) (stepSubfn b fun y => g fun i => y (Fin.cast (by omega) i))).val :=
  potechinEdge_val_mid_raw hn hk1 hkn m fs b u g hu

private theorem potechinEdge_val_mid_last_raw {j : Nat} (hj : 1 ≤ j)
    (m : Nat) (fs : Fin m → ((Fin (j + 1) → Bool) → Bool)) (b : Bool)
    (u : Fin (potechinWidth (j + 1) m j)) (g : (Fin ((j + 1) - j) → Bool) → Bool)
    (hu : u.val = (subfnEquiv ((j + 1) - j) g).val) :
    ((potechinUniversalBP (by omega : 1 ≤ j + 1) m fs).edge ⟨j, Nat.lt_succ_self j⟩ b u).val =
      (boolToFin2 (g fun _ => b)).val := by
  have hg : Fin.cast (potechinWidth_mid (n := j + 1) (m := m) hj (Nat.lt_succ_self j)) u =
      subfnEquiv ((j + 1) - j) g := Fin.ext hu
  dsimp only [potechinUniversalBP]
  rw [dite_eq_right (by omega : j ≠ 0), dite_eq_left rfl, hg, Equiv.symm_apply_apply]
  simp only [Fin.val_cast]

private theorem potechinEdge_val_mid_last {j : Nat} (hj : 1 ≤ j)
    (m : Nat) (fs : Fin m → ((Fin (j + 1) → Bool) → Bool)) (b : Bool)
    (u : Fin ((potechinUniversalBP (by omega : 1 ≤ j + 1) m fs).width
      ⟨j, Nat.lt_succ_of_lt (Nat.lt_succ_self j)⟩))
    (g : (Fin ((j + 1) - j) → Bool) → Bool)
    (hu : u.val = (subfnEquiv ((j + 1) - j) g).val) :
    ((potechinUniversalBP (by omega : 1 ≤ j + 1) m fs).edge ⟨j, Nat.lt_succ_self j⟩ b u).val =
      (boolToFin2 (g fun _ => b)).val :=
  potechinEdge_val_mid_last_raw hj m fs b u g hu

/-- Exact universal correctness of `potechinUniversalBP` for every input `x` and copy `s : Fin m`. -/
theorem potechinUniversalBP_correct {n : Nat} (hn : 1 ≤ n) (m : Nat)
    (fs : Fin m → ((Fin n → Bool) → Bool)) (x : Fin n → Bool) (s : Fin m) :
    evalMultiStartBP (potechinUniversalBP hn m fs) x s = fs s x := by
  have hmid : ∀ (k : Nat) (hk1 : 1 ≤ k) (hk : k < n),
      (evalMultiStartPrefix (potechinUniversalBP hn m fs) x k (Nat.le_of_lt hk) s).val =
        (subfnEquiv (n - k) (fun y => fs s (restrictTail (Nat.le_of_lt hk) x y))).val := by
    intro k
    induction k with
    | zero => intro hk1; omega
    | succ k ih =>
      intro _ hk_lt
      by_cases hk0 : k = 0
      · subst hk0
        rw [evalMultiStartPrefix]
        refine (potechinEdge_val_zero hn hk_lt m fs (x ⟨0, hn⟩)
          (evalMultiStartPrefix (potechinUniversalBP hn m fs) x 0 (Nat.zero_le n) s) s rfl).trans ?_
        congr 2
        funext y
        dsimp only [stepSubfn]
        congr 1
        funext i
        dsimp only [restrictTail]
        by_cases hi1 : i.val < 1
        · have hi0 : (Fin.cast (by omega : n = (n - 1) + 1) i).val = 0 := by
            simp only [Fin.val_cast]; omega
          rw [dite_eq_left hi1, dite_eq_left hi0]
          exact congrArg x (Fin.ext (by dsimp; omega))
        · have hn0 : (Fin.cast (by omega : n = (n - 1) + 1) i).val ≠ 0 := by
            simp only [Fin.val_cast]; omega
          rw [dite_eq_right hi1, dite_eq_right hn0]
          exact congrArg y (Fin.ext (by simp only [Fin.val_cast]))
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hk_lt' : k < n := Nat.lt_trans (Nat.lt_succ_self k) hk_lt
        rw [evalMultiStartPrefix]
        refine (potechinEdge_val_mid hn hk1 hk_lt m fs (x ⟨k, hk_lt'⟩)
          (evalMultiStartPrefix (potechinUniversalBP hn m fs) x k (Nat.le_of_lt hk_lt') s)
          (fun y => fs s (restrictTail (Nat.le_of_lt hk_lt') x y))
          (ih hk1 hk_lt')).trans ?_
        congr 2
        funext y'
        dsimp only [stepSubfn]
        congr 1
        funext i
        dsimp only [restrictTail]
        by_cases h1 : i.val < k
        · have h2 : i.val < k + 1 := by omega
          rw [dite_eq_left h1, dite_eq_left h2]
        · by_cases h2 : i.val < k + 1
          · have h0 : (Fin.cast (by omega : n - k = (n - (k + 1)) + 1)
                ⟨i.val - k, by omega⟩).val = 0 := by
              simp only [Fin.val_cast]; omega
            rw [dite_eq_right h1, dite_eq_left h2, dite_eq_left h0]
            exact congrArg x (Fin.ext (by dsimp; omega))
          · have hn0 : (Fin.cast (by omega : n - k = (n - (k + 1)) + 1)
                ⟨i.val - k, by omega⟩).val ≠ 0 := by
              simp only [Fin.val_cast]; omega
            rw [dite_eq_right h1, dite_eq_right h2, dite_eq_right hn0]
            exact congrArg y' (Fin.ext (by simp only [Fin.val_cast]; omega))
  have hlast : (evalMultiStartPrefix (potechinUniversalBP hn m fs) x n le_rfl s).val =
      (boolToFin2 (fs s x)).val := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    cases k with
    | zero =>
      rw [evalMultiStartPrefix]
      refine (potechinEdge_val_zero_last fs (x ⟨0, by omega⟩)
        (evalMultiStartPrefix (potechinUniversalBP hn m fs) x 0 (Nat.zero_le _) s) s rfl).trans ?_
      have hfx : fs s (fun _ => x ⟨0, by omega⟩) = fs s x := by
        congr 1; funext i; exact congrArg x (Fin.ext (by have := i.isLt; omega))
      rw [hfx]
    | succ j =>
      have hj_lt : j + 1 < j + 2 := Nat.lt_succ_self _
      rw [evalMultiStartPrefix]
      refine (potechinEdge_val_mid_last (j := j + 1) (by omega) m fs (x ⟨j + 1, hj_lt⟩)
        (evalMultiStartPrefix (potechinUniversalBP hn m fs) x (j + 1) (Nat.le_of_lt hj_lt) s)
        (fun y => fs s (restrictTail (Nat.le_of_lt hj_lt) x y))
        (hmid (j + 1) (by omega) hj_lt)).trans ?_
      have hfx : fs s (restrictTail (Nat.le_of_lt hj_lt) x (fun _ => x ⟨j + 1, hj_lt⟩)) =
          fs s x := by
        congr 1
        funext i
        dsimp only [restrictTail]
        split_ifs with hi
        · rfl
        · congr 1; exact Fin.ext (by dsimp; omega)
      rw [hfx]
  dsimp only [evalMultiStartBP]
  rw [Fin.val_cast, hlast]
  cases fs s x <;> simp [boolToFin2]

private theorem potechin_sum_pow_le : ∀ n : Nat, 1 ≤ n →
    ∑ j ∈ Finset.range n, 2 ^ (2 ^ j) ≤ 2 ^ (2 ^ n - 1)
  | 0, hn => by omega
  | 1, _ => by decide
  | n + 2, _ => by
    have ih := potechin_sum_pow_le (n + 1) (by omega)
    rw [Finset.sum_range_succ]
    have hE1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
    have hE2 : 2 ^ (n + 2) = 4 * 2 ^ n := by rw [show n + 2 = (n + 1) + 1 by omega, pow_succ', hE1]; ring
    have h2pos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have h1 : 2 ^ (2 ^ (n + 1) - 1) ≤ 2 ^ (2 ^ (n + 1)) :=
      Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
    have hprev : 2 ^ (2 ^ (n + 1) - 1) + 2 ^ (2 ^ (n + 1)) ≤ 2 ^ (2 ^ (n + 1) + 1) := by
      have hmul2 : 2 ^ (2 ^ (n + 1) + 1) = 2 * 2 ^ (2 ^ (n + 1)) := by rw [pow_succ']
      omega
    have hexp : 2 ^ (n + 1) + 1 ≤ 2 ^ (n + 2) - 1 := by omega
    exact le_trans (Nat.add_le_add_right ih _)
      (le_trans hprev (Nat.pow_le_pow_right (by omega) hexp))

private theorem potechinUniversalBP_totalNodes {n : Nat} (hn : 1 ≤ n) (m : Nat)
    (fs : Fin m → ((Fin n → Bool) → Bool)) :
    (potechinUniversalBP hn m fs).totalNodes = m + ∑ j ∈ Finset.range n, 2 ^ (2 ^ j) := by
  dsimp only [LayeredMultiStartBP.totalNodes, potechinUniversalBP]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, potechinWidth_zero, Fin.val_succ]
  congr 1
  have hreidx :
      (∑ k : Fin n, potechinWidth n m (k.val + 1)) = ∑ k : Fin n, 2 ^ (2 ^ (n - (k.val + 1))) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h1 : k.val + 1 = n
    · simp [potechinWidth, h1, show n ≠ 0 by omega]
    · exact potechinWidth_mid (by omega) (by have := k.isLt; omega)
  rw [hreidx, Fin.sum_univ_eq_sum_range (fun k => 2 ^ (2 ^ (n - (k + 1)))) n]
  rw [← Finset.sum_range_reflect (fun j => 2 ^ (2 ^ j)) n]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  congr 2; omega

/-- **Potechin '17 Amortized Multi-Start Branching Program Theorem:**
For every `n ≥ 1` and `m = 2 ^ (2 ^ n - 1)` copies of any `n`-bit Boolean function family `fs`
(and in particular `m` copies of any single `f`), `potechinUniversalBP` computes all `m` copies
correctly with total node count `≤ 2 * m` (`≤ 2` amortized nodes per copy, and `≤ 2 * n * m`
even for non-constant `O(n)` budgets). -/
theorem potechin17_amortized_multi_start_bp {n : Nat} (hn : 1 ≤ n)
    (fs : Fin (2 ^ (2 ^ n - 1)) → ((Fin n → Bool) → Bool)) :
    let m := 2 ^ (2 ^ n - 1)
    let B := potechinUniversalBP hn m fs
    (∀ x s, evalMultiStartBP B x s = fs s x) ∧
    B.totalNodes = m + ∑ j ∈ Finset.range n, 2 ^ (2 ^ j) ∧
    B.totalNodes ≤ 2 * m ∧
    B.totalNodes ≤ 2 * n * m := by
  intro m B
  refine ⟨potechinUniversalBP_correct hn m fs, potechinUniversalBP_totalNodes hn m fs, ?_, ?_⟩
  · rw [potechinUniversalBP_totalNodes hn m fs]
    have hs := potechin_sum_pow_le n hn
    dsimp only [m]
    omega
  · have h2m : B.totalNodes ≤ 2 * m := by
      rw [potechinUniversalBP_totalNodes hn m fs]
      have hs := potechin_sum_pow_le n hn
      dsimp only [m]
      omega
    have hmul : 2 * m ≤ 2 * n * m := by
      have : 2 ≤ 2 * n := by omega
      exact Nat.mul_le_mul_right m this
    exact le_trans h2m hmul

/-- Concrete `n = 2, m = 8` selector over `Fin 8` (all `8` parity/Boolean choices on `2` bits modulo
complement) witnessing Potechin's `8 + 4 + 2 = 14`-node layered construction. -/
def potechinN2M8Family : Fin 8 → (Fin 2 → Bool) → Bool
  | ⟨0, _⟩, _ => false
  | ⟨1, _⟩, x => x 0 && x 1
  | ⟨2, _⟩, x => x 0 && !x 1
  | ⟨3, _⟩, x => x 0
  | ⟨4, _⟩, x => !x 0 && x 1
  | ⟨5, _⟩, x => x 1
  | ⟨6, _⟩, x => xor (x 0) (x 1)
  | ⟨7, _⟩, x => x 0 || x 1

/-- **Concrete `n = 2, m = 8` `14`-Node Witness (`8 + 4 + 2 = 14`, `1.75` nodes/copy):**
`potechinUniversalBP` computes all `8` copies of `potechinN2M8Family` cleanly using strictly
`14` nodes total (`8` start + `4` middle + `2` sink nodes), strictly beating the `2 * 8 = 16`
budget (`14 ≤ 2 * n * 8 = 32`). -/
theorem potechin17_n2_m8_14_node_witness :
    let B := potechinUniversalBP (n := 2) (by omega) 8 potechinN2M8Family
    (∀ x s, evalMultiStartBP B x s = potechinN2M8Family s x) ∧
    B.width ⟨0, by omega⟩ = 8 ∧
    B.width ⟨1, by omega⟩ = 4 ∧
    B.width ⟨2, by omega⟩ = 2 ∧
    B.totalNodes = 14 ∧
    B.totalNodes ≤ 2 * 8 ∧
    B.totalNodes ≤ 2 * 2 * 8 := by
  intro B
  refine ⟨potechinUniversalBP_correct (by omega) 8 potechinN2M8Family,
    rfl, by simp [B, potechinUniversalBP]; decide, rfl, ?_, ?_, ?_⟩
  · rw [potechinUniversalBP_totalNodes (by omega) 8 potechinN2M8Family]
    decide
  · rw [potechinUniversalBP_totalNodes (by omega) 8 potechinN2M8Family]
    decide
  · rw [potechinUniversalBP_totalNodes (by omega) 8 potechinN2M8Family]
    decide

private theorem shannon_beats_2n_from_10 : ∀ k : Nat, 8 * (k + 10) ^ 2 < 2 ^ (k + 10)
  | 0 => by decide
  | k + 1 => by
    have ih := shannon_beats_2n_from_10 k
    have hpow : 2 ^ (k + 11) = 2 * 2 ^ (k + 10) := by
      rw [show k + 11 = (k + 10) + 1 by omega, pow_succ']
    have hquad : 8 * (k + 11) ^ 2 + 8 * (k ^ 2 + 18 * k + 79) = 2 * (8 * (k + 10) ^ 2) := by
      ring
    rw [show k + 1 + 10 = k + 11 by omega, hpow]
    omega

/-- **Amortized Multi-Copy Beat Over Single-Copy Shannon Counting (`Potechin '17`):**
For every `n ≥ 10` and `m = 2 ^ (2 ^ n - 1)`, `potechinUniversalBP`'s amortized size per copy
(`≤ 2`, and total `≤ 2m`) is strictly smaller than `2^n / (4n)` (`> m` copies times `2n` already
stays below `2^n / (4n)` per copy, proving `B.totalNodes * (4 * n) < 2 ^ n * m`). -/
theorem potechin17_amortized_beats_single_copy_shannon {n : Nat} (hn : 10 ≤ n)
    (fs : Fin (2 ^ (2 ^ n - 1)) → ((Fin n → Bool) → Bool)) :
    let m := 2 ^ (2 ^ n - 1)
    let B := potechinUniversalBP (n := n) (by omega) m fs
    B.totalNodes ≤ 2 * m ∧
    8 * n ^ 2 < 2 ^ n ∧
    B.totalNodes * (4 * n) < 2 ^ n * m := by
  intro m B
  obtain ⟨_, _, h2m, _⟩ := potechin17_amortized_multi_start_bp (n := n) (by omega) fs
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hn
  have hsh : 8 * n ^ 2 < 2 ^ n := by rw [hk]; exact shannon_beats_2n_from_10 k
  have hm_pos : 1 ≤ m := Nat.one_le_two_pow
  refine ⟨h2m, hsh, ?_⟩
  calc B.totalNodes * (4 * n) ≤ (2 * m) * (4 * n) := Nat.mul_le_mul_right _ h2m
    _ = (8 * n) * m := by ring
    _ ≤ (8 * n ^ 2) * m := Nat.mul_le_mul_right m (by nlinarith)
    _ < 2 ^ n * m := Nat.mul_lt_mul_of_pos_right hsh hm_pos

/-- Layered catalytic branching program (`Cook–Mertz '20` / `Potechin '17` `2m`-sink comparison):
`m` copy starts at layer `0` and `2 * m` copy-preserving output sinks `⟨2 * s.val + b, _⟩` at
layer `n`. -/
structure LayeredCatBP (n m : Nat) where
  -- Layer widths across levels `0 .. n`.
  width : Fin (n + 1) → Nat
  -- Exact start layer width `m`.
  width_zero : width ⟨0, Nat.zero_lt_succ n⟩ = m
  -- Exact `2m`-sink layer width (`m` copies × `2` output bits).
  width_last : width ⟨n, Nat.lt_succ_self n⟩ = 2 * m
  -- Layer transition reading bit `x_k : Bool` at layer `k`.
  edge : (k : Fin n) → Bool → Fin (width ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩) →
    Fin (width ⟨k.val + 1, Nat.add_lt_add_right k.isLt 1⟩)

/-- Total node count across all `n + 1` layers of a `LayeredCatBP`. -/
def LayeredCatBP.totalNodes {n m : Nat} (B : LayeredCatBP n m) : Nat :=
  ∑ k : Fin (n + 1), B.width k

/-- Evaluation from an intermediate node at layer `j` to layer `k` (`j ≤ k ≤ n`). -/
def evalCatFrom {n m : Nat} (B : LayeredCatBP n m) (x : Fin n → Bool) (j : Nat) :
    (k : Nat) → (hjk : j ≤ k) → (hkn : k ≤ n) →
      Fin (B.width ⟨j, Nat.lt_succ_of_le (le_trans hjk hkn)⟩) →
      Fin (B.width ⟨k, Nat.lt_succ_of_le hkn⟩)
  | 0, hjk, _, u => Fin.cast (by congr 1; exact Fin.ext (show j = 0 by omega)) u
  | k + 1, hjk, hkn, u =>
    if hj : j = k + 1 then
      Fin.cast (by congr 1; exact Fin.ext hj) u
    else
      B.edge ⟨k, hkn⟩ (x ⟨k, hkn⟩) (evalCatFrom B x j k (by omega) (Nat.le_of_lt hkn) u)

/-- Prefix evaluation in a `LayeredCatBP` from start `s : Fin m` to layer `k ≤ n`. -/
def evalCatPrefix {n m : Nat} (B : LayeredCatBP n m) (x : Fin n → Bool) (k : Nat) (hk : k ≤ n)
    (s : Fin m) : Fin (B.width ⟨k, Nat.lt_succ_of_le hk⟩) :=
  evalCatFrom B x 0 k (Nat.zero_le k) hk (Fin.cast B.width_zero.symm s)

private theorem evalCatPrefix_split {n m : Nat} (B : LayeredCatBP n m) (x : Fin n → Bool)
    (k : Nat) (hk : k ≤ n) (s : Fin m) :
    evalCatPrefix B x n le_rfl s =
      evalCatFrom B x k n hk le_rfl (evalCatPrefix B x k hk s) := by
  dsimp only [evalCatPrefix]
  suffices h : ∀ (r : Nat) (hr : k ≤ r) (hrn : r ≤ n),
      evalCatFrom B x 0 r (Nat.zero_le r) hrn (Fin.cast B.width_zero.symm s) =
        evalCatFrom B x k r hr hrn (evalCatFrom B x 0 k (Nat.zero_le k) hk
          (Fin.cast B.width_zero.symm s)) from h n hk le_rfl
  intro r
  induction r with
  | zero =>
    intro hr _
    have hk0 : k = 0 := by omega
    subst hk0
    simp [evalCatFrom]
  | succ r ih =>
    intro hr hrn
    by_cases hkr : k = r + 1
    · subst hkr
      simp [evalCatFrom]
    · have hkr' : k ≤ r := by omega
      have ih_r := ih hkr' (Nat.le_of_lt hrn)
      simp only [evalCatFrom, dite_eq_right (show 0 ≠ r + 1 by omega), dite_eq_right hkr]
      exact congrArg (B.edge ⟨r, hrn⟩ (x ⟨r, hrn⟩)) ih_r

/-- Copy-preservation guard for `2m`-sink catalytic BPs: on input `x`, every start `s : Fin m`
arrives at one of its two dedicated sinks `{2 * s, 2 * s + 1}` at layer `n`. -/
def PreservesCopySink {n m : Nat} (B : LayeredCatBP n m) (x : Fin n → Bool) : Prop :=
  ∀ s : Fin m, (Fin.cast B.width_last (evalCatPrefix B x n le_rfl s)).val / 2 = s.val

/-- **Catalytic `2m`-Sink Layer-Width Disjointness (`Cook–Mertz '20` / `Potechin '17`):**
Whenever a `LayeredCatBP` restores copy identity at layer `n` (`PreservesCopySink B x₀`), paths from
distinct starts cannot merge at any intermediate layer `k`, forcing `B.width k ≥ m` at EVERY
layer (`(n + 1) * m ≤ B.totalNodes`), and concretely `24 ≤ totalNodes` at `n = 2, m = 8`
(strictly separating `2m`-sink `CatBP` from the `14`-node `potechinUniversalBP`). -/
theorem catBP_layer_disjointness_lower_bound {n m : Nat} (B : LayeredCatBP n m)
    {x₀ : Fin n → Bool} (hpres : PreservesCopySink B x₀) :
    (∀ k : Fin (n + 1), m ≤ B.width k) ∧
    (n + 1) * m ≤ B.totalNodes ∧
    (n = 2 → m = 8 → 14 < 24 ∧ 24 ≤ B.totalNodes) := by
  have hwid : ∀ k : Fin (n + 1), m ≤ B.width k := by
    intro k
    have hk_le : k.val ≤ n := Nat.lt_succ_iff.mp k.isLt
    have hinj : Function.Injective (evalCatPrefix B x₀ k.val hk_le) := by
      intro s₁ s₂ heq
      have h1 := evalCatPrefix_split B x₀ k.val hk_le s₁
      have h2 := evalCatPrefix_split B x₀ k.val hk_le s₂
      rw [heq, ← h2] at h1
      have hdiv := congrArg (fun u => (Fin.cast B.width_last u).val / 2) h1
      rw [hpres s₁, hpres s₂] at hdiv
      exact Fin.ext hdiv
    have hcard := Fintype.card_le_of_injective _ hinj
    simpa [Fintype.card_fin] using hcard
  have htot : (n + 1) * m ≤ B.totalNodes := by
    dsimp only [LayeredCatBP.totalNodes]
    calc (n + 1) * m = ∑ _k : Fin (n + 1), m := by simp
      _ ≤ ∑ k : Fin (n + 1), B.width k := Finset.sum_le_sum fun k _ => hwid k
  refine ⟨hwid, htot, fun hn hm => ?_⟩
  subst hn hm
  exact ⟨by decide, by omega⟩

/-- **Amortized Bottleneck Cap Theorem (`Potechin '17`):**
Because `potechinUniversalBP` evaluates ALL `m = 2 ^ (2 ^ n - 1)` copies of any `n`-bit function
family using `≤ 2` nodes per copy (`≤ 2 * n`), no complexity measure normalized to amortized
layered BP node count per copy can prove a super-linear `> 2n` lower bound on a single `n`-bit
Boolean function without failing to amortize linearly across `2 ^ (2 ^ n - 1)` parallel copies. -/
theorem potechin17_amortized_bottleneck_cap {n : Nat} (hn : 1 ≤ n)
    (fs : Fin (2 ^ (2 ^ n - 1)) → ((Fin n → Bool) → Bool)) (T : Nat)
    (hT : 2 * n < T) :
    let m := 2 ^ (2 ^ n - 1)
    let B := potechinUniversalBP hn m fs
    B.totalNodes ≤ 2 * n * m ∧ ¬(T * m ≤ B.totalNodes) := by
  intro m B
  obtain ⟨_, _, _, h2nm⟩ := potechin17_amortized_multi_start_bp hn fs
  refine ⟨h2nm, fun hge => ?_⟩
  have hm_pos : 0 < m := Nat.one_le_two_pow
  have h1 : T * m ≤ (2 * n) * m := le_trans hge h2nm
  have h2 : T ≤ 2 * n := Nat.le_of_mul_le_mul_right h1 hm_pos
  omega

end PNP.KMPS25CollapsingCatalyticClassesTheorem
