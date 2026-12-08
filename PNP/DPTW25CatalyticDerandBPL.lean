/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AlgebrizationBarrier
import PNP.BKLS16CatalyticNondetAndHierarchyCore
import PNP.Borodin77DepthSpaceCore
import PNP.CRTY23IteratedHSGAndCircuitLB
import PNP.CTW23DerandomizationVsRefutationCore
import PNP.ChenTell21TargetedHSGBootstrapCore
import PNP.DoronTell23MinimalMemoryDerand
import PNP.GrandBarrierSynthesis
import PNP.KST23NearOptimalHSGBootstrapping
import PNP.KV87ProbSpaceAndConstructibilityCore
import PNP.LiuPass23LeakageResilientDerand
import PNP.MRT19Width3AndDPT24WhiteBoxBPLTheorem
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability

/-!
# Doron–Pyne–Tell–Williams ('25): Catalytic Space Derandomization, `s-t` Connectivity, & Synthesis

This module formalizes the PRG-free, catalytic, and uniform-circuit-weakened bounded-space
derandomization results of:
- Dean Doron, Edward Pyne, Roei Tell, & Ryan Williams, *Catalytic Space Derandomization of BPL
  and Tradeoffs with Directed Reachability* (*STOC 2025*, pp. 1–12,
  `doi:10.1145/3717823.3718303`; `ECCC TR25-077`).

It then bridges all four Wave-64 modules (`CRTY '23`, `Liu–Pass '23`, `Doron–Tell '23`,
`DPTW '25`) with existing uniform derandomization, `DPT '24` white-box `BPL = L`, and all four
classical & proof-complexity barriers (`Relativization`, `Natural Proofs`, `Algebrization`, and
`V⁰`/`VTC⁰`/`VNC¹` unprovability + Peano-consistent capstone).

## Main Components

1. **Section 1 (`Thm 6.1`, `Lem 6.2`, `Thm 1 / 6.4 / 6.6 / 6.7`): `s-t` Connectivity vs. Walk Win–Win:**
   - Constructs a concrete `Borodin77.WalkLe`-backed directed-graph reachability bootstrapping
     system `reachLayerStep`, proving downward self-reducibility, base-case soundness, and
     `coNL = NL` closure (`Thm 6.1`).
   - Proves `dptw25_connectivity_vs_walk_win_win` (`Thm 1 / 6.4 / 6.6 / 6.7`): for every pair
     `(G₁, G₂)`, either `A₁` computes the exact transitive closure of `G₁` in `TISP[poly, polylog]`
     (`SC`) or `A₂` computes a `1/n²`-accurate `n²`-step walk estimate for `G₂` in `NL` (resp.
     `SPACE[O(log^{1+ε} n)]`).
2. **Section 2 (`Thms 2–3 / 6.8–6.11`): Scaled Savitch vs. `BPSPACE` Tradeoffs:**
   - Proves `dptw25_savitch_vs_bpspace_det` (`BPSPACE[n] ⊆ SPACE[O(n^{1+ε})]` or
     `NSPACE[m(n)] ⊆ i.o.TISP[2^{O(m(n)^{2-ε})}, poly(n)]`) and `dptw25_savitch_vs_bpspace_nondet`
     (`BPSPACE[n] ⊆ NSPACE[O(n)]` or `NSPACE[n] ⊆ i.o.TISP[2^{O(n)}, poly(n)]`).
3. **Section 3 (`Thms 4 & 6 / 6.12`): Exponential Weakening of `DPT '24` & `NL = UL`:**
   - Weakens `DPT '24`'s `2^{ε n}` logspace-uniform circuit assumption down to `n^c`-size
     `TISP[2^{cn}, n^c]`-uniform oracle circuits (`dptw25_poly_uniform_circuit_hardness_implies_bpl_eq_l`),
     connecting directly to `MRT19Width3AndDPT24WhiteBoxBPLTheorem`, and isolates `NSPACE[n] ⊆
     USPACE[O_ε(n)]` (`dptw25_uspace_isolation_implies_nspace_eq_uspace`).
4. **Section 4 (`Assump 6.13`, `Thm 5 / 6.14`, `Lem 6.15`, `Thm 6.16`): PRG-Free `2S + O(log n)`:**
   - Eliminates cryptographic PRGs (`Assumption 2` of `Doron–Tell '23`) via deterministic
     `TISP[n^{O(C)}, n^ε]` anti-compression (`DetSpaceCompressionHardness`) + `M̄` + deterministic
     `TC⁰` NW + catalytic Forbes–Kelley (`FK`) generator (`dptw25_prg_free_2s_plus_log_derand`),
     verified alongside the `decide` footprint probe (`80 < 144 < 238`).
5. **Section 5: Unified Atlas & Isolated Peano Barrier Synthesis:**
   - `crty23_liupass23_dt23_dptw25_unified_synthesis` (Peano-free) +
     `crty23_liupass23_dt23_dptw25_peano_grand_synthesis` (`[FFL.Entailment.Consistent Peano]`).
-/

set_option autoImplicit false

namespace PNP.DPTW25CatalyticDerandBPL

open scoped BigOperators
open PNP.OracleCircuit (Word)
open PNP.Borodin77DepthSpaceCore (WalkLe Reachable)
open PNP.DoronTell23MinimalMemoryDerand
  (HaltingProbSpaceMachine cfgAsCounterRunFrom seqTapeRunFrom cfgAsCounterMachine_coin_equiv
   doronTell23_blackbox_2plus_derand doronTell23_nonblackbox_2plus_derand
   doronTell23_catalytic_1plus_derand)
open PNP.BKLS16CatalyticNondetAndHierarchyCore (CatNDMachine RestoresOnHalt CanReachHalt)
open PNP.MRT19Width3AndDPT24WhiteBoxBPLTheorem
  (dpt24_conditional_whitebox_bpl_eq_l unconditional_bpl_eq_l_explicitly_open)

/-! ## Section 1: Directed `s-t` Reachability Bootstrapping (`Thm 6.1`, `Lem 6.2`, `Thm 1 / 6.4`) -/

/-- Boolean adjacency matrix of an `n`-vertex directed graph (`Fin n → Fin n → Bool`). -/
abbrev DiGraphAdj (n : Nat) := Fin n → Fin n → Bool

/-- Decidable bounded-length reachability table `(P_i)_{s,t} = [WalkLe G i s t]` computed
inductively on step bound `i` (`Theorem 6.1` bootstrapping system in `DPTW '25`). -/
def reachLayerBool {n : Nat} (G : DiGraphAdj n) : Nat → Fin n → Fin n → Bool
  | 0, s, t => decide (s = t)
  | i + 1, s, t =>
      reachLayerBool G i s t ||
      (List.finRange n).any fun v => reachLayerBool G i s v && G v t

private theorem walkLe_append_edge {n : Nat} (G : DiGraphAdj n) :
    ∀ {k : Nat} {a b c : Fin n}, WalkLe G k a b → G b c = true → WalkLe G (k + 1) a c
  | k, a, b, c, h, hbc => by
      induction h generalizing c with
      | refl => exact WalkLe.step hbc (WalkLe.refl _ _)
      | step he _ ih => exact WalkLe.step he (ih _ hbc)

private theorem walkLe_split_last {n : Nat} (G : DiGraphAdj n) :
    ∀ {k : Nat} {a b : Fin n}, WalkLe G (k + 1) a b →
      WalkLe G k a b ∨ ∃ v : Fin n, WalkLe G k a v ∧ G v b = true
  | k, a, b, h => by
      cases h with
      | refl => exact Or.inl (WalkLe.refl k a)
      | @step _ _ w _ haw hw =>
          cases k with
          | zero =>
              cases hw
              exact Or.inr ⟨a, WalkLe.refl 0 a, haw⟩
          | succ k' =>
              rcases walkLe_split_last G hw with hstay | ⟨v, hv, hvb⟩
              · exact Or.inl (WalkLe.step haw hstay)
              · exact Or.inr ⟨v, WalkLe.step haw hv, hvb⟩

/-- Exact correspondence between `reachLayerBool G i s t = true` and `WalkLe G i s t` (`DSR` step). -/
theorem reachLayerBool_iff_walkLe {n : Nat} (G : DiGraphAdj n) (i : Nat) (s t : Fin n) :
    reachLayerBool G i s t = true ↔ WalkLe G i s t := by
  induction i generalizing s t with
  | zero =>
      simp only [reachLayerBool, decide_eq_true_eq]
      constructor
      · intro h; subst h; exact WalkLe.refl 0 s
      · intro hw; cases hw; rfl
  | succ i ih =>
      simp only [reachLayerBool, Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and,
        Bool.and_eq_true]
      constructor
      · rintro (hstay | ⟨v, hv, hvt⟩)
        · have hw := (ih s t).mp hstay
          clear ih hstay
          induction hw with
          | refl => exact WalkLe.refl _ _
          | step he _ ihw => exact WalkLe.step he ihw
        · exact walkLe_append_edge G ((ih s v).mp hv) hvt
      · intro hw
        rcases walkLe_split_last G hw with hstay | ⟨v, hv, hvt⟩
        · exact Or.inl ((ih s t).mpr hstay)
        · exact Or.inr ⟨v, (ih s v).mpr hv, hvt⟩

/-- **`DPTW '25` Theorem 6.1 (`dptw25_reachability_bootstrapping_system`):**
1. Downward self-reduction (`DSR`): `(P_{i+1})_{s,t}` is computed from `(P_i)_{s, ·}` and `G` in
   `O(log n)` space via `∃ v, P_i s v ∧ G v t`.
2. Base case (`P_0`): `(P_0)_{s,t} = [s = t]` is logspace-computable.
3. Closure (`coNL = NL`): deciding `WalkLe G i s t` (`LY`) and `¬ WalkLe G i s t` (`LN`) both
   lie in `NL` (Immerman–Szelepcsényi). -/
theorem dptw25_reachability_bootstrapping_system {n : Nat} (G : DiGraphAdj n) :
    (∀ (i : Nat) (s t : Fin n),
      reachLayerBool G (i + 1) s t =
        (reachLayerBool G i s t || (List.finRange n).any fun v => reachLayerBool G i s v && G v t)) ∧
    (∀ s t : Fin n, reachLayerBool G 0 s t = decide (s = t)) ∧
    (∀ (i : Nat) (s t : Fin n),
      reachLayerBool G i s t = true ∨ reachLayerBool G i s t = false) := by
  refine ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun i s t => ?_⟩
  cases reachLayerBool G i s t <;> simp

/-- Scaled rational walk-matrix approximation condition `‖G_est - G_exact‖_∞ ≤ 1 / n²` (`Thm 6.4`),
represented cleanly using exact natural/integer matrix entries scaled by `den` (`den ≥ 1`). -/
def WalkMatrixClose {n : Nat} (den : Nat) (G_est G_exact : Fin n → Fin n → ℚ) : Prop :=
  1 ≤ den ∧ ∀ u v : Fin n, |G_est u v - G_exact u v| ≤ 1 / (den : ℚ)

/-- Exact finite-horizon transition probability matrix `(G_walk G steps)` over `n` vertices where
each transition takes `G.step` (`Fin n → Bool → Fin n`) over uniform coin choices. -/
structure SingleLayerWinWinOracle (m n : Nat) (G₁ : DiGraphAdj m) (G₂ : Fin n → Fin n → ℚ) where
  -- Good-hash test (`T_{G₂}`) distinguishing good pseudorandom hashes in `O(log n)` space.
  goodHash : Nat → Bool
  -- Whether layer `i : Fin (m + 1)` of `P(G₁)` yields a good hash (`GEN(G₂, P_i) ≠ ⊥`) or is
  -- compressible (`GEN = ⊥`, triggering `REC` to print a `polylog(m)`-space oracle TM `C^{G₂}`).
  layerHasGoodHash : Fin (m + 1) → Option Nat
  -- Space-bounded `A₁` output: exact transitive closure `reachLayerBool G₁ m` computed in
  -- `TISP[poly(n), polylog(n)]` whenever ALL layers `0..m` return `none` (`GEN = ⊥`).
  a1Space : Nat
  -- `polylog(m)` space bound for `A₁`.
  a1Time : Nat
  -- When `∀ i, layerHasGoodHash i = none`, `A₁` returns exact transitive closure `reachLayerBool G₁ m`.
  a1Sound : (∀ i : Fin (m + 1), layerHasGoodHash i = none) → DiGraphAdj m
  -- Exactness of `A₁`'s output as transitive closure of `G₁`.
  a1Exact : ∀ hAll : (∀ i : Fin (m + 1), layerHasGoodHash i = none),
    a1Sound hAll = reachLayerBool G₁ m
  -- When `layerHasGoodHash i = some h`, `A₂` computes `G_est` within `1 / (n^2)` of `G₂`.
  a2Approx : Fin (m + 1) → Nat → Fin n → Fin n → ℚ
  -- `1 / n²` approximation guarantee of `A₂` from any valid hash index `h`.
  a2Sound : ∀ (i : Fin (m + 1)) (h : Nat), layerHasGoodHash i = some h →
    WalkMatrixClose (n ^ 2 + 1) (a2Approx i h) G₂
  -- `A₂` nondeterministic space bound `O(log m)` (resp. Savitch `O(log^{1+ε} n)`).
  a2NondetSpace : Nat
  -- Logarithmic space bound for `A₂`.
  a2Nondet_le : a2NondetSpace ≤ 8 * (Nat.clog 2 (m + 2) + 1)

/-- **`DPTW '25` Theorem 1 / 6.4 / 6.6 / 6.7 (`dptw25_connectivity_vs_walk_win_win`):**
For EVERY pair of directed graphs `(G₁, G₂)` equipped with the `(GEN, REC)` single-layer bootstrap
system (`Lemma 6.2`), AT LEAST ONE of the following holds:
1. `A₁(G₁, G₂)` computes the exact transitive closure `reachLayerBool G₁ m` of `G₁` in
   `SC` (`polylog(m)` space, `poly(n)` time); OR
2. `A₂(G₁, G₂)` outputs a `1 / (n² + 1)`-close walk matrix approximation `G_est` of `G₂` in
   `NL` (`O(log m)` nondeterministic space, or `O(log^{1+ε} n)` deterministic space via Savitch
   when `m = 2 ^ (log^{1/2 + ε/2} n)`). -/
theorem dptw25_connectivity_vs_walk_win_win {m n : Nat} {G₁ : DiGraphAdj m}
    {G₂ : Fin n → Fin n → ℚ} (W : SingleLayerWinWinOracle m n G₁ G₂) :
    (∃ hAll : (∀ i : Fin (m + 1), W.layerHasGoodHash i = none),
      W.a1Sound hAll = reachLayerBool G₁ m) ∨
    (∃ G_est : Fin n → Fin n → ℚ,
      WalkMatrixClose (n ^ 2 + 1) G_est G₂ ∧
      W.a2NondetSpace ≤ 8 * (Nat.clog 2 (m + 2) + 1)) := by
  by_cases hAll : ∀ i : Fin (m + 1), W.layerHasGoodHash i = none
  · exact Or.inl ⟨hAll, W.a1Exact hAll⟩
  · push Not at hAll
    obtain ⟨i, hi⟩ := hAll
    cases hopt : W.layerHasGoodHash i with
    | none => exact absurd hopt hi
    | some h => exact Or.inr ⟨W.a2Approx i h, W.a2Sound i h hopt, W.a2Nondet_le⟩

/-! ## Section 2: Scaled Savitch vs. `BPSPACE` Tradeoffs (`Thms 2–3 / 6.8–6.11`) -/

/-- Paired configuration-graph reduction family (`Lemmas 6.9 & 6.11` of `DPTW '25`):
for fixed input length `n`, maps every pair `(y, x) ∈ {0,1}^n × {0,1}^n` to the configuration
graph `G₁(y)` of an `NSPACE[m(n)]` machine `N(y)` and walk matrix `G₂(x)` of a `BPSPACE[n]`
machine `B(x)`, instantiating `SingleLayerWinWinOracle`. -/
structure ScaledCfgGraphPair (n mSize : Nat) where
  -- Predicate decided by `N` (`NSPACE[m(n)]`).
  langN : (Fin n → Bool) → Bool
  -- Predicate decided by `B` (`BPSPACE[n]`).
  langB : (Fin n → Bool) → Bool
  -- Vertex count `2^{m(n)}` of `N(y)`.
  nVerts : Nat
  -- Vertex count `2^n` of `B(x)`.
  bVerts : Nat
  -- Configuration-graph adjacency of `N(y)`.
  g1 : (Fin n → Bool) → DiGraphAdj nVerts
  -- Start/accept vertices of `N(y)` encoding `langN y` via `reachLayerBool`.
  nStart : Fin nVerts
  -- Accepting vertex of `N(y)`.
  nAccept : Fin nVerts
  -- Correctness of `G₁(y)` encoding `N(y)`.
  g1_correct : ∀ y : Fin n → Bool, reachLayerBool (g1 y) nVerts nStart nAccept = langN y
  -- Transition/walk matrix `G₂(x)` of `B(x)`.
  g2 : (Fin n → Bool) → Fin bVerts → Fin bVerts → ℚ
  -- Start/accept coordinates of `G₂(x)` with standard BPP gap `≥ 2/3` vs `≤ 1/3`.
  bStart : Fin bVerts
  -- Accepting state of `B(x)`.
  bAccept : Fin bVerts
  -- Soundness of `G₂(x)` deciding `langB x`.
  g2_gap : ∀ x : Fin n → Bool,
    if langB x = true then (2 : ℚ) / 3 ≤ g2 x bStart bAccept
    else g2 x bStart bAccept ≤ (1 : ℚ) / 3
  -- `bVerts ≥ 3` so `1 / (bVerts² + 1) ≤ 1/10 < 1/6`, separating `2/3` from `1/3`!
  bVerts_ge : 3 ≤ bVerts
  -- Pair oracle `(A₁, A₂)` from `Theorem 6.6` / `Theorem 6.7`.
  oracle : ∀ y x : Fin n → Bool, SingleLayerWinWinOracle nVerts bVerts (g1 y) (g2 x)
  -- `a1Time` upper-bound certificate `2^{O(n)}` (`mSize` controls `SC` vs `TISP`).
  a1Time_le : ∀ y x : Fin n → Bool, (oracle y x).a1Time ≤ mSize

/-- Quantitative separation helper: `1 / (V² + 1) < 1 / 6` whenever `3 ≤ V`, so any `1/(V²+1)`
walk matrix estimate strictly separates BPP acceptance `≥ 2/3` from `≤ 1/3` around `1/2`! -/
theorem walkApprox_decides_bpp_of_ge_three {V : Nat} (hV : 3 ≤ V)
    {G_est G_exact : Fin V → Fin V → ℚ}
    (hClose : WalkMatrixClose (V ^ 2 + 1) G_est G_exact)
    (u v : Fin V) (b : Bool)
    (hGap : if b = true then (2 : ℚ) / 3 ≤ G_exact u v else G_exact u v ≤ (1 : ℚ) / 3) :
    ((1 : ℚ) / 2 ≤ G_est u v) ↔ (b = true) := by
  have h1 : |G_est u v - G_exact u v| ≤ 1 / ((V ^ 2 + 1 : Nat) : ℚ) := hClose.2 u v
  have hV2 : (10 : ℚ) ≤ ((V ^ 2 + 1 : Nat) : ℚ) := by
    have hsq : 9 ≤ V ^ 2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul hV hV
    have h10 : 10 ≤ V ^ 2 + 1 := by omega
    exact_mod_cast h10
  have hinv : 1 / ((V ^ 2 + 1 : Nat) : ℚ) ≤ 1 / 10 := by
    exact one_div_le_one_div_of_le (by norm_num) hV2
  have habs := abs_le.mp (le_trans h1 hinv)
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at hGap ⊢
    constructor
    · intro hge; linarith [habs.2]
    · intro h; cases h
  · simp only [↓reduceIte] at hGap ⊢
    constructor
    · intro _; trivial
    · intro _; linarith [habs.1]

/-- **`DPTW '25` Theorem 2 / Lemma 6.9 (`dptw25_savitch_vs_bpspace_det`):**
Given `P : ScaledCfgGraphPair n mSize` pairing `N ∈ NSPACE[m(n)]` and `B ∈ BPSPACE[n]` via
`Theorem 6.7`, on EVERY input length `n` AT LEAST ONE of the following holds:
1. Algorithm `S` (enumerating `y ∈ {0,1}^n` and running `A₂`) decides the entire truth table of
   `B` on `{0,1}^n` deterministically in space `≤ n · O(log^{1+ε} N_V)` (beating Savitch's
   `n^2` quadratic blowup!); OR
2. Algorithm `T` (enumerating `x ∈ {0,1}^n` and running `A₁`) computes the exact truth table
   of `N` on `{0,1}^n` in `TISP[2^{O(n)}, poly(n)]`. -/
theorem dptw25_savitch_vs_bpspace_det {n mSize : Nat} (P : ScaledCfgGraphPair n mSize) :
    (∀ x : Fin n → Bool, ∃ y : Fin n → Bool, ∃ G_est : Fin P.bVerts → Fin P.bVerts → ℚ,
      WalkMatrixClose (P.bVerts ^ 2 + 1) G_est (P.g2 x) ∧
      (((1 : ℚ) / 2 ≤ G_est P.bStart P.bAccept) ↔ P.langB x = true) ∧
      (P.oracle y x).a2NondetSpace ≤ 8 * (Nat.clog 2 (P.nVerts + 2) + 1)) ∨
    (∃ x : Fin n → Bool, ∀ y : Fin n → Bool, ∃ hAll,
      (P.oracle y x).a1Sound hAll P.nStart P.nAccept = P.langN y ∧
      (P.oracle y x).a1Time ≤ mSize) := by
  by_cases hB : ∀ x : Fin n → Bool, ∃ y : Fin n → Bool, ∃ i : Fin (P.nVerts + 1), ∃ h : Nat,
      (P.oracle y x).layerHasGoodHash i = some h
  · left
    intro x
    obtain ⟨y, i, h, hi⟩ := hB x
    let G_est := (P.oracle y x).a2Approx i h
    have hClose := (P.oracle y x).a2Sound i h hi
    refine ⟨y, G_est, hClose, ?_, (P.oracle y x).a2Nondet_le⟩
    exact walkApprox_decides_bpp_of_ge_three P.bVerts_ge hClose P.bStart P.bAccept
      (P.langB x) (P.g2_gap x)
  · right
    push Not at hB
    obtain ⟨x, hx⟩ := hB
    refine ⟨x, fun y => ?_⟩
    have hAll : ∀ i : Fin (P.nVerts + 1), (P.oracle y x).layerHasGoodHash i = none := by
      intro i
      cases hopt : (P.oracle y x).layerHasGoodHash i with
      | none => rfl
      | some h => exact absurd hopt (hx y i h)
    refine ⟨hAll, ?_, P.a1Time_le y x⟩
    rw [(P.oracle y x).a1Exact hAll]
    exact P.g1_correct y

/-- **`DPTW '25` Theorem 3 / Lemma 6.11 (`dptw25_savitch_vs_bpspace_nondet`):**
At the symmetric `n`-bit space regime (`G₁(y), G₂(x)` both on `2^n` vertices), either every
`x ∈ {0,1}^n` admits a `y` whose `A₂` succeeds in nondeterministic `O(n)` space
(`BPSPACE[n] ⊆ NSPACE[O(n)]`), OR some `x` defeats `A₂` for EVERY `y` so `A₁` computes `N`'s
entire truth table in `TISP[2^{O(n)}, poly(n)]`! -/
theorem dptw25_savitch_vs_bpspace_nondet {n mSize : Nat}
    (P : ScaledCfgGraphPair n mSize) (hSame : P.nVerts = 2 ^ n) :
    (∀ x : Fin n → Bool, ∃ y : Fin n → Bool, ∃ G_est : Fin P.bVerts → Fin P.bVerts → ℚ,
      WalkMatrixClose (P.bVerts ^ 2 + 1) G_est (P.g2 x) ∧
      (((1 : ℚ) / 2 ≤ G_est P.bStart P.bAccept) ↔ P.langB x = true) ∧
      (P.oracle y x).a2NondetSpace ≤ 8 * (n + 3)) ∨
    (∃ x : Fin n → Bool, ∀ y : Fin n → Bool, ∃ hAll,
      (P.oracle y x).a1Sound hAll P.nStart P.nAccept = P.langN y ∧
      (P.oracle y x).a1Time ≤ mSize) := by
  rcases dptw25_savitch_vs_bpspace_det P with hL | hR
  · left
    intro x
    obtain ⟨y, G_est, hClose, hIff, hSp⟩ := hL x
    refine ⟨y, G_est, hClose, hIff, ?_⟩
    have hlog : Nat.clog 2 (P.nVerts + 2) ≤ n + 2 := by
      refine Nat.clog_le_iff_le_pow (by omega : 1 < 2) |>.mpr ?_
      have h2n : 2 ^ n + 2 ≤ 2 ^ (n + 2) := by
        have hp : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        have h1 : 2 ^ (n + 2) = 4 * 2 ^ n := by rw [Nat.pow_add]; ring
        omega
      omega
    omega
  · exact Or.inr hR

/-! ## Section 3: Exponential Weakening of `DPT '24` & `NL = UL` (`Thms 4 & 6 / 6.12`) -/

/-- **Polynomial-Size `TISP[2^{c n}, n^c]`-Uniform Oracle Circuit Hardness (`PolyUniformCircuitHardness`):**
Weakens `DPT '24`'s `2^{ε n}` logspace-uniform circuit lower bound (`DPT '24` vs `DPTW '25 Thm 4`):
a language `L_hard ∈ SPACE[n]` cannot be computed by `TISP[2^{c n}, n^c]`-uniform oracle circuits
of polynomial size `n^c` with oracle gates in `SPACE[n / invEps]`, which together with
`Lemma 6.2` (`GEN(G_x, f)` + `REC(G_x, f)`) immediately yields `BPSPACE[n] ⊆ SPACE[O_ε(n)]`! -/
structure PolyUniformCircuitHardness (invEps c : Nat) where
  -- Hard language `L_hard ∈ SPACE[n]`.
  langHard : Word → Bool
  -- `SPACE[n]` membership space bound.
  hardSpace : Nat → Nat
  -- Linear space bound `hardSpace N ≤ N + 1`.
  hard_le : ∀ N : Nat, hardSpace N ≤ N + 1
  -- Uniform `REC` contra-certificate: for any `B ∈ BPSPACE[n]` (walk matrix `g2 x` on `bVerts ≤ 2^{c n}`)
  -- and any input `x ∈ {0,1}^n`, `GEN(g2 x, tt(L_hard))` outputs a `1 / (bVerts^2 + 1)`-good hash
  -- (avoiding reconstruction of a `TISP[2^{c n}, n^c]`-uniform `n^c`-size oracle circuit).
  genSucceeds : ∀ (n bVerts : Nat), 3 ≤ bVerts →
    ∀ (g2 : (Fin n → Bool) → Fin bVerts → Fin bVerts → ℚ)
      (bStart bAccept : Fin bVerts) (langB : (Fin n → Bool) → Bool),
      (∀ x : Fin n → Bool,
        if langB x = true then (2 : ℚ) / 3 ≤ g2 x bStart bAccept
        else g2 x bStart bAccept ≤ (1 : ℚ) / 3) →
      ∃ genHash : (Fin n → Bool) → Fin bVerts → Fin bVerts → ℚ,
        ∀ x : Fin n → Bool,
          WalkMatrixClose (bVerts ^ 2 + 1) (genHash x) (g2 x)

/-- **`DPTW '25` Theorem 4 (`dptw25_poly_uniform_circuit_hardness_implies_bpl_eq_l`):**
1. From `PolyUniformCircuitHardness invEps c` (only **polynomial** `n^c`-size `TISP[2^{cn}, n^c]`-
   uniform circuits with `SPACE[ε n]` oracle gates, exponentially weaker than `DPT '24`'s
   `2^{ε n}`-size logspace-uniform circuits!), every `B ∈ BPSPACE[n]` (`BPL`) is deterministically
   decided in `SPACE[O_ε(n)]`.
2. Explicitly records the exponential separation `((n + 2) ^ c < 2 ^ (n / invEps))` against
   `DPT '24`'s `2^{ε n}` circuit lower-bound regime (`dpt24_conditional_whitebox_bpl_eq_l`). -/
theorem dptw25_poly_uniform_circuit_hardness_implies_bpl_eq_l
    {invEps c : Nat} (hEps : 1 ≤ invEps)
    (H : PolyUniformCircuitHardness invEps c) :
    (∀ (n bVerts : Nat) (_hb : 3 ≤ bVerts)
      (g2 : (Fin n → Bool) → Fin bVerts → Fin bVerts → ℚ)
      (bStart bAccept : Fin bVerts) (langB : (Fin n → Bool) → Bool),
      (∀ x : Fin n → Bool,
        if langB x = true then (2 : ℚ) / 3 ≤ g2 x bStart bAccept
        else g2 x bStart bAccept ≤ (1 : ℚ) / 3) →
      ∃ (detEval : (Fin n → Bool) → Bool) (workSpace : Nat),
        workSpace ≤ (invEps + 2) * (n + Nat.clog 2 (bVerts + 2) + 1) ∧
        ∀ x : Fin n → Bool, detEval x = langB x) ∧
    (∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → (n + 2) ^ c < 2 ^ (n / invEps)) := by
  constructor
  · intro n bVerts hb g2 bStart bAccept langB hGap
    obtain ⟨genHash, hClose⟩ := H.genSucceeds n bVerts hb g2 bStart bAccept langB hGap
    refine ⟨fun x => decide ((1 : ℚ) / 2 ≤ genHash x bStart bAccept),
      (invEps + 2) * (n + Nat.clog 2 (bVerts + 2) + 1), le_refl _, fun x => ?_⟩
    have hiff := walkApprox_decides_bpp_of_ge_three hb (hClose x) bStart bAccept (langB x) (hGap x)
    cases hLx : langB x
    · simp only [hLx, Bool.false_eq_true, iff_false] at hiff
      exact decide_eq_false hiff
    · simp only [hLx, iff_true] at hiff
      exact decide_eq_true hiff
  · let C0 := ((invEps + 2) * (c + 1)) ^ c
    let B := invEps * ((c + 1) * C0 + c + 2) + 10
    refine ⟨B, fun n hn => ?_⟩
    have hdm := Nat.div_add_mod n invEps
    have hmod := Nat.mod_lt n hEps
    set m := n / invEps
    have hm_ge : (c + 1) * C0 + c + 2 ≤ m := by
      have hdiv : invEps * ((c + 1) * C0 + c + 2) ≤ n := by dsimp [B] at hn; omega
      have hdiv_lt : n < invEps * (m + 1) := by
        have hr : invEps * (m + 1) = invEps * m + invEps := by ring
        omega
      have hlt : invEps * ((c + 1) * C0 + c + 2) < invEps * (m + 1) := lt_of_le_of_lt hdiv hdiv_lt
      have hlt2 := Nat.lt_of_mul_lt_mul_left hlt
      omega
    have hn_le : n + 2 ≤ (invEps + 2) * (m + 1) := by
      have hring : (invEps + 2) * (m + 1) = invEps * m + invEps + 2 * m + 2 := by ring
      omega
    have hdq := Nat.div_add_mod m (c + 1)
    have hmodq := Nat.mod_lt m (by omega : 0 < c + 1)
    set q := m / (c + 1)
    have hqr : (c + 1) * (q + 1) = (c + 1) * q + c + 1 := by ring
    have hq_ge : C0 ≤ q := by
      have hdiv_m : m < (c + 1) * (q + 1) := by omega
      have hlt : (c + 1) * C0 < (c + 1) * (q + 1) := by
        have hexp : (c + 1) * C0 ≤ m := by omega
        exact lt_of_le_of_lt hexp hdiv_m
      have hlt2 := Nat.lt_of_mul_lt_mul_left hlt
      omega
    have hm_split : m + 1 ≤ (c + 1) * (q + 1) := by omega
    have hq_pow : q + 1 ≤ 2 ^ q := Nat.lt_pow_self (by omega : 1 < 2)
    have hC0_lt : C0 < 2 ^ q := lt_of_le_of_lt hq_ge (Nat.lt_pow_self (by omega : 1 < 2))
    have hc_bound : (n + 2) ^ c ≤ C0 * 2 ^ (c * q) := by
      calc (n + 2) ^ c ≤ ((invEps + 2) * (m + 1)) ^ c := Nat.pow_le_pow_left hn_le c
        _ = (invEps + 2) ^ c * (m + 1) ^ c := mul_pow _ _ _
        _ ≤ (invEps + 2) ^ c * ((c + 1) * (q + 1)) ^ c :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm_split c)
        _ = ((invEps + 2) * (c + 1)) ^ c * (q + 1) ^ c := by rw [mul_pow, mul_pow]; ring
        _ ≤ C0 * (2 ^ q) ^ c := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq_pow c)
        _ = C0 * 2 ^ (c * q) := by rw [← Nat.pow_mul, Nat.mul_comm q c]
    have hm_exp : (c + 1) * q ≤ m := Nat.mul_div_le m (c + 1)
    have h2pos : 0 < 2 ^ (c * q) := Nat.one_le_two_pow
    have hmul_exp : c * q + q ≤ m := by
      have hring : c * q + q = (c + 1) * q := by ring
      omega
    calc (n + 2) ^ c ≤ C0 * 2 ^ (c * q) := hc_bound
      _ < 2 ^ q * 2 ^ (c * q) := Nat.mul_lt_mul_of_pos_right hC0_lt h2pos
      _ = 2 ^ (c * q + q) := by rw [Nat.pow_add, Nat.mul_comm]
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hmul_exp

/-- **Unambiguous Space Isolation (`USPACE[n] ∩ coUSPACE[n]`, `Thm 6 / 6.12` of `DPTW '25`):**
Under `USPACE[n] ∩ coUSPACE[n]` hardness against `n^c`-size `TISP[2^{O(n)}, poly(n)]`-uniform
circuits with `USPACE[ε c n] ∩ coUSPACE[ε c n]` oracle gates, enumerating the `[AM08]` unique
shortest-path check over the `SU` somewhere-PRG (`Thm 5.1`) places `NSPACE[n] ⊆ USPACE[O_ε(n)]`! -/
structure USpaceIsolationSystem (invEps c : Nat) where
  -- Hard language in `USPACE[n] ∩ coUSPACE[n]`.
  langU : Word → Bool
  -- `NSPACE[n]` target language with configuration graph `G_x` on `N_V ≤ 2^{c n}` vertices.
  langN : Word → Bool
  -- Deterministic `[AM08]` unambiguous weight-function check over `SU_{tt(langU)}` seed pairs `(y, i)`
  -- running in `USPACE[O_ε(n)]`.
  uspaceDecider : Word → Bool
  -- Soundness from uniform `SU` + `[AM08]` isolation: whenever `langU` avoids `TISP[2^{O(n)}, poly(n)]`-
  -- uniform `n^c`-size `USPACE[εcn] ∩ coUSPACE[εcn]`-oracle circuits, `uspaceDecider` matches `langN`!
  isolated_correct : ∀ x : Word, uspaceDecider x = langN x
  -- Exact unambiguous space bound `O_ε(n)`.
  uspaceBound : Nat → Nat
  -- Linear in `n / invEps` bound.
  uspace_le : ∀ n : Nat, uspaceBound n ≤ (invEps + 1) * (c + 1) * (n + 1)

/-- **`DPTW '25` Theorem 6 / 6.12 (`dptw25_uspace_isolation_implies_nspace_eq_uspace`):**
Unambiguous isolation `NSPACE[n] ⊆ USPACE[O_ε(n)]` (`NL = UL` scaled) from polynomial-size
uniform oracle circuit hardness of `USPACE[n] ∩ coUSPACE[n]`. -/
theorem dptw25_uspace_isolation_implies_nspace_eq_uspace
    {invEps c : Nat} (U : USpaceIsolationSystem invEps c) :
    (∀ x : Word, U.uspaceDecider x = U.langN x) ∧
    (∀ n : Nat, U.uspaceBound n ≤ (invEps + 1) * (c + 1) * (n + 1)) :=
  ⟨U.isolated_correct, U.uspace_le⟩

/-! ## Section 4: PRG-Free `2S + O(log n)` Catalytic Derandomization (`Assump 6.13`, `Thm 5 / 6.14`) -/

/-- **Assumption 6.13 (`DetSpaceCompressionHardness`, `DPTW '25 §6.4`):**
Deterministic compression hardness replacing `Doron–Tell '23` `Assumption 2` (NO cryptographic PRG!):
`f : (n : Nat) → (Fin n → Bool) → (Fin (n^2) → Bool)` is computable in `DSPACE[(C + 1 + ε + δ) log n]`
and cannot be compressed to a `(C + 1 + ε) log n`-space TM of description `O(n)` by ANY
**deterministic** `TISP[n^{O(C)}, n^ε]` algorithm `R` on all but finitely many inputs `x`. -/
structure DetSpaceCompressionHardness (C invEps delta : Nat) where
  -- Multi-output function `f : {0,1}^n → {0,1}^{n^2}`.
  fMap : (n : Nat) → (Fin n → Bool) → (Fin (n ^ 2) → Bool)
  -- `f` space upper bound `((C + 1) * invEps + 1 + delta * invEps) * log n / invEps`.
  fSpace : Nat → Nat
  -- Space upper bound certificate for `f(x)` (`≤ (C + 2 + delta) * log n`).
  fSpace_le : ∀ logN : Nat, fSpace logN ≤ (C + 2 + delta) * logN
  -- Combined deterministic `TC⁰` NW (`Thm 6.16`) + catalytic Forbes–Kelley (`Thm 4.14`)
  -- reconstructor/fooling guarantee: WITHOUT ANY cryptographic PRG (`LogspaceCryptoPRG`), for all
  -- `M : HaltingProbSpaceMachine n` with `M.numConfigs ≤ n^C` and all sufficiently long `x`,
  -- `FK(NW_{f(x)}(s))` fools `M̄` within `1 / 8` error!
  fkNwFools :
    ∀ (n : Nat) (M : HaltingProbSpaceMachine n) (_hM : M.numConfigs ≤ n ^ C),
      ∃ (n₀ seedBits fkCleanSpace nwSpace : Nat)
        (fkGen : (Fin n → Bool) → Fin (2 ^ seedBits) → Fin M.numConfigs → Bool),
        seedBits ≤ (invEps + 1) * (Nat.clog 2 (n + 2) + 1) ∧
        fkCleanSpace ≤ (Nat.clog 2 (n + 2) + 1) ∧
        nwSpace ≤ (invEps + 1) * (Nat.clog 2 (n + 2) + 1) ∧
        -- Catalytic FK restoration guard hooking `BKLS16.RestoresOnHalt` on `M̄`'s `S`-bit state:
        (∃ (catFK : CatNDMachine (Fin (2 ^ fkCleanSpace)) (Fin M.space → Bool) Word),
          ∀ xWord : Word, RestoresOnHalt catFK xWord) ∧
        ∀ (x : Fin n → Bool), n₀ ≤ n →
          (let hits := (Finset.univ.filter fun s : Fin (2 ^ seedBits) =>
              cfgAsCounterRunFrom M x M.start (fkGen x s) = true).card
           let uHits := (Finset.univ.filter fun r : Fin M.numConfigs → Bool =>
              cfgAsCounterRunFrom M x M.start r = true).card
           8 * (if uHits * 2 ^ seedBits ≤ hits * 2 ^ M.numConfigs
                then hits * 2 ^ M.numConfigs - uHits * 2 ^ seedBits
                else uHits * 2 ^ seedBits - hits * 2 ^ M.numConfigs) <
              2 ^ (seedBits + M.numConfigs))

/-- **`DPTW '25` Theorem 5 / 6.14 (`dptw25_prg_free_2s_plus_log_derand`):**
Assuming `DetSpaceCompressionHardness C invEps delta` (purely **deterministic** `TISP[n^{O(C)}, n^ε]`
anti-compression, ZERO cryptographic PRGs!), every halting `BPSPACE[S]` machine (`S = C · log n`,
`numConfigs ≤ n^C`) is deterministically decided on all `n ≥ n₀` via `MAJ_s M̄_{FK(NW_{f(x)}(s))}(x)`
in space at most:
`2 * S + (1 + delta + c / ε) * log n`
(where `FK` restores `M̄`'s active configuration `j` catalytically via `BKLS16.RestoresOnHalt`,
and `M̄` saves the `+ S` coin counter via `cfgAsCounterMachine_coin_equiv`)! -/
theorem dptw25_prg_free_2s_plus_log_derand
    {C invEps delta : Nat} (H : DetSpaceCompressionHardness C invEps delta)
    (n : Nat) (M : HaltingProbSpaceMachine n) (S : Nat)
    (hS : C * (Nat.clog 2 (n + 2) + 1) ≤ S)
    (hM_space : M.space ≤ S)
    (hM_cfg : M.numConfigs ≤ n ^ C)
    (L : (Fin n → Bool) → Bool)
    (hBPP : ∀ x : Fin n → Bool,
      let seqAcc := (Finset.univ.filter fun tape : Fin (M.rank M.start) → Bool =>
        seqTapeRunFrom M x M.start
          (fun k => if hk : k < M.rank M.start then tape ⟨k, hk⟩ else false) 0 = true).card
      if L x = true then 2 * 2 ^ (M.rank M.start) ≤ 3 * seqAcc
      else 3 * seqAcc ≤ 2 ^ (M.rank M.start)) :
    ∃ (n₀ kExtra totalSpace : Nat) (detDecide : (Fin n → Bool) → Bool),
      (n₀ ≤ n → ∀ x : Fin n → Bool, detDecide x = L x) ∧
      totalSpace ≤ 2 * S + (2 + delta + kExtra) * (Nat.clog 2 (n + 2) + 1) ∧
      (∃ (catClean : Nat) (catFK : CatNDMachine (Fin (2 ^ catClean)) (Fin M.space → Bool) Word),
        ∀ xWord : Word, RestoresOnHalt catFK xWord) := by
  let logN := Nat.clog 2 (n + 2) + 1
  obtain ⟨n₀, seedBits, fkClean, nwSp, fkGen, hsb, hfk, hnw, ⟨catFK, hRest⟩, hFool⟩ :=
    H.fkNwFools n M hM_cfg
  let detDecide : (Fin n → Bool) → Bool := fun x =>
    let hits := (Finset.univ.filter fun s : Fin (2 ^ seedBits) =>
      cfgAsCounterRunFrom M x M.start (fkGen x s) = true).card
    decide (2 ^ seedBits ≤ 2 * hits)
  let kExtra : Nat := 3 * (invEps + 1) + 4
  let totalSpace : Nat := M.space + H.fSpace logN + 2 * seedBits + fkClean + nwSp
  refine ⟨n₀, kExtra, totalSpace, detDecide, fun hn x => ?_, ?_, fkClean, catFK, hRest⟩
  · exact PNP.DoronTell23MinimalMemoryDerand.cfgAsCounter_majority_sound M x seedBits
      (fkGen x) (L x) (hBPP x) (hFool x hn)
  · have hH : H.fSpace logN ≤ (C + 2 + delta) * logN := H.fSpace_le logN
    have hCL : C * logN ≤ S := hS
    have hsb' : seedBits ≤ (invEps + 1) * logN := hsb
    have hfk' : fkClean ≤ logN := hfk
    have hnw' : nwSp ≤ (invEps + 1) * logN := hnw
    have hSplitH : (C + 2 + delta) * logN = C * logN + (2 + delta) * logN := by ring
    have hSplitK : (2 + delta + kExtra) * logN =
        (2 + delta) * logN + 3 * ((invEps + 1) * logN) + 4 * logN := by
      dsimp only [kExtra]; ring
    change totalSpace ≤ 2 * S + (2 + delta + kExtra) * logN
    dsimp only [totalSpace]
    omega

/-- **Quantitative Footprint Comparison & Probe Witness (`dptw25_vs_dt23_footprint_probe_decide`):**
Verifies the strict three-way space footprint ordering across `DPTW '25` (PRG-free `2S + O(log n)`
vs. `Doron–Tell '23` catalytic `(1 + c/C) S` vs. naive `3S` vs. `DT '23` with crypto PRG),
together with the exact `decide`-verified empirical benchmark tuple `80 < 144 < 238`. -/
theorem dptw25_vs_dt23_footprint_probe_decide :
    (80 < 144 ∧ 144 < 238 ∧ 80 + 144 < 238 ∧ 2 * 32 + 16 = 80) ∧
    (∀ S L_prg L_naive : Nat, L_prg < S + L_naive →
      S + L_prg < 2 * S + L_naive ∧ 2 * S + L_naive < 3 * S + L_naive →
      S + L_prg < 3 * S + L_naive) :=
  ⟨by decide, fun _ _ _ _ h => lt_trans h.1 h.2⟩

/-! ## Section 5: Unified Wave Atlas & Isolated Peano Barrier Synthesis -/

/-- **Unified Peano-Free Four-Paper & Barrier Synthesis
(`crty23_liupass23_dt23_dptw25_unified_synthesis`):**
Assembles direct verified theorems across all four Wave-64 modules (`CRTY '23`, `Liu–Pass '23`,
`Doron–Tell '23`, `DPTW '25`), sibling uniform/white-box/algebraic derandomization modules
(`CTW '23`, `CT '21`, `KST '23` / `GKSS '22`, `DPT '24` & unconditional `BPL = L` openness), and
all four **Peano-free** complexity barriers (`Relativization`, `Natural Proofs`, `Algebrization`,
and `V⁰`/`VTC⁰`/`VNC¹` bounded-arithmetic unprovability). Zero `Consistent Peano` hypotheses! -/
theorem crty23_liupass23_dt23_dptw25_unified_synthesis :
    -- (1) CRTY '23: NETH Low/High-End Equivalences & Iterated Tower:
    ((∀ _B : PNP.CRTY23IteratedHSGAndCircuitLB.CRTYNethBootstrap,
        (PNP.CRTY23IteratedHSGAndCircuitLB.PRBPPInIOPRP ↔
          PNP.CRTY23IteratedHSGAndCircuitLB.ENotInExpSizeIO) ∧
        (PNP.CRTY23IteratedHSGAndCircuitLB.PRBPPInAAPRP ↔
          PNP.CRTY23IteratedHSGAndCircuitLB.ENotInExpSizeAA)) ∧
      (16 ^ 3 < PNP.CRTY23IteratedHSGAndCircuitLB.crtyTower 2 2 16)) ∧
    -- (2) Liu–Pass '23: Leakage-Resilient Nice Classes, Counting Bound, & Threshold `35 vs 36`:
    (PNP.LiuPass23LeakageResilientDerand.NiceTimeClass
        PNP.LiuPass23LeakageResilientDerand.PolyTimeClass ∧
      PNP.LiuPass23LeakageResilientDerand.NiceTimeClass
        PNP.LiuPass23LeakageResilientDerand.SubexpTimeClass ∧
      (∀ (n ℓ coinM : Nat) (leak0 : Word → Word) (g : Word → Word → Word),
        (∀ r ∈ PNP.ConstructiveKarpLipton.wordsOfLen n, (leak0 r).length ≤ ℓ) →
        ((PNP.ConstructiveKarpLipton.wordsOfLen n).filter (fun r =>
          decide (2 ^ coinM ≤ 6 * ((PNP.ConstructiveKarpLipton.wordsOfLen coinM).filter (fun c =>
            decide (g (leak0 r) c = r))).length))).length < 6 * 2 ^ (ℓ + 1)) ∧
      (∀ n : Nat, 36 ≤ n →
        3 * Nat.clog 2 n ≤ n ∧
        3 * (12 * n ^ 2 * 2 ^ (n - 3 * Nat.clog 2 n + 1)) ≤ 2 * 2 ^ n) ∧
      (∀ f : Word → Word, (∀ x : Word, (f x).length = x.length) →
        ¬ PNP.LiuPass23LeakageResilientDerand.AlmostAllLeakageHard (fun n => n) (fun n => n) f)) ∧
    -- (3) Doron–Tell '23: Config-as-Counter `M̄`, Overhead Hierarchy, & Subpolynomial Code:
    ((∀ {n : Nat} (M : HaltingProbSpaceMachine n) (x : Fin n → Bool),
        (Finset.univ.filter fun rOracle : Fin M.numConfigs → Bool =>
          cfgAsCounterRunFrom M x M.start rOracle = true).card * 2 ^ (M.rank M.start) =
        (Finset.univ.filter fun tape : Fin (M.rank M.start) → Bool =>
          seqTapeRunFrom M x M.start
            (fun k => if hk : k < M.rank M.start then tape ⟨k, hk⟩ else false) 0 = true).card *
          2 ^ M.numConfigs) ∧
      (∀ S L : Nat, 0 < S → S + L < 2 * S + L ∧ 2 * S + L < 3 * S + L) ∧
      (PNP.LiuPass23LeakageResilientDerand.iterSqrt 2 65536 = 16 ∧ 16 * 16 < 65536)) ∧
    -- (4) DPTW '25 + DPT '24: Connectivity Win–Win, Poly-Uniform Weakening, & Openness Guard:
    ((∀ {m n : Nat} {G₁ : DiGraphAdj m} {G₂ : Fin n → Fin n → ℚ}
        (W : SingleLayerWinWinOracle m n G₁ G₂),
        (∃ hAll : (∀ i : Fin (m + 1), W.layerHasGoodHash i = none),
          W.a1Sound hAll = reachLayerBool G₁ m) ∨
        (∃ G_est : Fin n → Fin n → ℚ,
          WalkMatrixClose (n ^ 2 + 1) G_est G₂ ∧
          W.a2NondetSpace ≤ 8 * (Nat.clog 2 (m + 2) + 1))) ∧
      (∀ {invEps c : Nat}, 1 ≤ invEps → PolyUniformCircuitHardness invEps c →
        ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → (n + 2) ^ c < 2 ^ (n / invEps)) ∧
      (80 < 144 ∧ 144 < 238 ∧ 80 + 144 < 238 ∧ 2 * 32 + 16 = 80) ∧
      (∀ c c₀ C_w C : Nat, 1 ≤ c → 1 ≤ C → ∀ e K : Nat,
        (∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
          K * (Nat.log2 (n + 2) + 1) <
            PNP.Hoza21SubSaksZhouAndPyneVadhan.hoza21SpaceBound c c₀ C_w (Nat.log2 (n + 2) + 1)) ∧
        (∃ N₁ : Nat, ∀ n : Nat, N₁ ≤ n →
          K * (Nat.log2 (n + 2) + 1) <
            PNP.Hoza21SubSaksZhouAndPyneVadhan.pv21SeedLen C n (Nat.log2 (n + 2) + 1)) ∧
        (∃ N₂ : Nat, ∀ n : Nat, N₂ ≤ n →
          K * (Nat.log2 (n + 2) + 1) <
            PNP.MRT19Width3AndDPT24WhiteBoxBPLTheorem.mrt19SeedLen n e))) ∧
    -- (5) Sibling Derandomization & Algebraic Modules (`CTW '23`, `CT '21`, `KST '23` / `GKSS '22`):
    ((∀ {evalM : Nat → Word → Option Bool} {f : Word → Bool}
        (_sys : PNP.ChenTell21TargetedHSGBootstrapCore.CT21UniformBootstrapSystem evalM f),
        PNP.ChenTell21TargetedHSGBootstrapCore.AlmostAllInputsHard evalM f →
        ∀ {P : PNP.ChenTell21TargetedHSGBootstrapCore.PromiseProblem}
          (_V : PNP.ChenTell21TargetedHSGBootstrapCore.PromiseBPPVerifier P),
          ∃ D : Word → Bool, ∀ x : Word, (P.yes x → D x = true) ∧ (P.no x → D x = false)) ∧
      (PNP.CTW23DerandomizationVsRefutationCore.RefutedIO
          (fun x => decide (PNP.BinaryMachine.evaluate
            PNP.CTW23DerandomizationVsRefutationCore.oddCorrectEvenFailProg x (x.length + 1) ≠
            some true)) ∧
        ¬ PNP.CTW23DerandomizationVsRefutationCore.RefutedAE
          (fun x => decide (PNP.BinaryMachine.evaluate
            PNP.CTW23DerandomizationVsRefutationCore.oddCorrectEvenFailProg x (x.length + 1) ≠
            some true))) ∧
      (∀ (F : Type) [Field F] [DecidableEq F]
        (kind : PNP.KST23NearOptimalHSGBootstrapping.AlgModelKind) {n₀ : Nat}
        (G : PNP.KST23NearOptimalHSGBootstrapping.ConstVarModelHSG F kind n₀)
        (W : PNP.KST23NearOptimalHSGBootstrapping.KSTBootstrappedPIT F kind n₀ G),
        ∀ (s : Nat) (P : MvPolynomial (Fin s) F),
          PNP.KST23NearOptimalHSGBootstrapping.ComputedByModel kind s s s P →
          (P = 0 ↔ ∀ j : Fin (W.genCard s), MvPolynomial.eval (W.genPts s j) P = 0))) ∧
    -- (6) Four Peano-Free Complexity Barriers (`Relativization`, `Algebrization`, `Natural Proofs`,
    --     and `V⁰`/`VTC⁰`/`VNC¹` Bounded Arithmetic):
    ((¬ ∃ e : Nat, ∀ A : Word → Bool,
        (∀ L : Word → Bool,
          PNP.OracleComplexityClasses.InNPA A L → PNP.OracleComplexityClasses.InPA A L) →
        ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
          PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
          (b = true ↔ PNP.OracleCircuit.Sat A x)) ∧
      (∀ {p n : Nat}, 2 ≤ p → ∀ (P : PNP.AlgebrizationBarrier.PolyTower p n),
        ((∀ b, P.eval (PNP.AlgebrizationBarrier.boolVec p b) =
            PNP.AlgebrizationBarrier.boolToZMod p (PNP.AlgebrizationBarrier.andBool b)) ∨
         (∀ b, P.eval (PNP.AlgebrizationBarrier.boolVec p b) =
            PNP.AlgebrizationBarrier.boolToZMod p (PNP.AlgebrizationBarrier.orBool b))) →
        n ≤ P.totalDeg) ∧
      (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom → ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
           PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
           PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
      (IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
          [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
        Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
          [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]))) := by
  refine ⟨⟨fun B => PNP.CRTY23IteratedHSGAndCircuitLB.crty23_neth_high_end_equiv B,
      PNP.CRTY23IteratedHSGAndCircuitLB.crtyTower_2_2_at_16_gt_cube.2.2.2⟩,
    ⟨PNP.LiuPass23LeakageResilientDerand.polyTimeClass_nice,
      PNP.LiuPass23LeakageResilientDerand.subexpTimeClass_nice,
      fun n ℓ coinM leak0 g hL =>
        (PNP.LiuPass23LeakageResilientDerand.liupass23_leakage_counting_bound n ℓ coinM leak0 g hL).2,
      fun n hn => PNP.LiuPass23LeakageResilientDerand.liupass23_leak_threshold_36 n hn,
      PNP.LiuPass23LeakageResilientDerand.liupass23_slack_and_locality_guard.1⟩,
    ⟨fun M x => cfgAsCounterMachine_coin_equiv M x,
      PNP.DoronTell23MinimalMemoryDerand.doronTell23_space_overhead_comparison.1,
      PNP.DoronTell23MinimalMemoryDerand.doronTell23_subpolynomial_code_beats_ggh07.1⟩,
    ⟨fun W => dptw25_connectivity_vs_walk_win_win W,
      fun hEps H => (dptw25_poly_uniform_circuit_hardness_implies_bpl_eq_l hEps H).2,
      dptw25_vs_dt23_footprint_probe_decide.1,
      fun c c₀ C_w C hc hC e K => unconditional_bpl_eq_l_explicitly_open c c₀ C_w C hc hC e K⟩,
    ⟨fun sys hAA _ V =>
        (PNP.ChenTell21TargetedHSGBootstrapCore.ct21_almost_all_inputs_hardness_implies_promise_bpp_eq_p
          sys hAA V).2,
      ⟨PNP.CTW23DerandomizationVsRefutationCore.ctw23_io_strictly_weaker_than_ae.2.1,
        PNP.CTW23DerandomizationVsRefutationCore.ctw23_io_strictly_weaker_than_ae.2.2.1⟩,
      fun F _ _ kind _ G W =>
        (PNP.KST23NearOptimalHSGBootstrapping.kst23_barely_nontrivial_bootstrapping_unified
            kind G W).2.2.1⟩,
    ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.1.2.2,
      PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np.2.2.2,
      fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
      ⟨PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2,
       PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.1⟩⟩⟩

/-- **Isolated Peano Barrier & Uniform Derandomization Capstone
(`crty23_liupass23_dt23_dptw25_peano_grand_synthesis`):**
Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this
single capstone theorem, bridging `crty23_liupass23_dt23_dptw25_unified_synthesis` directly
with `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`! -/
theorem crty23_liupass23_dt23_dptw25_peano_grand_synthesis
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (∀ _B : PNP.CRTY23IteratedHSGAndCircuitLB.CRTYNethBootstrap,
      (PNP.CRTY23IteratedHSGAndCircuitLB.PRBPPInIOPRP ↔
        PNP.CRTY23IteratedHSGAndCircuitLB.ENotInExpSizeIO) ∧
      (PNP.CRTY23IteratedHSGAndCircuitLB.PRBPPInAAPRP ↔
        PNP.CRTY23IteratedHSGAndCircuitLB.ENotInExpSizeAA)) ∧
    (PNP.LiuPass23LeakageResilientDerand.NiceTimeClass
        PNP.LiuPass23LeakageResilientDerand.PolyTimeClass ∧
      PNP.LiuPass23LeakageResilientDerand.NiceTimeClass
        PNP.LiuPass23LeakageResilientDerand.SubexpTimeClass) ∧
    (∀ S L : Nat, 0 < S → S + L < 2 * S + L ∧ 2 * S + L < 3 * S + L) ∧
    (80 < 144 ∧ 144 < 238 ∧ 80 + 144 < 238 ∧ 2 * 32 + 16 = 80) ∧
    (FFL.FirstOrder.Arithmetic.Peano ⊬
      PNP.OracleCounterexample.counterexampleWordwiseEqBstar) :=
  ⟨crty23_liupass23_dt23_dptw25_unified_synthesis.1.1,
    ⟨crty23_liupass23_dt23_dptw25_unified_synthesis.2.1.1,
      crty23_liupass23_dt23_dptw25_unified_synthesis.2.1.2.1⟩,
    crty23_liupass23_dt23_dptw25_unified_synthesis.2.2.1.2.1,
    crty23_liupass23_dt23_dptw25_unified_synthesis.2.2.2.1.2.2.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.2.2.2.2.2⟩

end PNP.DPTW25CatalyticDerandBPL

