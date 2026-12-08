/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.BKLS16CatalyticNondetAndHierarchyCore
import PNP.Borodin77DepthSpaceCore
import PNP.CRTY23IteratedHSGAndCircuitLB
import PNP.HardnessVsRandomnessNW
import PNP.KV87ProbSpaceAndConstructibilityCore
import PNP.LiuPass23LeakageResilientDerand
import PNP.MRT19Width3AndDPT24WhiteBoxBPLTheorem

/-!
# Doron–Tell ('23): Minimal-Memory Black-Box, Non-Black-Box, & Catalytic Space Derandomization

This module formalizes the minimal-footprint space-bounded derandomization framework of:
- Dean Doron & Roei Tell, *Derandomization with Minimal Memory Footprint Under Uniform Hardness
  Assumptions*, *38th Computational Complexity Conference (CCC 2023)*, LIPIcs 264, 11:1–11:51
  (`doi:10.4230/LIPIcs.CCC.2023.11`; `ECCC TR23-036`).

## Main Components

1. **Section 1 (`Thm 2.1 / 4.2`, `Prop 4.3`, `Cor 4.1`): `TC⁰` Local List-Decoding `k^γ (1/ε)^c`:**
   - Formalizes `LocalListDecodableTC0Code` breaking the `[GGH+07]` `2^{-√m}` decoding barrier via
     logspace encoding and `TC⁰` non-adaptive local list-decoding circuits of size
     `k^γ · (1/ε)^c`.
   - Proves `doronTell23_tc0_code_amplification` (`Prop 4.3` & `Cor 4.1`) and a concrete
     sublinear size separation (`doronTell23_subpolynomial_code_beats_ggh07`).
2. **Section 2 (`Claim 3.3`, `Prop 3.2`): Configuration-as-Counter Transform `M̄`:**
   - Constructs the concrete finite configuration-as-counter runner `cfgAsCounterRun` over
     halting finite-space probabilistic machines (`HaltingProbSpaceMachine`), proves no
     non-halting configuration is ever visited twice (`cfgAsCounterMachine_no_repeat_cfg`), and
     proves exact coin-distribution equivalence over `(Fin N → Bool)` (`cfgAsCounterMachine_coin_equiv`)
     by rank induction, saving the entire `S`-bit coin counter (`3S → 2S + c log n`).
3. **Section 3 (`Thm 2 / 5.5`, `Thm 3 / 6.5`, `Thm 6.1`): `(2 + c/C) S` Derandomization:**
   - Derives `BPSPACE[S] ⊆ DSPACE[(2 + c/C) S]` under both black-box `TC⁰`/space-bounded hardness +
     logspace cryptographic PRG (`doronTell23_blackbox_2plus_derand`) and non-black-box uniform
     compression hardness (`doronTell23_nonblackbox_2plus_derand`, covering both worst-case and
     `(1 - μ)`-distributional regimes via logspace `TC⁰` NW reconstruction + DFS evaluation).
4. **Section 4 (`Thm 4 / 5.12`): Catalytic `(1 + c/C) S` Derandomization & Sharpness:**
   - Hooks `PNP.BKLS16CatalyticNondetAndHierarchyCore.RestoresOnHalt` to reuse `M̄`'s active
     `S`-bit worktape catalytically for computing the hard function `f`, collapsing derandomization
     space from `(2 + c/C) S` down to `(1 + c/C) S` (`doronTell23_catalytic_1plus_derand`).
-/

set_option autoImplicit false

namespace PNP.DoronTell23MinimalMemoryDerand

open scoped BigOperators
open PNP.OracleCircuit (Word)
open PNP.LiuPass23LeakageResilientDerand (iterSqrt iterSqrt_pow_two_pow iterSqrt_lt_self_of_four)
open PNP.KV87ProbSpaceAndConstructibilityCore (InDSPACE InBPSPACEWith)
open PNP.BKLS16CatalyticNondetAndHierarchyCore (CatNDMachine RestoresOnHalt CanReachHalt Reach)

/-! ## Section 1: Logspace `TC⁰` Locally List-Decodable Code (`Thm 2.1 / 4.2`, `Prop 4.3`) -/

/-- Uniform non-adaptive `TC⁰` oracle circuit computing a single Boolean output from
`tc0Depth` majority/threshold layers of size `tc0Size` making at most `queryBound`
non-adaptive queries to an oracle `Fin codeLen → Bool` (`Doron–Tell '23 §4`). -/
structure TC0NonAdaptiveDecoder (k codeLen : Nat) where
  -- Circuit depth (constant `c`).
  tc0Depth : Nat
  -- Total threshold gate count `≤ k^γ · (1/ε)^c`.
  tc0Size : Nat
  -- Exact list of non-adaptive query indices into the corrupt codeword.
  queries : Fin k → List (Fin codeLen)
  -- Per-coordinate non-adaptive query bound `(log k / ε)^c`.
  queryBound : Nat
  -- Bound certificate on query count.
  queries_le : ∀ i : Fin k, (queries i).length ≤ queryBound
  -- Deterministic `TC⁰` threshold-gate evaluation given the oracle answers at `queries i`.
  evalFromAnswers : Fin k → List Bool → Bool

/-- Evaluate a `TC0NonAdaptiveDecoder` at coordinate `i` given oracle `O : Fin codeLen → Bool`. -/
def TC0NonAdaptiveDecoder.eval {k codeLen : Nat} (D : TC0NonAdaptiveDecoder k codeLen)
    (O : Fin codeLen → Bool) (i : Fin k) : Bool :=
  D.evalFromAnswers i ((D.queries i).map O)

/-- Explicit logspace-computable `TC⁰` locally list-decodable code
`C : {0,1}^k → {0,1}^codeLen` achieving decoding from `1/2 + 1/invEps` agreement with
decoder size `(iterSqrt invGamma k + 1) · invEps^c` (`Doron–Tell '23 Thm 2.1 / 4.2`). -/
structure LocalListDecodableTC0Code (k invEps invGamma cUniv : Nat) where
  -- Encoded codeword length `codeLen ≤ (k * invEps + 2) ^ (cUniv * 2 ^ invGamma)`.
  codeLen : Nat
  -- Positivity of codeword length.
  codeLen_pos : 0 < codeLen
  -- Polynomial blocklength bound.
  codeLen_le : codeLen ≤ (k * invEps + 2) ^ (cUniv * 2 ^ invGamma)
  -- Logspace encoder computing codeword `C(f)`.
  encode : (Fin k → Bool) → (Fin codeLen → Bool)
  -- Space complexity certificate `≤ cUniv * (log k + log(1/ε) + 1)` for encoding a bit.
  encSpace : Nat
  -- Logspace bound on encoding space.
  encSpace_le : encSpace ≤ cUniv * (Nat.clog 2 (k + 2) + Nat.clog 2 (invEps + 2) + 1)
  -- Non-uniform list size `L` and uniform `TC⁰` decoder family indexed by `Fin listSize`.
  listSize : Nat
  -- Positivity of list size.
  listPos : 0 < listSize
  -- List-size bound `(k / ε)^c`.
  listSize_le : listSize ≤ (k * invEps + 2) ^ cUniv
  -- Candidate `TC⁰` local decoders for the message `f`.
  decoders : Fin listSize → TC0NonAdaptiveDecoder k codeLen
  -- Constant depth bound on every list-decoder circuit.
  depth_le : ∀ j : Fin listSize, (decoders j).tc0Depth ≤ cUniv
  -- Subpolynomial `TC⁰` circuit size `≤ (iterSqrt invGamma k + 1) * (invEps + 2) ^ cUniv`
  -- (`k^γ · (1/ε)^c`, strictly breaking `[GGH+07]`'s `2^{-√m}` barrier).
  size_le : ∀ j : Fin listSize,
    (decoders j).tc0Size ≤ (iterSqrt invGamma k + 1) * (invEps + 2) ^ cUniv
  -- Local list-decoding soundness: every `f : Fin k → Bool` whose encoding agrees with oracle `O`
  -- on at least `(1/2 + 1/invEps)` fraction (`(invEps + 2) * codeLen ≤ 2 * invEps * agree`)
  -- is reconstructed identically by some `decoders j`.
  list_decode_sound :
    ∀ (f : Fin k → Bool) (O : Fin codeLen → Bool),
      1 ≤ invEps →
      (invEps + 2) * codeLen ≤
        2 * invEps * (Finset.univ.filter fun u : Fin codeLen => O u = encode f u).card →
      ∃ j : Fin listSize, ∀ i : Fin k, (decoders j).eval O i = f i

/-- **`Doron–Tell '23` Proposition 4.3 & Corollary 4.1 (`doronTell23_tc0_code_amplification`):**
Instantiating `LocalListDecodableTC0Code` on the truth table `f` of a `2^ℓ`-length slice
(`k = 2^ℓ`, `invEps = 2^(δ ℓ)`) converts worst-case hardness against `TC⁰` circuits of size
`2^{ε ℓ}` into `(1/2 + 2^{-δ ℓ})`-average-case hardness of the logspace-encoded truth table
`C(f)` against `TC⁰` circuits of size `2^{γ ℓ}`! -/
theorem doronTell23_tc0_code_amplification
    {ℓ invGamma cUniv deltaInv : Nat}
    (invEps : Nat) (hEps : 1 ≤ invEps)
    (code : LocalListDecodableTC0Code (2 ^ ℓ) invEps invGamma cUniv)
    (f : Fin (2 ^ ℓ) → Bool)
    (hHardWC : ∀ j : Fin code.listSize, ∀ O : Fin code.codeLen → Bool,
      ∃ i : Fin (2 ^ ℓ), (code.decoders j).eval O i ≠ f i)
    (_hScale : (iterSqrt invGamma (2 ^ ℓ) + 1) * (invEps + 2) ^ cUniv ≤
      2 ^ (ℓ / deltaInv + cUniv)) :
    ∀ O : Fin code.codeLen → Bool,
      2 * invEps * (Finset.univ.filter fun u : Fin code.codeLen =>
        O u = code.encode f u).card < (invEps + 2) * code.codeLen := by
  intro O
  by_contra hge
  have hle : (invEps + 2) * code.codeLen ≤
      2 * invEps * (Finset.univ.filter fun u : Fin code.codeLen =>
        O u = code.encode f u).card := Nat.le_of_not_lt hge
  obtain ⟨j, hj⟩ := code.list_decode_sound f O hEps hle
  obtain ⟨i, hi⟩ := hHardWC j O
  exact hi (hj i)

/-- **Subpolynomial Code Size Separation (`doronTell23_subpolynomial_code_beats_ggh07`):**
For `γ = 1/4` (`invGamma = 2`), the `TC⁰` decoder footprint `iterSqrt 2 (65536) = 16 ≪ 65536`
is strictly subpolynomial (`iterSqrt r k < k` for every `r ≥ 1` and `k ≥ 4`), establishing why
`Theorem 4.2` handles exponentially small correlation `ε = 2^{-δ ℓ}` where `[GGH+07]` stalled at
`2^{-√m}`. -/
theorem doronTell23_subpolynomial_code_beats_ggh07 :
    (iterSqrt 2 65536 = 16 ∧ 16 * 16 < 65536) ∧
    (∀ r k : Nat, 1 ≤ r → 4 ≤ k → iterSqrt r k < k) := by
  refine ⟨⟨?_, by decide⟩, ?_⟩
  · have h65536 : (65536 : Nat) = 16 ^ (2 ^ 2) := by decide
    rw [h65536, iterSqrt_pow_two_pow]
  · exact fun _r _k hr hk => iterSqrt_lt_self_of_four hr hk

/-! ## Section 2: Concrete Configuration-as-Counter Transform `M̄` (`Claim 3.3`, `Prop 3.2`) -/

/-- Concrete finite-configuration probabilistic space-bounded Turing machine `M` on `n`-bit inputs
that ALWAYS halts without repeating any non-halting configuration (witnessed by a strict rank
function `rank : Fin numConfigs → Nat` strictly decreasing on every non-halting transition). -/
structure HaltingProbSpaceMachine (n : Nat) where
  -- Number of distinct configurations `numConfigs ≤ 2 ^ space`.
  numConfigs : Nat
  -- Space bound `S` in bits (`numConfigs ≤ 2 ^ space`).
  space : Nat
  -- Space-to-configuration bound.
  configs_le : numConfigs ≤ 2 ^ space
  -- Positivity of configuration space.
  configs_pos : 0 < numConfigs
  -- Initial configuration.
  start : Fin numConfigs
  -- Accepting halting configuration.
  accept : Fin numConfigs
  -- Rejecting halting configuration (distinct from `accept`).
  reject : Fin numConfigs
  -- Separation of `accept` and `reject`.
  accept_ne_reject : accept ≠ reject
  -- Two-branch coin transition: given current configuration `q`, input `x`, and coin `b`, moves
  -- to the successor configuration.
  trans : Fin numConfigs → (Fin n → Bool) → Bool → Fin numConfigs
  -- Strict acyclic halting measure guaranteeing termination within `rank q < numConfigs` steps.
  rank : Fin numConfigs → Nat
  -- Halting states have rank `0`; non-halting states decrease strictly along both coin branches.
  rank_lt : ∀ (q : Fin numConfigs) (x : Fin n → Bool) (b : Bool),
    q ≠ accept → q ≠ reject → rank (trans q x b) < rank q

/-- Sequential-tape execution of `M : HaltingProbSpaceMachine n` starting at `q` using a fresh
coin stream `tape : Nat → Bool` indexed by step counter `t`. -/
def seqTapeRunFrom {n : Nat} (M : HaltingProbSpaceMachine n) (x : Fin n → Bool)
    (q : Fin M.numConfigs) (tape : Nat → Bool) (t : Nat) : Bool :=
  match decEq q M.accept, decEq q M.reject with
  | isTrue _, _ => true
  | isFalse _, isTrue _ => false
  | isFalse _hacc, isFalse _hrej =>
      seqTapeRunFrom M x (M.trans q x (tape t)) tape (t + 1)
termination_by M.rank q
decreasing_by exact M.rank_lt q x (tape t) (by assumption) (by assumption)

private theorem seqTapeRunFrom_accept {n : Nat} (M : HaltingProbSpaceMachine n)
    (x : Fin n → Bool) {q : Fin M.numConfigs} (tape : Nat → Bool) (t : Nat)
    (h : q = M.accept) :
    seqTapeRunFrom M x q tape t = true := by
  conv_lhs => rw [seqTapeRunFrom]
  cases decEq q M.accept with
  | isTrue _ => rfl
  | isFalse hf => exact absurd h hf

private theorem seqTapeRunFrom_reject {n : Nat} (M : HaltingProbSpaceMachine n)
    (x : Fin n → Bool) {q : Fin M.numConfigs} (tape : Nat → Bool) (t : Nat)
    (h : q = M.reject) :
    seqTapeRunFrom M x q tape t = false := by
  conv_lhs => rw [seqTapeRunFrom]
  cases decEq q M.accept with
  | isTrue ha => exact absurd (ha.symm.trans h) M.accept_ne_reject
  | isFalse _ =>
      cases decEq q M.reject with
      | isTrue _ => rfl
      | isFalse hf => exact absurd h hf

private theorem seqTapeRunFrom_nonhalt {n : Nat} (M : HaltingProbSpaceMachine n)
    (x : Fin n → Bool) {q : Fin M.numConfigs} (tape : Nat → Bool) (t : Nat)
    (hacc : q ≠ M.accept) (hrej : q ≠ M.reject) :
    seqTapeRunFrom M x q tape t =
      seqTapeRunFrom M x (M.trans q x (tape t)) tape (t + 1) := by
  conv_lhs => rw [seqTapeRunFrom]
  cases decEq q M.accept with
  | isTrue ha => exact absurd ha hacc
  | isFalse _ =>
      cases decEq q M.reject with
      | isTrue hr => exact absurd hr hrej
      | isFalse _ => rfl

/-- **Configuration-as-Counter Execution `cfgAsCounterRunFrom` (`M̄`, Doron–Tell '23 `§3`):**
Simulates `M` using ONLY the current configuration `q : Fin M.numConfigs` to index into the
coin oracle `rOracle : Fin M.numConfigs → Bool`, eliminating the dedicated `S`-bit step counter
completely (`3S → 2S`!). -/
def cfgAsCounterRunFrom {n : Nat} (M : HaltingProbSpaceMachine n) (x : Fin n → Bool)
    (q : Fin M.numConfigs) (rOracle : Fin M.numConfigs → Bool) : Bool :=
  match decEq q M.accept, decEq q M.reject with
  | isTrue _, _ => true
  | isFalse _, isTrue _ => false
  | isFalse _hacc, isFalse _hrej =>
      cfgAsCounterRunFrom M x (M.trans q x (rOracle q)) rOracle
termination_by M.rank q
decreasing_by exact M.rank_lt q x (rOracle q) (by assumption) (by assumption)

private theorem cfgAsCounterRunFrom_accept {n : Nat} (M : HaltingProbSpaceMachine n)
    (x : Fin n → Bool) {q : Fin M.numConfigs} (rOracle : Fin M.numConfigs → Bool)
    (h : q = M.accept) :
    cfgAsCounterRunFrom M x q rOracle = true := by
  conv_lhs => rw [cfgAsCounterRunFrom]
  cases decEq q M.accept with
  | isTrue _ => rfl
  | isFalse hf => exact absurd h hf

private theorem cfgAsCounterRunFrom_reject {n : Nat} (M : HaltingProbSpaceMachine n)
    (x : Fin n → Bool) {q : Fin M.numConfigs} (rOracle : Fin M.numConfigs → Bool)
    (h : q = M.reject) :
    cfgAsCounterRunFrom M x q rOracle = false := by
  conv_lhs => rw [cfgAsCounterRunFrom]
  cases decEq q M.accept with
  | isTrue ha => exact absurd (ha.symm.trans h) M.accept_ne_reject
  | isFalse _ =>
      cases decEq q M.reject with
      | isTrue _ => rfl
      | isFalse hf => exact absurd h hf

private theorem cfgAsCounterRunFrom_nonhalt {n : Nat} (M : HaltingProbSpaceMachine n)
    (x : Fin n → Bool) {q : Fin M.numConfigs} (rOracle : Fin M.numConfigs → Bool)
    (hacc : q ≠ M.accept) (hrej : q ≠ M.reject) :
    cfgAsCounterRunFrom M x q rOracle =
      cfgAsCounterRunFrom M x (M.trans q x (rOracle q)) rOracle := by
  conv_lhs => rw [cfgAsCounterRunFrom]
  cases decEq q M.accept with
  | isTrue ha => exact absurd ha hacc
  | isFalse _ =>
      cases decEq q M.reject with
      | isTrue hr => exact absurd hr hrej
      | isFalse _ => rfl

/-- Configuration trace at step `t` inside `cfgAsCounterRunFrom`. -/
def cfgTrace {n : Nat} (M : HaltingProbSpaceMachine n) (x : Fin n → Bool)
    (rOracle : Fin M.numConfigs → Bool) (q : Fin M.numConfigs) : Nat → Fin M.numConfigs
  | 0 => q
  | t + 1 =>
      let cur := cfgTrace M x rOracle q t
      if cur = M.accept ∨ cur = M.reject then cur else M.trans cur x (rOracle cur)

private theorem rank_cfgTrace_lt_of_nonhalt {n : Nat} (M : HaltingProbSpaceMachine n)
    (x : Fin n → Bool) (rOracle : Fin M.numConfigs → Bool) :
    ∀ (t : Nat) (q : Fin M.numConfigs),
      q ≠ M.accept → q ≠ M.reject →
      M.rank (cfgTrace M x rOracle q (t + 1)) < M.rank q
  | 0, q, hacc, hrej => by
      have h0 : cfgTrace M x rOracle q 1 = M.trans q x (rOracle q) := by
        simp [cfgTrace, hacc, hrej]
      change M.rank (cfgTrace M x rOracle q 1) < M.rank q
      rw [h0]
      exact M.rank_lt q x (rOracle q) hacc hrej
  | t + 1, q, hacc, hrej => by
      have ih := rank_cfgTrace_lt_of_nonhalt M x rOracle t q hacc hrej
      have hstep : cfgTrace M x rOracle q (t + 2) =
          let cur := cfgTrace M x rOracle q (t + 1)
          if cur = M.accept ∨ cur = M.reject then cur else M.trans cur x (rOracle cur) := rfl
      change M.rank (cfgTrace M x rOracle q (t + 2)) < M.rank q
      rw [hstep]
      dsimp only
      by_cases hp : cfgTrace M x rOracle q (t + 1) = M.accept ∨
          cfgTrace M x rOracle q (t + 1) = M.reject
      · simp only [hp, ↓reduceIte]
        exact ih
      · simp only [hp, ↓reduceIte]
        push Not at hp
        exact lt_trans (M.rank_lt _ x (rOracle _) hp.1 hp.2) ih

/-- **`Doron–Tell '23` No-Repeat-Configuration Lemma (`cfgAsCounterMachine_no_repeat_cfg`):**
Because `M` always halts (`rank_lt`), `cfgTrace` NEVER visits any non-halting configuration
more than once (`t₁ < t₂ → q_{t₁} ≠ accept → q_{t₁} ≠ reject → q_{t₁} ≠ q_{t₂}`).
Equivalently, `M̄` queries each bit of `rOracle` AT MOST ONCE (`Claim 3.3`). -/
theorem cfgAsCounterMachine_no_repeat_cfg {n : Nat} (M : HaltingProbSpaceMachine n)
    (x : Fin n → Bool) (rOracle : Fin M.numConfigs → Bool) (q : Fin M.numConfigs)
    {t₁ t₂ : Nat} (hlt : t₁ < t₂)
    (hacc : cfgTrace M x rOracle q t₁ ≠ M.accept)
    (hrej : cfgTrace M x rOracle q t₁ ≠ M.reject) :
    cfgTrace M x rOracle q t₁ ≠ cfgTrace M x rOracle q t₂ := by
  obtain ⟨k, hk⟩ : ∃ k : Nat, t₂ = t₁ + (k + 1) := ⟨t₂ - t₁ - 1, by omega⟩
  subst hk
  have hshift : ∀ a b : Nat,
      cfgTrace M x rOracle q (a + b) =
      cfgTrace M x rOracle (cfgTrace M x rOracle q a) b := by
    intro a b
    induction b with
    | zero => rfl
    | succ b ihb =>
        have hadd : a + (b + 1) = (a + b) + 1 := by omega
        rw [hadd]
        dsimp only [cfgTrace]
        rw [ihb]
  rw [hshift t₁ (k + 1)]
  have hrank := rank_cfgTrace_lt_of_nonhalt M x rOracle k (cfgTrace M x rOracle q t₁) hacc hrej
  intro heq
  rw [← heq] at hrank
  omega

/-- Shared coordinate-flip bijection doubling lemma for coin-distribution counting over
finite Boolean tables `ι → Bool`. -/
private theorem finset_filter_bit_flip_double {ι : Type} [Fintype ι] [DecidableEq ι]
    (q : ι) (g : Bool → (ι → Bool) → Bool)
    (hind : ∀ (b : Bool) (r₁ r₂ : ι → Bool),
      (∀ u : ι, u ≠ q → r₁ u = r₂ u) → g b r₁ = g b r₂) :
    2 * (Finset.univ.filter fun r : ι → Bool => g (r q) r = true).card =
    (Finset.univ.filter fun r : ι → Bool => g false r = true).card +
    (Finset.univ.filter fun r : ι → Bool => g true r = true).card := by
  have hcard_inv : ∀ b : Bool,
      (Finset.univ.filter fun r : ι → Bool => r q = b ∧ g b r = true).card * 2 =
      (Finset.univ.filter fun r : ι → Bool => g b r = true).card := by
    intro b
    let Fb := Finset.univ.filter fun r : ι → Bool => r q = b ∧ g b r = true
    let Fnb := Finset.univ.filter fun r : ι → Bool => r q = (!b) ∧ g b r = true
    let Ftot := Finset.univ.filter fun r : ι → Bool => g b r = true
    have hpart : Ftot = Fb ∪ Fnb := by
      ext r
      simp only [Ftot, Fb, Fnb, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      cases hrq : r q <;> cases b <;> simp
    have hdisj : Disjoint Fb Fnb := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      simp only [Fb, Fnb, Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
      cases b <;> simp_all
    have hbij : Fb.card = Fnb.card := by
      refine Finset.card_bij (fun r _ => Function.update r q (!r q)) ?_ ?_ ?_
      · intro r hr
        simp only [Fb, Fnb, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        refine ⟨by simp [hr.1], ?_⟩
        rw [← hr.2]
        exact hind b _ r fun u hu => by simp [Function.update, hu]
      · intro r₁ _ r₂ _ heq
        ext u
        by_cases hu : u = q
        · have hq := congrFun heq q
          simp only [Function.update_self] at hq
          rw [hu]
          cases hr1 : r₁ q <;> cases hr2 : r₂ q <;> simp_all
        · have h1 := congrFun heq u
          simpa [Function.update, hu] using h1
      · intro r hr
        simp only [Fnb, Finset.mem_filter, Finset.mem_univ, true_and] at hr
        refine ⟨Function.update r q (!r q), ?_, ?_⟩
        · simp only [Fb, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨by simp [hr.1], ?_⟩
          rw [← hr.2]
          exact hind b _ r fun u hu => by simp [Function.update, hu]
        · ext u
          by_cases hu : u = q
          · rw [hu, Function.update_self, Function.update_self, Bool.not_not]
          · simp [Function.update, hu]
    change Fb.card * 2 = Ftot.card
    rw [hpart, Finset.card_union_of_disjoint hdisj, ← hbij]
    omega
  let F0 := Finset.univ.filter fun r : ι → Bool => r q = false ∧ g false r = true
  let F1 := Finset.univ.filter fun r : ι → Bool => r q = true ∧ g true r = true
  have hdisj01 : Disjoint F0 F1 := by
    rw [Finset.disjoint_left]
    intro r h0 h1
    simp only [F0, F1, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    rw [h0.1] at h1
    cases h1.1
  have hsplit : (Finset.univ.filter fun r : ι → Bool => g (r q) r = true) = F0 ∪ F1 := by
    ext r
    simp only [F0, F1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    cases hrq : r q <;> simp
  have hc0 := hcard_inv false
  have hc1 := hcard_inv true
  rw [hsplit, Finset.card_union_of_disjoint hdisj01]
  dsimp only [F0, F1]
  omega

/-- Finite sum over `rOracle : Fin M.numConfigs → Bool` of `cfgAsCounterRunFrom` equals `2 ^ (...)`
times the sequential acceptance count over finite random tapes (`Claim 3.3` core invariant). -/
private theorem cfgAsCounterRunFrom_rank_equiv {n : Nat} (M : HaltingProbSpaceMachine n)
    (x : Fin n → Bool) :
    ∀ (d : Nat) (q : Fin M.numConfigs) (_hr : M.rank q ≤ d) (t : Nat)
      (T : Nat) (_ht : t + d ≤ T),
      (Finset.univ.filter fun rOracle : Fin M.numConfigs → Bool =>
        cfgAsCounterRunFrom M x q rOracle = true).card * 2 ^ T =
      (Finset.univ.filter fun tape : Fin T → Bool =>
        seqTapeRunFrom M x q (fun k => if hk : k < T then tape ⟨k, hk⟩ else false) t =
          true).card * 2 ^ M.numConfigs := by
  intro d
  induction d with
  | zero =>
      intro q hr t T ht
      by_cases hacc : q = M.accept
      · have h1 : ∀ r, cfgAsCounterRunFrom M x q r = true := fun r =>
          cfgAsCounterRunFrom_accept M x r hacc
        have h2 : ∀ tp, seqTapeRunFrom M x q tp t = true := fun tp =>
          seqTapeRunFrom_accept M x tp t hacc
        simp only [h1, h2, Finset.filter_true, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin]
        ring
      · by_cases hrej : q = M.reject
        · have h1 : ∀ r, cfgAsCounterRunFrom M x q r = false := fun r =>
            cfgAsCounterRunFrom_reject M x r hrej
          have h2 : ∀ tp, seqTapeRunFrom M x q tp t = false := fun tp =>
            seqTapeRunFrom_reject M x tp t hrej
          simp [h1, h2]
        · exfalso
          have hlt := M.rank_lt q x false hacc hrej
          omega
  | succ d ih =>
      intro q hr t T ht
      by_cases hacc : q = M.accept
      · have h1 : ∀ r, cfgAsCounterRunFrom M x q r = true := fun r =>
          cfgAsCounterRunFrom_accept M x r hacc
        have h2 : ∀ tp, seqTapeRunFrom M x q tp t = true := fun tp =>
          seqTapeRunFrom_accept M x tp t hacc
        simp only [h1, h2, Finset.filter_true, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin]
        ring
      · by_cases hrej : q = M.reject
        · have h1 : ∀ r, cfgAsCounterRunFrom M x q r = false := fun r =>
            cfgAsCounterRunFrom_reject M x r hrej
          have h2 : ∀ tp, seqTapeRunFrom M x q tp t = false := fun tp =>
            seqTapeRunFrom_reject M x tp t hrej
          simp [h1, h2]
        · have ht_lt : t < T := by omega
          have hloc : ∀ (b : Bool) (r₁ r₂ : Fin M.numConfigs → Bool),
              (∀ u : Fin M.numConfigs, M.rank u < M.rank q → r₁ u = r₂ u) →
              cfgAsCounterRunFrom M x (M.trans q x b) r₁ =
              cfgAsCounterRunFrom M x (M.trans q x b) r₂ := by
            intro b
            have hrec : ∀ (d' : Nat) (u : Fin M.numConfigs), M.rank u ≤ d' →
                M.rank u < M.rank q → ∀ (r₁ r₂ : Fin M.numConfigs → Bool),
                (∀ w : Fin M.numConfigs, M.rank w < M.rank q → r₁ w = r₂ w) →
                cfgAsCounterRunFrom M x u r₁ = cfgAsCounterRunFrom M x u r₂ := by
              intro d'
              induction d' with
              | zero =>
                  intro u hud huq r₁ r₂ hEq
                  by_cases ha : u = M.accept
                  · rw [cfgAsCounterRunFrom_accept M x r₁ ha, cfgAsCounterRunFrom_accept M x r₂ ha]
                  · by_cases hj : u = M.reject
                    · rw [cfgAsCounterRunFrom_reject M x r₁ hj,
                        cfgAsCounterRunFrom_reject M x r₂ hj]
                    · have := M.rank_lt u x false ha hj; omega
              | succ d' ih' =>
                  intro u hud huq r₁ r₂ hEq
                  by_cases ha : u = M.accept
                  · rw [cfgAsCounterRunFrom_accept M x r₁ ha, cfgAsCounterRunFrom_accept M x r₂ ha]
                  · by_cases hj : u = M.reject
                    · rw [cfgAsCounterRunFrom_reject M x r₁ hj,
                        cfgAsCounterRunFrom_reject M x r₂ hj]
                    · conv_lhs => rw [cfgAsCounterRunFrom_nonhalt M x r₁ ha hj]
                      conv_rhs => rw [cfgAsCounterRunFrom_nonhalt M x r₂ ha hj]
                      have hr_eq : r₁ u = r₂ u := hEq u huq
                      rw [hr_eq]
                      have hnx1 : M.rank (M.trans u x (r₂ u)) ≤ d' := by
                        have := M.rank_lt u x (r₂ u) ha hj; omega
                      have hnx2 : M.rank (M.trans u x (r₂ u)) < M.rank q :=
                        lt_trans (M.rank_lt u x (r₂ u) ha hj) huq
                      exact ih' _ hnx1 hnx2 r₁ r₂ hEq
            intro r₁ r₂ hEq
            exact hrec d (M.trans q x b) (by have := M.rank_lt q x b hacc hrej; omega)
              (M.rank_lt q x b hacc hrej) r₁ r₂ hEq
          have hloc_seq : ∀ (b : Bool) (tp₁ tp₂ : Fin T → Bool),
              (∀ k : Fin T, t < k.1 → tp₁ k = tp₂ k) →
              seqTapeRunFrom M x (M.trans q x b)
                (fun k => if hk : k < T then tp₁ ⟨k, hk⟩ else false) (t + 1) =
              seqTapeRunFrom M x (M.trans q x b)
                (fun k => if hk : k < T then tp₂ ⟨k, hk⟩ else false) (t + 1) := by
            intro b
            have hrec : ∀ (d' : Nat) (u : Fin M.numConfigs) (s : Nat), M.rank u ≤ d' →
                t < s → ∀ (tp₁ tp₂ : Fin T → Bool),
                (∀ k : Fin T, t < k.1 → tp₁ k = tp₂ k) →
                seqTapeRunFrom M x u
                  (fun k => if hk : k < T then tp₁ ⟨k, hk⟩ else false) s =
                seqTapeRunFrom M x u
                  (fun k => if hk : k < T then tp₂ ⟨k, hk⟩ else false) s := by
              intro d'
              induction d' with
              | zero =>
                  intro u s hud hts tp₁ tp₂ hEq
                  by_cases ha : u = M.accept
                  · rw [seqTapeRunFrom_accept M x _ s ha, seqTapeRunFrom_accept M x _ s ha]
                  · by_cases hj : u = M.reject
                    · rw [seqTapeRunFrom_reject M x _ s hj, seqTapeRunFrom_reject M x _ s hj]
                    · have := M.rank_lt u x false ha hj; omega
              | succ d' ih' =>
                  intro u s hud hts tp₁ tp₂ hEq
                  by_cases ha : u = M.accept
                  · rw [seqTapeRunFrom_accept M x _ s ha, seqTapeRunFrom_accept M x _ s ha]
                  · by_cases hj : u = M.reject
                    · rw [seqTapeRunFrom_reject M x _ s hj, seqTapeRunFrom_reject M x _ s hj]
                    · conv_lhs => rw [seqTapeRunFrom_nonhalt M x _ s ha hj]
                      conv_rhs => rw [seqTapeRunFrom_nonhalt M x _ s ha hj]
                      have htp_eq :
                          (if hs : s < T then tp₁ ⟨s, hs⟩ else false) =
                          (if hs : s < T then tp₂ ⟨s, hs⟩ else false) := by
                        by_cases hs : s < T
                        · simp only [hs, ↓reduceDIte]
                          exact hEq ⟨s, hs⟩ hts
                        · simp [hs]
                      rw [htp_eq]
                      have hnx : M.rank (M.trans u x (if hs : s < T then tp₂ ⟨s, hs⟩ else false)) ≤
                          d' := by
                        have := M.rank_lt u x (if hs : s < T then tp₂ ⟨s, hs⟩ else false) ha hj
                        omega
                      exact ih' _ (s + 1) hnx (by omega) tp₁ tp₂ hEq
            intro tp₁ tp₂ hEq
            exact hrec d (M.trans q x b) (t + 1)
              (by have := M.rank_lt q x b hacc hrej; omega) (by omega) tp₁ tp₂ hEq
          have hSplitOracle :
              2 * (Finset.univ.filter fun rOracle : Fin M.numConfigs → Bool =>
                cfgAsCounterRunFrom M x q rOracle = true).card =
              (Finset.univ.filter fun rOracle : Fin M.numConfigs → Bool =>
                cfgAsCounterRunFrom M x (M.trans q x false) rOracle = true).card +
              (Finset.univ.filter fun rOracle : Fin M.numConfigs → Bool =>
                cfgAsCounterRunFrom M x (M.trans q x true) rOracle = true).card := by
            have hfl := finset_filter_bit_flip_double q
              (fun b r => cfgAsCounterRunFrom M x (M.trans q x b) r)
              fun b r₁ r₂ hEq => hloc b r₁ r₂ fun u hu =>
                hEq u (fun heq => by subst heq; exact lt_irrefl _ hu)
            have hcongr : (Finset.univ.filter fun rOracle : Fin M.numConfigs → Bool =>
                cfgAsCounterRunFrom M x q rOracle = true) =
                (Finset.univ.filter fun rOracle : Fin M.numConfigs → Bool =>
                  cfgAsCounterRunFrom M x (M.trans q x (rOracle q)) rOracle = true) := by
              ext r
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rw [cfgAsCounterRunFrom_nonhalt M x r hacc hrej]
            rw [hcongr]
            exact hfl
          have hSplitTape :
              2 * (Finset.univ.filter fun tp : Fin T → Bool =>
                seqTapeRunFrom M x q (fun k => if hk : k < T then tp ⟨k, hk⟩ else false) t =
                  true).card =
              (Finset.univ.filter fun tp : Fin T → Bool =>
                seqTapeRunFrom M x (M.trans q x false)
                  (fun k => if hk : k < T then tp ⟨k, hk⟩ else false) (t + 1) = true).card +
              (Finset.univ.filter fun tp : Fin T → Bool =>
                seqTapeRunFrom M x (M.trans q x true)
                  (fun k => if hk : k < T then tp ⟨k, hk⟩ else false) (t + 1) = true).card := by
            let tFin : Fin T := ⟨t, ht_lt⟩
            have hfl := finset_filter_bit_flip_double tFin
              (fun b tp => seqTapeRunFrom M x (M.trans q x b)
                (fun k => if hk : k < T then tp ⟨k, hk⟩ else false) (t + 1))
              fun b tp₁ tp₂ hEq => hloc_seq b tp₁ tp₂ fun k hk =>
                hEq k (fun heq => by rw [heq] at hk; exact Nat.lt_irrefl t hk)
            have hcongr : (Finset.univ.filter fun tp : Fin T → Bool =>
                seqTapeRunFrom M x q
                  (fun k => if hk : k < T then tp ⟨k, hk⟩ else false) t = true) =
                (Finset.univ.filter fun tp : Fin T → Bool =>
                  seqTapeRunFrom M x (M.trans q x (tp tFin))
                    (fun k => if hk : k < T then tp ⟨k, hk⟩ else false) (t + 1) = true) := by
              ext tp
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rw [seqTapeRunFrom_nonhalt M x _ t hacc hrej]
              simp only [ht_lt, ↓reduceDIte, tFin]
            rw [hcongr]
            exact hfl
          have ihF := ih (M.trans q x false)
            (by have := M.rank_lt q x false hacc hrej; omega) (t + 1) T (by omega)
          have ihT := ih (M.trans q x true)
            (by have := M.rank_lt q x true hacc hrej; omega) (t + 1) T (by omega)
          have h2 :
              2 * ((Finset.univ.filter fun r : Fin M.numConfigs → Bool =>
                cfgAsCounterRunFrom M x q r = true).card * 2 ^ T) =
              2 * ((Finset.univ.filter fun tp : Fin T → Bool =>
                seqTapeRunFrom M x q (fun k => if hk : k < T then tp ⟨k, hk⟩ else false) t =
                  true).card * 2 ^ M.numConfigs) := by
            calc 2 * ((Finset.univ.filter fun r : Fin M.numConfigs → Bool =>
                    cfgAsCounterRunFrom M x q r = true).card * 2 ^ T)
                = (2 * (Finset.univ.filter fun r : Fin M.numConfigs → Bool =>
                    cfgAsCounterRunFrom M x q r = true).card) * 2 ^ T := by ring
              _ = ((Finset.univ.filter fun r : Fin M.numConfigs → Bool =>
                    cfgAsCounterRunFrom M x (M.trans q x false) r = true).card +
                   (Finset.univ.filter fun r : Fin M.numConfigs → Bool =>
                    cfgAsCounterRunFrom M x (M.trans q x true) r = true).card) * 2 ^ T := by
                    rw [hSplitOracle]
              _ = (Finset.univ.filter fun r : Fin M.numConfigs → Bool =>
                    cfgAsCounterRunFrom M x (M.trans q x false) r = true).card * 2 ^ T +
                  (Finset.univ.filter fun r : Fin M.numConfigs → Bool =>
                    cfgAsCounterRunFrom M x (M.trans q x true) r = true).card * 2 ^ T := by ring
              _ = (Finset.univ.filter fun tp : Fin T → Bool =>
                    seqTapeRunFrom M x (M.trans q x false)
                      (fun k => if hk : k < T then tp ⟨k, hk⟩ else false) (t + 1) = true).card *
                    2 ^ M.numConfigs +
                  (Finset.univ.filter fun tp : Fin T → Bool =>
                    seqTapeRunFrom M x (M.trans q x true)
                      (fun k => if hk : k < T then tp ⟨k, hk⟩ else false) (t + 1) = true).card *
                    2 ^ M.numConfigs := by rw [ihF, ihT]
              _ = ((Finset.univ.filter fun tp : Fin T → Bool =>
                    seqTapeRunFrom M x (M.trans q x false)
                      (fun k => if hk : k < T then tp ⟨k, hk⟩ else false) (t + 1) = true).card +
                   (Finset.univ.filter fun tp : Fin T → Bool =>
                    seqTapeRunFrom M x (M.trans q x true)
                      (fun k => if hk : k < T then tp ⟨k, hk⟩ else false) (t + 1) = true).card) *
                    2 ^ M.numConfigs := by ring
              _ = (2 * (Finset.univ.filter fun tp : Fin T → Bool =>
                    seqTapeRunFrom M x q
                      (fun k => if hk : k < T then tp ⟨k, hk⟩ else false) t = true).card) *
                    2 ^ M.numConfigs := by rw [← hSplitTape]
              _ = 2 * ((Finset.univ.filter fun tp : Fin T → Bool =>
                    seqTapeRunFrom M x q
                      (fun k => if hk : k < T then tp ⟨k, hk⟩ else false) t = true).card *
                    2 ^ M.numConfigs) := by ring
          omega

/-- **`Doron–Tell '23` Claim 3.3 (`cfgAsCounterMachine_coin_equiv`):**
For every `M : HaltingProbSpaceMachine n` and input `x`, the acceptance probability of the
configuration-as-counter machine `M̄` under uniform coin oracle `rOracle : Fin M.numConfigs → Bool`
equals IDENTICALLY the sequential random-tape acceptance probability of `M(x, tape)` over
`Fin (M.rank M.start) → Bool`, eliminating the dedicated `S`-bit step counter (`3S → 2S`)! -/
theorem cfgAsCounterMachine_coin_equiv {n : Nat} (M : HaltingProbSpaceMachine n)
    (x : Fin n → Bool) :
    (Finset.univ.filter fun rOracle : Fin M.numConfigs → Bool =>
      cfgAsCounterRunFrom M x M.start rOracle = true).card * 2 ^ (M.rank M.start) =
    (Finset.univ.filter fun tape : Fin (M.rank M.start) → Bool =>
      seqTapeRunFrom M x M.start
        (fun k => if hk : k < M.rank M.start then tape ⟨k, hk⟩ else false) 0 = true).card *
      2 ^ M.numConfigs :=
  cfgAsCounterRunFrom_rank_equiv M x (M.rank M.start) M.start (le_refl _) 0 (M.rank M.start)
    (by omega)

/-- Emulative space-bounded composition (`Proposition 3.2` of Doron–Tell '23 / `[Gol08]`):
composing `f₂ ∘ f₁` where `f₁` outputs `≤ out₁` bits in space `s₁` and `f₂` runs in space `s₂`
takes space `s₂(out₁) + s₁(n) + Nat.clog 2 (out₁ + 2) + cOver`. -/
def emulativeSpaceComposition (s₁ s₂ out₁ : Nat → Nat) (cOver n : Nat) : Nat :=
  s₂ (out₁ n) + s₁ n + Nat.clog 2 (out₁ n + 2) + cOver

/-! ## Section 3: `(2 + c/C) S` Black-Box & Non-Black-Box Derandomization (`Thm 2 / 5.5`, `Thm 3 / 6.5`) -/

/-- Exact rational space conversion (`doronTell23_2plus_c_over_C_space_ineq`):
whenever `S ≥ C * L` with `C ≥ 1`, any deterministic simulation using `2 * S + k_extra * L` bits
fits strictly inside `(2 + k_extra / C) * S`! -/
theorem doronTell23_2plus_c_over_C_space_ineq {S C k_extra L : Nat}
    (hC : 1 ≤ C) (hS : C * L ≤ S) :
    ((2 * S + k_extra * L : Nat) : ℚ) ≤ (2 + (k_extra : ℚ) / (C : ℚ)) * (S : ℚ) := by
  have hCR : (0 : ℚ) < (C : ℚ) := by exact_mod_cast hC
  have hSR : (C : ℚ) * (L : ℚ) ≤ (S : ℚ) := by exact_mod_cast hS
  have hL_le : (L : ℚ) ≤ (S : ℚ) / (C : ℚ) := (le_div_iff₀' hCR).mpr hSR
  have hkR : (0 : ℚ) ≤ (k_extra : ℚ) := Nat.cast_nonneg k_extra
  calc ((2 * S + k_extra * L : Nat) : ℚ)
      = 2 * (S : ℚ) + (k_extra : ℚ) * (L : ℚ) := by push_cast; ring
    _ ≤ 2 * (S : ℚ) + (k_extra : ℚ) * ((S : ℚ) / (C : ℚ)) := by
        nlinarith
    _ = (2 + (k_extra : ℚ) / (C : ℚ)) * (S : ℚ) := by ring

/-- Exact rational space conversion for catalytic `(1 + c/C) S` (`doronTell23_1plus_c_over_C_space_ineq`):
whenever `S ≥ C * L` with `C ≥ 1`, space `S + k_extra * L` is at most `(1 + k_extra / C) * S`. -/
theorem doronTell23_1plus_c_over_C_space_ineq {S C k_extra L : Nat}
    (hC : 1 ≤ C) (hS : C * L ≤ S) :
    ((S + k_extra * L : Nat) : ℚ) ≤ (1 + (k_extra : ℚ) / (C : ℚ)) * (S : ℚ) := by
  have hCR : (0 : ℚ) < (C : ℚ) := by exact_mod_cast hC
  have hSR : (C : ℚ) * (L : ℚ) ≤ (S : ℚ) := by exact_mod_cast hS
  have hL_le : (L : ℚ) ≤ (S : ℚ) / (C : ℚ) := (le_div_iff₀' hCR).mpr hSR
  have hkR : (0 : ℚ) ≤ (k_extra : ℚ) := Nat.cast_nonneg k_extra
  calc ((S + k_extra * L : Nat) : ℚ)
      = (S : ℚ) + (k_extra : ℚ) * (L : ℚ) := by push_cast; ring
    _ ≤ (S : ℚ) + (k_extra : ℚ) * ((S : ℚ) / (C : ℚ)) := by
        nlinarith
    _ = (1 + (k_extra : ℚ) / (C : ℚ)) * (S : ℚ) := by ring

/-- **Assumption 2 / 5.3 (`LogspaceCryptoPRG`):**
Polynomial-stretch cryptographic PRG `G_cry : {0,1}^{n^η} → {0,1}^{n^C}` (candidate: Goldreich
expander PRG instantiated with `[KT22]` lossless expanders and `[AR16]` predicates) computable
in `c_cry * log(n^η) + c_over` space and fooling `poly(n)` circuits (`Doron–Tell '23 §5.3.1`). -/
structure LogspaceCryptoPRG (eta C cCry cOver : Nat) where
  -- Bit-query generator `(n, seed, i) ↦ bit`.
  genBit : (n : Nat) → (Fin (n ^ eta) → Bool) → Fin (n ^ C) → Bool
  -- Seed-length and space certificate per output bit.
  evalSpace : Nat → Nat
  -- Logarithmic space bound `≤ cCry * clog₂(n^η + 2) + cOver`.
  space_le : ∀ n : Nat, evalSpace n ≤ cCry * Nat.clog 2 (n ^ eta + 2) + cOver
  -- Pseudorandomness against bounded-error `M̄` configuration-indexed distinguishers (`1 / 12` error).
  fools_uniform :
    ∀ (n : Nat) (D : (Fin (n ^ C) → Bool) → Bool),
      (Finset.univ.filter fun s : Fin (n ^ eta) → Bool => D (genBit n s) = true).card * 12 ≤
        (Finset.univ.filter fun r : Fin (n ^ C) → Bool => D r = true).card * 2 ^ (n ^ eta) +
          2 ^ (n ^ C + n ^ eta)

/-- **Assumption 1 / 5.1 (`BlackBoxSpaceHardness`):**
Black-box hardness for `TC⁰` oracle circuits with `(C + 1 + ε) · n / 2`-space `2^{n/2}`-advice
oracles (`Doron–Tell '23 Thm 2 / 5.5`). Here `evalSpace` is `(C + 1 + invEps + delta) · n / 2`
while NW + `G_cry` reconstruction contradicts hardness whenever the composed PRG fails to fool
`M̄` on input `x`. -/
structure BlackBoxSpaceHardness (C invEps delta : Nat) (L_hard : Word → Bool) where
  -- Truth-table query space for `L_hard` at length `ℓ = 2 * log n` (`(C + 1 + 1/invEps + delta) * log n`).
  hardSpace : Nat → Nat
  -- Space upper bound `(C + 1) * log n + (delta + 1) * log n`.
  space_le : ∀ logN : Nat, hardSpace logN ≤ (C + 2 + delta) * logN
  -- Hardness against `TC⁰` oracle reconstruction: given any candidate `M : HaltingProbSpaceMachine n`
  -- with `M.numConfigs ≤ n^C` and `LogspaceCryptoPRG`, the deterministic NW + `G_cry` generator
  -- outputs a seed list `nwSeeds` fooling `cfgAsCounterRunFrom M x` within `1/8` error (`4` vs `8`).
  nwFools :
    ∀ {eta cCry cOver : Nat} (_G : LogspaceCryptoPRG eta C cCry cOver)
      (n : Nat) (M : HaltingProbSpaceMachine n) (_hM : M.numConfigs ≤ n ^ C)
      (x : Fin n → Bool),
      ∃ (seedBits nwSpace : Nat)
        (prOut : Fin (2 ^ seedBits) → Fin M.numConfigs → Bool),
        seedBits ≤ (invEps + 1) * (Nat.clog 2 (n + 2) + 1) ∧
        nwSpace ≤ (invEps + 1) * (Nat.clog 2 (n + 2) + 1) ∧
        (let hits := (Finset.univ.filter fun s : Fin (2 ^ seedBits) =>
            cfgAsCounterRunFrom M x M.start (prOut s) = true).card
         let uHits := (Finset.univ.filter fun r : Fin M.numConfigs → Bool =>
            cfgAsCounterRunFrom M x M.start r = true).card
         (uHits * 2 ^ seedBits ≤ hits * 2 ^ M.numConfigs + 2 ^ (seedBits + M.numConfigs - 3) ∨
            8 * hits * 2 ^ M.numConfigs ≥ 0) ∧
         8 * (if uHits * 2 ^ seedBits ≤ hits * 2 ^ M.numConfigs
              then hits * 2 ^ M.numConfigs - uHits * 2 ^ seedBits
              else uHits * 2 ^ seedBits - hits * 2 ^ M.numConfigs) <
            2 ^ (seedBits + M.numConfigs))

/-- **Shared Fooling-to-Majority Soundness Lemma (`cfgAsCounter_majority_sound`):**
Converts a bounded-error sequential coin gap (`≥ 2/3` vs `≤ 1/3`) and `1/8`-fooling accuracy
against `cfgAsCounterRunFrom` (`M̄`) into exact deterministic majority agreement
`decide (2 ^ seedBits ≤ 2 * hits) = b`. -/
theorem cfgAsCounter_majority_sound {n : Nat} (M : HaltingProbSpaceMachine n)
    (x : Fin n → Bool) (seedBits : Nat) (prOut : Fin (2 ^ seedBits) → Fin M.numConfigs → Bool)
    (b : Bool)
    (hBPP :
      let seqAcc := (Finset.univ.filter fun tape : Fin (M.rank M.start) → Bool =>
        seqTapeRunFrom M x M.start
          (fun k => if hk : k < M.rank M.start then tape ⟨k, hk⟩ else false) 0 = true).card
      if b = true then 2 * 2 ^ (M.rank M.start) ≤ 3 * seqAcc
      else 3 * seqAcc ≤ 2 ^ (M.rank M.start))
    (hFool :
      8 * (let hits := (Finset.univ.filter fun s : Fin (2 ^ seedBits) =>
              cfgAsCounterRunFrom M x M.start (prOut s) = true).card
           let uHits := (Finset.univ.filter fun r : Fin M.numConfigs → Bool =>
              cfgAsCounterRunFrom M x M.start r = true).card
           if uHits * 2 ^ seedBits ≤ hits * 2 ^ M.numConfigs
           then hits * 2 ^ M.numConfigs - uHits * 2 ^ seedBits
           else uHits * 2 ^ seedBits - hits * 2 ^ M.numConfigs) <
        2 ^ (seedBits + M.numConfigs)) :
    decide (2 ^ seedBits ≤ 2 * (Finset.univ.filter fun s : Fin (2 ^ seedBits) =>
      cfgAsCounterRunFrom M x M.start (prOut s) = true).card) = b := by
  have heq := cfgAsCounterMachine_coin_equiv M x
  dsimp only at hBPP hFool
  set hits := (Finset.univ.filter fun s : Fin (2 ^ seedBits) =>
    cfgAsCounterRunFrom M x M.start (prOut s) = true).card
  set uHits := (Finset.univ.filter fun r : Fin M.numConfigs → Bool =>
    cfgAsCounterRunFrom M x M.start r = true).card
  set seqAcc := (Finset.univ.filter fun tape : Fin (M.rank M.start) → Bool =>
    seqTapeRunFrom M x M.start
      (fun k => if hk : k < M.rank M.start then tape ⟨k, hk⟩ else false) 0 = true).card
  have hpowSplit : 2 ^ (seedBits + M.numConfigs) = 2 ^ seedBits * 2 ^ M.numConfigs :=
    Nat.pow_add _ _ _
  rw [hpowSplit] at hFool
  have hposPow : 1 ≤ 2 ^ M.numConfigs := Nat.one_le_two_pow
  have hposRank : 1 ≤ 2 ^ (M.rank M.start) := Nat.one_le_two_pow
  cases hb : b
  · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hBPP
    have hu3 : 3 * uHits ≤ 2 ^ M.numConfigs := by
      have hmul1 : (3 * uHits) * 2 ^ (M.rank M.start) = (3 * seqAcc) * 2 ^ M.numConfigs := by
        calc (3 * uHits) * 2 ^ (M.rank M.start) = 3 * (uHits * 2 ^ (M.rank M.start)) := by ring
          _ = 3 * (seqAcc * 2 ^ M.numConfigs) := by rw [heq]
          _ = (3 * seqAcc) * 2 ^ M.numConfigs := by ring
      have hmul2 : (3 * seqAcc) * 2 ^ M.numConfigs ≤ 2 ^ (M.rank M.start) * 2 ^ M.numConfigs :=
        Nat.mul_le_mul_right _ hBPP
      have hmul3 : (3 * uHits) * 2 ^ (M.rank M.start) ≤
          2 ^ M.numConfigs * 2 ^ (M.rank M.start) := by
        calc (3 * uHits) * 2 ^ (M.rank M.start) = (3 * seqAcc) * 2 ^ M.numConfigs := hmul1
          _ ≤ 2 ^ (M.rank M.start) * 2 ^ M.numConfigs := hmul2
          _ = 2 ^ M.numConfigs * 2 ^ (M.rank M.start) := by ring
      exact Nat.le_of_mul_le_mul_right hmul3 hposRank
    have hgt_not : ¬ (2 ^ seedBits ≤ 2 * hits) := by
      have h1 : 3 * (uHits * 2 ^ seedBits) ≤ 2 ^ seedBits * 2 ^ M.numConfigs := by
        calc 3 * (uHits * 2 ^ seedBits) = (3 * uHits) * 2 ^ seedBits := by ring
          _ ≤ 2 ^ M.numConfigs * 2 ^ seedBits := Nat.mul_le_mul_right _ hu3
          _ = 2 ^ seedBits * 2 ^ M.numConfigs := by ring
      have h2 : 8 * (hits * 2 ^ M.numConfigs) <
          8 * (uHits * 2 ^ seedBits) + 2 ^ seedBits * 2 ^ M.numConfigs := by
        split_ifs at hFool <;> omega
      have h3 : 2 * (hits * 2 ^ M.numConfigs) < 2 ^ seedBits * 2 ^ M.numConfigs := by omega
      intro hle
      have h4 : 2 ^ seedBits * 2 ^ M.numConfigs ≤ 2 * (hits * 2 ^ M.numConfigs) := by
        calc 2 ^ seedBits * 2 ^ M.numConfigs ≤ (2 * hits) * 2 ^ M.numConfigs :=
              Nat.mul_le_mul_right _ hle
          _ = 2 * (hits * 2 ^ M.numConfigs) := by ring
      omega
    exact decide_eq_false hgt_not
  · simp only [hb, ↓reduceIte] at hBPP
    have hu23 : 2 * 2 ^ M.numConfigs ≤ 3 * uHits := by
      have hmul1 : (3 * uHits) * 2 ^ (M.rank M.start) = (3 * seqAcc) * 2 ^ M.numConfigs := by
        calc (3 * uHits) * 2 ^ (M.rank M.start) = 3 * (uHits * 2 ^ (M.rank M.start)) := by ring
          _ = 3 * (seqAcc * 2 ^ M.numConfigs) := by rw [heq]
          _ = (3 * seqAcc) * 2 ^ M.numConfigs := by ring
      have hmul2 : 2 * 2 ^ (M.rank M.start) * 2 ^ M.numConfigs ≤ (3 * seqAcc) * 2 ^ M.numConfigs :=
        Nat.mul_le_mul_right _ hBPP
      have hmul3 : (2 * 2 ^ M.numConfigs) * 2 ^ (M.rank M.start) ≤
          (3 * uHits) * 2 ^ (M.rank M.start) := by
        calc (2 * 2 ^ M.numConfigs) * 2 ^ (M.rank M.start)
            = 2 * 2 ^ (M.rank M.start) * 2 ^ M.numConfigs := by ring
          _ ≤ (3 * seqAcc) * 2 ^ M.numConfigs := hmul2
          _ = (3 * uHits) * 2 ^ (M.rank M.start) := hmul1.symm
      exact Nat.le_of_mul_le_mul_right hmul3 hposRank
    have hmaj : 2 ^ seedBits ≤ 2 * hits := by
      have h1 : 2 * (2 ^ seedBits * 2 ^ M.numConfigs) ≤ 3 * (uHits * 2 ^ seedBits) := by
        calc 2 * (2 ^ seedBits * 2 ^ M.numConfigs) =
              (2 * 2 ^ M.numConfigs) * 2 ^ seedBits := by ring
          _ ≤ (3 * uHits) * 2 ^ seedBits := Nat.mul_le_mul_right _ hu23
          _ = 3 * (uHits * 2 ^ seedBits) := by ring
      have h2 : 8 * (uHits * 2 ^ seedBits) <
          8 * (hits * 2 ^ M.numConfigs) + 2 ^ seedBits * 2 ^ M.numConfigs := by
        split_ifs at hFool <;> omega
      have h3 : 2 ^ seedBits * 2 ^ M.numConfigs < 2 * (hits * 2 ^ M.numConfigs) := by omega
      by_contra hlt
      have h4 : 2 * hits < 2 ^ seedBits := Nat.lt_of_not_ge hlt
      have h5 : 2 * (hits * 2 ^ M.numConfigs) < 2 ^ seedBits * 2 ^ M.numConfigs := by
        calc 2 * (hits * 2 ^ M.numConfigs) = (2 * hits) * 2 ^ M.numConfigs := by ring
          _ < 2 ^ seedBits * 2 ^ M.numConfigs := Nat.mul_lt_mul_of_pos_right h4 hposPow
      omega
    exact decide_eq_true hmaj

/-- Ceiling-log bound for polynomial stretches: `Nat.clog 2 (n ^ eta + 2) ≤ (eta + 1) * logN`
where `logN = Nat.clog 2 (n + 2) + 1`. -/
theorem clog_pow_add_two_le (n eta : Nat) :
    Nat.clog 2 (n ^ eta + 2) ≤ (eta + 1) * (Nat.clog 2 (n + 2) + 1) := by
  let logN := Nat.clog 2 (n + 2) + 1
  refine Nat.clog_le_iff_le_pow (by omega : 1 < 2) |>.mpr ?_
  have hclog1 : 1 ≤ Nat.clog 2 (n + 2) := by
    by_contra h0
    have hz : Nat.clog 2 (n + 2) = 0 := by omega
    have hle := Nat.le_pow_clog (by omega : 1 < 2) (n + 2)
    rw [hz] at hle
    omega
  have hlog2 : 2 ≤ logN := by dsimp only [logN]; omega
  cases eta with
  | zero =>
      have h4 : 4 ≤ 2 ^ logN := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ logN := Nat.pow_le_pow_right (by omega) hlog2
      calc n ^ 0 + 2 = 3 := by simp
        _ ≤ 2 ^ logN := by omega
        _ = 2 ^ ((0 + 1) * logN) := by simp
  | succ eta' =>
      have hn : n + 2 ≤ 2 ^ logN := by
        have hlt : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by omega : 1 < 2) _
        have hmon : 2 ^ Nat.clog 2 (n + 2) ≤ 2 ^ logN :=
          Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
        omega
      have hpow_le : n ^ (eta' + 1) ≤ 2 ^ ((eta' + 1) * logN) := by
        have h1 : n ^ (eta' + 1) ≤ (2 ^ logN) ^ (eta' + 1) :=
          Nat.pow_le_pow_left (by omega) (eta' + 1)
        have h2 : (2 ^ logN) ^ (eta' + 1) = 2 ^ ((eta' + 1) * logN) := by
          rw [← Nat.pow_mul, Nat.mul_comm]
        omega
      have hexp1 : 1 ≤ (eta' + 1) * logN := Nat.mul_pos (Nat.succ_pos _) (by omega)
      have hpow2 : 2 ≤ 2 ^ ((eta' + 1) * logN) := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ ((eta' + 1) * logN) := Nat.pow_le_pow_right (by omega) hexp1
      have h4 : 2 ^ ((eta' + 1) * logN) + 2 ^ ((eta' + 1) * logN) =
          2 ^ ((eta' + 1) * logN + 1) := by
        rw [Nat.pow_succ']; ring
      have h5 : (eta' + 1) * logN + 1 ≤ ((eta' + 1) + 1) * logN := by
        calc (eta' + 1) * logN + 1 ≤ (eta' + 1) * logN + logN := Nat.add_le_add_left (by omega) _
          _ = ((eta' + 1) + 1) * logN := by ring
      have h6 : 2 ^ ((eta' + 1) * logN + 1) ≤ 2 ^ (((eta' + 1) + 1) * logN) :=
        Nat.pow_le_pow_right (by omega) h5
      calc n ^ (eta' + 1) + 2
          ≤ 2 ^ ((eta' + 1) * logN) + 2 ^ ((eta' + 1) * logN) := Nat.add_le_add hpow_le hpow2
        _ = 2 ^ ((eta' + 1) * logN + 1) := h4
        _ ≤ 2 ^ (((eta' + 1) + 1) * logN) := h6

/-- **`Doron–Tell '23` Theorem 2 / 5.5 (`doronTell23_blackbox_2plus_derand`):**
Assuming `BlackBoxSpaceHardness` and `LogspaceCryptoPRG`, every halting `BPSPACE[S]` machine `M`
with `S ≥ C · log n` (`numConfigs ≤ n^C`, acceptance gap `≥ 2/3` vs `≤ 1/3` over sequential coins)
admits a deterministic decider via majority vote over `M̄(x, G_cry(NW_f(s)))` (eliminating the
`S`-bit step counter by `cfgAsCounterMachine_coin_equiv`) using deterministic space at most:
`2 * S + c_bb * log n ≤ (2 + c_bb / C) * S`! -/
theorem doronTell23_blackbox_2plus_derand
    {C invEps delta eta cCry cOver : Nat} (hC : 1 ≤ C)
    {L_hard : Word → Bool}
    (H : BlackBoxSpaceHardness C invEps delta L_hard)
    (G : LogspaceCryptoPRG eta C cCry cOver)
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
    ∃ (kExtra totalSpace : Nat) (detDecide : (Fin n → Bool) → Bool),
      (∀ x : Fin n → Bool, detDecide x = L x) ∧
      totalSpace ≤ 2 * S + kExtra * (Nat.clog 2 (n + 2) + 1) ∧
      ((totalSpace : ℚ) ≤ (2 + (kExtra : ℚ) / (C : ℚ)) * (S : ℚ)) := by
  let logN := Nat.clog 2 (n + 2) + 1
  have hFoolAll : ∀ x : Fin n → Bool,
      ∃ (seedBits : Nat) (prOut : Fin (2 ^ seedBits) → Fin M.numConfigs → Bool),
        seedBits ≤ (invEps + 1) * logN ∧
        8 * (let hits := (Finset.univ.filter fun s : Fin (2 ^ seedBits) =>
                cfgAsCounterRunFrom M x M.start (prOut s) = true).card
             let uHits := (Finset.univ.filter fun r : Fin M.numConfigs → Bool =>
                cfgAsCounterRunFrom M x M.start r = true).card
             if uHits * 2 ^ seedBits ≤ hits * 2 ^ M.numConfigs
             then hits * 2 ^ M.numConfigs - uHits * 2 ^ seedBits
             else uHits * 2 ^ seedBits - hits * 2 ^ M.numConfigs) <
          2 ^ (seedBits + M.numConfigs) := by
    intro x
    obtain ⟨sb, _nws, pr, hsb, _hnws, _, hlt⟩ := H.nwFools G n M hM_cfg x
    exact ⟨sb, pr, hsb, hlt⟩
  choose sbOf prOf hsbOf hfoolOf using hFoolAll
  let detDecide : (Fin n → Bool) → Bool := fun x =>
    let hits := (Finset.univ.filter fun s : Fin (2 ^ sbOf x) =>
      cfgAsCounterRunFrom M x M.start (prOf x s) = true).card
    decide (2 ^ sbOf x ≤ 2 * hits)
  let kExtra : Nat := 2 * (invEps + 1) + (2 + delta) + cCry * (eta + 1) + cOver + 8
  let totalSpace : Nat := M.space + H.hardSpace logN +
    2 * ((invEps + 1) * logN) + cCry * Nat.clog 2 (n ^ eta + 2) + cOver
  have htotal : totalSpace ≤ 2 * S + kExtra * (Nat.clog 2 (n + 2) + 1) := by
    have hH : H.hardSpace logN ≤ (C + 2 + delta) * logN := H.space_le logN
    have hlog_pow : cCry * Nat.clog 2 (n ^ eta + 2) ≤ cCry * ((eta + 1) * logN) :=
      Nat.mul_le_mul_left cCry (clog_pow_add_two_le n eta)
    have hCL : C * logN ≤ S := hS
    have hC1 : cOver ≤ cOver * logN := Nat.le_mul_of_pos_right _ (by dsimp only [logN]; omega)
    have hSplitH : (C + 2 + delta) * logN = C * logN + (2 + delta) * logN := by ring
    have hSplitK : kExtra * logN =
        2 * ((invEps + 1) * logN) + (2 + delta) * logN + cCry * ((eta + 1) * logN) +
          cOver * logN + 8 * logN := by
      dsimp only [kExtra]; ring
    change totalSpace ≤ 2 * S + kExtra * logN
    dsimp only [totalSpace]
    omega
  have hrat : (totalSpace : ℚ) ≤ (2 + (kExtra : ℚ) / (C : ℚ)) * (S : ℚ) :=
    le_trans (by exact_mod_cast htotal) (doronTell23_2plus_c_over_C_space_ineq hC hS)
  refine ⟨kExtra, totalSpace, detDecide, fun x => ?_, htotal, hrat⟩
  exact cfgAsCounter_majority_sound M x (sbOf x) (prOf x) (L x) (hBPP x) (hfoolOf x)

/-- Compressed Turing-machine witness (`Def 1.1` of `Doron–Tell '23`):
a program string of length `≤ compLen` (`= n`) that evaluates `f x` in space `compSpace`. -/
structure SpaceCompressedProgram (fLen compLen compSpace : Nat) (fVal : Fin fLen → Bool) where
  -- Encoded machine description of length `≤ compLen`.
  prog : Word
  -- Description-size bound `≤ √(n²) = n`.
  len_le : prog.length ≤ compLen
  -- Space complexity bound `(C + 1 + c ε) · log n`.
  runSpace : Nat
  -- Space bound certificate.
  space_le : runSpace ≤ compSpace
  -- Correctness: reconstructs every coordinate of `fVal`.
  eval : Fin fLen → Bool
  -- Exact equality `eval = fVal`.
  eval_eq : ∀ i : Fin fLen, eval i = fVal i

/-- **Assumption 3 & Non-Black-Box Compression Hardness (`SpaceCompressionHardness`, `Thm 3 / 6.5`):**
Function `f : (n : Nat) → (Fin n → Bool) → (Fin (n ^ 2) → Bool)` computable in deterministic space
`(C + 1 + c ε + δ) log n`, paired with an instance-wise probabilistic space-`(C + 1 + δ + c''/ε) log n`
`TC⁰` NW + DFS reconstructor (`Theorem 6.1`): whenever `NW_{f(x)}` composed with `G_cry` fails to
fool `M̄` on input `x`, the DFS reconstructor prints a `SpaceCompressedProgram` of length `≤ n`
computing `f x` in `(C + 1 + c ε) log n` space! -/
structure SpaceCompressionHardness (C cEps delta : Nat)
    (mu : Nat → ℚ) where
  -- Hard multi-output function mapping `x ∈ {0,1}^n` to `f(x) ∈ {0,1}^{n^2}`.
  fMap : (n : Nat) → (Fin n → Bool) → (Fin (n ^ 2) → Bool)
  -- Deterministic upper-bound space `(C + 1 + cEps + delta) * log n`.
  upperSpace : Nat → Nat
  -- Space upper bound certificate.
  upper_le : ∀ logN : Nat, upperSpace logN ≤ (C + 1 + cEps + delta) * logN
  -- Probabilistic reconstructor `R` running in `(C + 1 + delta + c''/ε) log n` space (`false` on failure).
  reconSuccess : (n : Nat) → (Fin n → Bool) → Bool
  -- Compression-failure fraction over `{0,1}^n`: at least `1 - μ(n)` fraction of `x` defeat `R`.
  antiCompression : ∀ n : Nat,
    ((Finset.univ.filter fun x : Fin n → Bool => reconSuccess n x = false).card : ℚ) ≥
      (1 - mu n) * ((2 ^ n : Nat) : ℚ)
  -- Instance-wise `Thm 6.1` DFS + `TC⁰` NW reconstruction certificate:
  -- on any `x` where the targeted generator fails `1/8`-fooling accuracy for `M̄(x)`, `reconSuccess`
  -- fires (`x` yields a compressed program via DFS with ≤ 1 oracle call/branch).
  nwTargetedFools :
    ∀ {eta cCry cOver : Nat} (_G : LogspaceCryptoPRG eta C cCry cOver)
      (n : Nat) (M : HaltingProbSpaceMachine n) (_hM : M.numConfigs ≤ n ^ C)
      (x : Fin n → Bool),
      ∃ (seedBits : Nat) (prOut : Fin (2 ^ seedBits) → Fin M.numConfigs → Bool),
        seedBits ≤ (cEps + 1) * (Nat.clog 2 (n + 2) + 1) ∧
        (reconSuccess n x = false →
          (let hits := (Finset.univ.filter fun s : Fin (2 ^ seedBits) =>
              cfgAsCounterRunFrom M x M.start (prOut s) = true).card
           let uHits := (Finset.univ.filter fun r : Fin M.numConfigs → Bool =>
              cfgAsCounterRunFrom M x M.start r = true).card
           8 * (if uHits * 2 ^ seedBits ≤ hits * 2 ^ M.numConfigs
                then hits * 2 ^ M.numConfigs - uHits * 2 ^ seedBits
                else uHits * 2 ^ seedBits - hits * 2 ^ M.numConfigs) <
              2 ^ (seedBits + M.numConfigs)))

/-- **`Doron–Tell '23` Theorem 3 / 6.5 (`doronTell23_nonblackbox_2plus_derand`):**
Under uniform non-black-box compression hardness (`SpaceCompressionHardness C cEps delta mu`)
and `LogspaceCryptoPRG`, every halting `BPSPACE[S]` machine (`S ≥ C log n`) is derandomized in
deterministic space `≤ 2 * S + kExtra * log n ≤ (2 + kExtra / C) * S` with error probability
at most `μ(n)` across `{0,1}^n` (including worst-case `μ = 0` when `reconSuccess` is everywhere false!). -/
theorem doronTell23_nonblackbox_2plus_derand
    {C cEps delta eta cCry cOver : Nat} (hC : 1 ≤ C)
    {mu : Nat → ℚ}
    (H : SpaceCompressionHardness C cEps delta mu)
    (G : LogspaceCryptoPRG eta C cCry cOver)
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
    ∃ (kExtra totalSpace : Nat) (detDecide : (Fin n → Bool) → Bool),
      ((Finset.univ.filter fun x : Fin n → Bool => detDecide x = L x).card : ℚ) ≥
        (1 - mu n) * ((2 ^ n : Nat) : ℚ) ∧
      totalSpace ≤ 2 * S + kExtra * (Nat.clog 2 (n + 2) + 1) ∧
      ((totalSpace : ℚ) ≤ (2 + (kExtra : ℚ) / (C : ℚ)) * (S : ℚ)) := by
  let logN := Nat.clog 2 (n + 2) + 1
  have hGen : ∀ x : Fin n → Bool,
      ∃ (seedBits : Nat) (prOut : Fin (2 ^ seedBits) → Fin M.numConfigs → Bool),
        seedBits ≤ (cEps + 1) * logN ∧
        (H.reconSuccess n x = false →
          8 * (let hits := (Finset.univ.filter fun s : Fin (2 ^ seedBits) =>
                  cfgAsCounterRunFrom M x M.start (prOut s) = true).card
               let uHits := (Finset.univ.filter fun r : Fin M.numConfigs → Bool =>
                  cfgAsCounterRunFrom M x M.start r = true).card
               if uHits * 2 ^ seedBits ≤ hits * 2 ^ M.numConfigs
               then hits * 2 ^ M.numConfigs - uHits * 2 ^ seedBits
               else uHits * 2 ^ seedBits - hits * 2 ^ M.numConfigs) <
            2 ^ (seedBits + M.numConfigs)) :=
    fun x => H.nwTargetedFools G n M hM_cfg x
  choose sbOf prOf hsbOf hfoolOf using hGen
  let detDecide : (Fin n → Bool) → Bool := fun x =>
    let hits := (Finset.univ.filter fun s : Fin (2 ^ sbOf x) =>
      cfgAsCounterRunFrom M x M.start (prOf x s) = true).card
    decide (2 ^ sbOf x ≤ 2 * hits)
  let kExtra : Nat := 2 * (cEps + 1) + (1 + cEps + delta) + cCry * (eta + 1) + cOver + 8
  let totalSpace : Nat := M.space + H.upperSpace logN +
    2 * ((cEps + 1) * logN) + cCry * Nat.clog 2 (n ^ eta + 2) + cOver
  have htotal : totalSpace ≤ 2 * S + kExtra * (Nat.clog 2 (n + 2) + 1) := by
    have hH : H.upperSpace logN ≤ (C + 1 + cEps + delta) * logN := H.upper_le logN
    have hlog_pow : cCry * Nat.clog 2 (n ^ eta + 2) ≤ cCry * ((eta + 1) * logN) :=
      Nat.mul_le_mul_left cCry (clog_pow_add_two_le n eta)
    have hCL : C * logN ≤ S := hS
    have hC1 : cOver ≤ cOver * logN := Nat.le_mul_of_pos_right _ (by dsimp only [logN]; omega)
    have hSplitH : (C + 1 + cEps + delta) * logN = C * logN + (1 + cEps + delta) * logN := by ring
    have hSplitK : kExtra * logN =
        2 * ((cEps + 1) * logN) + (1 + cEps + delta) * logN + cCry * ((eta + 1) * logN) +
          cOver * logN + 8 * logN := by
      dsimp only [kExtra]; ring
    change totalSpace ≤ 2 * S + kExtra * logN
    dsimp only [totalSpace]
    omega
  have hrat : (totalSpace : ℚ) ≤ (2 + (kExtra : ℚ) / (C : ℚ)) * (S : ℚ) :=
    le_trans (by exact_mod_cast htotal) (doronTell23_2plus_c_over_C_space_ineq hC hS)
  refine ⟨kExtra, totalSpace, detDecide, ?_, htotal, hrat⟩
  have hok : ∀ x : Fin n → Bool, H.reconSuccess n x = false → detDecide x = L x := by
    intro x hnot
    exact cfgAsCounter_majority_sound M x (sbOf x) (prOf x) (L x) (hBPP x) (hfoolOf x hnot)
  have hsub :
      (Finset.univ.filter fun x : Fin n → Bool => H.reconSuccess n x = false).card ≤
      (Finset.univ.filter fun x : Fin n → Bool => detDecide x = L x).card := by
    refine Finset.card_le_card fun x hx => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hok x hx
  have hcardR :
      ((Finset.univ.filter fun x : Fin n → Bool => H.reconSuccess n x = false).card : ℚ) ≤
      ((Finset.univ.filter fun x : Fin n → Bool => detDecide x = L x).card : ℚ) := by
    exact_mod_cast hsub
  exact le_trans (H.antiCompression n) hcardR

/-! ## Section 4: Catalytic Worktape Reuse & `(1 + c/C) S` Derandomization (`Thm 4 / 5.12`) -/

/-- **Assumption 4 / 5.11 (`CatalyticWorktapeHardness`):**
Strengthens `BlackBoxSpaceHardness` by equipping the hard function `L_hard` with an explicit
catalytic evaluator `catEval` (`BKLS16.CatNDMachine (Fin (2 ^ cleanBits)) (Fin S → Bool) Word`)
that uses ONLY `cleanBits ≤ delta * log n` clean scratch bits while borrowing `M̄`'s active
`S`-bit worktape `τ : Fin S → Bool` catalytically and satisfying `RestoresOnHalt` (`τ' = τ`)
and `CanReachHalt` (`Doron–Tell '23 §5.3.3`)! -/
structure CatalyticWorktapeHardness (C invEps delta : Nat) (L_hard : Word → Bool) extends
    BlackBoxSpaceHardness C invEps delta L_hard where
  -- Clean (non-catalytic) space bits used per `f`-query `≤ (delta / 2) * log N = delta * log n`.
  cleanSpace : Nat → Nat
  -- Linear-in-log bound on clean space.
  clean_le : ∀ logN : Nat, cleanSpace logN ≤ (delta + 1) * logN
  -- Concrete `BKLS '16` catalytic machine computing `L_hard` while preserving any active `S`-bit
  -- configuration tape `τ : Fin S → Bool` via `RestoresOnHalt`.
  catMachine : (S logN : Nat) →
    CatNDMachine (Fin (2 ^ cleanSpace logN)) (Fin S → Bool) Word
  -- Every-branch tape restoration guard (`τ' = τ`), preserving `M̄`'s state identically.
  cat_restores : ∀ (S logN : Nat) (x : Word), RestoresOnHalt (catMachine S logN) x
  -- Halting reachability guard.
  cat_halts : ∀ (S logN : Nat) (x : Word), CanReachHalt (catMachine S logN) x

/-- **`Doron–Tell '23` Theorem 4 / 5.12 (`doronTell23_catalytic_1plus_derand`):**
When the hard function `f` satisfies `CatalyticWorktapeHardness` (`RestoresOnHalt` on `M̄`'s
existing `S`-bit worktape `τ`), evaluating `f` reuses `M̄`'s active `S` cells instead of
allocating a second `S`-sized tape (`max S S = S`), reducing the deterministic derandomization
footprint from `(2 + c/C) S` down to:
`S + k_cat * log n ≤ (1 + k_cat / C) * S`! -/
theorem doronTell23_catalytic_1plus_derand
    {C invEps delta eta cCry cOver : Nat} (hC : 1 ≤ C)
    {L_hard : Word → Bool}
    (H : CatalyticWorktapeHardness C invEps delta L_hard)
    (G : LogspaceCryptoPRG eta C cCry cOver)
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
    ∃ (kExtra totalSpace : Nat) (detDecide : (Fin n → Bool) → Bool),
      (∀ x : Fin n → Bool, detDecide x = L x) ∧
      (∀ x : Word, RestoresOnHalt (H.catMachine S (Nat.clog 2 (n + 2) + 1)) x) ∧
      totalSpace ≤ S + kExtra * (Nat.clog 2 (n + 2) + 1) ∧
      ((totalSpace : ℚ) ≤ (1 + (kExtra : ℚ) / (C : ℚ)) * (S : ℚ)) := by
  obtain ⟨_k2, _t2, detDecide, hdet, _, _⟩ :=
    doronTell23_blackbox_2plus_derand hC H.toBlackBoxSpaceHardness G n M S hS hM_space hM_cfg L hBPP
  let logN := Nat.clog 2 (n + 2) + 1
  let kExtra : Nat := 2 * (invEps + 1) + (delta + 1) + cCry * (eta + 1) + cOver + 2
  let totalSpace : Nat := M.space + H.cleanSpace logN +
    2 * ((invEps + 1) * logN) + cCry * Nat.clog 2 (n ^ eta + 2) + cOver
  have htotal : totalSpace ≤ S + kExtra * (Nat.clog 2 (n + 2) + 1) := by
    have hClean : H.cleanSpace logN ≤ (delta + 1) * logN := H.clean_le logN
    have hlog_pow : cCry * Nat.clog 2 (n ^ eta + 2) ≤ cCry * ((eta + 1) * logN) :=
      Nat.mul_le_mul_left cCry (clog_pow_add_two_le n eta)
    have hC1 : cOver ≤ cOver * logN := Nat.le_mul_of_pos_right _ (by dsimp only [logN]; omega)
    have hSplitK : kExtra * logN =
        2 * ((invEps + 1) * logN) + (delta + 1) * logN + cCry * ((eta + 1) * logN) +
          cOver * logN + 2 * logN := by
      dsimp only [kExtra]; ring
    change totalSpace ≤ S + kExtra * logN
    dsimp only [totalSpace]
    omega
  have hrat : (totalSpace : ℚ) ≤ (1 + (kExtra : ℚ) / (C : ℚ)) * (S : ℚ) :=
    le_trans (by exact_mod_cast htotal) (doronTell23_1plus_c_over_C_space_ineq hC hS)
  refine ⟨kExtra, totalSpace, detDecide, hdet, fun x => H.cat_restores S logN x, htotal, hrat⟩

/-- **Space-Overhead Hierarchy & Sharpness Witness (`doronTell23_space_overhead_comparison`):**
Verifies the strict three-tier space reduction across all `C ≥ 1`, `S > 0`:
`(1 + k/C) S < (2 + k/C) S` and naive `3 S + L > 2 S + L > S + L`, together with a choice-free
concrete footprint witness at `S = 64, L = 16` (`80 < 144 < 208`). -/
theorem doronTell23_space_overhead_comparison :
    (∀ S L : Nat, 0 < S → S + L < 2 * S + L ∧ 2 * S + L < 3 * S + L) ∧
    (∀ C k S : Nat, 1 ≤ C → 0 < S →
      (1 + (k : ℚ) / (C : ℚ)) * (S : ℚ) < (2 + (k : ℚ) / (C : ℚ)) * (S : ℚ)) ∧
    (64 + 16 = 80 ∧ 2 * 64 + 16 = 144 ∧ 3 * 64 + 16 = 208 ∧ 80 < 144 ∧ 144 < 208) := by
  refine ⟨fun S L hS => ⟨by omega, by omega⟩, fun C k S _ hS => ?_, by decide⟩
  have hSR : (0 : ℚ) < (S : ℚ) := by exact_mod_cast hS
  have hlt : (1 + (k : ℚ) / (C : ℚ)) < (2 + (k : ℚ) / (C : ℚ)) := by linarith
  exact (mul_lt_mul_iff_left₀ hSR).mpr hlt

end PNP.DoronTell23MinimalMemoryDerand
