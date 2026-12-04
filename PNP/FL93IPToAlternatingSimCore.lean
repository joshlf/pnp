/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Lemmas
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.FL93PublicCoinInteractiveCore

/-!
# Fortnow–Lund (1993) Bidirectional Simulation Core: `IP ↔ ATISP`

This module proves the two core simulation directions of Lance Fortnow and Carsten Lund,
*Interactive proof systems and alternating time—space complexity* (*Theoretical Computer Science*
113(1):55–73, 1993, `doi:10.1016/0304-3975(93)90210-k`):

## Contents

1. **Direction 1 — Public-Coin `IP` to Alternating Time–Space (`fl93_ip_to_alternating_exact`,
   `fl93_ip_to_alternating_sim`):** Given any finite-round `PublicCoinVerifier V` and any integer
   acceptance threshold `K ≤ V.coinCard ^ V.rounds`, constructs a concrete binary-branching
   `AltTimeSpaceMachine` using binary-tree budget splitting across the verifier's coin tree.
   Proves exact equivalence `(ipSimMachine V K).accepts = true ↔ K ≤ bellmanCount ...` and
   derives exact language decision for any completeness/soundness gap `s < c` via the ceiling
   threshold `K = ⌈c · C ^ r⌉`.
2. **Finite-Field Lagrange Interpolation & Line Linearization (`lagrange1`, `lagrangeGrid`, `lde`,
   `ldeLinePoly`):** Univariate and `m`-dimensional radix-`B` Lagrange low-degree extensions over
   `ZMod p`, together with the degree-preserving Shamir–Fortnow–Lund line restriction
   `ldeLinePoly` of degree `≤ m · (B - 1)`.
3. **Abstract Sum-Check Tower (`SumCheckTower`, `sepTower`, `sumCheckPred`):** Modular `k`-round
   sum-check verifier combinator with exact completeness (`= 1`) and unconditional Schwartz–Zippel
   soundness (`≤ k · d / p + ε`) via univariate polynomial root bounds over `ZMod p`.
4. **Direction 2 — Arithmetizing `AltGridMachine m B` into Public-Coin `IP`
   (`fl93ArithVerifier`, `fl93ArithVerifier_completeness`, `fl93ArithVerifier_soundness`):**
   Layer-by-layer sum-check (`2 * m` rounds of degree `≤ 2 * (B - 1)`) paired with line
   linearization (`1` round of degree `≤ m * (B - 1)`), preventing exponential degree blowup
   across `T` alternating layers. Proves exact completeness `= 1`, unconditional soundness
   `≤ 5 · T · m · (B - 1) / p`, and Bertrand-postulate prime selection (`exists_fl93_prime`)
   ensuring soundness `≤ 1 / 3` with field bit-width `O(log(T · m · B))`.

## Scope Note

In Direction 2, the arithmetized wiring predicates `wiringAnd` and `wiringOr` are defined
mathematically via their global low-degree extension sums over `Fin m → Fin B`, while the
`PublicCoinVerifier` resource fields (`timeBound`, `spaceBound`) track the protocol's round,
degree, coordinate-storage, and field-arithmetic budgets (matching the uniform local-evaluation
model of GKR / Fortnow–Lund).
-/

namespace PNP.FL93IPToAlternatingSimCore

open PNP.FL93PublicCoinInteractiveCore

/-! ## Section 1: Direction 1 — Exact Binary-Tree Budget-Splitting Simulation (`IP → ATISP`) -/

/-- Phase of the binary-branching alternating simulator for a public-coin interactive protocol. -/
inductive SimPhase where
  -- Existentially guessing bits of the current prover message `m_i`.
  | guessMsg
  -- Existentially guessing bits of the left-half coin-sum budget `leftBudget`.
  | guessSplit
  -- Universally branching on the next coin bit (`0` = left half, `1` = right half).
  | branchCoin
  -- Early-decided terminal state (`true` = accept, `false` = reject).
  | halted (ans : Bool)
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance on `SimPhase` of cardinality `5`. -/
instance : Fintype SimPhase where
  elems := {.guessMsg, .guessSplit, .branchCoin, .halted false, .halted true}
  complete := by
    intro x
    cases x with
    | guessMsg => simp
    | guessSplit => simp
    | branchCoin => simp
    | halted b => cases b <;> simp

/-- Cardinality of `SimPhase` is `5`. -/
theorem card_simPhase : Fintype.card SimPhase = 5 := by decide

/-- Bit-width needed to index a prover message in `Fin M` (`M ≤ 2 ^ msgBits M`). -/
def msgBits (M : Nat) : Nat := Nat.clog 2 M

/-- Bit-width needed to index a verifier coin in `Fin C` (`C ≤ 2 ^ coinBits C`). -/
def coinBits (C : Nat) : Nat := Nat.clog 2 C

/-- Bit-width needed to represent any coin-sum budget in `0..C ^ r` (`C ^ r + 1 ≤ 2 ^ budgetBits C r`). -/
def budgetBits (C r : Nat) : Nat := Nat.clog 2 (C ^ r + 1)

/-- Number of alternating steps spent per interactive round in `ipSimMachine`. -/
def simStepsPerRound (M C r : Nat) : Nat :=
  msgBits M + coinBits C * (budgetBits C r + 1)

/-- Total alternating time bound of `ipSimMachine V K`. -/
def simTimeBound (V : PublicCoinVerifier) : Nat :=
  V.rounds * simStepsPerRound V.msgCard V.coinCard V.rounds

/-- Configuration space of the alternating simulator for `V : PublicCoinVerifier`. -/
structure SimCfg (V : PublicCoinVerifier) where
  -- Current interactive round index `0..V.rounds`.
  roundIdx : Fin (V.rounds + 1)
  -- Chosen prover messages for completed rounds.
  msgs : Fin V.rounds → Fin V.msgCard
  -- Chosen verifier coins for completed rounds.
  coins : Fin V.rounds → Fin V.coinCard
  -- Current target accepting-coin count `0..V.coinCard ^ V.rounds`.
  budget : Fin (V.coinCard ^ V.rounds + 1)
  -- Current control phase.
  phase : SimPhase
  -- Bit counter inside `guessMsg` or `guessSplit`.
  bitIdx : Fin (max (msgBits V.msgCard) (budgetBits V.coinCard V.rounds) + 1)
  -- Partial integer accumulator being guessed bit-by-bit.
  accVal : Fin (2 ^ max (msgBits V.msgCard) (budgetBits V.coinCard V.rounds))
  -- Coin-tree bit depth `0..coinBits V.coinCard`.
  coinDepth : Fin (coinBits V.coinCard + 1)
  -- Partial coin index formed by the top `coinDepth` bits.
  coinPrefix : Fin (2 ^ coinBits V.coinCard)
  deriving DecidableEq

/-- Explicit equivalence flattening `SimCfg V` into a nested product of `Fin` types. -/
def simCfgEquiv (V : PublicCoinVerifier) :
    SimCfg V ≃
      Fin (V.rounds + 1) × (Fin V.rounds → Fin V.msgCard) × (Fin V.rounds → Fin V.coinCard) ×
      Fin (V.coinCard ^ V.rounds + 1) × SimPhase ×
      Fin (max (msgBits V.msgCard) (budgetBits V.coinCard V.rounds) + 1) ×
      Fin (2 ^ max (msgBits V.msgCard) (budgetBits V.coinCard V.rounds)) ×
      Fin (coinBits V.coinCard + 1) × Fin (2 ^ coinBits V.coinCard) where
  toFun c :=
    (c.roundIdx, c.msgs, c.coins, c.budget, c.phase, c.bitIdx, c.accVal, c.coinDepth, c.coinPrefix)
  invFun t :=
    ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1,
      t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2⟩
  left_inv c := by cases c; rfl
  right_inv _ := rfl

/-- `Fintype` instance for `SimCfg V` transferred via `simCfgEquiv V`. -/
instance (V : PublicCoinVerifier) : Fintype (SimCfg V) :=
  Fintype.ofEquiv _ (simCfgEquiv V).symm

/-- Explicit configuration space bound (in bits) of `ipSimMachine V K`. -/
def simSpaceBound (V : PublicCoinVerifier) : Nat :=
  let bM := msgBits V.msgCard
  let bC := coinBits V.coinCard
  let bK := budgetBits V.coinCard V.rounds
  let bMax := max bM bK
  Nat.clog 2 (V.rounds + 1) + V.rounds * bM + V.rounds * bC + bK + 3 +
    Nat.clog 2 (bMax + 1) + bMax + Nat.clog 2 (bC + 1) + bC

/-- Cardinality of `SimCfg V` is bounded above by `2 ^ simSpaceBound V`. -/
theorem card_simCfg_le (V : PublicCoinVerifier) :
    Fintype.card (SimCfg V) ≤ 2 ^ simSpaceBound V := by
  let bM := msgBits V.msgCard
  let bC := coinBits V.coinCard
  let bK := budgetBits V.coinCard V.rounds
  let bMax := max bM bK
  rw [Fintype.card_congr (simCfgEquiv V)]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, card_simPhase]
  have h1 : V.rounds + 1 ≤ 2 ^ Nat.clog 2 (V.rounds + 1) := Nat.le_pow_clog Nat.one_lt_two _
  have h2 : V.msgCard ^ V.rounds ≤ 2 ^ (V.rounds * bM) := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two V.msgCard) V.rounds
  have h3 : V.coinCard ^ V.rounds ≤ 2 ^ (V.rounds * bC) := by
    rw [Nat.mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two V.coinCard) V.rounds
  have h4 : V.coinCard ^ V.rounds + 1 ≤ 2 ^ bK := Nat.le_pow_clog Nat.one_lt_two _
  have h5 : 5 ≤ 2 ^ 3 := by decide
  have h6 : bMax + 1 ≤ 2 ^ Nat.clog 2 (bMax + 1) := Nat.le_pow_clog Nat.one_lt_two _
  have h7 : 2 ^ bMax ≤ 2 ^ bMax := le_rfl
  have h8 : bC + 1 ≤ 2 ^ Nat.clog 2 (bC + 1) := Nat.le_pow_clog Nat.one_lt_two _
  have h9 : 2 ^ bC ≤ 2 ^ bC := le_rfl
  have hprod :
      (V.rounds + 1) * (V.msgCard ^ V.rounds * (V.coinCard ^ V.rounds *
        ((V.coinCard ^ V.rounds + 1) * (5 * ((bMax + 1) * (2 ^ bMax * ((bC + 1) * 2 ^ bC))))))) ≤
      2 ^ Nat.clog 2 (V.rounds + 1) * (2 ^ (V.rounds * bM) * (2 ^ (V.rounds * bC) *
        (2 ^ bK * (2 ^ 3 * (2 ^ Nat.clog 2 (bMax + 1) * (2 ^ bMax *
          (2 ^ Nat.clog 2 (bC + 1) * 2 ^ bC))))))) := by
    exact Nat.mul_le_mul h1 (Nat.mul_le_mul h2 (Nat.mul_le_mul h3
      (Nat.mul_le_mul h4 (Nat.mul_le_mul h5 (Nat.mul_le_mul h6
        (Nat.mul_le_mul h7 (Nat.mul_le_mul h8 h9)))))))
  refine le_trans hprod ?_
  unfold simSpaceBound
  simp only [pow_add]
  exact le_of_eq (by ring)

/-- Single binary transition step of the IP-to-alternation simulator on branch bit `b : Bool`. -/
def simStep (V : PublicCoinVerifier) (b : Bool) (c : SimCfg V) : SimCfg V :=
  let bM := msgBits V.msgCard
  let bC := coinBits V.coinCard
  let bK := budgetBits V.coinCard V.rounds
  let bMax := max bM bK
  let bitVal : Nat := if b then 1 else 0
  let zeroBit : Fin (bMax + 1) := ⟨0, Nat.zero_lt_succ _⟩
  let zeroAcc : Fin (2 ^ bMax) := ⟨0, Nat.two_pow_pos _⟩
  let zeroDepth : Fin (bC + 1) := ⟨0, Nat.zero_lt_succ _⟩
  let zeroPref : Fin (2 ^ bC) := ⟨0, Nat.two_pow_pos _⟩
  match c.phase with
  | .halted _ => c
  | .guessMsg =>
      if hround : c.roundIdx.val < V.rounds then
        if hbit : c.bitIdx.val < bM then
          let nextVal := 2 * c.accVal.val + bitVal
          if hlast : c.bitIdx.val + 1 = bM then
            if hm : nextVal < V.msgCard then
              let msgs' := Function.update c.msgs ⟨c.roundIdx.val, hround⟩ ⟨nextVal, hm⟩
              if hbC : bC = 0 then
                -- Only one coin (`0 : Fin V.coinCard`); finish round immediately.
                let coins' := Function.update c.coins ⟨c.roundIdx.val, hround⟩ ⟨0, V.coinCard_pos⟩
                { c with
                    roundIdx := ⟨c.roundIdx.val + 1, Nat.succ_lt_succ hround⟩
                    msgs := msgs'
                    coins := coins'
                    phase := SimPhase.guessMsg
                    bitIdx := zeroBit
                    accVal := zeroAcc
                    coinDepth := zeroDepth
                    coinPrefix := zeroPref }
              else
                { c with
                    msgs := msgs'
                    phase := if bK = 0 then SimPhase.branchCoin else SimPhase.guessSplit
                    bitIdx := zeroBit
                    accVal := zeroAcc
                    coinDepth := zeroDepth
                    coinPrefix := zeroPref }
            else
              { c with phase := SimPhase.halted false }
          else
            if hacc : nextVal < 2 ^ bMax then
              { c with
                  bitIdx := ⟨c.bitIdx.val + 1, by omega⟩
                  accVal := ⟨nextVal, hacc⟩ }
            else
              { c with phase := SimPhase.halted false }
        else
          { c with phase := SimPhase.halted false }
      else
        c
  | .guessSplit =>
      if hbit : c.bitIdx.val < bK then
        let nextVal := 2 * c.accVal.val + bitVal
        if hacc : nextVal < 2 ^ bMax then
          if hlast : c.bitIdx.val + 1 = bK then
            { c with
                phase := SimPhase.branchCoin
                bitIdx := zeroBit
                accVal := ⟨nextVal, hacc⟩ }
          else
            { c with
                bitIdx := ⟨c.bitIdx.val + 1, by omega⟩
                accVal := ⟨nextVal, hacc⟩ }
        else
          { c with phase := SimPhase.halted false }
      else
        { c with phase := SimPhase.halted false }
  | .branchCoin =>
      if hround : c.roundIdx.val < V.rounds then
        if hdepth : c.coinDepth.val < bC then
          let leftBudget := c.accVal.val
          if hle : leftBudget ≤ c.budget.val then
            let newBudgetVal := if b then c.budget.val - leftBudget else leftBudget
            let newPrefVal := 2 * c.coinPrefix.val + bitVal
            if hpref : newPrefVal < 2 ^ bC then
              if hlast : c.coinDepth.val + 1 = bC then
                if hc : newPrefVal < V.coinCard then
                  let coins' := Function.update c.coins ⟨c.roundIdx.val, hround⟩ ⟨newPrefVal, hc⟩
                  { c with
                      roundIdx := ⟨c.roundIdx.val + 1, Nat.succ_lt_succ hround⟩
                      coins := coins'
                      budget := ⟨newBudgetVal, lt_of_le_of_lt (by
                        dsimp only [newBudgetVal]; split_ifs <;> omega) c.budget.isLt⟩
                      phase :=
                        if bM = 0 then
                          if bC = 0 then SimPhase.guessMsg
                          else if bK = 0 then SimPhase.branchCoin
                          else SimPhase.guessSplit
                        else SimPhase.guessMsg
                      bitIdx := zeroBit
                      accVal := zeroAcc
                      coinDepth := zeroDepth
                      coinPrefix := zeroPref }
                else
                  { c with phase := SimPhase.halted (decide (newBudgetVal = 0)) }
              else
                { c with
                    budget := ⟨newBudgetVal, lt_of_le_of_lt (by
                      dsimp only [newBudgetVal]; split_ifs <;> omega) c.budget.isLt⟩
                    phase := if bK = 0 then SimPhase.branchCoin else SimPhase.guessSplit
                    bitIdx := zeroBit
                    accVal := zeroAcc
                    coinDepth := ⟨c.coinDepth.val + 1, Nat.succ_lt_succ hdepth⟩
                    coinPrefix := ⟨newPrefVal, hpref⟩ }
            else
              { c with phase := SimPhase.halted false }
          else
            { c with phase := SimPhase.halted false }
        else
          { c with phase := SimPhase.halted false }
      else
        c

/-- Leaf acceptance predicate of the IP-to-alternation simulator. -/
def simLeaf (V : PublicCoinVerifier) (c : SimCfg V) : Bool :=
  match c.phase with
  | .halted ans => ans
  | _ =>
      if c.budget.val = 0 then true
      else if c.budget.val = 1 then V.decideTranscript c.msgs c.coins
      else false

/-- Quantifier mode of the IP-to-alternation simulator: `branchCoin` is universal (`∀`), while
`guessMsg`, `guessSplit`, and `halted` are existential (`∃`). -/
def simMode (V : PublicCoinVerifier) (c : SimCfg V) : AltMode :=
  match c.phase with
  | .branchCoin => .forallMode
  | _ => .existsMode

/-- Initial configuration for simulating `K ≤ bellmanCount V.decideTranscript`. -/
def simStartCfg (V : PublicCoinVerifier) (K : Nat) (hK : K ≤ V.coinCard ^ V.rounds) : SimCfg V :=
  let bM := msgBits V.msgCard
  let bC := coinBits V.coinCard
  let bK := budgetBits V.coinCard V.rounds
  { roundIdx := ⟨0, Nat.zero_lt_succ _⟩
    msgs := fun _ => ⟨0, V.msgCard_pos⟩
    coins := fun _ => ⟨0, V.coinCard_pos⟩
    budget := ⟨K, Nat.lt_succ_of_le hK⟩
    phase :=
      if bM = 0 then
        if bC = 0 then SimPhase.guessMsg
        else if bK = 0 then SimPhase.branchCoin
        else SimPhase.guessSplit
      else SimPhase.guessMsg
    bitIdx := ⟨0, Nat.zero_lt_succ _⟩
    accVal := ⟨0, Nat.two_pow_pos _⟩
    coinDepth := ⟨0, Nat.zero_lt_succ _⟩
    coinPrefix := ⟨0, Nat.two_pow_pos _⟩ }

/-- Concrete binary-branching `AltTimeSpaceMachine` deciding whether the optimal prover for `V`
accepts on at least `K` verifier coin sequences. -/
def ipSimMachine (V : PublicCoinVerifier) (K : Nat) (hK : K ≤ V.coinCard ^ V.rounds) :
    AltTimeSpaceMachine where
  Cfg := SimCfg V
  timeBound := simTimeBound V
  spaceBound := simSpaceBound V
  card_le := card_simCfg_le V
  mode := fun _ c => simMode V c
  leftNext := fun _ c => simStep V false c
  rightNext := fun _ c => simStep V true c
  leafVal := simLeaf V
  startCfg := simStartCfg V K hK

/-- Once the simulator enters `.halted ans`, evaluation for any number of remaining steps returns
`ans`. -/
theorem ipSimMachine_eval_halted (V : PublicCoinVerifier) (K : Nat)
    (hK : K ≤ V.coinCard ^ V.rounds) (ans : Bool) :
    ∀ (t : Nat) (c : SimCfg V), c.phase = .halted ans →
      (ipSimMachine V K hK).eval t c = ans
  | 0, c, hph => by simp [AltTimeSpaceMachine.eval, ipSimMachine, simLeaf, hph]
  | t + 1, c, hph => by
      have hrec : (ipSimMachine V K hK).eval (t + 1) c =
          ((ipSimMachine V K hK).eval t c || (ipSimMachine V K hK).eval t c) := by
        simp [AltTimeSpaceMachine.eval, ipSimMachine, simMode, simStep, hph]
      rw [hrec, ipSimMachine_eval_halted V K hK ans t c hph]
      cases ans <;> rfl

/-- Helper lemma: splitting a non-negative integer budget `K ≤ A + B` into `K₀ ≤ A` and
`K - K₀ ≤ B` with `K₀ ≤ K`. -/
theorem nat_le_add_iff_exists_split (K A B : Nat) :
    K ≤ A + B ↔ ∃ K₀ : Nat, K₀ ≤ K ∧ K₀ ≤ A ∧ K - K₀ ≤ B := by
  constructor
  · intro h
    refine ⟨min K A, Nat.min_le_left K A, Nat.min_le_right K A, ?_⟩
    omega
  · rintro ⟨K₀, h1, h2, h3⟩
    omega

/-- Helper lemma: splitting a sum over `Fin (2 ^ (d + 1))` into its left and right halves of size
`2 ^ d`. -/
theorem sum_range_pow_succ (g : Nat → Nat) (pref d : Nat) :
    (∑ o ∈ Finset.range (2 ^ (d + 1)), g (pref * 2 ^ (d + 1) + o)) =
      (∑ o ∈ Finset.range (2 ^ d), g ((2 * pref) * 2 ^ d + o)) +
      (∑ o ∈ Finset.range (2 ^ d), g ((2 * pref + 1) * 2 ^ d + o)) := by
  have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
  rw [hpow, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun o _ => ?_
    congr 1; ring
  · refine Finset.sum_congr rfl fun o _ => ?_
    congr 1; ring

/-- Helper lemma: `Finset.range (2 ^ bC)` sum of a zero-padded `Fin C` function equals the `Fin C`
sum whenever `C ≤ 2 ^ bC`. -/
theorem sum_range_padded_eq_fin_sum {C bC : Nat} (hC : C ≤ 2 ^ bC) (g : Fin C → Nat) :
    (∑ o ∈ Finset.range (2 ^ bC), if h : o < C then g ⟨o, h⟩ else 0) = ∑ c : Fin C, g c := by
  have hsplit : 2 ^ bC = C + (2 ^ bC - C) := by omega
  rw [hsplit, Finset.sum_range_add]
  have htail : (∑ x ∈ Finset.range (2 ^ bC - C),
      if h : C + x < C then g ⟨C + x, h⟩ else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro x _
    have hnot : ¬ (C + x < C) := by omega
    simp [hnot]
  rw [htail, add_zero, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp [c.isLt]

/-- Congruence helper for rewriting configurations inside `ipSimMachine.eval`. -/
theorem ipSimMachine_eval_of_cfg_eq {V : PublicCoinVerifier} {K : Nat}
    {hK : K ≤ V.coinCard ^ V.rounds} {t : Nat} {c₁ c₂ : SimCfg V}
    (hEq : c₁ = c₂) (h : (ipSimMachine V K hK).eval t c₁ = true) :
    (ipSimMachine V K hK).eval t c₂ = true :=
  hEq ▸ h

/-- Existential bit-guessing lemma for `guessSplit`: starting with `d` bits left (`1 ≤ d ≤ bK`)
and partial accumulator `acc < 2 ^ (bK - d)`, `d` steps of `guessSplit` existentially guess any
`val < 2 ^ bK` matching `acc` in its top `bK - d` bits and land in `branchCoin` with `accVal = val`. -/
theorem ipSimMachine_guessSplit_eval (V : PublicCoinVerifier) (K : Nat)
    (hK : K ≤ V.coinCard ^ V.rounds) (rem : Nat) :
    let bK := budgetBits V.coinCard V.rounds
    let bMax := max (msgBits V.msgCard) bK
    ∀ (d : Nat), 1 ≤ d → d ≤ bK → ∀ (c : SimCfg V),
      c.phase = .guessSplit →
      c.bitIdx.val = bK - d →
      c.accVal.val < 2 ^ (bK - d) →
      ((ipSimMachine V K hK).eval (d + rem) c = true ↔
        ∃ offset : Nat, offset < 2 ^ d ∧
          ∃ hacc : c.accVal.val * 2 ^ d + offset < 2 ^ bMax,
            (ipSimMachine V K hK).eval rem
              { c with
                  phase := SimPhase.branchCoin
                  bitIdx := ⟨0, Nat.zero_lt_succ _⟩
                  accVal := ⟨c.accVal.val * 2 ^ d + offset, hacc⟩ } = true) := by
  intro bK bMax d
  induction d with
  | zero => intro hd1; omega
  | succ d' ih =>
      intro _ hdbK c hph hbit haccLt
      have hbitLt : c.bitIdx.val < bK := by omega
      have hpowLe : 2 ^ bK ≤ 2 ^ bMax := Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      have hnextLt0 : 2 * c.accVal.val < 2 ^ bMax := by
        have h1 : 2 * c.accVal.val + 1 < 2 ^ (bK - d') := by
          have : bK - d' = (bK - (d' + 1)) + 1 := by omega
          rw [this, pow_succ']; omega
        have h2 : 2 ^ (bK - d') ≤ 2 ^ bK := Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
        omega
      have hnextLt1 : 2 * c.accVal.val + 1 < 2 ^ bMax := by
        have h1 : 2 * c.accVal.val + 1 < 2 ^ (bK - d') := by
          have : bK - d' = (bK - (d' + 1)) + 1 := by omega
          rw [this, pow_succ']; omega
        have h2 : 2 ^ (bK - d') ≤ 2 ^ bK := Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
        omega
      have hadd : (d' + 1) + rem = (d' + rem) + 1 := by omega
      rw [hadd]
      have hstep :
          (ipSimMachine V K hK).eval ((d' + rem) + 1) c =
          ((ipSimMachine V K hK).eval (d' + rem) (simStep V false c) ||
           (ipSimMachine V K hK).eval (d' + rem) (simStep V true c)) := by
        simp [AltTimeSpaceMachine.eval, ipSimMachine, simMode, hph]
      rw [hstep, Bool.or_eq_true]
      have hbitLt' : c.bitIdx.val < budgetBits V.coinCard V.rounds := hbitLt
      have hnextLt0' : 2 * c.accVal.val < 2 ^ max (msgBits V.msgCard) (budgetBits V.coinCard V.rounds) := hnextLt0
      have hnextLt1' : 2 * c.accVal.val + 1 < 2 ^ max (msgBits V.msgCard) (budgetBits V.coinCard V.rounds) := hnextLt1
      by_cases hd0 : d' = 0
      · subst hd0
        have hlast : c.bitIdx.val + 1 = budgetBits V.coinCard V.rounds := by omega
        have hL : simStep V false c =
            { c with
                phase := SimPhase.branchCoin
                bitIdx := ⟨0, Nat.zero_lt_succ _⟩
                accVal := ⟨2 * c.accVal.val, hnextLt0⟩ } := by
          unfold simStep; rw [hph]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hbitLt', hnextLt0', hlast,
            ↓reduceDIte]
        have hR : simStep V true c =
            { c with
                phase := SimPhase.branchCoin
                bitIdx := ⟨0, Nat.zero_lt_succ _⟩
                accVal := ⟨2 * c.accVal.val + 1, hnextLt1⟩ } := by
          unfold simStep; rw [hph]
          simp only [↓reduceIte, hbitLt', hnextLt1', hlast, ↓reduceDIte]
        rw [hL, hR, Nat.zero_add]
        constructor
        · rintro (h | h)
          · refine ⟨0, by decide, by simpa [Nat.mul_comm] using hnextLt0, ?_⟩
            exact ipSimMachine_eval_of_cfg_eq (by congr 1; apply Fin.ext; simp [Nat.mul_comm]) h
          · refine ⟨1, by decide, by simpa [Nat.mul_comm] using hnextLt1, ?_⟩
            exact ipSimMachine_eval_of_cfg_eq (by congr 1; apply Fin.ext; simp [Nat.mul_comm]) h
        · rintro ⟨off, hoff, hacc, h⟩
          have hoff' : off = 0 ∨ off = 1 := by omega
          rcases hoff' with rfl | rfl
          · left
            exact ipSimMachine_eval_of_cfg_eq (by congr 1; apply Fin.ext; simp [Nat.mul_comm]) h
          · right
            exact ipSimMachine_eval_of_cfg_eq (by congr 1; apply Fin.ext; simp [Nat.mul_comm]) h
      · have hd'1 : 1 ≤ d' := by omega
        have hnotlast : c.bitIdx.val + 1 ≠ budgetBits V.coinCard V.rounds := by omega
        let cL : SimCfg V :=
          { c with
              bitIdx := ⟨c.bitIdx.val + 1, by omega⟩
              accVal := ⟨2 * c.accVal.val, hnextLt0⟩ }
        let cR : SimCfg V :=
          { c with
              bitIdx := ⟨c.bitIdx.val + 1, by omega⟩
              accVal := ⟨2 * c.accVal.val + 1, hnextLt1⟩ }
        have hL : simStep V false c = cL := by
          unfold simStep; rw [hph]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hbitLt', hnextLt0',
            eq_false hnotlast, ↓reduceDIte, cL, hph]
        have hR : simStep V true c = cR := by
          unfold simStep; rw [hph]
          simp only [↓reduceIte, hbitLt', hnextLt1', eq_false hnotlast, ↓reduceDIte, cR, hph]
        have hacc0 : cL.accVal.val < 2 ^ (bK - d') := by
          have hsub : bK - d' = (bK - (d' + 1)) + 1 := by clear * - hdbK; omega
          rw [hsub, pow_succ']; dsimp [cL]; omega
        have hacc1 : cR.accVal.val < 2 ^ (bK - d') := by
          have hsub : bK - d' = (bK - (d' + 1)) + 1 := by clear * - hdbK; omega
          rw [hsub, pow_succ']; dsimp [cR]; omega
        rw [hL, hR]
        rw [ih hd'1 (by omega) cL hph (by dsimp [cL]; omega) hacc0,
            ih hd'1 (by omega) cR hph (by dsimp [cR]; omega) hacc1]
        constructor
        · rintro (⟨off, hoff, hacc, h⟩ | ⟨off, hoff, hacc, h⟩)
          · refine ⟨off, by rw [pow_succ']; omega, ?_, ?_⟩
            · simpa [cL, show c.accVal.val * 2 ^ (d' + 1) + off = (2 * c.accVal.val) * 2 ^ d' + off
                by ring] using hacc
            · exact ipSimMachine_eval_of_cfg_eq (by congr 1; apply Fin.ext; simp [cL]; ring) h
          · refine ⟨2 ^ d' + off, by rw [pow_succ']; omega, ?_, ?_⟩
            · simpa [cR, show c.accVal.val * 2 ^ (d' + 1) + (2 ^ d' + off) =
                (2 * c.accVal.val + 1) * 2 ^ d' + off by ring] using hacc
            · exact ipSimMachine_eval_of_cfg_eq (by congr 1; apply Fin.ext; simp [cR]; ring) h
        · rintro ⟨off, hoff, hacc, h⟩
          by_cases hlow : off < 2 ^ d'
          · left
            refine ⟨off, hlow, ?_, ?_⟩
            · simpa [cL, show (2 * c.accVal.val) * 2 ^ d' + off =
                c.accVal.val * 2 ^ (d' + 1) + off by ring] using hacc
            · exact ipSimMachine_eval_of_cfg_eq (by congr 1; apply Fin.ext; simp [cL]; ring) h
          · right
            have hge : 2 ^ d' ≤ off := by clear * - hlow; omega
            have heq : (2 * c.accVal.val + 1) * 2 ^ d' + (off - 2 ^ d') =
                c.accVal.val * 2 ^ (d' + 1) + off := by
              have h2 : c.accVal.val * 2 ^ (d' + 1) = 2 * c.accVal.val * 2 ^ d' := by ring
              have h3 : (2 * c.accVal.val + 1) * 2 ^ d' = 2 * c.accVal.val * 2 ^ d' + 2 ^ d' := by ring
              clear * - hge h2 h3; omega
            refine ⟨off - 2 ^ d', by rw [pow_succ'] at hoff; clear * - hoff hge; omega,
              by simpa [cR, heq] using hacc, ?_⟩
            exact ipSimMachine_eval_of_cfg_eq (by congr 1; apply Fin.ext; simpa [cR] using heq.symm) h

/-- Post-message configuration helper for `guessMsg`. -/
def postMsgCfg (V : PublicCoinVerifier) (c : SimCfg V) (hround : c.roundIdx.val < V.rounds)
    (m : Fin V.msgCard) : SimCfg V :=
  let msgs' := Function.update c.msgs ⟨c.roundIdx.val, hround⟩ m
  if coinBits V.coinCard = 0 then
    { c with
        roundIdx := ⟨c.roundIdx.val + 1, Nat.succ_lt_succ hround⟩
        msgs := msgs'
        coins := Function.update c.coins ⟨c.roundIdx.val, hround⟩ ⟨0, V.coinCard_pos⟩
        phase := SimPhase.guessMsg
        bitIdx := ⟨0, Nat.zero_lt_succ _⟩
        accVal := ⟨0, Nat.two_pow_pos _⟩
        coinDepth := ⟨0, Nat.zero_lt_succ _⟩
        coinPrefix := ⟨0, Nat.two_pow_pos _⟩ }
  else
    { c with
        msgs := msgs'
        phase := if budgetBits V.coinCard V.rounds = 0 then SimPhase.branchCoin else SimPhase.guessSplit
        bitIdx := ⟨0, Nat.zero_lt_succ _⟩
        accVal := ⟨0, Nat.two_pow_pos _⟩
        coinDepth := ⟨0, Nat.zero_lt_succ _⟩
        coinPrefix := ⟨0, Nat.two_pow_pos _⟩ }

/-- `postMsgCfg` depends only on `c`'s fields outside `bitIdx` and `accVal`, plus the message `m`. -/
theorem postMsgCfg_congr (V : PublicCoinVerifier) (c₁ c₂ : SimCfg V)
    (h1 : c₁.roundIdx.val < V.rounds) (h2 : c₂.roundIdx.val < V.rounds)
    (m₁ m₂ : Fin V.msgCard)
    (hr : c₁.roundIdx = c₂.roundIdx) (hms : c₁.msgs = c₂.msgs) (hcs : c₁.coins = c₂.coins)
    (hb : c₁.budget = c₂.budget) (hm : m₁ = m₂) :
    postMsgCfg V c₁ h1 m₁ = postMsgCfg V c₂ h2 m₂ := by
  unfold postMsgCfg
  cases c₁; cases c₂
  simp only at hr hms hcs hb
  subst hr; subst hms; subst hcs; subst hb; subst hm
  split_ifs <;> rfl

/-- Existential bit-guessing lemma for `guessMsg`: `bM` steps (`1 ≤ bM`) existentially guess a
valid prover message `m : Fin V.msgCard` and transition to `postMsgCfg`. -/
theorem ipSimMachine_guessMsg_eval (V : PublicCoinVerifier) (K : Nat)
    (hK : K ≤ V.coinCard ^ V.rounds) (rem : Nat) :
    let bM := msgBits V.msgCard
    ∀ (d : Nat), 1 ≤ d → d ≤ bM → ∀ (c : SimCfg V)
      (hround : c.roundIdx.val < V.rounds),
      c.phase = .guessMsg →
      c.bitIdx.val = bM - d →
      c.accVal.val < 2 ^ (bM - d) →
      ((ipSimMachine V K hK).eval (d + rem) c = true ↔
        ∃ offset : Nat, offset < 2 ^ d ∧
          ∃ hm : c.accVal.val * 2 ^ d + offset < V.msgCard,
            (ipSimMachine V K hK).eval rem (postMsgCfg V c hround ⟨_, hm⟩) = true) := by
  intro bM d
  let bK := budgetBits V.coinCard V.rounds
  let bMax := max bM bK
  induction d with
  | zero => intro hd1; omega
  | succ d' ih =>
      intro _ hdbM c hround hph hbit haccLt
      have hbitLt : c.bitIdx.val < bM := by omega
      have hpowLe : 2 ^ bM ≤ 2 ^ bMax := Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _)
      have hnextLt0 : 2 * c.accVal.val < 2 ^ bMax := by
        have h1 : 2 * c.accVal.val + 1 < 2 ^ (bM - d') := by
          have : bM - d' = (bM - (d' + 1)) + 1 := by omega
          rw [this, pow_succ']; omega
        have h2 : 2 ^ (bM - d') ≤ 2 ^ bM := Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
        omega
      have hnextLt1 : 2 * c.accVal.val + 1 < 2 ^ bMax := by
        have h1 : 2 * c.accVal.val + 1 < 2 ^ (bM - d') := by
          have : bM - d' = (bM - (d' + 1)) + 1 := by omega
          rw [this, pow_succ']; omega
        have h2 : 2 ^ (bM - d') ≤ 2 ^ bM := Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
        omega
      have hadd : (d' + 1) + rem = (d' + rem) + 1 := by omega
      rw [hadd]
      have hstep :
          (ipSimMachine V K hK).eval ((d' + rem) + 1) c =
          ((ipSimMachine V K hK).eval (d' + rem) (simStep V false c) ||
           (ipSimMachine V K hK).eval (d' + rem) (simStep V true c)) := by
        simp [AltTimeSpaceMachine.eval, ipSimMachine, simMode, hph]
      rw [hstep, Bool.or_eq_true]
      have hbitLt' : c.bitIdx.val < msgBits V.msgCard := hbitLt
      have hnextLt0' : 2 * c.accVal.val < 2 ^ max (msgBits V.msgCard) (budgetBits V.coinCard V.rounds) := hnextLt0
      have hnextLt1' : 2 * c.accVal.val + 1 < 2 ^ max (msgBits V.msgCard) (budgetBits V.coinCard V.rounds) := hnextLt1
      by_cases hd0 : d' = 0
      · subst hd0
        have hlast : c.bitIdx.val + 1 = msgBits V.msgCard := by omega
        rw [Nat.zero_add]
        have hbranch : ∀ (b : Bool),
            (ipSimMachine V K hK).eval rem (simStep V b c) = true ↔
              ∃ hm : 2 * c.accVal.val + (if b then 1 else 0) < V.msgCard,
                (ipSimMachine V K hK).eval rem (postMsgCfg V c hround ⟨_, hm⟩) = true := by
          intro b
          by_cases hm : 2 * c.accVal.val + (if b then 1 else 0) < V.msgCard
          · have hsim : simStep V b c = postMsgCfg V c hround ⟨_, hm⟩ := by
              unfold simStep postMsgCfg; rw [hph]
              simp only [hround, hbitLt', hlast, hm, ↓reduceDIte]
              split_ifs <;> rfl
            rw [hsim]
            exact ⟨fun h => ⟨hm, h⟩, fun ⟨_, h⟩ => h⟩
          · have hhalted : (simStep V b c).phase = .halted false := by
              unfold simStep; rw [hph]
              simp only [hround, hbitLt', hlast, hm, ↓reduceDIte]
            rw [ipSimMachine_eval_halted V K hK false rem _ hhalted]
            simp [hm]
        rw [hbranch false, hbranch true]
        constructor
        · rintro (⟨hm, h⟩ | ⟨hm, h⟩)
          · refine ⟨0, by decide, by simpa [Nat.mul_comm] using hm, ?_⟩
            exact ipSimMachine_eval_of_cfg_eq
              (postMsgCfg_congr V c c hround hround _ _ rfl rfl rfl rfl
                (Fin.ext (by simp [Nat.mul_comm]))) h
          · refine ⟨1, by decide, by simpa [Nat.mul_comm] using hm, ?_⟩
            exact ipSimMachine_eval_of_cfg_eq
              (postMsgCfg_congr V c c hround hround _ _ rfl rfl rfl rfl
                (Fin.ext (by simp [Nat.mul_comm]))) h
        · rintro ⟨off, hoff, hm, h⟩
          have hoff' : off = 0 ∨ off = 1 := by omega
          rcases hoff' with rfl | rfl
          · left
            refine ⟨by simpa [Nat.mul_comm] using hm, ?_⟩
            exact ipSimMachine_eval_of_cfg_eq
              (postMsgCfg_congr V c c hround hround _ _ rfl rfl rfl rfl
                (Fin.ext (by simp [Nat.mul_comm]))) h
          · right
            refine ⟨by simpa [Nat.mul_comm] using hm, ?_⟩
            exact ipSimMachine_eval_of_cfg_eq
              (postMsgCfg_congr V c c hround hround _ _ rfl rfl rfl rfl
                (Fin.ext (by simp [Nat.mul_comm]))) h
      · have hd'1 : 1 ≤ d' := by omega
        have hnotlast : c.bitIdx.val + 1 ≠ msgBits V.msgCard := by omega
        let cL : SimCfg V :=
          { c with
              bitIdx := ⟨c.bitIdx.val + 1, by omega⟩
              accVal := ⟨2 * c.accVal.val, hnextLt0⟩ }
        let cR : SimCfg V :=
          { c with
              bitIdx := ⟨c.bitIdx.val + 1, by omega⟩
              accVal := ⟨2 * c.accVal.val + 1, hnextLt1⟩ }
        have hL : simStep V false c = cL := by
          unfold simStep; rw [hph]
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hround, hbitLt',
            eq_false hnotlast, hnextLt0', ↓reduceDIte, cL, hph]
        have hR : simStep V true c = cR := by
          unfold simStep; rw [hph]
          simp only [↓reduceIte, hround, hbitLt', eq_false hnotlast, hnextLt1', ↓reduceDIte, cR, hph]
        have hacc0 : cL.accVal.val < 2 ^ (bM - d') := by
          have hsub : bM - d' = (bM - (d' + 1)) + 1 := by clear * - hdbM; omega
          rw [hsub, pow_succ']; dsimp [cL]; omega
        have hacc1 : cR.accVal.val < 2 ^ (bM - d') := by
          have hsub : bM - d' = (bM - (d' + 1)) + 1 := by clear * - hdbM; omega
          rw [hsub, pow_succ']; dsimp [cR]; omega
        rw [hL, hR]
        rw [ih hd'1 (by omega) cL hround hph (by dsimp [cL]; omega) hacc0,
            ih hd'1 (by omega) cR hround hph (by dsimp [cR]; omega) hacc1]
        constructor
        · rintro (⟨off, hoff, hm, h⟩ | ⟨off, hoff, hm, h⟩)
          · refine ⟨off, by rw [pow_succ']; omega, ?_, ?_⟩
            · simpa [cL, show c.accVal.val * 2 ^ (d' + 1) + off = (2 * c.accVal.val) * 2 ^ d' + off
                by ring] using hm
            · exact ipSimMachine_eval_of_cfg_eq
                (postMsgCfg_congr V cL c hround hround _ _ rfl rfl rfl rfl
                  (Fin.ext (by simp [cL]; ring))) h
          · refine ⟨2 ^ d' + off, by rw [pow_succ']; omega, ?_, ?_⟩
            · simpa [cR, show c.accVal.val * 2 ^ (d' + 1) + (2 ^ d' + off) =
                (2 * c.accVal.val + 1) * 2 ^ d' + off by ring] using hm
            · exact ipSimMachine_eval_of_cfg_eq
                (postMsgCfg_congr V cR c hround hround _ _ rfl rfl rfl rfl
                  (Fin.ext (by simp [cR]; ring))) h
        · rintro ⟨off, hoff, hm, h⟩
          by_cases hlow : off < 2 ^ d'
          · left
            refine ⟨off, hlow, ?_, ?_⟩
            · simpa [cL, show (2 * c.accVal.val) * 2 ^ d' + off =
                c.accVal.val * 2 ^ (d' + 1) + off by ring] using hm
            · exact ipSimMachine_eval_of_cfg_eq
                (postMsgCfg_congr V c cL hround hround _ _ rfl rfl rfl rfl
                  (Fin.ext (by simp [cL]; ring))) h
          · right
            have hge : 2 ^ d' ≤ off := by clear * - hlow; omega
            have heq : (2 * c.accVal.val + 1) * 2 ^ d' + (off - 2 ^ d') =
                c.accVal.val * 2 ^ (d' + 1) + off := by
              have h2 : c.accVal.val * 2 ^ (d' + 1) = 2 * c.accVal.val * 2 ^ d' := by ring
              have h3 : (2 * c.accVal.val + 1) * 2 ^ d' = 2 * c.accVal.val * 2 ^ d' + 2 ^ d' := by ring
              clear * - hge h2 h3; omega
            refine ⟨off - 2 ^ d', by rw [pow_succ'] at hoff; clear * - hoff hge; omega,
              by simpa [cR, heq] using hm, ?_⟩
            exact ipSimMachine_eval_of_cfg_eq
              (postMsgCfg_congr V c cR hround hround _ _ rfl rfl rfl rfl
                (Fin.ext (by simpa [cR] using heq.symm))) h

/-- Helper predicate: residual `rem`-round verifier obtained by fixing the first `V.rounds - rem`
messages and coins of `V`. -/
def residualPred (V : PublicCoinVerifier) (rem : Nat) (hrem : rem ≤ V.rounds)
    (msgs : Fin V.rounds → Fin V.msgCard) (coins : Fin V.rounds → Fin V.coinCard) :
    (Fin rem → Fin V.msgCard) → (Fin rem → Fin V.coinCard) → Bool :=
  fun ms cs =>
    V.decideTranscript
      (fun i =>
        if h : i.val < V.rounds - rem then msgs i
        else ms ⟨i.val - (V.rounds - rem), by omega⟩)
      (fun i =>
        if h : i.val < V.rounds - rem then coins i
        else cs ⟨i.val - (V.rounds - rem), by omega⟩)

/-- Updating `msgs` and `coins` at index `V.rounds - (rem + 1)` matches `Fin.cons` in
`residualPred`. -/
theorem residualPred_cons (V : PublicCoinVerifier) (rem : Nat) (hrem : rem + 1 ≤ V.rounds)
    (msgs : Fin V.rounds → Fin V.msgCard) (coins : Fin V.rounds → Fin V.coinCard)
    (m : Fin V.msgCard) (c : Fin V.coinCard) :
    (fun ms cs => residualPred V (rem + 1) hrem msgs coins (Fin.cons m ms) (Fin.cons c cs)) =
      residualPred V rem (by omega)
        (Function.update msgs ⟨V.rounds - (rem + 1), by omega⟩ m)
        (Function.update coins ⟨V.rounds - (rem + 1), by omega⟩ c) := by
  funext ms cs
  unfold residualPred
  congr 1
  · funext i
    by_cases hlt : i.val < V.rounds - (rem + 1)
    · have hlt' : i.val < V.rounds - rem := by omega
      have hne : i ≠ ⟨V.rounds - (rem + 1), by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [hlt, hlt', Function.update, hne]
    · by_cases heq : i.val = V.rounds - (rem + 1)
      · have hlt' : i.val < V.rounds - rem := by omega
        have hieq : i = ⟨V.rounds - (rem + 1), by omega⟩ := Fin.ext heq
        have hzero : (⟨i.val - (V.rounds - (rem + 1)), by omega⟩ : Fin (rem + 1)) = 0 := by
          ext; simp [heq]
        simp only [hlt, hlt', ↓reduceDIte, hzero, Fin.cons_zero]
        rw [hieq, Function.update_self]
      · have hgt : ¬ (i.val < V.rounds - rem) := by omega
        have hsucc : (⟨i.val - (V.rounds - (rem + 1)), by omega⟩ : Fin (rem + 1)) =
            (⟨i.val - (V.rounds - rem), by omega⟩ : Fin rem).succ := by
          ext; simp only [Fin.val_succ]; omega
        simp only [hlt, hgt, ↓reduceDIte, hsucc, Fin.cons_succ]
  · funext i
    by_cases hlt : i.val < V.rounds - (rem + 1)
    · have hlt' : i.val < V.rounds - rem := by omega
      have hne : i ≠ ⟨V.rounds - (rem + 1), by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      simp [hlt, hlt', Function.update, hne]
    · by_cases heq : i.val = V.rounds - (rem + 1)
      · have hlt' : i.val < V.rounds - rem := by omega
        have hieq : i = ⟨V.rounds - (rem + 1), by omega⟩ := Fin.ext heq
        have hzero : (⟨i.val - (V.rounds - (rem + 1)), by omega⟩ : Fin (rem + 1)) = 0 := by
          ext; simp [heq]
        simp only [hlt, hlt', ↓reduceDIte, hzero, Fin.cons_zero]
        rw [hieq, Function.update_self]
      · have hgt : ¬ (i.val < V.rounds - rem) := by omega
        have hsucc : (⟨i.val - (V.rounds - (rem + 1)), by omega⟩ : Fin (rem + 1)) =
            (⟨i.val - (V.rounds - rem), by omega⟩ : Fin rem).succ := by
          ext; simp only [Fin.val_succ]; omega
        simp only [hlt, hgt, ↓reduceDIte, hsucc, Fin.cons_succ]

/-- Coin-tree budget-splitting invariant: starting with `d` coin bits remaining (`1 ≤ d ≤ bC`) and
prefix `pref < 2 ^ (bC - d)`, the simulator accepts iff `budget` is at most the sum of `g` over
the `2 ^ d` leaves under `pref`. -/
theorem ipSimMachine_coinTree_eval (V : PublicCoinVerifier) (K : Nat)
    (hK : K ≤ V.coinCard ^ V.rounds) (rem : Nat)
    (rIdx : Fin (V.rounds + 1)) (hround : rIdx.val < V.rounds)
    (msgs : Fin V.rounds → Fin V.msgCard) (coins : Fin V.rounds → Fin V.coinCard)
    (g : Fin V.coinCard → Nat)
    (hcont : ∀ (coin : Fin V.coinCard) (b : Fin (V.coinCard ^ V.rounds + 1)),
      (ipSimMachine V K hK).eval rem
        { roundIdx := ⟨rIdx.val + 1, Nat.succ_lt_succ hround⟩
          msgs := msgs
          coins := Function.update coins ⟨rIdx.val, hround⟩ coin
          budget := b
          phase :=
            if msgBits V.msgCard = 0 then
              if coinBits V.coinCard = 0 then SimPhase.guessMsg
              else if budgetBits V.coinCard V.rounds = 0 then SimPhase.branchCoin
              else SimPhase.guessSplit
            else SimPhase.guessMsg
          bitIdx := ⟨0, Nat.zero_lt_succ _⟩
          accVal := ⟨0, Nat.two_pow_pos _⟩
          coinDepth := ⟨0, Nat.zero_lt_succ _⟩
          coinPrefix := ⟨0, Nat.two_pow_pos _⟩ } = true ↔ b.val ≤ g coin) :
    let bC := coinBits V.coinCard
    let bK := budgetBits V.coinCard V.rounds
    ∀ (d : Nat), 1 ≤ d → d ≤ bC → ∀ (c : SimCfg V),
      c.roundIdx = rIdx →
      c.msgs = msgs →
      c.coins = coins →
      c.phase = (if bK = 0 then SimPhase.branchCoin else SimPhase.guessSplit) →
      c.bitIdx.val = 0 →
      c.accVal.val = 0 →
      c.coinDepth.val = bC - d →
      c.coinPrefix.val < 2 ^ (bC - d) →
      ((ipSimMachine V K hK).eval (d * (bK + 1) + rem) c = true ↔
        c.budget.val ≤
          ∑ o ∈ Finset.range (2 ^ d),
            if h : c.coinPrefix.val * 2 ^ d + o < V.coinCard then g ⟨_, h⟩ else 0) := by
  intro bC bK d
  have hbKpos : 1 ≤ bK := by
    have hge2 : 2 ≤ V.coinCard ^ V.rounds + 1 := by
      have := Nat.pow_pos V.coinCard_pos (n := V.rounds); omega
    have hne : bK ≠ 0 := by
      intro h0
      have hle := Nat.le_pow_clog Nat.one_lt_two (V.coinCard ^ V.rounds + 1)
      change V.coinCard ^ V.rounds + 1 ≤ 2 ^ bK at hle
      rw [h0, pow_zero] at hle
      omega
    omega
  have hbKne : bK ≠ 0 := by omega
  induction d with
  | zero => intro hd1; omega
  | succ d' ih =>
      intro _ hdbC c hrEq hmsgsEq hcoinsEq hph hbit0 hacc0 hdepth hpref
      have hroundC : c.roundIdx.val < V.rounds := by rw [hrEq]; exact hround
      have hphSplit : c.phase = .guessSplit := by simpa [hbKne] using hph
      have hsteps : (d' + 1) * (bK + 1) + rem = bK + ((d' * (bK + 1) + rem) + 1) := by ring
      rw [hsteps]
      have hgs := ipSimMachine_guessSplit_eval V K hK ((d' * (bK + 1) + rem) + 1)
        bK hbKpos le_rfl c hphSplit (by simp [hbit0, bK]) (by simp [hacc0, bK])
      rw [hgs]
      have hdepthLt : c.coinDepth.val < bC := by omega
      have hsubB : bC - d' = (bC - (d' + 1)) + 1 := by clear * - hdbC; omega
      have hpref0 : 2 * c.coinPrefix.val < 2 ^ bC := by
        have h1 : 2 * c.coinPrefix.val + 1 < 2 ^ (bC - d') := by
          rw [hsubB, pow_succ']; omega
        have h2 : 2 ^ (bC - d') ≤ 2 ^ bC := Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
        omega
      have hpref1 : 2 * c.coinPrefix.val + 1 < 2 ^ bC := by
        have h1 : 2 * c.coinPrefix.val + 1 < 2 ^ (bC - d') := by
          rw [hsubB, pow_succ']; omega
        have h2 : 2 ^ (bC - d') ≤ 2 ^ bC := Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _)
        omega
      have hbudgetLt2bK : c.budget.val < 2 ^ bK := by
        have h1 := c.budget.isLt
        have h2 : V.coinCard ^ V.rounds + 1 ≤ 2 ^ bK := Nat.le_pow_clog Nat.one_lt_two _
        omega
      have hbKLeMax : 2 ^ bK ≤ 2 ^ max (msgBits V.msgCard) bK :=
        Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _)
      rw [sum_range_pow_succ (fun idx => if h : idx < V.coinCard then g ⟨idx, h⟩ else 0)
        c.coinPrefix.val d', nat_le_add_iff_exists_split]
      have hdepthLt' : c.coinDepth.val < coinBits V.coinCard := hdepthLt
      have hpref0' : 2 * c.coinPrefix.val < 2 ^ coinBits V.coinCard := hpref0
      have hpref1' : 2 * c.coinPrefix.val + 1 < 2 ^ coinBits V.coinCard := hpref1
      have hstepForVal : ∀ (leftB : Nat) (hacc : leftB < 2 ^ max (msgBits V.msgCard) bK),
          ((ipSimMachine V K hK).eval ((d' * (bK + 1) + rem) + 1)
            { c with
                phase := SimPhase.branchCoin
                bitIdx := ⟨0, Nat.zero_lt_succ _⟩
                accVal := ⟨leftB, hacc⟩ } = true) ↔
          (leftB ≤ c.budget.val ∧
            leftB ≤ ∑ o ∈ Finset.range (2 ^ d'),
              (if h : 2 * c.coinPrefix.val * 2 ^ d' + o < V.coinCard then g ⟨_, h⟩ else 0) ∧
            c.budget.val - leftB ≤ ∑ o ∈ Finset.range (2 ^ d'),
              (if h : (2 * c.coinPrefix.val + 1) * 2 ^ d' + o < V.coinCard then g ⟨_, h⟩ else 0)) := by
        intro leftB hacc
        let cBranch : SimCfg V :=
          { c with
              phase := SimPhase.branchCoin
              bitIdx := ⟨0, Nat.zero_lt_succ _⟩
              accVal := ⟨leftB, hacc⟩ }
        have hstepB :
            (ipSimMachine V K hK).eval ((d' * (bK + 1) + rem) + 1) cBranch =
            ((ipSimMachine V K hK).eval (d' * (bK + 1) + rem) (simStep V false cBranch) &&
             (ipSimMachine V K hK).eval (d' * (bK + 1) + rem) (simStep V true cBranch)) := by
          simp [AltTimeSpaceMachine.eval, ipSimMachine, simMode, cBranch]
        rw [hstepB, Bool.and_eq_true]
        by_cases hle : leftB ≤ c.budget.val
        · simp only [hle, true_and]
          by_cases hd0 : d' = 0
          · subst hd0
            have hlast : c.coinDepth.val + 1 = coinBits V.coinCard := by omega
            have hOne : ∀ (b : Bool),
                (ipSimMachine V K hK).eval (0 * (bK + 1) + rem) (simStep V b cBranch) = true ↔
                  (if b then c.budget.val - leftB else leftB) ≤
                    (if h : 2 * c.coinPrefix.val + (if b then 1 else 0) < V.coinCard then
                      g ⟨_, h⟩ else 0) := by
              intro b
              rw [Nat.zero_mul, Nat.zero_add]
              by_cases hc : 2 * c.coinPrefix.val + (if b then 1 else 0) < V.coinCard
              · simp only [hc, ↓reduceDIte]
                have hsim : simStep V b cBranch =
                    { roundIdx := ⟨rIdx.val + 1, Nat.succ_lt_succ hround⟩
                      msgs := msgs
                      coins := Function.update coins ⟨rIdx.val, hround⟩ ⟨_, hc⟩
                      budget := ⟨if b then c.budget.val - leftB else leftB, by
                        have := c.budget.isLt; cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega⟩
                      phase :=
                        if msgBits V.msgCard = 0 then
                          if coinBits V.coinCard = 0 then SimPhase.guessMsg
                          else if budgetBits V.coinCard V.rounds = 0 then SimPhase.branchCoin
                          else SimPhase.guessSplit
                        else SimPhase.guessMsg
                      bitIdx := ⟨0, Nat.zero_lt_succ _⟩
                      accVal := ⟨0, Nat.two_pow_pos _⟩
                      coinDepth := ⟨0, Nat.zero_lt_succ _⟩
                      coinPrefix := ⟨0, Nat.two_pow_pos _⟩ } := by
                  cases b
                  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc ⊢
                    unfold simStep; dsimp only [cBranch]
                    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hroundC, hdepthLt',
                      hle, hpref0', hlast, hc, ↓reduceDIte]
                    cases c; simp only at hrEq hmsgsEq hcoinsEq; subst hrEq; subst hmsgsEq; subst hcoinsEq; rfl
                  · simp only [↓reduceIte] at hc ⊢
                    unfold simStep; dsimp only [cBranch]
                    simp only [↓reduceIte, hroundC, hdepthLt', hle, hpref1', hlast, hc, ↓reduceDIte]
                    cases c; simp only at hrEq hmsgsEq hcoinsEq; subst hrEq; subst hmsgsEq; subst hcoinsEq; rfl
                rw [hsim, hcont ⟨_, hc⟩ _]
              · simp only [hc, ↓reduceDIte]
                have hhalted : (simStep V b cBranch).phase =
                    .halted (decide ((if b then c.budget.val - leftB else leftB) = 0)) := by
                  cases b
                  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc ⊢
                    unfold simStep; dsimp only [cBranch]
                    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hroundC, hdepthLt',
                      hle, hpref0', hlast, hc, ↓reduceDIte]
                  · simp only [↓reduceIte] at hc ⊢
                    unfold simStep; dsimp only [cBranch]
                    simp only [↓reduceIte, hroundC, hdepthLt', hle, hpref1', hlast, hc, ↓reduceDIte]
                rw [ipSimMachine_eval_halted V K hK _ rem _ hhalted]
                simp
            rw [hOne false, hOne true]
            simp
          · have hd'1 : 1 ≤ d' := by omega
            have hnotlast : c.coinDepth.val + 1 ≠ coinBits V.coinCard := by omega
            let cL : SimCfg V :=
              { c with
                  budget := ⟨leftB, by have := c.budget.isLt; omega⟩
                  phase := if bK = 0 then SimPhase.branchCoin else SimPhase.guessSplit
                  bitIdx := ⟨0, Nat.zero_lt_succ _⟩
                  accVal := ⟨0, Nat.two_pow_pos _⟩
                  coinDepth := ⟨c.coinDepth.val + 1, Nat.succ_lt_succ hdepthLt⟩
                  coinPrefix := ⟨2 * c.coinPrefix.val, hpref0⟩ }
            let cR : SimCfg V :=
              { c with
                  budget := ⟨c.budget.val - leftB, by have := c.budget.isLt; omega⟩
                  phase := if bK = 0 then SimPhase.branchCoin else SimPhase.guessSplit
                  bitIdx := ⟨0, Nat.zero_lt_succ _⟩
                  accVal := ⟨0, Nat.two_pow_pos _⟩
                  coinDepth := ⟨c.coinDepth.val + 1, Nat.succ_lt_succ hdepthLt⟩
                  coinPrefix := ⟨2 * c.coinPrefix.val + 1, hpref1⟩ }
            have hL : simStep V false cBranch = cL := by
              unfold simStep; dsimp only [cBranch]
              simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hroundC, hdepthLt', hle,
                hpref0', eq_false hnotlast, ↓reduceDIte, cL, bK]
            have hR : simStep V true cBranch = cR := by
              unfold simStep; dsimp only [cBranch]
              simp only [↓reduceIte, hroundC, hdepthLt', hle, hpref1', eq_false hnotlast,
                ↓reduceDIte, cR, bK]
            have hsub : bC - d' = (bC - (d' + 1)) + 1 := by clear * - hdbC; omega
            have hpref0'' : cL.coinPrefix.val < 2 ^ (bC - d') := by
              rw [hsub, pow_succ']; dsimp [cL]; omega
            have hpref1'' : cR.coinPrefix.val < 2 ^ (bC - d') := by
              rw [hsub, pow_succ']; dsimp [cR]; omega
            rw [hL, hR]
            rw [ih hd'1 (by omega) cL hrEq hmsgsEq hcoinsEq rfl rfl rfl (by dsimp [cL]; omega) hpref0'',
                ih hd'1 (by omega) cR hrEq hmsgsEq hcoinsEq rfl rfl rfl (by dsimp [cR]; omega) hpref1'']
        · have hhalted : (simStep V false cBranch).phase = .halted false := by
            unfold simStep; dsimp only [cBranch]
            simp only [hroundC, hdepthLt', eq_false hle, ↓reduceDIte]
          rw [ipSimMachine_eval_halted V K hK false _ _ hhalted]
          simp [hle]
      constructor
      · rintro ⟨off, _, hacc, hev⟩
        have hacc' : off < 2 ^ max (msgBits V.msgCard) bK := by simpa [hacc0] using hacc
        have hev' : (ipSimMachine V K hK).eval ((d' * (bK + 1) + rem) + 1)
            { c with
                phase := SimPhase.branchCoin
                bitIdx := ⟨0, Nat.zero_lt_succ _⟩
                accVal := ⟨off, hacc'⟩ } = true :=
          ipSimMachine_eval_of_cfg_eq (by congr 1; apply Fin.ext; simp [hacc0]) hev
        obtain ⟨h1, h2, h3⟩ := (hstepForVal off hacc').mp hev'
        exact ⟨off, h1, h2, h3⟩
      · rintro ⟨K₀, h1, h2, h3⟩
        have hK0Lt : K₀ < 2 ^ bK := by omega
        have hK0Max : c.accVal.val * 2 ^ bK + K₀ < 2 ^ max (msgBits V.msgCard) bK := by
          rw [hacc0, Nat.zero_mul, Nat.zero_add]; omega
        refine ⟨K₀, hK0Lt, hK0Max, ?_⟩
        have hK0Max' : K₀ < 2 ^ max (msgBits V.msgCard) bK := by simpa [hacc0] using hK0Max
        have hev' := (hstepForVal K₀ hK0Max').mpr ⟨h1, h2, h3⟩
        exact ipSimMachine_eval_of_cfg_eq (by congr 1; apply Fin.ext; simp [hacc0]) hev'

/-- Main inductive invariant for `ipSimMachine`: with `rem` interactive rounds remaining, the
simulator accepts iff `budget ≤ bellmanCount rem (residualPred V rem ...)`. -/
theorem ipSimMachine_round_eval (V : PublicCoinVerifier) (K : Nat)
    (hK : K ≤ V.coinCard ^ V.rounds) :
    ∀ (rem : Nat) (hrem : rem ≤ V.rounds) (c : SimCfg V),
      c.roundIdx.val = V.rounds - rem →
      c.phase =
        (if msgBits V.msgCard = 0 then
          if coinBits V.coinCard = 0 then SimPhase.guessMsg
          else if budgetBits V.coinCard V.rounds = 0 then SimPhase.branchCoin
          else SimPhase.guessSplit
        else SimPhase.guessMsg) →
      c.bitIdx.val = 0 →
      c.accVal.val = 0 →
      c.coinDepth.val = 0 →
      c.coinPrefix.val = 0 →
      ((ipSimMachine V K hK).eval (rem * simStepsPerRound V.msgCard V.coinCard V.rounds) c = true ↔
        c.budget.val ≤
          bellmanCount V.msgCard V.coinCard V.msgCard_pos rem
            (residualPred V rem hrem c.msgs c.coins)) := by
  intro rem
  induction rem with
  | zero =>
      intro hrem c _ hph _ _ _ _
      simp only [Nat.zero_mul, AltTimeSpaceMachine.eval, ipSimMachine, simLeaf, bellmanCount_zero]
      have hnotHalted : ∀ b, c.phase ≠ .halted b := by
        intro b h
        rw [h] at hph
        split_ifs at hph
      have hpred : residualPred V 0 hrem c.msgs c.coins Fin.elim0 Fin.elim0 =
          V.decideTranscript c.msgs c.coins := by
        unfold residualPred
        congr 1 <;> funext i <;> simp [i.isLt]
      rw [hpred]
      have hleafCheck : ∀ (x : Bool),
          ((if c.budget.val = 0 then true else if c.budget.val = 1 then x else false) = true) ↔
            c.budget.val ≤ if x = true then 1 else 0 := by
        intro x
        by_cases hb0 : c.budget.val = 0
        · simp [hb0]
        · by_cases hb1 : c.budget.val = 1
          · simp only [hb1, ↓reduceIte]
            cases x <;> simp
          · simp only [hb0, hb1, ↓reduceIte, Bool.false_eq_true, false_iff]
            cases x <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      cases hph' : c.phase with
      | halted ans => exact False.elim (hnotHalted ans hph')
      | guessMsg => exact hleafCheck (V.decideTranscript c.msgs c.coins)
      | guessSplit => exact hleafCheck (V.decideTranscript c.msgs c.coins)
      | branchCoin => exact hleafCheck (V.decideTranscript c.msgs c.coins)
  | succ rem' ih =>
      intro hrem c hround hph hbit0 hacc0 hdepth0 hpref0
      let bM := msgBits V.msgCard
      let bC := coinBits V.coinCard
      let bK := budgetBits V.coinCard V.rounds
      have hroundLt : c.roundIdx.val < V.rounds := by omega
      have hidxEq : (⟨c.roundIdx.val, hroundLt⟩ : Fin V.rounds) =
          ⟨V.rounds - (rem' + 1), by omega⟩ := Fin.ext hround
      rw [le_bellmanCount_succ_iff]
      have hsteps :
          (rem' + 1) * simStepsPerRound V.msgCard V.coinCard V.rounds =
          bM + (bC * (bK + 1) + rem' * simStepsPerRound V.msgCard V.coinCard V.rounds) := by
        unfold simStepsPerRound; ring
      rw [hsteps]
      have hAfterMsg : ∀ (m : Fin V.msgCard),
          ((ipSimMachine V K hK).eval
            (bC * (bK + 1) + rem' * simStepsPerRound V.msgCard V.coinCard V.rounds)
            (postMsgCfg V c hroundLt m) = true) ↔
          c.budget.val ≤
            ∑ coin : Fin V.coinCard,
              bellmanCount V.msgCard V.coinCard V.msgCard_pos rem'
                (fun ms cs => residualPred V (rem' + 1) hrem c.msgs c.coins
                  (Fin.cons m ms) (Fin.cons coin cs)) := by
        intro m
        let msgs' := Function.update c.msgs ⟨c.roundIdx.val, hroundLt⟩ m
        unfold postMsgCfg
        by_cases hbC : bC = 0
        · have hC1 : V.coinCard = 1 := by
            have hle := Nat.le_pow_clog Nat.one_lt_two V.coinCard
            change V.coinCard ≤ 2 ^ bC at hle
            rw [hbC, pow_zero] at hle
            have := V.coinCard_pos; omega
          simp only [hbC, ↓reduceIte, Nat.zero_mul, Nat.zero_add, bC]
          have hih := ih (by omega)
            { c with
                roundIdx := ⟨c.roundIdx.val + 1, Nat.succ_lt_succ hroundLt⟩
                msgs := msgs'
                coins := Function.update c.coins ⟨c.roundIdx.val, hroundLt⟩ ⟨0, V.coinCard_pos⟩
                phase := SimPhase.guessMsg
                bitIdx := ⟨0, Nat.zero_lt_succ _⟩
                accVal := ⟨0, Nat.two_pow_pos _⟩
                coinDepth := ⟨0, Nat.zero_lt_succ _⟩
                coinPrefix := ⟨0, Nat.two_pow_pos _⟩ }
            (by simp; omega) (by simp [hbC, bC]) rfl rfl rfl rfl
          rw [hih]
          have hsum1 :
              (∑ coin : Fin V.coinCard,
                bellmanCount V.msgCard V.coinCard V.msgCard_pos rem'
                  (fun ms cs => residualPred V (rem' + 1) hrem c.msgs c.coins
                    (Fin.cons m ms) (Fin.cons coin cs))) =
              bellmanCount V.msgCard V.coinCard V.msgCard_pos rem'
                (fun ms cs => residualPred V (rem' + 1) hrem c.msgs c.coins
                  (Fin.cons m ms) (Fin.cons ⟨0, V.coinCard_pos⟩ cs)) := by
            have huniv : (Finset.univ : Finset (Fin V.coinCard)) = {⟨0, V.coinCard_pos⟩} := by
              ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
              ext; have := x.isLt; omega
            rw [huniv, Finset.sum_singleton]
          rw [hsum1, residualPred_cons]
          simp [msgs', hidxEq]
        · have hbC1 : 1 ≤ bC := by omega
          simp only [hbC, ↓reduceIte, bC]
          let g : Fin V.coinCard → Nat := fun coin =>
            bellmanCount V.msgCard V.coinCard V.msgCard_pos rem'
              (fun ms cs => residualPred V (rem' + 1) hrem c.msgs c.coins
                (Fin.cons m ms) (Fin.cons coin cs))
          have hct := ipSimMachine_coinTree_eval V K hK
            (rem' * simStepsPerRound V.msgCard V.coinCard V.rounds)
            c.roundIdx hroundLt msgs' c.coins g
            (fun coin b => by
              have hih := ih (by omega)
                { roundIdx := ⟨c.roundIdx.val + 1, Nat.succ_lt_succ hroundLt⟩
                  msgs := msgs'
                  coins := Function.update c.coins ⟨c.roundIdx.val, hroundLt⟩ coin
                  budget := b
                  phase :=
                    if msgBits V.msgCard = 0 then
                      if coinBits V.coinCard = 0 then SimPhase.guessMsg
                      else if budgetBits V.coinCard V.rounds = 0 then SimPhase.branchCoin
                      else SimPhase.guessSplit
                    else SimPhase.guessMsg
                  bitIdx := ⟨0, Nat.zero_lt_succ _⟩
                  accVal := ⟨0, Nat.two_pow_pos _⟩
                  coinDepth := ⟨0, Nat.zero_lt_succ _⟩
                  coinPrefix := ⟨0, Nat.two_pow_pos _⟩ }
                (by simp; omega) rfl rfl rfl rfl rfl
              rw [hih]
              simp only [g, residualPred_cons, msgs', hidxEq])
            bC hbC1 le_rfl
            { c with
                msgs := msgs'
                phase := if bK = 0 then SimPhase.branchCoin else SimPhase.guessSplit
                bitIdx := ⟨0, Nat.zero_lt_succ _⟩
                accVal := ⟨0, Nat.two_pow_pos _⟩
                coinDepth := ⟨0, Nat.zero_lt_succ _⟩
                coinPrefix := ⟨0, Nat.two_pow_pos _⟩ }
            rfl rfl rfl rfl rfl rfl (by simp [bC]) (by simp [bC])
          rw [hct]
          simp only [Nat.zero_mul, Nat.zero_add]
          rw [sum_range_padded_eq_fin_sum (bC := bC) (Nat.le_pow_clog Nat.one_lt_two V.coinCard) g]
      by_cases hbM : bM = 0
      · have hM1 : V.msgCard = 1 := by
          have hle := Nat.le_pow_clog Nat.one_lt_two V.msgCard
          change V.msgCard ≤ 2 ^ bM at hle
          rw [hbM, pow_zero] at hle
          have := V.msgCard_pos; omega
        have huniqM : ∀ m : Fin V.msgCard, m = ⟨0, V.msgCard_pos⟩ := fun m => by
          ext; have := m.isLt; omega
        have hmsgsEq : Function.update c.msgs ⟨c.roundIdx.val, hroundLt⟩ ⟨0, V.msgCard_pos⟩ =
            c.msgs := by
          funext i
          by_cases hi : i = ⟨c.roundIdx.val, hroundLt⟩
          · subst hi; simp [Function.update, huniqM (c.msgs _)]
          · simp [Function.update, hi]
        rw [hbM, Nat.zero_add]
        have hZero := hAfterMsg ⟨0, V.msgCard_pos⟩
        have hphC : c.phase = (if bC = 0 then SimPhase.guessMsg
            else if bK = 0 then SimPhase.branchCoin else SimPhase.guessSplit) := by
          simpa [hbM, bM, bC, bK] using hph
        have hEqEval :
            (ipSimMachine V K hK).eval
              (bC * (bK + 1) + rem' * simStepsPerRound V.msgCard V.coinCard V.rounds) c =
            (ipSimMachine V K hK).eval
              (bC * (bK + 1) + rem' * simStepsPerRound V.msgCard V.coinCard V.rounds)
              (postMsgCfg V c hroundLt ⟨0, V.msgCard_pos⟩) := by
          unfold postMsgCfg
          by_cases hbC : bC = 0
          · have hC1 : V.coinCard = 1 := by
              have hle := Nat.le_pow_clog Nat.one_lt_two V.coinCard
              change V.coinCard ≤ 2 ^ bC at hle
              rw [hbC, pow_zero] at hle
              have := V.coinCard_pos; omega
            have huniqC : ∀ coin : Fin V.coinCard, coin = ⟨0, V.coinCard_pos⟩ := fun coin => by
              ext; have := coin.isLt; omega
            have hcoinsEq : Function.update c.coins ⟨c.roundIdx.val, hroundLt⟩ ⟨0, V.coinCard_pos⟩ =
                c.coins := by
              funext i
              by_cases hi : i = ⟨c.roundIdx.val, hroundLt⟩
              · subst hi; simp [Function.update, huniqC (c.coins _)]
              · simp [Function.update, hi]
            simp only [hbC, ↓reduceIte, Nat.zero_mul, Nat.zero_add, hmsgsEq, hcoinsEq, bC]
            have hstep0 : simStepsPerRound V.msgCard V.coinCard V.rounds = 0 := by
              simp [simStepsPerRound, bM, bC, hbM, hbC]
            simp only [hstep0, Nat.mul_zero, AltTimeSpaceMachine.eval, ipSimMachine, simLeaf]
            simp [hphC, hbC]
          · simp only [hbC, ↓reduceIte, hmsgsEq, bC]
            congr 1
            cases c
            dsimp only at hphC hbit0 hacc0 hdepth0 hpref0 ⊢
            congr 1
            · simpa [hbC, bC] using hphC
            · exact Fin.ext hbit0
            · exact Fin.ext hacc0
            · exact Fin.ext hdepth0
            · exact Fin.ext hpref0
        rw [hEqEval, hZero]
        constructor
        · intro h; exact ⟨⟨0, V.msgCard_pos⟩, h⟩
        · rintro ⟨m, hm⟩; rwa [huniqM m] at hm
      · have hbM1 : 1 ≤ bM := by omega
        have hphMsg : c.phase = .guessMsg := by simpa [hbM, bM] using hph
        have hgm := ipSimMachine_guessMsg_eval V K hK
          (bC * (bK + 1) + rem' * simStepsPerRound V.msgCard V.coinCard V.rounds)
          bM hbM1 le_rfl c hroundLt hphMsg (by simp [hbit0, bM]) (by simp [hacc0, bM])
        rw [hgm]
        constructor
        · rintro ⟨off, _, hm, hev⟩
          have hm' : off < V.msgCard := by simpa [hacc0] using hm
          refine ⟨⟨off, hm'⟩, (hAfterMsg ⟨off, hm'⟩).mp ?_⟩
          exact ipSimMachine_eval_of_cfg_eq
            (postMsgCfg_congr V c c hroundLt hroundLt _ _ rfl rfl rfl rfl
              (Fin.ext (by simp [hacc0]))) hev
        · rintro ⟨m, hm⟩
          have hmlt : m.val < 2 ^ bM := lt_of_lt_of_le m.isLt (Nat.le_pow_clog Nat.one_lt_two V.msgCard)
          refine ⟨m.val, hmlt, by simp [hacc0, m.isLt], ?_⟩
          have hev := (hAfterMsg m).mpr hm
          exact ipSimMachine_eval_of_cfg_eq
            (postMsgCfg_congr V c c hroundLt hroundLt _ _ rfl rfl rfl rfl
              (Fin.ext (by simp [hacc0]))) hev

/-- **Direction 1 Exact Threshold Simulation (`fl93_ip_to_alternating_exact`):**
For every finite-round `PublicCoinVerifier V` and every target integer count
`K ≤ V.coinCard ^ V.rounds`, the binary-branching alternating machine `ipSimMachine V K hK`
accepts if and only if `optProverProb V ≥ K / V.coinCard ^ V.rounds`. -/
theorem fl93_ip_to_alternating_exact (V : PublicCoinVerifier) (K : Nat)
    (hK : K ≤ V.coinCard ^ V.rounds) :
    (ipSimMachine V K hK).accepts = true ↔
      (K : ℚ) / (V.coinCard : ℚ) ^ V.rounds ≤ optProverProb V := by
  have hev := ipSimMachine_round_eval V K hK V.rounds le_rfl (simStartCfg V K hK)
    (by simp [simStartCfg]) rfl rfl rfl rfl rfl
  have hpred : residualPred V V.rounds le_rfl
      (simStartCfg V K hK).msgs (simStartCfg V K hK).coins = V.decideTranscript := by
    funext ms cs
    unfold residualPred
    simp only [Nat.sub_self, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero]
  change (ipSimMachine V K hK).eval (V.rounds * simStepsPerRound V.msgCard V.coinCard V.rounds)
      (simStartCfg V K hK) = true ↔ _
  rw [hev, hpred]
  simp only [simStartCfg, optProverProb, bellmanVal]
  have hCpos : (0 : ℚ) < (V.coinCard : ℚ) ^ V.rounds := by
    have := V.coinCard_pos; positivity
  rw [div_le_div_iff_of_pos_right hCpos]
  exact_mod_cast Iff.rfl

/-- Exact ceiling threshold separating soundness `s` from completeness `c` whenever `s < c` and
`0 ≤ c ≤ 1`. -/
theorem ceil_threshold_separates {c s : ℚ} (hsc : s < c) (hc1 : c ≤ 1) (N : Nat) (hN : 0 < N) :
    let K := Nat.ceil (c * (N : ℚ))
    K ≤ N ∧
    (∀ b : Nat, c ≤ (b : ℚ) / (N : ℚ) → K ≤ b) ∧
    (∀ b : Nat, (b : ℚ) / (N : ℚ) ≤ s → ¬ (K ≤ b)) := by
  intro K
  have hNpos : (0 : ℚ) < (N : ℚ) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · exact Nat.ceil_le.mpr (by nlinarith)
  · intro b hb
    rw [le_div_iff₀ hNpos] at hb
    exact Nat.ceil_le.mpr hb
  · intro b hb hKb
    rw [div_le_iff₀ hNpos] at hb
    have h1 : c * (N : ℚ) ≤ (K : ℚ) := Nat.le_ceil _
    have h2 : (K : ℚ) ≤ (b : ℚ) := by exact_mod_cast hKb
    nlinarith

/-- **Direction 1 Language Simulation (`fl93_ip_to_alternating_sim`):**
Every language decided by a public-coin interactive verifier family `P` with completeness `c ≤ 1`
and soundness `s < c` is decided by an explicit family of `AltTimeSpaceMachine`s with alternating
time `simTimeBound (P.verifier n x)` and space `simSpaceBound (P.verifier n x)`. -/
theorem fl93_ip_to_alternating_sim {L : BoolLang} {T S R : Nat → Nat} {c s : ℚ}
    (P : PublicCoinIPFamily T S R) (hDec : P.Decides L c s) (hsc : s < c) (hc1 : c ≤ 1)
    (T_alt S_alt : Nat → Nat)
    (hT : ∀ n x, simTimeBound (P.verifier n x) ≤ T_alt n)
    (hS : ∀ n x, simSpaceBound (P.verifier n x) ≤ S_alt n) :
    InATISP L T_alt S_alt := by
  obtain ⟨hcomp, hsound⟩ := hDec
  let K : (n : Nat) → (Fin n → Bool) → Nat := fun n x =>
    Nat.ceil (c * (((P.verifier n x).coinCard ^ (P.verifier n x).rounds : Nat) : ℚ))
  have hK_le : ∀ n x, K n x ≤ (P.verifier n x).coinCard ^ (P.verifier n x).rounds := fun n x =>
    (ceil_threshold_separates hsc hc1 ((P.verifier n x).coinCard ^ (P.verifier n x).rounds)
      (Nat.pow_pos (P.verifier n x).coinCard_pos)).1
  refine ⟨fun n x => ipSimMachine (P.verifier n x) (K n x) (hK_le n x),
    fun n x => hT n x, fun n x => hS n x, fun n x => ?_⟩
  rw [fl93_ip_to_alternating_exact]
  have hsep := ceil_threshold_separates hsc hc1
    ((P.verifier n x).coinCard ^ (P.verifier n x).rounds)
    (Nat.pow_pos (P.verifier n x).coinCard_pos)
  have hCpos : (0 : ℚ) < ((P.verifier n x).coinCard : ℚ) ^ (P.verifier n x).rounds := by
    have := (P.verifier n x).coinCard_pos; positivity
  constructor
  · intro hge
    by_contra hnx
    have hs := hsound n x hnx
    have hnot := hsep.2.2 (bellmanCount (P.verifier n x).msgCard (P.verifier n x).coinCard
      (P.verifier n x).msgCard_pos (P.verifier n x).rounds (P.verifier n x).decideTranscript)
    unfold optProverProb bellmanVal at hge hs
    rw [div_le_div_iff_of_pos_right hCpos] at hge
    have hleNat : K n x ≤ bellmanCount (P.verifier n x).msgCard (P.verifier n x).coinCard
        (P.verifier n x).msgCard_pos (P.verifier n x).rounds (P.verifier n x).decideTranscript := by
      exact_mod_cast hge
    exact hnot (by simpa [Nat.cast_pow] using hs) hleNat
  · intro hx
    have hc := hcomp n x hx
    have hok := hsep.2.1 (bellmanCount (P.verifier n x).msgCard (P.verifier n x).coinCard
      (P.verifier n x).msgCard_pos (P.verifier n x).rounds (P.verifier n x).decideTranscript)
    unfold optProverProb bellmanVal at hc ⊢
    rw [div_le_div_iff_of_pos_right hCpos]
    exact_mod_cast hok (by simpa [Nat.cast_pow] using hc)

/-! ## Section 2: Finite-Field Lagrange Interpolation and Line Linearization (`ZMod p`) -/

/-- Invariance of `bellmanVal` under round-index casts. -/
theorem bellmanVal_cast {M C r r' : Nat} (hM : 0 < M) (hr : r = r')
    (f : (Fin r' → Fin M) → (Fin r' → Fin C) → Bool) :
    bellmanVal M C hM r (fun ms cs => f (ms ∘ Fin.cast hr.symm) (cs ∘ Fin.cast hr.symm)) =
      bellmanVal M C hM r' f := by
  subst hr
  rfl

/-- Univariate Schwartz–Zippel bound over `ZMod p`: two distinct polynomials of degree at most `d`
agree on at most `d` points of `ZMod p`. -/
theorem card_eval_eq_le_degree {p d : Nat} [Fact (Nat.Prime p)]
    {f g : Polynomial (ZMod p)} (hne : f ≠ g)
    (hf : f.natDegree ≤ d) (hg : g.natDegree ≤ d) :
    (Finset.univ.filter (fun α : ZMod p => f.eval α = g.eval α)).card ≤ d := by
  have hsub : f - g ≠ 0 := sub_ne_zero.mpr hne
  have hdeg : (f - g).natDegree ≤ d :=
    le_trans (Polynomial.natDegree_sub_le f g) (max_le hf hg)
  have hsubset :
      Finset.univ.filter (fun α : ZMod p => f.eval α = g.eval α) ⊆ (f - g).roots.toFinset := by
    intro α hα
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub, Polynomial.IsRoot.def,
      Polynomial.eval_sub, hα, sub_self]
  calc
    (Finset.univ.filter (fun α : ZMod p => f.eval α = g.eval α)).card
        ≤ (f - g).roots.toFinset.card := Finset.card_le_card hsubset
    _ ≤ (f - g).roots.card := Multiset.toFinset_card_le (f - g).roots
    _ ≤ (f - g).natDegree := Polynomial.card_roots' (f - g)
    _ ≤ d := hdeg

/-- Helper: distinct elements of `Fin B` embed to distinct elements of `ZMod p` whenever `B ≤ p`. -/
theorem natCast_ne_zmod_of_fin_ne {p B : Nat} (hBp : B ≤ p) {a b : Fin B} (hab : a ≠ b) :
    (a.val : ZMod p) ≠ (b.val : ZMod p) := by
  intro heq
  have hval : (a.val : ZMod p).val = (b.val : ZMod p).val := congrArg ZMod.val heq
  have ha : a.val < p := lt_of_lt_of_le a.isLt hBp
  have hb : b.val < p := lt_of_lt_of_le b.isLt hBp
  have hp : 0 < p := lt_of_le_of_lt (Nat.zero_le _) ha
  have : NeZero p := ⟨Nat.ne_of_gt hp⟩
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
  exact hab (Fin.ext hval)

/-- 1D Lagrange basis polynomial `L_{B, a}(X) ∈ (ZMod p)[X]` interpolating `1` at `a` and `0` at
all `b ∈ Fin B \ {a}`. -/
noncomputable def lagrange1 (p B : Nat) (a : Fin B) : Polynomial (ZMod p) :=
  ∏ b ∈ Finset.univ.erase a,
    Polynomial.C (((a.val : ZMod p) - (b.val : ZMod p))⁻¹) *
      (Polynomial.X - Polynomial.C (b.val : ZMod p))

/-- `lagrange1 p B a` evaluates to `1` at `(a.val : ZMod p)` when `p` is prime and `B ≤ p`. -/
theorem lagrange1_eval_self {p B : Nat} [Fact (Nat.Prime p)] (hBp : B ≤ p) (a : Fin B) :
    (lagrange1 p B a).eval (a.val : ZMod p) = 1 := by
  unfold lagrange1
  rw [Polynomial.eval_prod]
  apply Finset.prod_eq_one
  intro b hb
  have hba : b ≠ a := (Finset.mem_erase.mp hb).1
  have hne : (a.val : ZMod p) - (b.val : ZMod p) ≠ 0 :=
    sub_ne_zero.mpr (natCast_ne_zmod_of_fin_ne hBp hba.symm)
  simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
    inv_mul_cancel₀ hne]

/-- `lagrange1 p B a` evaluates to `0` at `(c.val : ZMod p)` for every `c ≠ a` in `Fin B`. -/
theorem lagrange1_eval_ne {p B : Nat} (a c : Fin B) (hca : c ≠ a) :
    (lagrange1 p B a).eval (c.val : ZMod p) = 0 := by
  unfold lagrange1
  rw [Polynomial.eval_prod]
  apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hca, Finset.mem_univ c⟩)
  simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]

/-- Degree bound for `lagrange1 p B a`: `natDegree ≤ B - 1`. -/
theorem lagrange1_natDegree_le (p B : Nat) (a : Fin B) :
    (lagrange1 p B a).natDegree ≤ B - 1 := by
  unfold lagrange1
  calc
    (∏ b ∈ Finset.univ.erase a,
        Polynomial.C (((a.val : ZMod p) - (b.val : ZMod p))⁻¹) *
          (Polynomial.X - Polynomial.C (b.val : ZMod p))).natDegree
        ≤ ∑ b ∈ Finset.univ.erase a,
            (Polynomial.C (((a.val : ZMod p) - (b.val : ZMod p))⁻¹) *
              (Polynomial.X - Polynomial.C (b.val : ZMod p))).natDegree :=
      Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _b ∈ Finset.univ.erase a, 1 := by
      apply Finset.sum_le_sum
      intro b _
      refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
      exact le_trans (Polynomial.natDegree_sub_le _ _) (by simp [Polynomial.natDegree_X_le])
    _ = (Finset.univ.erase a).card := by simp
    _ = B - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ a)]

/-- Embed a grid point `u : Fin m → Fin B` into `(ZMod p)^m`. -/
def gridEmbed {m B p : Nat} (u : Fin m → Fin B) : Fin m → ZMod p :=
  fun i => (u i).val

/-- `m`-dimensional radix-`B` Lagrange basis kernel `∏_i L_{B, u_i}(x_i)`. -/
noncomputable def lagrangeGrid (p B : Nat) {m : Nat} (x : Fin m → ZMod p)
    (u : Fin m → Fin B) : ZMod p :=
  ∏ i : Fin m, (lagrange1 p B (u i)).eval (x i)

/-- Kronecker-delta property of `lagrangeGrid` on grid points `Fin m → Fin B`. -/
theorem lagrangeGrid_eval_grid {p B m : Nat} [Fact (Nat.Prime p)] (hBp : B ≤ p)
    (w u : Fin m → Fin B) :
    lagrangeGrid p B (gridEmbed w) u = if w = u then 1 else 0 := by
  unfold lagrangeGrid gridEmbed
  by_cases hwu : w = u
  · subst hwu
    simp only [↓reduceIte]
    apply Finset.prod_eq_one
    intro i _
    exact lagrange1_eval_self hBp (w i)
  · simp only [hwu, ↓reduceIte]
    have hex : ∃ i : Fin m, w i ≠ u i := by
      by_contra hall
      push Not at hall
      exact hwu (funext hall)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (lagrange1_eval_ne (u i) (w i) hi)

/-- Low-degree extension (LDE) of `f : (Fin m → Fin B) → ZMod p` to `(ZMod p)^m`. -/
noncomputable def lde (p B : Nat) {m : Nat} (f : (Fin m → Fin B) → ZMod p)
    (x : Fin m → ZMod p) : ZMod p :=
  ∑ u : Fin m → Fin B, lagrangeGrid p B x u * f u

/-- `lde` agrees identically with `f` on every grid point `w : Fin m → Fin B`. -/
theorem lde_eval_grid {p B m : Nat} [Fact (Nat.Prime p)] (hBp : B ≤ p)
    (f : (Fin m → Fin B) → ZMod p) (w : Fin m → Fin B) :
    lde p B f (gridEmbed w) = f w := by
  unfold lde
  have hterm : ∀ u : Fin m → Fin B,
      lagrangeGrid p B (gridEmbed w) u * f u = if w = u then f w else 0 := by
    intro u
    rw [lagrangeGrid_eval_grid hBp w u]
    split_ifs with h
    · subst h; simp
    · simp
  simp_rw [hterm]
  simp

/-- Affine line `ℓ(τ) = (1 - τ) · v + τ · w = v + τ · (w - v)` in `(ZMod p)^m` passing through `v`
at `τ = 0` and `w` at `τ = 1`. -/
def linePoint {m p : Nat} (v w : Fin m → ZMod p) (τ : ZMod p) : Fin m → ZMod p :=
  fun i => v i + τ * (w i - v i)

/-- `linePoint v w 0 = v`. -/
@[simp]
theorem linePoint_zero {m p : Nat} (v w : Fin m → ZMod p) : linePoint v w 0 = v := by
  funext i; simp [linePoint]

/-- `linePoint v w 1 = w`. -/
@[simp]
theorem linePoint_one {m p : Nat} (v w : Fin m → ZMod p) : linePoint v w 1 = w := by
  funext i; simp [linePoint]

/-- Coordinate affine linear polynomial `v_i + X · (w_i - v_i)` of degree `≤ 1`. -/
noncomputable def lineCoordPoly {p : Nat} (vi wi : ZMod p) : Polynomial (ZMod p) :=
  Polynomial.C vi + Polynomial.X * Polynomial.C (wi - vi)

/-- Degree of `lineCoordPoly` is at most `1`. -/
theorem lineCoordPoly_natDegree_le {p : Nat} (vi wi : ZMod p) :
    (lineCoordPoly vi wi).natDegree ≤ 1 := by
  unfold lineCoordPoly
  refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
  refine le_trans (Polynomial.natDegree_mul_le) ?_
  simp [Polynomial.natDegree_X_le]

/-- **Shamir–Fortnow–Lund Line-Linearization Polynomial:** univariate restriction
`q(τ) = lde p B f (linePoint v w τ)` of degree at most `m * (B - 1)`. -/
noncomputable def ldeLinePoly (p B : Nat) {m : Nat} (f : (Fin m → Fin B) → ZMod p)
    (v w : Fin m → ZMod p) : Polynomial (ZMod p) :=
  ∑ u : Fin m → Fin B,
    Polynomial.C (f u) * ∏ i : Fin m, (lagrange1 p B (u i)).comp (lineCoordPoly (v i) (w i))

/-- Evaluation identity: `(ldeLinePoly p B f v w).eval τ = lde p B f (linePoint v w τ)`. -/
theorem ldeLinePoly_eval (p B : Nat) {m : Nat} (f : (Fin m → Fin B) → ZMod p)
    (v w : Fin m → ZMod p) (τ : ZMod p) :
    (ldeLinePoly p B f v w).eval τ = lde p B f (linePoint v w τ) := by
  unfold ldeLinePoly lde lagrangeGrid linePoint lineCoordPoly
  rw [Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_C]

/-- Endpoint `τ = 0`: `(ldeLinePoly p B f v w).eval 0 = lde p B f v`. -/
theorem ldeLinePoly_eval_zero (p B : Nat) {m : Nat} (f : (Fin m → Fin B) → ZMod p)
    (v w : Fin m → ZMod p) :
    (ldeLinePoly p B f v w).eval 0 = lde p B f v := by
  rw [ldeLinePoly_eval, linePoint_zero]

/-- Endpoint `τ = 1`: `(ldeLinePoly p B f v w).eval 1 = lde p B f w`. -/
theorem ldeLinePoly_eval_one (p B : Nat) {m : Nat} (f : (Fin m → Fin B) → ZMod p)
    (v w : Fin m → ZMod p) :
    (ldeLinePoly p B f v w).eval 1 = lde p B f w := by
  rw [ldeLinePoly_eval, linePoint_one]

/-- Degree bound for `ldeLinePoly`: independent of circuit depth `T`, bounded by `m * (B - 1)`. -/
theorem ldeLinePoly_natDegree_le (p B : Nat) {m : Nat} (f : (Fin m → Fin B) → ZMod p)
    (v w : Fin m → ZMod p) :
    (ldeLinePoly p B f v w).natDegree ≤ m * (B - 1) := by
  unfold ldeLinePoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun u _ => ?_
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  calc
    (∏ i : Fin m, (lagrange1 p B (u i)).comp (lineCoordPoly (v i) (w i))).natDegree
        ≤ ∑ i : Fin m, ((lagrange1 p B (u i)).comp (lineCoordPoly (v i) (w i))).natDegree :=
      Polynomial.natDegree_prod_le _ _
    _ ≤ ∑ _i : Fin m, (B - 1) := by
      apply Finset.sum_le_sum
      intro i _
      calc
        ((lagrange1 p B (u i)).comp (lineCoordPoly (v i) (w i))).natDegree
            ≤ (lagrange1 p B (u i)).natDegree * (lineCoordPoly (v i) (w i)).natDegree :=
          Polynomial.natDegree_comp_le
        _ ≤ (B - 1) * 1 :=
          Nat.mul_le_mul (lagrange1_natDegree_le p B (u i)) (lineCoordPoly_natDegree_le (v i) (w i))
        _ = B - 1 := Nat.mul_one _
    _ = m * (B - 1) := by simp

/-! ## Section 3: Abstract Sum-Check Tower and Separable Polynomials -/

/-- Canonical equivalence between `Fin (p ^ (D + 1))` and coefficient vectors
`Fin (D + 1) → ZMod p`. -/
noncomputable def polyMsgEquiv (p D : Nat) [NeZero p] :
    Fin (p ^ (D + 1)) ≃ (Fin (D + 1) → ZMod p) :=
  (finCongr (by simp [Fintype.card_pi, ZMod.card])).trans
    (Fintype.equivFin (Fin (D + 1) → ZMod p)).symm

/-- Decode a prover message `m : Fin (p ^ (D + 1))` as a polynomial of degree `≤ D` over `ZMod p`. -/
noncomputable def decodePoly (p D : Nat) [NeZero p] (m : Fin (p ^ (D + 1))) :
    Polynomial (ZMod p) :=
  ∑ i : Fin (D + 1), Polynomial.C (polyMsgEquiv p D m i) * Polynomial.X ^ i.val

/-- Encode any polynomial `g : Polynomial (ZMod p)` (truncated to degree `≤ D`) as a prover message. -/
noncomputable def encodePoly (p D : Nat) [NeZero p] (g : Polynomial (ZMod p)) :
    Fin (p ^ (D + 1)) :=
  (polyMsgEquiv p D).symm (fun i => g.coeff i.val)

/-- `decodePoly` always produces a polynomial of degree at most `D`. -/
theorem decodePoly_natDegree_le (p D : Nat) [NeZero p] (m : Fin (p ^ (D + 1))) :
    (decodePoly p D m).natDegree ≤ D := by
  unfold decodePoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
  refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
  exact le_trans (Polynomial.natDegree_X_pow_le i.val) (Nat.lt_succ_iff.mp i.isLt)

/-- Round-trip property: `decodePoly p D (encodePoly p D g) = g` whenever `g.natDegree ≤ D`. -/
theorem decodePoly_encodePoly (p D : Nat) [NeZero p] (g : Polynomial (ZMod p))
    (hdeg : g.natDegree ≤ D) :
    decodePoly p D (encodePoly p D g) = g := by
  ext n
  unfold decodePoly encodePoly
  simp only [Equiv.apply_symm_apply, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow]
  by_cases hn : n < D + 1
  · have hsum :
        (∑ i : Fin (D + 1), g.coeff i.val * (if n = i.val then (1 : ZMod p) else 0)) =
        g.coeff n := by
      have hterm : ∀ i : Fin (D + 1),
          g.coeff i.val * (if n = i.val then (1 : ZMod p) else 0) =
            if i = ⟨n, hn⟩ then g.coeff n else 0 := by
        intro i
        by_cases hi : i = ⟨n, hn⟩
        · subst hi; simp
        · have hne : n ≠ i.val := fun h => hi (Fin.ext h.symm)
          simp [hi, hne]
      simp_rw [hterm]
      simp
    exact hsum
  · have hgt : g.natDegree < n := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    apply Finset.sum_eq_zero
    intro i _
    have hne : n ≠ i.val := by have := i.isLt; omega
    simp [hne]

/-- Convert a verifier coin `c : Fin p` to an element of `ZMod p`. -/
def coinToZMod {p : Nat} (c : Fin p) : ZMod p := (c.val : ZMod p)

/-- Bijection between `Fin p` and `ZMod p` for positive `p`. -/
def coinEquivZMod (p : Nat) [NeZero p] : Fin p ≃ ZMod p where
  toFun := coinToZMod
  invFun x := ⟨x.val, ZMod.val_lt x⟩
  left_inv c := by
    ext
    simp only [coinToZMod]
    exact ZMod.val_natCast_of_lt c.isLt
  right_inv x := by
    simp only [coinToZMod, ZMod.natCast_zmod_val]

/-- Inductive tower of consistent univariate sum-check marginals of degree `≤ d` over `Fin B`. -/
inductive SumCheckTower (p B d : Nat) : Nat → Type
  | base (target : ZMod p) : SumCheckTower p B d 0
  | step {k : Nat} (poly : Polynomial (ZMod p)) (deg_le : poly.natDegree ≤ d)
      (next : ZMod p → SumCheckTower p B d k) : SumCheckTower p B d (k + 1)

/-- Top-level claimed sum of a `SumCheckTower`. -/
noncomputable def SumCheckTower.val {p B d : Nat} : {k : Nat} → SumCheckTower p B d k → ZMod p
  | 0, .base target => target
  | _ + 1, .step poly _ _ => ∑ a : Fin B, poly.eval (a.val : ZMod p)

/-- Consistency invariant: at every step and every challenge `α : ZMod p`, `(next α).val` equals
`poly.eval α`. -/
def SumCheckTower.Consistent {p B d : Nat} : {k : Nat} → SumCheckTower p B d k → Prop
  | 0, .base _ => True
  | _ + 1, .step poly _ next =>
      (∀ α : ZMod p, (next α).val = poly.eval α) ∧ ∀ α : ZMod p, (next α).Consistent

/-- Leaf evaluation of a `SumCheckTower` at a challenge tuple `xs : Fin k → ZMod p`. -/
def SumCheckTower.leaf {p B d : Nat} :
    {k : Nat} → SumCheckTower p B d k → (Fin k → ZMod p) → ZMod p
  | 0, .base target => fun _ => target
  | _ + 1, .step _ _ next => fun xs => (next (xs 0)).leaf (fun i => xs i.succ)

/-- Build a `SumCheckTower p B d k` for any separable sum
`F(x) = ∑ s : ι, coeff s * ∏ i : Fin k, (factor s i).eval (x i)` with each factor of degree `≤ d`. -/
noncomputable def sepTower (p B d : Nat) {ι : Type} [Fintype ι] :
    (k : Nat) → (ι → ZMod p) → (factor : ι → Fin k → Polynomial (ZMod p)) →
    (∀ s i, (factor s i).natDegree ≤ d) → SumCheckTower p B d k
  | 0, coeff, _, _ => .base (∑ s : ι, coeff s)
  | k + 1, coeff, factor, hdeg =>
      let poly : Polynomial (ZMod p) :=
        ∑ s : ι,
          Polynomial.C (coeff s * ∏ j : Fin k, ∑ a : Fin B, (factor s j.succ).eval (a.val : ZMod p)) *
            factor s 0
      have hpolyDeg : poly.natDegree ≤ d := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s _ => ?_
        exact le_trans (Polynomial.natDegree_C_mul_le _ _) (hdeg s 0)
      .step poly hpolyDeg fun α =>
        sepTower p B d k (fun s => coeff s * (factor s 0).eval α)
          (fun s j => factor s j.succ) (fun s j => hdeg s j.succ)

/-- Closed-form formula for `(sepTower ...).val`. -/
theorem sepTower_val (p B d : Nat) {ι : Type} [Fintype ι] :
    ∀ (k : Nat) (coeff : ι → ZMod p) (factor : ι → Fin k → Polynomial (ZMod p))
      (hdeg : ∀ s i, (factor s i).natDegree ≤ d),
      (sepTower p B d k coeff factor hdeg).val =
        ∑ s : ι, coeff s * ∏ j : Fin k, ∑ a : Fin B, (factor s j).eval (a.val : ZMod p)
  | 0, coeff, _, _ => by simp [sepTower, SumCheckTower.val]
  | k + 1, coeff, factor, hdeg => by
      simp only [sepTower, SumCheckTower.val, Polynomial.eval_finsetSum, Polynomial.eval_mul,
        Polynomial.eval_C]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.mul_sum, Fin.prod_univ_succ]
      ring

/-- Every `sepTower` is automatically consistent. -/
theorem sepTower_consistent (p B d : Nat) {ι : Type} [Fintype ι] :
    ∀ (k : Nat) (coeff : ι → ZMod p) (factor : ι → Fin k → Polynomial (ZMod p))
      (hdeg : ∀ s i, (factor s i).natDegree ≤ d),
      (sepTower p B d k coeff factor hdeg).Consistent
  | 0, _, _, _ => trivial
  | k + 1, coeff, factor, hdeg => by
      refine ⟨fun α => ?_, fun α => sepTower_consistent p B d k _ _ _⟩
      rw [sepTower_val]
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
      refine Finset.sum_congr rfl fun s _ => by ring

/-- Closed-form leaf evaluation of `sepTower`. -/
theorem sepTower_leaf (p B d : Nat) {ι : Type} [Fintype ι] :
    ∀ (k : Nat) (coeff : ι → ZMod p) (factor : ι → Fin k → Polynomial (ZMod p))
      (hdeg : ∀ s i, (factor s i).natDegree ≤ d) (xs : Fin k → ZMod p),
      (sepTower p B d k coeff factor hdeg).leaf xs =
        ∑ s : ι, coeff s * ∏ j : Fin k, (factor s j).eval (xs j)
  | 0, coeff, _, _, _ => by simp [sepTower, SumCheckTower.leaf]
  | k + 1, coeff, factor, hdeg, xs => by
      simp only [sepTower, SumCheckTower.leaf]
      rw [sepTower_leaf]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Fin.prod_univ_succ]
      ring

/-- Grid-sum identity: `(sepTower ...).val` equals the sum of `(sepTower ...).leaf` over all
grid points `Fin k → Fin B`. -/
theorem sepTower_val_eq_sum_leaf (p B d : Nat) {ι : Type} [Fintype ι] (k : Nat)
    (coeff : ι → ZMod p) (factor : ι → Fin k → Polynomial (ZMod p))
    (hdeg : ∀ s i, (factor s i).natDegree ≤ d) :
    (sepTower p B d k coeff factor hdeg).val =
      ∑ u : Fin k → Fin B, (sepTower p B d k coeff factor hdeg).leaf (gridEmbed u) := by
  rw [sepTower_val]
  simp_rw [sepTower_leaf]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  exact Fintype.prod_sum (fun (j : Fin k) (a : Fin B) => (factor s j).eval (a.val : ZMod p))

/-- Modular `k`-round sum-check verifier combinator (degree bound `d ≤ D`, summation grid `Fin B`)
followed by a `rem`-round continuation verifier `cont`. -/
noncomputable def sumCheckPred (p D B d : Nat) [NeZero p] :
    (k rem : Nat) →
    ((Fin k → ZMod p) → ZMod p →
      (Fin rem → Fin (p ^ (D + 1))) → (Fin rem → Fin p) → Bool) →
    ZMod p →
    (Fin (k + rem) → Fin (p ^ (D + 1))) → (Fin (k + rem) → Fin p) → Bool
  | 0, rem, cont, claim => fun ms cs =>
      cont Fin.elim0 claim
        (ms ∘ Fin.cast (Nat.zero_add rem).symm)
        (cs ∘ Fin.cast (Nat.zero_add rem).symm)
  | k + 1, rem, cont, claim => fun ms cs =>
      let m₀ := ms ⟨0, by omega⟩
      let c₀ := cs ⟨0, by omega⟩
      let g := decodePoly p D m₀
      let α := coinToZMod c₀
      if g.natDegree ≤ d ∧ (∑ a : Fin B, g.eval (a.val : ZMod p)) = claim then
        sumCheckPred p D B d k rem
          (fun rest => cont (Fin.cons α rest))
          (g.eval α)
          (fun i => ms ⟨i.val + 1, by omega⟩)
          (fun i => cs ⟨i.val + 1, by omega⟩)
      else
        false

/-- Exact completeness (`= 1`) of `sumCheckPred` for any consistent `SumCheckTower` with `d ≤ D`. -/
theorem sumCheckPred_completeness {p D B d : Nat} [Fact (Nat.Prime p)] (hdD : d ≤ D) :
    ∀ (k rem : Nat) (T : SumCheckTower p B d k)
      (cont : (Fin k → ZMod p) → ZMod p →
        (Fin rem → Fin (p ^ (D + 1))) → (Fin rem → Fin p) → Bool)
      (claim : ZMod p),
      T.Consistent →
      claim = T.val →
      (∀ xs, bellmanVal (p ^ (D + 1)) p (Nat.pow_pos (Fact.out : Nat.Prime p).pos) rem
        (cont xs (T.leaf xs)) = 1) →
      bellmanVal (p ^ (D + 1)) p (Nat.pow_pos (Fact.out : Nat.Prime p).pos) (k + rem)
        (sumCheckPred p D B d k rem cont claim) = 1
  | 0, rem, .base target, cont, claim, _, hclaim, hcont => by
      have hM : 0 < p ^ (D + 1) := Nat.pow_pos (Fact.out : Nat.Prime p).pos
      change bellmanVal (p ^ (D + 1)) p hM (0 + rem)
        (fun ms cs => cont Fin.elim0 claim
          (ms ∘ Fin.cast (Nat.zero_add rem).symm)
          (cs ∘ Fin.cast (Nat.zero_add rem).symm)) = 1
      rw [bellmanVal_cast hM (Nat.zero_add rem) (cont Fin.elim0 claim)]
      subst hclaim
      exact hcont Fin.elim0
  | k + 1, rem, .step poly hdeg next, cont, claim, ⟨hval, hcons⟩, hclaim, hcont => by
      have hp : 0 < p := (Fact.out : Nat.Prime p).pos
      have hM : 0 < p ^ (D + 1) := Nat.pow_pos hp
      apply le_antisymm (bellmanVal_le_one _ _ hM hp _ _)
      have hcast :
          bellmanVal (p ^ (D + 1)) p hM ((k + 1) + rem)
            (sumCheckPred p D B d (k + 1) rem cont claim) =
          bellmanVal (p ^ (D + 1)) p hM ((k + rem) + 1)
            (fun ms cs => sumCheckPred p D B d (k + 1) rem cont claim
              (ms ∘ Fin.cast (Nat.succ_add k rem))
              (cs ∘ Fin.cast (Nat.succ_add k rem))) :=
        (bellmanVal_cast hM (Nat.succ_add k rem).symm _).symm
      rw [hcast]
      refine le_bellmanVal_succ_of_msg (p ^ (D + 1)) p hM hp (k + rem) _ (encodePoly p D poly) 1 ?_
      have hdec : decodePoly p D (encodePoly p D poly) = poly :=
        decodePoly_encodePoly p D poly (le_trans hdeg hdD)
      have hsum : (∑ a : Fin B, poly.eval (a.val : ZMod p)) = claim := hclaim.symm
      have hterm : ∀ c₀ : Fin p,
          bellmanVal (p ^ (D + 1)) p hM (k + rem)
            (fun ms cs => sumCheckPred p D B d (k + 1) rem cont claim
              ((Fin.cons (encodePoly p D poly) ms) ∘ Fin.cast (Nat.succ_add k rem))
              ((Fin.cons c₀ cs) ∘ Fin.cast (Nat.succ_add k rem))) = 1 := by
        intro c₀
        have hEq :
            (fun ms cs => sumCheckPred p D B d (k + 1) rem cont claim
              ((Fin.cons (encodePoly p D poly) ms) ∘ Fin.cast (Nat.succ_add k rem))
              ((Fin.cons c₀ cs) ∘ Fin.cast (Nat.succ_add k rem))) =
            sumCheckPred p D B d k rem (fun rest => cont (Fin.cons (coinToZMod c₀) rest))
              (poly.eval (coinToZMod c₀)) := by
          funext ms cs
          dsimp only [sumCheckPred]
          have h0m : (Fin.cons (α := fun _ => Fin (p ^ (D + 1))) (encodePoly p D poly) ms ∘
              Fin.cast (Nat.succ_add k rem)) ⟨0, by omega⟩ = encodePoly p D poly := rfl
          have h0c : (Fin.cons (α := fun _ => Fin p) c₀ cs ∘
              Fin.cast (Nat.succ_add k rem)) ⟨0, by omega⟩ = c₀ := rfl
          have hsm : (fun i : Fin (k + rem) =>
              (Fin.cons (α := fun _ => Fin (p ^ (D + 1))) (encodePoly p D poly) ms ∘
                Fin.cast (Nat.succ_add k rem)) ⟨i.val + 1, by omega⟩) = ms := by funext i; rfl
          have hsc : (fun i : Fin (k + rem) =>
              (Fin.cons (α := fun _ => Fin p) c₀ cs ∘
                Fin.cast (Nat.succ_add k rem)) ⟨i.val + 1, by omega⟩) = cs := by funext i; rfl
          simp only [h0m, h0c, hdec, hdeg, hsum, and_self, ↓reduceIte, hsm, hsc]
        rw [hEq]
        exact sumCheckPred_completeness hdD k rem (next (coinToZMod c₀))
          (fun rest => cont (Fin.cons (coinToZMod c₀) rest))
          (poly.eval (coinToZMod c₀))
          (hcons (coinToZMod c₀))
          (hval (coinToZMod c₀)).symm
          (fun rest => by
            have hleaf := hcont (Fin.cons (coinToZMod c₀) rest)
            simpa [SumCheckTower.leaf] using hleaf)
      simp_rw [hterm]
      have hpq : (p : ℚ) ≠ 0 := by positivity
      simp [hpq]

/-- Unconditional Schwartz–Zippel soundness of `sumCheckPred`: if `claim ≠ T.val` and every wrong
leaf claim has continuation value `≤ ε`, then the optimal prover succeeds with probability at most
`k * d / p + ε`. -/
theorem sumCheckPred_soundness {p D B d : Nat} [Fact (Nat.Prime p)] :
    ∀ (k rem : Nat) (T : SumCheckTower p B d k)
      (cont : (Fin k → ZMod p) → ZMod p →
        (Fin rem → Fin (p ^ (D + 1))) → (Fin rem → Fin p) → Bool)
      (claim : ZMod p) (ε : ℚ),
      0 ≤ ε →
      T.Consistent →
      claim ≠ T.val →
      (∀ xs c, c ≠ T.leaf xs →
        bellmanVal (p ^ (D + 1)) p (Nat.pow_pos (Fact.out : Nat.Prime p).pos) rem
          (cont xs c) ≤ ε) →
      bellmanVal (p ^ (D + 1)) p (Nat.pow_pos (Fact.out : Nat.Prime p).pos) (k + rem)
        (sumCheckPred p D B d k rem cont claim) ≤ ((k * d : Nat) : ℚ) / (p : ℚ) + ε
  | 0, rem, .base target, cont, claim, ε, _, _, hne, hcont => by
      have hM : 0 < p ^ (D + 1) := Nat.pow_pos (Fact.out : Nat.Prime p).pos
      change bellmanVal (p ^ (D + 1)) p hM (0 + rem)
        (fun ms cs => cont Fin.elim0 claim
          (ms ∘ Fin.cast (Nat.zero_add rem).symm)
          (cs ∘ Fin.cast (Nat.zero_add rem).symm)) ≤ _
      rw [bellmanVal_cast hM (Nat.zero_add rem) (cont Fin.elim0 claim)]
      simp only [Nat.zero_mul, Nat.cast_zero, zero_div, zero_add]
      exact hcont Fin.elim0 claim hne
  | k + 1, rem, .step poly hdeg next, cont, claim, ε, hε, ⟨hval, hcons⟩, hne, hcont => by
      have hp : 0 < p := (Fact.out : Nat.Prime p).pos
      have hM : 0 < p ^ (D + 1) := Nat.pow_pos hp
      have hpq : (0 : ℚ) < (p : ℚ) := by positivity
      have hcast :
          bellmanVal (p ^ (D + 1)) p hM ((k + 1) + rem)
            (sumCheckPred p D B d (k + 1) rem cont claim) =
          bellmanVal (p ^ (D + 1)) p hM ((k + rem) + 1)
            (fun ms cs => sumCheckPred p D B d (k + 1) rem cont claim
              (ms ∘ Fin.cast (Nat.succ_add k rem))
              (cs ∘ Fin.cast (Nat.succ_add k rem))) :=
        (bellmanVal_cast hM (Nat.succ_add k rem).symm _).symm
      rw [hcast]
      apply bellmanVal_succ_le (p ^ (D + 1)) p hM hp (k + rem)
      intro m₀
      let g := decodePoly p D m₀
      by_cases hchk : g.natDegree ≤ d ∧ (∑ a : Fin B, g.eval (a.val : ZMod p)) = claim
      · have hnePoly : g ≠ poly := by
          intro hEq
          exact hne (by rw [← hchk.2, hEq]; rfl)
        let bad : Finset (ZMod p) := Finset.univ.filter (fun α : ZMod p => g.eval α = poly.eval α)
        have hbadCard : bad.card ≤ d := card_eval_eq_le_degree hnePoly hchk.1 hdeg
        let tailBound : ℚ := ((k * d : Nat) : ℚ) / (p : ℚ) + ε
        have htailNonneg : 0 ≤ tailBound := by unfold tailBound; positivity
        have hpoint : ∀ c₀ : Fin p,
            bellmanVal (p ^ (D + 1)) p hM (k + rem)
              (fun ms cs => sumCheckPred p D B d (k + 1) rem cont claim
                ((Fin.cons m₀ ms) ∘ Fin.cast (Nat.succ_add k rem))
                ((Fin.cons c₀ cs) ∘ Fin.cast (Nat.succ_add k rem))) ≤
            (if coinToZMod c₀ ∈ bad then (1 : ℚ) else 0) + tailBound := by
          intro c₀
          have hEq :
              (fun ms cs => sumCheckPred p D B d (k + 1) rem cont claim
                ((Fin.cons m₀ ms) ∘ Fin.cast (Nat.succ_add k rem))
                ((Fin.cons c₀ cs) ∘ Fin.cast (Nat.succ_add k rem))) =
              sumCheckPred p D B d k rem (fun rest => cont (Fin.cons (coinToZMod c₀) rest))
                (g.eval (coinToZMod c₀)) := by
            funext ms cs
            dsimp only [sumCheckPred]
            have h0m : (Fin.cons (α := fun _ => Fin (p ^ (D + 1))) m₀ ms ∘
                Fin.cast (Nat.succ_add k rem)) ⟨0, by omega⟩ = m₀ := rfl
            have h0c : (Fin.cons (α := fun _ => Fin p) c₀ cs ∘
                Fin.cast (Nat.succ_add k rem)) ⟨0, by omega⟩ = c₀ := rfl
            have hsm : (fun i : Fin (k + rem) =>
                (Fin.cons (α := fun _ => Fin (p ^ (D + 1))) m₀ ms ∘
                  Fin.cast (Nat.succ_add k rem)) ⟨i.val + 1, by omega⟩) = ms := by
              funext i; rfl
            have hsc : (fun i : Fin (k + rem) =>
                (Fin.cons (α := fun _ => Fin p) c₀ cs ∘
                  Fin.cast (Nat.succ_add k rem)) ⟨i.val + 1, by omega⟩) = cs := by
              funext i; rfl
            simp only [h0m, h0c, hsm, hsc]
            change (if g.natDegree ≤ d ∧ (∑ a : Fin B, g.eval (a.val : ZMod p)) = claim then
              sumCheckPred p D B d k rem (fun rest => cont (Fin.cons (coinToZMod c₀) rest))
                (g.eval (coinToZMod c₀)) ms cs
              else false) = _
            exact ite_eq_left_of_eq_true _ _ (eq_true hchk)
          rw [hEq]
          by_cases hmem : coinToZMod c₀ ∈ bad
          · simp only [hmem, ↓reduceIte]
            have h1 := bellmanVal_le_one (p ^ (D + 1)) p hM hp (k + rem)
              (sumCheckPred p D B d k rem (fun rest => cont (Fin.cons (coinToZMod c₀) rest))
                (g.eval (coinToZMod c₀)))
            linarith
          · simp only [hmem, ↓reduceIte, zero_add]
            have hneEval : g.eval (coinToZMod c₀) ≠ (next (coinToZMod c₀)).val := by
              rw [hval (coinToZMod c₀)]
              intro hEqEval
              exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hEqEval⟩)
            exact sumCheckPred_soundness k rem (next (coinToZMod c₀))
              (fun rest => cont (Fin.cons (coinToZMod c₀) rest))
              (g.eval (coinToZMod c₀)) ε hε (hcons (coinToZMod c₀)) hneEval
              (fun rest c' hc' => hcont (Fin.cons (coinToZMod c₀) rest) c'
                (by simpa [SumCheckTower.leaf] using hc'))
        have hsumLe :
            (∑ c₀ : Fin p,
              bellmanVal (p ^ (D + 1)) p hM (k + rem)
                (fun ms cs => sumCheckPred p D B d (k + 1) rem cont claim
                  ((Fin.cons m₀ ms) ∘ Fin.cast (Nat.succ_add k rem))
                  ((Fin.cons c₀ cs) ∘ Fin.cast (Nat.succ_add k rem)))) ≤
            (d : ℚ) + (p : ℚ) * tailBound := by
          calc
            _ ≤ ∑ c₀ : Fin p, ((if coinToZMod c₀ ∈ bad then (1 : ℚ) else 0) + tailBound) :=
              Finset.sum_le_sum (fun c₀ _ => hpoint c₀)
            _ = (∑ c₀ : Fin p, if coinToZMod c₀ ∈ bad then (1 : ℚ) else 0) + (p : ℚ) * tailBound := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]
            _ = (bad.card : ℚ) + (p : ℚ) * tailBound := by
              congr 1
              change (∑ c₀ : Fin p, if coinEquivZMod p c₀ ∈ bad then (1 : ℚ) else 0) = (bad.card : ℚ)
              rw [Equiv.sum_comp (coinEquivZMod p) (fun α : ZMod p => if α ∈ bad then (1 : ℚ) else 0)]
              simp
            _ ≤ (d : ℚ) + (p : ℚ) * tailBound := by
              have hdq : (bad.card : ℚ) ≤ (d : ℚ) := by exact_mod_cast hbadCard
              linarith
        calc
          (∑ c₀ : Fin p,
            bellmanVal (p ^ (D + 1)) p hM (k + rem)
              (fun ms cs => sumCheckPred p D B d (k + 1) rem cont claim
                ((Fin.cons m₀ ms) ∘ Fin.cast (Nat.succ_add k rem))
                ((Fin.cons c₀ cs) ∘ Fin.cast (Nat.succ_add k rem)))) / (p : ℚ)
              ≤ ((d : ℚ) + (p : ℚ) * tailBound) / (p : ℚ) :=
            div_le_div_of_nonneg_right hsumLe (le_of_lt hpq)
          _ = (d : ℚ) / (p : ℚ) + tailBound := by
            rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt hpq)]
          _ = (((k + 1) * d : Nat) : ℚ) / (p : ℚ) + ε := by
            unfold tailBound
            rw [Nat.succ_mul, Nat.cast_add, add_div]
            ring
      · have hzero : ∀ c₀ : Fin p,
            bellmanVal (p ^ (D + 1)) p hM (k + rem)
              (fun ms cs => sumCheckPred p D B d (k + 1) rem cont claim
                ((Fin.cons m₀ ms) ∘ Fin.cast (Nat.succ_add k rem))
                ((Fin.cons c₀ cs) ∘ Fin.cast (Nat.succ_add k rem))) = 0 := by
          intro c₀
          have hEq :
              (fun ms cs => sumCheckPred p D B d (k + 1) rem cont claim
                ((Fin.cons m₀ ms) ∘ Fin.cast (Nat.succ_add k rem))
                ((Fin.cons c₀ cs) ∘ Fin.cast (Nat.succ_add k rem))) =
              (fun _ _ => false) := by
            funext ms cs
            dsimp only [sumCheckPred]
            have h0m : (Fin.cons (α := fun _ => Fin (p ^ (D + 1))) m₀ ms ∘
                Fin.cast (Nat.succ_add k rem)) ⟨0, by omega⟩ = m₀ := rfl
            simp only [h0m]
            change (if g.natDegree ≤ d ∧ (∑ a : Fin B, g.eval (a.val : ZMod p)) = claim then _ else false) = false
            simp only [hchk, ↓reduceIte]
          rw [hEq, bellmanVal_const_false]
        simp_rw [hzero]
        simp only [Finset.sum_const_zero, zero_div]
        positivity

/-! ## Section 4: Direction 2 — Arithmetizing `AltGridMachine m B` into Public-Coin `IP` -/

/-- Boolean truth value of layer `t` of `G : AltGridMachine m B` embedded into `{0, 1} ⊆ ZMod p`. -/
def layerValBool {m B : Nat} (p : Nat) (G : AltGridMachine m B) (t : Nat)
    (u : Fin m → Fin B) : ZMod p :=
  if G.eval t u then 1 else 0

/-- Multilinear / low-degree extension `Ṽ_t` of layer `t` of `G : AltGridMachine m B` over
`ZMod p`. -/
noncomputable def layerLDE {m B : Nat} (p : Nat) (G : AltGridMachine m B) (t : Nat)
    (x : Fin m → ZMod p) : ZMod p :=
  lde p B (layerValBool p G t) x

/-- Arithmetized universal (`∀` / `AND`) wiring predicate `W̃_and(r, v, w)` for layer `t`. -/
noncomputable def wiringAnd {m B : Nat} (p : Nat) (G : AltGridMachine m B) (t : Nat)
    (r v w : Fin m → ZMod p) : ZMod p :=
  ∑ u : Fin m → Fin B,
    lagrangeGrid p B r u *
      (if G.mode t u = .forallMode then
        lagrangeGrid p B v (G.leftNext t u) * lagrangeGrid p B w (G.rightNext t u)
      else 0)

/-- Arithmetized existential (`∃` / `OR`) wiring predicate `W̃_or(r, v, w)` for layer `t`. -/
noncomputable def wiringOr {m B : Nat} (p : Nat) (G : AltGridMachine m B) (t : Nat)
    (r v w : Fin m → ZMod p) : ZMod p :=
  ∑ u : Fin m → Fin B,
    lagrangeGrid p B r u *
      (if G.mode t u = .existsMode then
        lagrangeGrid p B v (G.leftNext t u) * lagrangeGrid p B w (G.rightNext t u)
      else 0)

/-- Arithmetic gate combination `wand · (a · b) + wor · (a + b - a · b)`. -/
def gateComb {p : Nat} (wand wor a b : ZMod p) : ZMod p :=
  wand * (a * b) + wor * (a + b - a * b)

/-- Layer summand `P_{t, r}(v, w)` whose sum over `v, w ∈ (Fin B)^m` equals `layerLDE p G (t + 1) r`. -/
noncomputable def layerSummand {m B : Nat} (p : Nat) (G : AltGridMachine m B) (t : Nat)
    (r v w : Fin m → ZMod p) : ZMod p :=
  gateComb (wiringAnd p G t r v w) (wiringOr p G t r v w) (layerLDE p G t v) (layerLDE p G t w)

/-- Split a `(2 * m)`-vector into its first `m` coordinates (`v`). -/
def fstHalf {α : Type} {m : Nat} (vw : Fin (2 * m) → α) : Fin m → α :=
  fun i => vw ⟨i.val, by omega⟩

/-- Split a `(2 * m)`-vector into its last `m` coordinates (`w`). -/
def sndHalf {α : Type} {m : Nat} (vw : Fin (2 * m) → α) : Fin m → α :=
  fun i => vw ⟨m + i.val, by omega⟩

/-- Exact layer-transition sum-check identity for `AltGridMachine m B`:
`Ṽ_{t+1}(r) = ∑_{v, w ∈ (Fin B)^m} layerSummand p G t r (gridEmbed v) (gridEmbed w)`. -/
theorem layerLDE_succ_eq_sum {m B p : Nat} [Fact (Nat.Prime p)] (hBp : B ≤ p)
    (G : AltGridMachine m B) (t : Nat) (r : Fin m → ZMod p) :
    layerLDE p G (t + 1) r =
      ∑ v : Fin m → Fin B, ∑ w : Fin m → Fin B,
        layerSummand p G t r (gridEmbed v) (gridEmbed w) := by
  have hgrid : ∀ u : Fin m → Fin B, layerLDE p G t (gridEmbed u) = layerValBool p G t u :=
    fun u => lde_eval_grid hBp (layerValBool p G t) u
  simp_rw [layerSummand, hgrid]
  unfold layerLDE lde gateComb wiringAnd wiringOr
  have hpoint : ∀ (v w : Fin m → Fin B),
      (∑ u : Fin m → Fin B, lagrangeGrid p B r u *
          (if G.mode t u = .forallMode then
            lagrangeGrid p B (gridEmbed v) (G.leftNext t u) *
            lagrangeGrid p B (gridEmbed w) (G.rightNext t u)
          else 0)) * (layerValBool p G t v * layerValBool p G t w) +
      (∑ u : Fin m → Fin B, lagrangeGrid p B r u *
          (if G.mode t u = .existsMode then
            lagrangeGrid p B (gridEmbed v) (G.leftNext t u) *
            lagrangeGrid p B (gridEmbed w) (G.rightNext t u)
          else 0)) * (layerValBool p G t v + layerValBool p G t w -
            layerValBool p G t v * layerValBool p G t w) =
      ∑ u : Fin m → Fin B,
        lagrangeGrid p B r u *
          if v = G.leftNext t u ∧ w = G.rightNext t u then layerValBool p G (t + 1) u else 0 := by
    intro v w
    rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [lagrangeGrid_eval_grid hBp v (G.leftNext t u),
        lagrangeGrid_eval_grid hBp w (G.rightNext t u)]
    by_cases hvw : v = G.leftNext t u ∧ w = G.rightNext t u
    · obtain ⟨hv, hw⟩ := hvw
      subst hv; subst hw
      simp only [↓reduceIte, and_self, mul_one]
      cases hmode : G.mode t u
      · simp only [reduceCtorEq, ↓reduceIte, mul_zero, zero_mul, zero_add, mul_one]
        congr 1
        unfold layerValBool
        rw [AltGridMachine.eval]
        simp only [hmode]
        cases G.eval t (G.leftNext t u) <;> cases G.eval t (G.rightNext t u) <;> simp
      · simp only [↓reduceIte, reduceCtorEq, mul_zero, zero_mul, add_zero, mul_one]
        congr 1
        unfold layerValBool
        rw [AltGridMachine.eval]
        simp only [hmode]
        cases G.eval t (G.leftNext t u) <;> cases G.eval t (G.rightNext t u) <;> simp
    · have hzero : (if v = G.leftNext t u then (1 : ZMod p) else 0) *
          (if w = G.rightNext t u then (1 : ZMod p) else 0) = 0 := by
        by_cases hv : v = G.leftNext t u
        · have hw : w ≠ G.rightNext t u := fun h => hvw ⟨hv, h⟩
          simp [hv, hw]
        · simp [hv]
      simp [hvw, hzero]
  simp_rw [hpoint]
  rw [Finset.sum_comm]
  have hswap :
      (∑ w : Fin m → Fin B, ∑ v : Fin m → Fin B, ∑ u : Fin m → Fin B,
        lagrangeGrid p B r u *
          if v = G.leftNext t u ∧ w = G.rightNext t u then layerValBool p G (t + 1) u else 0) =
      ∑ u : Fin m → Fin B, ∑ w : Fin m → Fin B, ∑ v : Fin m → Fin B,
        lagrangeGrid p B r u *
          if v = G.leftNext t u ∧ w = G.rightNext t u then layerValBool p G (t + 1) u else 0 := by
    calc
      _ = ∑ w : Fin m → Fin B, ∑ u : Fin m → Fin B, ∑ v : Fin m → Fin B, _ := by
        refine Finset.sum_congr rfl fun w _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hinner :
      (∑ w : Fin m → Fin B, ∑ v : Fin m → Fin B,
        lagrangeGrid p B r u *
          if v = G.leftNext t u ∧ w = G.rightNext t u then layerValBool p G (t + 1) u else 0) =
      lagrangeGrid p B r u * layerValBool p G (t + 1) u := by
    have h1 : ∀ w : Fin m → Fin B,
        (∑ v : Fin m → Fin B,
          lagrangeGrid p B r u *
            if v = G.leftNext t u ∧ w = G.rightNext t u then layerValBool p G (t + 1) u else 0) =
        if w = G.rightNext t u then lagrangeGrid p B r u * layerValBool p G (t + 1) u else 0 := by
      intro w
      by_cases hw : w = G.rightNext t u
      · subst hw
        simp only [and_true, ↓reduceIte, mul_ite, mul_zero]
        simp
      · simp [hw]
    simp_rw [h1]
    simp
  exact hinner.symm

/-- Index type for expanding `layerSummand p G t r` into a separable sum of degree-`≤ 2*(B-1)`
coordinate products over `2 * m` variables. -/
abbrev LayerTermIdx (m B : Nat) : Type :=
  (Fin m → Fin B) × (Fin m → Fin B) × (Fin m → Fin B) × Fin 4

/-- Coefficient of term `(u, a, b, tag)` in the separable expansion of `layerSummand`. -/
noncomputable def layerTermCoeff {m B : Nat} (p : Nat) (hB : 0 < B) (G : AltGridMachine m B)
    (t : Nat) (r : Fin m → ZMod p) (idx : LayerTermIdx m B) : ZMod p :=
  let u := idx.1
  let a := idx.2.1
  let b := idx.2.2.1
  let tag := idx.2.2.2
  let z0 : Fin m → Fin B := fun _ => ⟨0, hB⟩
  match tag with
  | ⟨0, _⟩ =>
      lagrangeGrid p B r u *
        (if G.mode t u = .forallMode then 1 else 0) *
        layerValBool p G t a * layerValBool p G t b
  | ⟨1, _⟩ =>
      if b = z0 then
        lagrangeGrid p B r u * (if G.mode t u = .existsMode then 1 else 0) * layerValBool p G t a
      else 0
  | ⟨2, _⟩ =>
      if a = z0 then
        lagrangeGrid p B r u * (if G.mode t u = .existsMode then 1 else 0) * layerValBool p G t b
      else 0
  | ⟨3, _⟩ =>
      -(lagrangeGrid p B r u *
        (if G.mode t u = .existsMode then 1 else 0) *
        layerValBool p G t a * layerValBool p G t b)

/-- Coordinate univariate polynomial factor of degree `≤ 2 * (B - 1)` for `layerSummand`. -/
noncomputable def layerTermFactor {m B : Nat} (p : Nat) (G : AltGridMachine m B) (t : Nat)
    (idx : LayerTermIdx m B) (k : Fin (2 * m)) : Polynomial (ZMod p) :=
  let u := idx.1
  let a := idx.2.1
  let b := idx.2.2.1
  let tag := idx.2.2.2
  if hk : k.val < m then
    let i : Fin m := ⟨k.val, hk⟩
    match tag with
    | ⟨0, _⟩ => lagrange1 p B (G.leftNext t u i) * lagrange1 p B (a i)
    | ⟨1, _⟩ => lagrange1 p B (G.leftNext t u i) * lagrange1 p B (a i)
    | ⟨2, _⟩ => lagrange1 p B (G.leftNext t u i)
    | ⟨3, _⟩ => lagrange1 p B (G.leftNext t u i) * lagrange1 p B (a i)
  else
    let i : Fin m := ⟨k.val - m, by omega⟩
    match tag with
    | ⟨0, _⟩ => lagrange1 p B (G.rightNext t u i) * lagrange1 p B (b i)
    | ⟨1, _⟩ => lagrange1 p B (G.rightNext t u i)
    | ⟨2, _⟩ => lagrange1 p B (G.rightNext t u i) * lagrange1 p B (b i)
    | ⟨3, _⟩ => lagrange1 p B (G.rightNext t u i) * lagrange1 p B (b i)

/-- Every coordinate factor of `layerTermFactor` has degree at most `2 * (B - 1)`. -/
theorem layerTermFactor_natDegree_le {m B : Nat} (p : Nat) (G : AltGridMachine m B) (t : Nat)
    (idx : LayerTermIdx m B) (k : Fin (2 * m)) :
    (layerTermFactor p G t idx k).natDegree ≤ 2 * (B - 1) := by
  unfold layerTermFactor
  split_ifs with hk
  · rcases idx with ⟨u, a, b, ⟨tag, htag⟩⟩
    dsimp only
    interval_cases tag
    · exact le_trans Polynomial.natDegree_mul_le (by
        have h1 := lagrange1_natDegree_le p B (G.leftNext t u ⟨k.val, hk⟩)
        have h2 := lagrange1_natDegree_le p B (a ⟨k.val, hk⟩); omega)
    · exact le_trans Polynomial.natDegree_mul_le (by
        have h1 := lagrange1_natDegree_le p B (G.leftNext t u ⟨k.val, hk⟩)
        have h2 := lagrange1_natDegree_le p B (a ⟨k.val, hk⟩); omega)
    · exact le_trans (lagrange1_natDegree_le p B (G.leftNext t u ⟨k.val, hk⟩)) (by omega)
    · exact le_trans Polynomial.natDegree_mul_le (by
        have h1 := lagrange1_natDegree_le p B (G.leftNext t u ⟨k.val, hk⟩)
        have h2 := lagrange1_natDegree_le p B (a ⟨k.val, hk⟩); omega)
  · rcases idx with ⟨u, a, b, ⟨tag, htag⟩⟩
    dsimp only
    interval_cases tag
    · exact le_trans Polynomial.natDegree_mul_le (by
        have h1 := lagrange1_natDegree_le p B (G.rightNext t u ⟨k.val - m, by omega⟩)
        have h2 := lagrange1_natDegree_le p B (b ⟨k.val - m, by omega⟩); omega)
    · exact le_trans (lagrange1_natDegree_le p B (G.rightNext t u ⟨k.val - m, by omega⟩)) (by omega)
    · exact le_trans Polynomial.natDegree_mul_le (by
        have h1 := lagrange1_natDegree_le p B (G.rightNext t u ⟨k.val - m, by omega⟩)
        have h2 := lagrange1_natDegree_le p B (b ⟨k.val - m, by omega⟩); omega)
    · exact le_trans Polynomial.natDegree_mul_le (by
        have h1 := lagrange1_natDegree_le p B (G.rightNext t u ⟨k.val - m, by omega⟩)
        have h2 := lagrange1_natDegree_le p B (b ⟨k.val - m, by omega⟩); omega)

/-- Product splitting helper for `Fin (2 * m)` into `Fin m` + `Fin m`. -/
theorem prod_fin_two_mul {α : Type} [CommMonoid α] (m : Nat) (f : Fin (2 * m) → α) :
    (∏ k : Fin (2 * m), f k) =
      (∏ i : Fin m, f ⟨i.val, by omega⟩) * (∏ i : Fin m, f ⟨m + i.val, by omega⟩) := by
  have h2m : 2 * m = m + m := by ring
  let e : Fin (m + m) ≃ Fin (2 * m) := finCongr h2m.symm
  rw [← Equiv.prod_comp e f, Fin.prod_univ_add]
  rfl

/-- Sum-check tower for layer `t` of `G : AltGridMachine m B` at evaluation point `r`. -/
noncomputable def layerSumCheckTower {m B : Nat} (p : Nat) (hB : 0 < B)
    (G : AltGridMachine m B) (t : Nat) (r : Fin m → ZMod p) :
    SumCheckTower p B (2 * (B - 1)) (2 * m) :=
  sepTower p B (2 * (B - 1)) (2 * m)
    (layerTermCoeff p hB G t r) (layerTermFactor p G t) (layerTermFactor_natDegree_le p G t)

/-- `layerSumCheckTower` is always consistent. -/
theorem layerSumCheckTower_consistent {m B : Nat} (p : Nat) (hB : 0 < B)
    (G : AltGridMachine m B) (t : Nat) (r : Fin m → ZMod p) :
    (layerSumCheckTower p hB G t r).Consistent :=
  sepTower_consistent p B (2 * (B - 1)) (2 * m) _ _ _

/-- Exact leaf identity: `(layerSumCheckTower p hB G t r).leaf vw` equals
`layerSummand p G t r (fstHalf vw) (sndHalf vw)` for every `vw : Fin (2 * m) → ZMod p`. -/
theorem layerSumCheckTower_leaf {m B : Nat} (p : Nat) (hB : 0 < B)
    (G : AltGridMachine m B) (t : Nat) (r : Fin m → ZMod p) (vw : Fin (2 * m) → ZMod p) :
    (layerSumCheckTower p hB G t r).leaf vw =
      layerSummand p G t r (fstHalf vw) (sndHalf vw) := by
  unfold layerSumCheckTower
  rw [sepTower_leaf]
  let v := fstHalf vw
  let w := sndHalf vw
  let z0 : Fin m → Fin B := fun _ => ⟨0, hB⟩
  have hprodTag : ∀ (u a b : Fin m → Fin B) (tag : Fin 4),
      (∏ k : Fin (2 * m), (layerTermFactor p G t (u, a, b, tag) k).eval (vw k)) =
      match tag with
      | ⟨0, _⟩ =>
          lagrangeGrid p B v (G.leftNext t u) * lagrangeGrid p B v a *
            (lagrangeGrid p B w (G.rightNext t u) * lagrangeGrid p B w b)
      | ⟨1, _⟩ =>
          lagrangeGrid p B v (G.leftNext t u) * lagrangeGrid p B v a *
            lagrangeGrid p B w (G.rightNext t u)
      | ⟨2, _⟩ =>
          lagrangeGrid p B v (G.leftNext t u) *
            (lagrangeGrid p B w (G.rightNext t u) * lagrangeGrid p B w b)
      | ⟨3, _⟩ =>
          lagrangeGrid p B v (G.leftNext t u) * lagrangeGrid p B v a *
            (lagrangeGrid p B w (G.rightNext t u) * lagrangeGrid p B w b) := by
    intro u a b ⟨tag, htag⟩
    rw [prod_fin_two_mul]
    have hL : ∀ i : Fin m, ¬ (m + i.val < m) := fun i => by omega
    have hsub : ∀ i : Fin m, m + i.val - m = i.val := fun i => by omega
    unfold layerTermFactor lagrangeGrid
    interval_cases tag
    · simp only [Fin.isLt, ↓reduceDIte, Polynomial.eval_mul, Finset.prod_mul_distrib, hL, hsub]
      rfl
    · simp only [Fin.isLt, ↓reduceDIte, Polynomial.eval_mul, Finset.prod_mul_distrib, hL, hsub]
      rfl
    · simp only [Fin.isLt, ↓reduceDIte, Polynomial.eval_mul, Finset.prod_mul_distrib, hL, hsub]
      rfl
    · simp only [Fin.isLt, ↓reduceDIte, Polynomial.eval_mul, Finset.prod_mul_distrib, hL, hsub]
      rfl
  have hsplit :
      (∑ u : Fin m → Fin B, ∑ a : Fin m → Fin B, ∑ b : Fin m → Fin B, ∑ tag : Fin 4,
        layerTermCoeff p hB G t r (u, a, b, tag) *
          ∏ k : Fin (2 * m), (layerTermFactor p G t (u, a, b, tag) k).eval (vw k)) =
      (∑ u : Fin m → Fin B, ∑ a : Fin m → Fin B, ∑ b : Fin m → Fin B,
        layerTermCoeff p hB G t r (u, a, b, 0) *
          (lagrangeGrid p B v (G.leftNext t u) * lagrangeGrid p B v a *
            (lagrangeGrid p B w (G.rightNext t u) * lagrangeGrid p B w b))) +
      (∑ u : Fin m → Fin B, ∑ a : Fin m → Fin B, ∑ b : Fin m → Fin B,
        layerTermCoeff p hB G t r (u, a, b, 1) *
          (lagrangeGrid p B v (G.leftNext t u) * lagrangeGrid p B v a *
            lagrangeGrid p B w (G.rightNext t u))) +
      (∑ u : Fin m → Fin B, ∑ a : Fin m → Fin B, ∑ b : Fin m → Fin B,
        layerTermCoeff p hB G t r (u, a, b, 2) *
          (lagrangeGrid p B v (G.leftNext t u) *
            (lagrangeGrid p B w (G.rightNext t u) * lagrangeGrid p B w b))) +
      (∑ u : Fin m → Fin B, ∑ a : Fin m → Fin B, ∑ b : Fin m → Fin B,
        layerTermCoeff p hB G t r (u, a, b, 3) *
          (lagrangeGrid p B v (G.leftNext t u) * lagrangeGrid p B v a *
            (lagrangeGrid p B w (G.rightNext t u) * lagrangeGrid p B w b))) := by
    simp only [Fin.sum_univ_four, hprodTag, Finset.sum_add_distrib]
  have hsum4 :
      (∑ u : Fin m → Fin B, ∑ p1 : (Fin m → Fin B) × (Fin m → Fin B) × Fin 4,
        layerTermCoeff p hB G t r (u, p1) *
          ∏ k : Fin (2 * m), (layerTermFactor p G t (u, p1) k).eval (vw k)) =
      ∑ u : Fin m → Fin B, ∑ a : Fin m → Fin B, ∑ b : Fin m → Fin B, ∑ tag : Fin 4,
        layerTermCoeff p hB G t r (u, a, b, tag) *
          ∏ k : Fin (2 * m), (layerTermFactor p G t (u, a, b, tag) k).eval (vw k) := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type]
  have hLHS :
      (∑ x : LayerTermIdx m B,
        layerTermCoeff p hB G t r x *
          ∏ k : Fin (2 * m), (layerTermFactor p G t x k).eval (vw k)) =
      (∑ u : Fin m → Fin B, ∑ a : Fin m → Fin B, ∑ b : Fin m → Fin B,
        layerTermCoeff p hB G t r (u, a, b, 0) *
          (lagrangeGrid p B v (G.leftNext t u) * lagrangeGrid p B v a *
            (lagrangeGrid p B w (G.rightNext t u) * lagrangeGrid p B w b))) +
      (∑ u : Fin m → Fin B, ∑ a : Fin m → Fin B, ∑ b : Fin m → Fin B,
        layerTermCoeff p hB G t r (u, a, b, 1) *
          (lagrangeGrid p B v (G.leftNext t u) * lagrangeGrid p B v a *
            lagrangeGrid p B w (G.rightNext t u))) +
      (∑ u : Fin m → Fin B, ∑ a : Fin m → Fin B, ∑ b : Fin m → Fin B,
        layerTermCoeff p hB G t r (u, a, b, 2) *
          (lagrangeGrid p B v (G.leftNext t u) *
            (lagrangeGrid p B w (G.rightNext t u) * lagrangeGrid p B w b))) +
      (∑ u : Fin m → Fin B, ∑ a : Fin m → Fin B, ∑ b : Fin m → Fin B,
        layerTermCoeff p hB G t r (u, a, b, 3) *
          (lagrangeGrid p B v (G.leftNext t u) * lagrangeGrid p B v a *
            (lagrangeGrid p B w (G.rightNext t u) * lagrangeGrid p B w b))) := by
    rw [Fintype.sum_prod_type, hsum4, hsplit]
  rw [hLHS]
  -- Simplify each of the 4 sums back to `wiringAnd`/`wiringOr` × `layerLDE`
  have hT0 :
      (∑ u : Fin m → Fin B, ∑ a : Fin m → Fin B, ∑ b : Fin m → Fin B,
        layerTermCoeff p hB G t r (u, a, b, 0) *
          (lagrangeGrid p B v (G.leftNext t u) * lagrangeGrid p B v a *
            (lagrangeGrid p B w (G.rightNext t u) * lagrangeGrid p B w b))) =
      wiringAnd p G t r v w * (layerLDE p G t v * layerLDE p G t w) := by
    unfold wiringAnd layerLDE lde layerTermCoeff
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only
    split_ifs <;> ring
  have hT1 :
      (∑ u : Fin m → Fin B, ∑ a : Fin m → Fin B, ∑ b : Fin m → Fin B,
        layerTermCoeff p hB G t r (u, a, b, 1) *
          (lagrangeGrid p B v (G.leftNext t u) * lagrangeGrid p B v a *
            lagrangeGrid p B w (G.rightNext t u))) =
      wiringOr p G t r v w * layerLDE p G t v := by
    unfold wiringOr layerLDE lde layerTermCoeff
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hinner : ∀ b : Fin m → Fin B,
        (if b = fun _ => ⟨0, hB⟩ then lagrangeGrid p B r u *
          (if G.mode t u = .existsMode then 1 else 0) * layerValBool p G t a else 0) *
          (lagrangeGrid p B v (G.leftNext t u) * lagrangeGrid p B v a *
            lagrangeGrid p B w (G.rightNext t u)) =
        if b = z0 then
          lagrangeGrid p B r u *
            (if G.mode t u = .existsMode then
              lagrangeGrid p B v (G.leftNext t u) * lagrangeGrid p B w (G.rightNext t u)
            else 0) * (lagrangeGrid p B v a * layerValBool p G t a)
        else 0 := by
      intro b
      by_cases hb : b = z0
      · simp only [hb, z0, ↓reduceIte]; split_ifs <;> ring
      · have hb' : b ≠ fun _ => ⟨0, hB⟩ := hb
        simp [hb, hb']
    dsimp only
    simp_rw [hinner]
    simp
  have hT2 :
      (∑ u : Fin m → Fin B, ∑ a : Fin m → Fin B, ∑ b : Fin m → Fin B,
        layerTermCoeff p hB G t r (u, a, b, 2) *
          (lagrangeGrid p B v (G.leftNext t u) *
            (lagrangeGrid p B w (G.rightNext t u) * lagrangeGrid p B w b))) =
      wiringOr p G t r v w * layerLDE p G t w := by
    unfold wiringOr layerLDE lde layerTermCoeff
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hinner : ∀ a : Fin m → Fin B,
        (if a = fun _ => ⟨0, hB⟩ then lagrangeGrid p B r u *
          (if G.mode t u = .existsMode then 1 else 0) * layerValBool p G t b else 0) *
          (lagrangeGrid p B v (G.leftNext t u) *
            (lagrangeGrid p B w (G.rightNext t u) * lagrangeGrid p B w b)) =
        if a = z0 then
          lagrangeGrid p B r u *
            (if G.mode t u = .existsMode then
              lagrangeGrid p B v (G.leftNext t u) * lagrangeGrid p B w (G.rightNext t u)
            else 0) * (lagrangeGrid p B w b * layerValBool p G t b)
        else 0 := by
      intro a
      by_cases ha : a = z0
      · simp only [ha, z0, ↓reduceIte]; split_ifs <;> ring
      · have ha' : a ≠ fun _ => ⟨0, hB⟩ := ha
        simp [ha, ha']
    dsimp only
    simp_rw [hinner]
    simp
  have hT3 :
      (∑ u : Fin m → Fin B, ∑ a : Fin m → Fin B, ∑ b : Fin m → Fin B,
        layerTermCoeff p hB G t r (u, a, b, 3) *
          (lagrangeGrid p B v (G.leftNext t u) * lagrangeGrid p B v a *
            (lagrangeGrid p B w (G.rightNext t u) * lagrangeGrid p B w b))) =
      -(wiringOr p G t r v w * (layerLDE p G t v * layerLDE p G t w)) := by
    unfold wiringOr layerLDE lde layerTermCoeff
    rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only
    split_ifs <;> ring
  rw [hT0, hT1, hT2, hT3]
  unfold layerSummand gateComb
  ring

/-- Top-level sum identity: `(layerSumCheckTower p hB G t r).val = layerLDE p G (t + 1) r`. -/
theorem layerSumCheckTower_val {m B p : Nat} [Fact (Nat.Prime p)] (hB : 0 < B) (hBp : B ≤ p)
    (G : AltGridMachine m B) (t : Nat) (r : Fin m → ZMod p) :
    (layerSumCheckTower p hB G t r).val = layerLDE p G (t + 1) r := by
  rw [layerSumCheckTower, sepTower_val_eq_sum_leaf]
  simp_rw [show ∀ vw, (sepTower p B (2 * (B - 1)) (2 * m) (layerTermCoeff p hB G t r)
    (layerTermFactor p G t) (layerTermFactor_natDegree_le p G t)).leaf vw =
    layerSummand p G t r (fstHalf vw) (sndHalf vw) from layerSumCheckTower_leaf p hB G t r]
  rw [layerLDE_succ_eq_sum hBp G t r]
  let e : (Fin (2 * m) → Fin B) ≃ (Fin m → Fin B) × (Fin m → Fin B) :=
    { toFun := fun vw => (fstHalf vw, sndHalf vw)
      invFun := fun p => fun k =>
        if h : k.val < m then p.1 ⟨k.val, h⟩ else p.2 ⟨k.val - m, by omega⟩
      left_inv := fun vw => by
        funext k
        by_cases hk : k.val < m
        · simp [fstHalf, hk]
        · have hidx : (⟨m + (k.val - m), by omega⟩ : Fin (2 * m)) = k := Fin.ext (by dsimp; omega)
          simp only [hk, ↓reduceDIte, sndHalf, hidx]
      right_inv := fun ⟨v, w⟩ => by
        ext i
        · simp [fstHalf, i.isLt]
        · have hnot : ¬ (m + i.val < m) := by omega
          simp [sndHalf, hnot] }
  rw [← Fintype.sum_prod_type']
  rw [← Equiv.sum_comp e]
  rfl

/-- Message degree bound per round of the Fortnow–Lund protocol on `AltGridMachine m B`. -/
def fl93MsgDeg (m B : Nat) : Nat := max (2 * (B - 1)) (m * (B - 1))

/-- Line-reduction continuation step for layer `t` of `fl93LayerPred`: verifies that the prover's
degree-`≤ m * (B - 1)` univariate polynomial `q` satisfies the gate equation at `(q(0), q(1))`,
and reduces the claim to `q(τ)` along `linePoint v w τ`. -/
noncomputable def fl93LineCont {m B : Nat} (p : Nat) [NeZero p] (G : AltGridMachine m B)
    (t : Nat) (r : Fin m → ZMod p)
    (sub : (Fin m → ZMod p) → ZMod p →
      (Fin (t * (2 * m + 1)) → Fin (p ^ (fl93MsgDeg m B + 1))) →
      (Fin (t * (2 * m + 1)) → Fin p) → Bool)
    (vw : Fin (2 * m) → ZMod p) (scClaim : ZMod p)
    (ms' : Fin (t * (2 * m + 1) + 1) → Fin (p ^ (fl93MsgDeg m B + 1)))
    (cs' : Fin (t * (2 * m + 1) + 1) → Fin p) : Bool :=
  let v := fstHalf vw
  let w := sndHalf vw
  let mLine := ms' 0
  let τ := coinToZMod (cs' 0)
  let q := decodePoly p (fl93MsgDeg m B) mLine
  if q.natDegree ≤ m * (B - 1) ∧
     gateComb (wiringAnd p G t r v w) (wiringOr p G t r v w) (q.eval 0) (q.eval 1) = scClaim
  then
    sub (linePoint v w τ) (q.eval τ) (fun i => ms' i.succ) (fun i => cs' i.succ)
  else
    false

/-- Evaluation of `fl93LineCont` on `Fin.cons mLine ms'` and `Fin.cons c₀ cs'`. -/
theorem fl93LineCont_cons {m B : Nat} (p : Nat) [NeZero p] (G : AltGridMachine m B)
    (t : Nat) (r : Fin m → ZMod p)
    (sub : (Fin m → ZMod p) → ZMod p →
      (Fin (t * (2 * m + 1)) → Fin (p ^ (fl93MsgDeg m B + 1))) →
      (Fin (t * (2 * m + 1)) → Fin p) → Bool)
    (vw : Fin (2 * m) → ZMod p) (scClaim : ZMod p)
    (mLine : Fin (p ^ (fl93MsgDeg m B + 1))) (c₀ : Fin p) :
    (fun ms' cs' =>
      fl93LineCont p G t r sub vw scClaim (Fin.cons mLine ms') (Fin.cons c₀ cs')) =
    if (decodePoly p (fl93MsgDeg m B) mLine).natDegree ≤ m * (B - 1) ∧
       gateComb (wiringAnd p G t r (fstHalf vw) (sndHalf vw))
         (wiringOr p G t r (fstHalf vw) (sndHalf vw))
         ((decodePoly p (fl93MsgDeg m B) mLine).eval 0)
         ((decodePoly p (fl93MsgDeg m B) mLine).eval 1) = scClaim
    then
      sub (linePoint (fstHalf vw) (sndHalf vw) (coinToZMod c₀))
        ((decodePoly p (fl93MsgDeg m B) mLine).eval (coinToZMod c₀))
    else
      fun _ _ => false := by
  funext ms' cs'
  unfold fl93LineCont
  simp only [Fin.cons_zero, Fin.cons_succ]
  split_ifs <;> rfl

/-- Recursive `t`-layer Fortnow–Lund interactive verifier predicate on `t * (2 * m + 1)` rounds:
each layer executes `2 * m` sum-check rounds (degree `≤ 2 * (B - 1)`) followed by `1` line-reduction
round (degree `≤ m * (B - 1)`), reducing the claim from layer `t + 1` to layer `t`. -/
noncomputable def fl93LayerPred {m B : Nat} (p : Nat) [NeZero p] (G : AltGridMachine m B) :
    (t : Nat) → (Fin m → ZMod p) → ZMod p →
    (Fin (t * (2 * m + 1)) → Fin (p ^ (fl93MsgDeg m B + 1))) →
    (Fin (t * (2 * m + 1)) → Fin p) → Bool
  | 0, r, claim => fun _ _ => decide (layerLDE p G 0 r = claim)
  | t + 1, r, claim => fun ms cs =>
      have hR : (t + 1) * (2 * m + 1) = 2 * m + (t * (2 * m + 1) + 1) := by ring
      sumCheckPred p (fl93MsgDeg m B) B (2 * (B - 1)) (2 * m) (t * (2 * m + 1) + 1)
        (fl93LineCont p G t r (fl93LayerPred p G t))
        claim
        (ms ∘ Fin.cast hR.symm)
        (cs ∘ Fin.cast hR.symm)

/-- Exact completeness (`= 1`) of `fl93LayerPred`: if `claim = layerLDE p G t r`, the honest prover
makes the verifier accept with probability `1`. -/
theorem fl93LayerPred_completeness {m B p : Nat} [Fact (Nat.Prime p)] (hB : 0 < B) (hBp : B ≤ p)
    (G : AltGridMachine m B) :
    ∀ (t : Nat) (r : Fin m → ZMod p),
      bellmanVal (p ^ (fl93MsgDeg m B + 1)) p (Nat.pow_pos (Fact.out : Nat.Prime p).pos)
        (t * (2 * m + 1)) (fl93LayerPred p G t r (layerLDE p G t r)) = 1
  | 0, r => by
      simp only [fl93LayerPred, decide_true]
      exact bellmanVal_const_true _ p (Nat.pow_pos (Fact.out : Nat.Prime p).pos)
        (Fact.out : Nat.Prime p).pos (0 * (2 * m + 1))
  | t + 1, r => by
      have hp : 0 < p := (Fact.out : Nat.Prime p).pos
      have hM : 0 < p ^ (fl93MsgDeg m B + 1) := Nat.pow_pos hp
      have hR : (t + 1) * (2 * m + 1) = 2 * m + (t * (2 * m + 1) + 1) := by ring
      unfold fl93LayerPred
      rw [bellmanVal_cast hM hR]
      refine sumCheckPred_completeness (le_max_left _ _) (2 * m) (t * (2 * m + 1) + 1)
        (layerSumCheckTower p hB G t r) _ (layerLDE p G (t + 1) r)
        (layerSumCheckTower_consistent p hB G t r)
        (layerSumCheckTower_val hB hBp G t r).symm ?_
      intro vw
      let v := fstHalf vw
      let w := sndHalf vw
      let trueQ := ldeLinePoly p B (layerValBool p G t) v w
      have hqDeg : trueQ.natDegree ≤ m * (B - 1) := ldeLinePoly_natDegree_le p B _ v w
      have hqDec : decodePoly p (fl93MsgDeg m B) (encodePoly p (fl93MsgDeg m B) trueQ) = trueQ :=
        decodePoly_encodePoly p (fl93MsgDeg m B) trueQ (le_trans hqDeg (le_max_right _ _))
      apply le_antisymm (bellmanVal_le_one _ _ hM hp _ _)
      refine le_bellmanVal_succ_of_msg _ p hM hp (t * (2 * m + 1)) _
        (encodePoly p (fl93MsgDeg m B) trueQ) 1 ?_
      have hleafEq : (layerSumCheckTower p hB G t r).leaf vw =
          gateComb (wiringAnd p G t r v w) (wiringOr p G t r v w)
            (trueQ.eval 0) (trueQ.eval 1) := by
        rw [layerSumCheckTower_leaf]
        unfold layerSummand trueQ layerLDE
        rw [ldeLinePoly_eval_zero, ldeLinePoly_eval_one]
      have hterm : ∀ c₀ : Fin p,
          bellmanVal (p ^ (fl93MsgDeg m B + 1)) p hM (t * (2 * m + 1))
            (fun ms' cs' =>
              fl93LineCont p G t r (fl93LayerPred p G t) vw
                ((layerSumCheckTower p hB G t r).leaf vw)
                (Fin.cons (encodePoly p (fl93MsgDeg m B) trueQ) ms') (Fin.cons c₀ cs')) = 1 := by
        intro c₀
        rw [fl93LineCont_cons]
        rw [hqDec, ite_eq_left_of_eq_true _ _ (eq_true ⟨hqDeg, hleafEq.symm⟩)]
        have hev : trueQ.eval (coinToZMod c₀) = layerLDE p G t (linePoint v w (coinToZMod c₀)) :=
          ldeLinePoly_eval p B (layerValBool p G t) v w (coinToZMod c₀)
        rw [hev]
        exact fl93LayerPred_completeness hB hBp G t (linePoint v w (coinToZMod c₀))
      simp_rw [hterm]
      have hpq : (p : ℚ) ≠ 0 := by positivity
      simp [hpq]

/-- Unconditional Schwartz–Zippel soundness of `fl93LayerPred`: if `claim ≠ layerLDE p G t r`,
then no adaptive cheating prover can succeed with probability exceeding
`(5 * t * m * (B - 1) : ℚ) / p`. -/
theorem fl93LayerPred_soundness {m B p : Nat} [Fact (Nat.Prime p)] (hB : 0 < B) (hBp : B ≤ p)
    (G : AltGridMachine m B) :
    ∀ (t : Nat) (r : Fin m → ZMod p) (claim : ZMod p),
      claim ≠ layerLDE p G t r →
      bellmanVal (p ^ (fl93MsgDeg m B + 1)) p (Nat.pow_pos (Fact.out : Nat.Prime p).pos)
        (t * (2 * m + 1)) (fl93LayerPred p G t r claim) ≤
          ((5 * t * m * (B - 1) : Nat) : ℚ) / (p : ℚ)
  | 0, r, claim, hne => by
      have hfalse : decide (layerLDE p G 0 r = claim) = false := by
        simp [hne.symm]
      simp only [fl93LayerPred, hfalse]
      rw [bellmanVal_const_false]
      simp
  | t + 1, r, claim, hne => by
      have hp : 0 < p := (Fact.out : Nat.Prime p).pos
      have hM : 0 < p ^ (fl93MsgDeg m B + 1) := Nat.pow_pos hp
      have hpq : (0 : ℚ) < (p : ℚ) := by positivity
      have hR : (t + 1) * (2 * m + 1) = 2 * m + (t * (2 * m + 1) + 1) := by ring
      unfold fl93LayerPred
      rw [bellmanVal_cast hM hR]
      let ε_line : ℚ := ((m * (B - 1) : Nat) : ℚ) / (p : ℚ) +
        ((5 * t * m * (B - 1) : Nat) : ℚ) / (p : ℚ)
      have hε_nonneg : 0 ≤ ε_line := by unfold ε_line; positivity
      have hsc := sumCheckPred_soundness (2 * m) (t * (2 * m + 1) + 1)
        (layerSumCheckTower p hB G t r)
        (fl93LineCont p G t r (fl93LayerPred p G t))
        claim ε_line hε_nonneg
        (layerSumCheckTower_consistent p hB G t r)
        (by rw [layerSumCheckTower_val hB hBp G t r]; exact hne)
        (fun vw scClaim hscNe => by
          let v := fstHalf vw
          let w := sndHalf vw
          let trueQ := ldeLinePoly p B (layerValBool p G t) v w
          have htrueDeg : trueQ.natDegree ≤ m * (B - 1) := ldeLinePoly_natDegree_le p B _ v w
          apply bellmanVal_succ_le _ p hM hp (t * (2 * m + 1))
          intro mLine
          let q := decodePoly p (fl93MsgDeg m B) mLine
          by_cases hchk : q.natDegree ≤ m * (B - 1) ∧
              gateComb (wiringAnd p G t r v w) (wiringOr p G t r v w) (q.eval 0) (q.eval 1) = scClaim
          · have hqNe : q ≠ trueQ := by
              intro hEq
              apply hscNe
              rw [layerSumCheckTower_leaf, ← hchk.2, hEq]
              unfold layerSummand trueQ layerLDE
              rw [ldeLinePoly_eval_zero, ldeLinePoly_eval_one]
            let bad : Finset (ZMod p) :=
              Finset.univ.filter (fun τ : ZMod p => q.eval τ = trueQ.eval τ)
            have hbadCard : bad.card ≤ m * (B - 1) :=
              card_eval_eq_le_degree hqNe hchk.1 htrueDeg
            let nextBound : ℚ := ((5 * t * m * (B - 1) : Nat) : ℚ) / (p : ℚ)
            have hnextNonneg : 0 ≤ nextBound := by unfold nextBound; positivity
            have hpoint : ∀ c₀ : Fin p,
                bellmanVal (p ^ (fl93MsgDeg m B + 1)) p hM (t * (2 * m + 1))
                  (fun ms' cs' =>
                    fl93LineCont p G t r (fl93LayerPred p G t) vw scClaim
                      (Fin.cons mLine ms') (Fin.cons c₀ cs')) ≤
                (if coinToZMod c₀ ∈ bad then (1 : ℚ) else 0) + nextBound := by
              intro c₀
              rw [fl93LineCont_cons]
              change bellmanVal (p ^ (fl93MsgDeg m B + 1)) p hM (t * (2 * m + 1))
                (if q.natDegree ≤ m * (B - 1) ∧
                    gateComb (wiringAnd p G t r v w) (wiringOr p G t r v w)
                      (q.eval 0) (q.eval 1) = scClaim
                 then fl93LayerPred p G t (linePoint v w (coinToZMod c₀)) (q.eval (coinToZMod c₀))
                 else fun _ _ => false) ≤ _
              rw [ite_eq_left_of_eq_true _ _ (eq_true hchk)]
              by_cases hmem : coinToZMod c₀ ∈ bad
              · simp only [hmem, ↓reduceIte]
                have h1 := bellmanVal_le_one (p ^ (fl93MsgDeg m B + 1)) p hM hp (t * (2 * m + 1))
                  (fl93LayerPred p G t (linePoint v w (coinToZMod c₀)) (q.eval (coinToZMod c₀)))
                linarith
              · simp only [hmem, ↓reduceIte, zero_add]
                have hneLayer :
                    q.eval (coinToZMod c₀) ≠ layerLDE p G t (linePoint v w (coinToZMod c₀)) := by
                  intro heq
                  apply hmem
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                  rw [heq]
                  exact (ldeLinePoly_eval p B (layerValBool p G t) v w (coinToZMod c₀)).symm
                exact fl93LayerPred_soundness hB hBp G t (linePoint v w (coinToZMod c₀))
                  (q.eval (coinToZMod c₀)) hneLayer
            have hsumLe :
                (∑ c₀ : Fin p,
                  bellmanVal (p ^ (fl93MsgDeg m B + 1)) p hM (t * (2 * m + 1))
                    (fun ms' cs' =>
                      fl93LineCont p G t r (fl93LayerPred p G t) vw scClaim
                        (Fin.cons mLine ms') (Fin.cons c₀ cs'))) ≤
                ((m * (B - 1) : Nat) : ℚ) + (p : ℚ) * nextBound := by
              calc
                _ ≤ ∑ c₀ : Fin p, ((if coinToZMod c₀ ∈ bad then (1 : ℚ) else 0) + nextBound) :=
                  Finset.sum_le_sum (fun c₀ _ => hpoint c₀)
                _ = (∑ c₀ : Fin p, if coinToZMod c₀ ∈ bad then (1 : ℚ) else 0) +
                      (p : ℚ) * nextBound := by
                  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                    nsmul_eq_mul]
                _ = (bad.card : ℚ) + (p : ℚ) * nextBound := by
                  congr 1
                  change (∑ c₀ : Fin p, if coinEquivZMod p c₀ ∈ bad then (1 : ℚ) else 0) = (bad.card : ℚ)
                  rw [Equiv.sum_comp (coinEquivZMod p)
                    (fun τ : ZMod p => if τ ∈ bad then (1 : ℚ) else 0)]
                  simp
                _ ≤ ((m * (B - 1) : Nat) : ℚ) + (p : ℚ) * nextBound := by
                  have hbq : (bad.card : ℚ) ≤ ((m * (B - 1) : Nat) : ℚ) := by exact_mod_cast hbadCard
                  linarith
            calc
              _ ≤ (((m * (B - 1) : Nat) : ℚ) + (p : ℚ) * nextBound) / (p : ℚ) :=
                div_le_div_of_nonneg_right hsumLe (le_of_lt hpq)
              _ = ε_line := by
                unfold ε_line nextBound
                rw [add_div, mul_div_cancel_left₀ _ (ne_of_gt hpq)]
          · have hzero : ∀ c₀ : Fin p,
                bellmanVal (p ^ (fl93MsgDeg m B + 1)) p hM (t * (2 * m + 1))
                  (fun ms' cs' =>
                    fl93LineCont p G t r (fl93LayerPred p G t) vw scClaim
                      (Fin.cons mLine ms') (Fin.cons c₀ cs')) = 0 := by
              intro c₀
              rw [fl93LineCont_cons]
              change bellmanVal (p ^ (fl93MsgDeg m B + 1)) p hM (t * (2 * m + 1))
                (if q.natDegree ≤ m * (B - 1) ∧
                    gateComb (wiringAnd p G t r v w) (wiringOr p G t r v w)
                      (q.eval 0) (q.eval 1) = scClaim
                 then fl93LayerPred p G t (linePoint v w (coinToZMod c₀)) (q.eval (coinToZMod c₀))
                 else fun _ _ => false) = 0
              simp only [hchk, ↓reduceIte, bellmanVal_const_false]
            simp_rw [hzero]
            simp only [Finset.sum_const_zero, zero_div]
            exact hε_nonneg)
      refine le_trans hsc ?_
      unfold ε_line
      have hnum : (2 * m * (2 * (B - 1)) + m * (B - 1) + 5 * t * m * (B - 1) : Nat) =
          5 * (t + 1) * m * (B - 1) := by ring
      have hq :
          ((2 * m * (2 * (B - 1)) : Nat) : ℚ) / (p : ℚ) +
          (((m * (B - 1) : Nat) : ℚ) / (p : ℚ) + ((5 * t * m * (B - 1) : Nat) : ℚ) / (p : ℚ)) =
          ((5 * (t + 1) * m * (B - 1) : Nat) : ℚ) / (p : ℚ) := by
        rw [← add_assoc, ← add_div, ← add_div, ← Nat.cast_add, ← Nat.cast_add, hnum]
      exact le_of_eq hq

/-- Protocol-level declared time budget for the Fortnow–Lund verifier on `AltGridMachine m B`
over prime field `ZMod p`. -/
def fl93VerifierTime (T m B p : Nat) : Nat :=
  (T + 1) * (2 * m + 1) * (fl93MsgDeg m B + 1) * (B + 1) * (Nat.clog 2 p + 1)

/-- Protocol-level declared workspace budget (in bits) for the Fortnow–Lund verifier: stores `O(m)`
field elements of `⌈log₂ p⌉ + 1` bits plus layer and round counters. -/
def fl93VerifierSpace (T m p : Nat) : Nat :=
  (4 * m + 6) * (Nat.clog 2 p + 1) + Nat.clog 2 (T + 1) + Nat.clog 2 (2 * m + 2)

/-- Concrete Fortnow–Lund public-coin interactive verifier for `G : AltGridMachine m B` over prime
field `ZMod p`. -/
noncomputable def fl93ArithVerifier {m B : Nat} (G : AltGridMachine m B) (p : Nat)
    [Fact (Nat.Prime p)] : PublicCoinVerifier where
  rounds := G.timeBound * (2 * m + 1)
  msgCard := p ^ (fl93MsgDeg m B + 1)
  coinCard := p
  msgCard_pos := Nat.pow_pos (Fact.out : Nat.Prime p).pos
  coinCard_pos := (Fact.out : Nat.Prime p).pos
  timeBound := fl93VerifierTime G.timeBound m B p
  spaceBound := fl93VerifierSpace G.timeBound m p
  decideTranscript := fl93LayerPred p G G.timeBound (gridEmbed G.startCfg) 1

/-- **Direction 2 Exact Completeness (`= 1`):** whenever `G.accepts = true`, the optimal prover
makes `fl93ArithVerifier G p` accept with probability `1`. -/
theorem fl93ArithVerifier_completeness {m B p : Nat} [Fact (Nat.Prime p)]
    (hB : 0 < B) (hBp : B ≤ p) (G : AltGridMachine m B) (hacc : G.accepts = true) :
    optProverProb (fl93ArithVerifier G p) = 1 := by
  unfold optProverProb fl93ArithVerifier
  simp only
  have hLDE : layerLDE p G G.timeBound (gridEmbed G.startCfg) = 1 := by
    unfold layerLDE
    rw [lde_eval_grid hBp]
    unfold layerValBool
    change (if G.accepts then (1 : ZMod p) else 0) = 1
    simp [hacc]
  rw [← hLDE]
  exact fl93LayerPred_completeness hB hBp G G.timeBound (gridEmbed G.startCfg)

/-- **Direction 2 Unconditional Soundness:** whenever `G.accepts = false`, no adaptive prover can
fool `fl93ArithVerifier G p` with probability exceeding `5 * G.timeBound * m * (B - 1) / p`. -/
theorem fl93ArithVerifier_soundness {m B p : Nat} [Fact (Nat.Prime p)]
    (hB : 0 < B) (hBp : B ≤ p) (G : AltGridMachine m B) (hrej : G.accepts = false) :
    optProverProb (fl93ArithVerifier G p) ≤
      ((5 * G.timeBound * m * (B - 1) : Nat) : ℚ) / (p : ℚ) := by
  unfold optProverProb fl93ArithVerifier
  simp only
  have hLDE : layerLDE p G G.timeBound (gridEmbed G.startCfg) = 0 := by
    unfold layerLDE
    rw [lde_eval_grid hBp]
    unfold layerValBool
    change (if G.accepts then (1 : ZMod p) else 0) = 0
    simp [hrej]
  have hne : (1 : ZMod p) ≠ layerLDE p G G.timeBound (gridEmbed G.startCfg) := by
    rw [hLDE]
    exact one_ne_zero
  exact fl93LayerPred_soundness hB hBp G G.timeBound (gridEmbed G.startCfg) 1 hne

/-- Soundness threshold corollary: whenever `15 * G.timeBound * m * (B - 1) < p`, soundness is at
most `1 / 3`. -/
theorem fl93ArithVerifier_soundness_le_third {m B p : Nat} [Fact (Nat.Prime p)]
    (hB : 0 < B) (hBp : B ≤ p) (G : AltGridMachine m B)
    (hpBound : 15 * G.timeBound * m * (B - 1) < p) (hrej : G.accepts = false) :
    optProverProb (fl93ArithVerifier G p) ≤ 1 / 3 := by
  refine le_trans (fl93ArithVerifier_soundness hB hBp G hrej) ?_
  have hp : (0 : ℚ) < (p : ℚ) := by have := (Fact.out : Nat.Prime p).pos; positivity
  rw [div_le_div_iff₀ hp (by norm_num)]
  have hnat : 3 * (5 * G.timeBound * m * (B - 1)) ≤ p := by
    have heq : 3 * (5 * G.timeBound * m * (B - 1)) = 15 * G.timeBound * m * (B - 1) := by ring
    omega
  have hq : (3 : ℚ) * ((5 * G.timeBound * m * (B - 1) : Nat) : ℚ) ≤ (p : ℚ) := by
    exact_mod_cast hnat
  linarith

/-- Prime selection via Bertrand's postulate: for every `T, m, B`, there exists a prime `p`
strictly above `max B (15 * T * m * (B - 1))` and at most `2 * max 2 (max B (15 * T * m * (B - 1)))`. -/
theorem exists_fl93_prime (T m B : Nat) :
    ∃ p : Nat, Nat.Prime p ∧
      B ≤ p ∧
      15 * T * m * (B - 1) < p ∧
      p ≤ 2 * max 2 (max B (15 * T * m * (B - 1))) := by
  let N := max 2 (max B (15 * T * m * (B - 1)))
  have hNne : N ≠ 0 := by dsimp [N]; omega
  obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul N hNne
  refine ⟨p, hp, ?_, ?_, hle⟩
  · have h1 : B ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
    omega
  · have h2 : 15 * T * m * (B - 1) ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
    omega

end PNP.FL93IPToAlternatingSimCore

