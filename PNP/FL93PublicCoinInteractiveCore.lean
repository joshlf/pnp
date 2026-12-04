/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fortnow–Lund (1993) Core: Public-Coin Interactive Proofs and Alternating Time–Space

This module builds the foundational semantic models for the formalization of Lance Fortnow and
Carsten Lund, *Interactive proof systems and alternating time—space complexity* (*Theoretical
Computer Science* 113(1):55–73, 1993, `doi:10.1016/0304-3975(93)90210-k`).

## Contents

1. **Bellman Optimal Prover Value (`bellmanCount`, `bellmanVal`):** Exact rational optimal prover
   acceptance probability for finite-round public-coin interactive protocols via an alternating
   maximum over prover messages and uniform average over verifier public coins.
2. **Public-Coin Interactive Verifiers (`PublicCoinVerifier`, `ProverStrategy`, `accProb`,
   `optProverProb`):** Concrete finite-round Arthur–Merlin verifiers carrying explicit time,
   space, round, message-alphabet, and coin-alphabet bounds. Proves exact Bellman optimality
   (`accProb_le_optProverProb`, `exists_optimal_prover`).
3. **Sequential and Parallel Soundness Amplification (`seqRepeat`, `parRepeat`):** Proves exact
   multiplicativity of optimal prover acceptance probability under both `k`-fold sequential
   repetition (`optProverProb_seqRepeat`) and `k`-fold parallel repetition
   (`optProverProb_parRepeat`) against arbitrary adaptive provers.
4. **Public-Coin IP Complexity Classes (`InPublicCoinIP`, `InPublicCoinIP_Standard`,
   `InPublicCoinIP_Perfect`):** Completeness/soundness definitions and threshold monotonicity.
5. **Alternating Time–Space Models (`AltTimeSpaceMachine`, `AltGridMachine`, `InATISP`,
   `InATIME`, `InASPACE`):** Bounded-time, bounded-space binary-branching alternating machines
   with exact minimax acceptance semantics and cardinality-preserving embedding into `m`-dimensional
   radix-`B` grid machines (`toAltGridMachine`) for arithmetization.
6. **Classical Special Cases (`InNP`, `InCoNP`, `InAM`, `InBPP`):** Exact embeddings of `NP` into
   perfect-completeness public-coin `IP` and `ATISP`, `coNP` into `ATISP`, `AM` into 2-round
   public-coin `IP`, and `BPP` into silent-prover public-coin `IP`.
-/

namespace PNP.FL93PublicCoinInteractiveCore

/-! ## Section 1: Bellman Optimal Prover Count and Rational Value -/

/-- Exact optimal accepting-coin count for a `r`-round public-coin verifier predicate `f`
with prover message alphabet `Fin M` (`0 < M`) and verifier coin alphabet `Fin C`.
In each round the prover maximizes over `m : Fin M` and the verifier sums over all `c : Fin C`. -/
def bellmanCount (M C : Nat) (hM : 0 < M) :
    (r : Nat) → ((Fin r → Fin M) → (Fin r → Fin C) → Bool) → Nat
  | 0, f => if f Fin.elim0 Fin.elim0 then 1 else 0
  | r + 1, f =>
      Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ fun m : Fin M =>
        ∑ c : Fin C, bellmanCount M C hM r (fun ms cs => f (Fin.cons m ms) (Fin.cons c cs))

/-- Exact rational optimal prover acceptance probability for an `r`-round public-coin predicate `f`,
defined as `bellmanCount M C hM r f / C ^ r`. -/
def bellmanVal (M C : Nat) (hM : 0 < M) (r : Nat)
    (f : (Fin r → Fin M) → (Fin r → Fin C) → Bool) : ℚ :=
  (bellmanCount M C hM r f : ℚ) / (C : ℚ) ^ r

/-- Base-case unfolding of `bellmanCount` at zero rounds. -/
@[simp]
theorem bellmanCount_zero (M C : Nat) (hM : 0 < M)
    (f : (Fin 0 → Fin M) → (Fin 0 → Fin C) → Bool) :
    bellmanCount M C hM 0 f = if f Fin.elim0 Fin.elim0 then 1 else 0 := rfl

/-- Step unfolding of `bellmanCount` at `r + 1` rounds. -/
theorem bellmanCount_succ (M C : Nat) (hM : 0 < M) (r : Nat)
    (f : (Fin (r + 1) → Fin M) → (Fin (r + 1) → Fin C) → Bool) :
    bellmanCount M C hM (r + 1) f =
      Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ fun m : Fin M =>
        ∑ c : Fin C, bellmanCount M C hM r (fun ms cs => f (Fin.cons m ms) (Fin.cons c cs)) := rfl

/-- Invariance of `bellmanCount` under round-index casts. -/
theorem bellmanCount_cast {M C r r' : Nat} (hM : 0 < M) (hr : r = r')
    (f : (Fin r' → Fin M) → (Fin r' → Fin C) → Bool) :
    bellmanCount M C hM r (fun ms cs => f (ms ∘ Fin.cast hr.symm) (cs ∘ Fin.cast hr.symm)) =
      bellmanCount M C hM r' f := by
  subst hr
  rfl

/-- Base-case unfolding of `bellmanVal` at zero rounds. -/
@[simp]
theorem bellmanVal_zero (M C : Nat) (hM : 0 < M)
    (f : (Fin 0 → Fin M) → (Fin 0 → Fin C) → Bool) :
    bellmanVal M C hM 0 f = if f Fin.elim0 Fin.elim0 then 1 else 0 := by
  unfold bellmanVal
  simp only [bellmanCount_zero, pow_zero, div_one]
  split_ifs <;> simp

/-- `bellmanCount` is always bounded above by `C ^ r`. -/
theorem bellmanCount_le (M C : Nat) (hM : 0 < M) :
    ∀ (r : Nat) (f : (Fin r → Fin M) → (Fin r → Fin C) → Bool),
      bellmanCount M C hM r f ≤ C ^ r
  | 0, f => by
      simp only [bellmanCount_zero, pow_zero]
      split_ifs <;> omega
  | r + 1, f => by
      rw [bellmanCount_succ]
      apply Finset.sup'_le
      intro m _
      calc
        ∑ c : Fin C, bellmanCount M C hM r (fun ms cs => f (Fin.cons m ms) (Fin.cons c cs))
            ≤ ∑ _c : Fin C, C ^ r := by
              apply Finset.sum_le_sum
              intro c _
              exact bellmanCount_le M C hM r _
        _ = C * C ^ r := by simp
        _ = C ^ (r + 1) := by rw [pow_succ']

/-- `bellmanVal` is always non-negative. -/
theorem bellmanVal_nonneg (M C : Nat) (hM : 0 < M) (r : Nat)
    (f : (Fin r → Fin M) → (Fin r → Fin C) → Bool) :
    0 ≤ bellmanVal M C hM r f := by
  unfold bellmanVal
  positivity

/-- `bellmanVal` is always at most `1` whenever `0 < C`. -/
theorem bellmanVal_le_one (M C : Nat) (hM : 0 < M) (hC : 0 < C) (r : Nat)
    (f : (Fin r → Fin M) → (Fin r → Fin C) → Bool) :
    bellmanVal M C hM r f ≤ 1 := by
  unfold bellmanVal
  have hpos : (0 : ℚ) < (C : ℚ) ^ r := by positivity
  rw [div_le_one hpos]
  exact_mod_cast bellmanCount_le M C hM r f

/-- Pointwise monotonicity of `bellmanCount` in the acceptance predicate. -/
theorem bellmanCount_mono (M C : Nat) (hM : 0 < M) :
    ∀ (r : Nat) {f₁ f₂ : (Fin r → Fin M) → (Fin r → Fin C) → Bool},
      (∀ ms cs, f₁ ms cs = true → f₂ ms cs = true) →
      bellmanCount M C hM r f₁ ≤ bellmanCount M C hM r f₂
  | 0, f₁, f₂, h => by
      simp only [bellmanCount_zero]
      cases h1 : f₁ Fin.elim0 Fin.elim0
      · simp
      · simp [h Fin.elim0 Fin.elim0 h1]
  | r + 1, f₁, f₂, h => by
      simp only [bellmanCount_succ]
      apply Finset.sup'_le
      intro m _
      refine le_trans ?_ (Finset.le_sup' (f := fun m : Fin M =>
        ∑ c : Fin C, bellmanCount M C hM r (fun ms cs => f₂ (Fin.cons m ms) (Fin.cons c cs)))
        (Finset.mem_univ m))
      apply Finset.sum_le_sum
      intro c _
      exact bellmanCount_mono M C hM r (fun ms cs h1 => h _ _ h1)

/-- Pointwise monotonicity of `bellmanVal` in the acceptance predicate. -/
theorem bellmanVal_mono (M C : Nat) (hM : 0 < M) (r : Nat)
    {f₁ f₂ : (Fin r → Fin M) → (Fin r → Fin C) → Bool}
    (h : ∀ ms cs, f₁ ms cs = true → f₂ ms cs = true) :
    bellmanVal M C hM r f₁ ≤ bellmanVal M C hM r f₂ := by
  unfold bellmanVal
  apply div_le_div_of_nonneg_right
  · exact_mod_cast bellmanCount_mono M C hM r h
  · positivity

/-- Threshold characterization of `bellmanCount` at `r + 1` rounds:
`K ≤ bellmanCount (r + 1) f` iff some prover message `m` achieves coin sum `≥ K`. -/
theorem le_bellmanCount_succ_iff (M C : Nat) (hM : 0 < M) (r K : Nat)
    (f : (Fin (r + 1) → Fin M) → (Fin (r + 1) → Fin C) → Bool) :
    K ≤ bellmanCount M C hM (r + 1) f ↔
      ∃ m : Fin M,
        K ≤ ∑ c : Fin C, bellmanCount M C hM r (fun ms cs => f (Fin.cons m ms) (Fin.cons c cs)) := by
  rw [bellmanCount_succ]
  constructor
  · intro hK
    obtain ⟨m, _, hm⟩ := Finset.exists_mem_eq_sup' (⟨⟨0, hM⟩, Finset.mem_univ _⟩)
      (fun m : Fin M =>
        ∑ c : Fin C, bellmanCount M C hM r (fun ms cs => f (Fin.cons m ms) (Fin.cons c cs)))
    exact ⟨m, by rw [← hm]; exact hK⟩
  · rintro ⟨m, hm⟩
    exact le_trans hm (Finset.le_sup' (f := fun m : Fin M =>
      ∑ c : Fin C, bellmanCount M C hM r (fun ms cs => f (Fin.cons m ms) (Fin.cons c cs)))
      (Finset.mem_univ m))

/-- Upper-bound characterization of `bellmanCount` at `r + 1` rounds. -/
theorem bellmanCount_succ_le_iff (M C : Nat) (hM : 0 < M) (r K : Nat)
    (f : (Fin (r + 1) → Fin M) → (Fin (r + 1) → Fin C) → Bool) :
    bellmanCount M C hM (r + 1) f ≤ K ↔
      ∀ m : Fin M,
        ∑ c : Fin C, bellmanCount M C hM r (fun ms cs => f (Fin.cons m ms) (Fin.cons c cs)) ≤ K := by
  rw [bellmanCount_succ]
  refine ⟨fun h m => le_trans (Finset.le_sup' (f := fun m : Fin M =>
      ∑ c : Fin C, bellmanCount M C hM r (fun ms cs => f (Fin.cons m ms) (Fin.cons c cs)))
      (Finset.mem_univ m)) h,
    fun h => Finset.sup'_le _ _ (fun m _ => h m)⟩

/-- Exact rational Bellman recurrence: at `r + 1` rounds, `bellmanVal` equals the maximum over
prover messages `m : Fin M` of the uniform average of `bellmanVal` over coins `c : Fin C`. -/
theorem bellmanVal_succ (M C : Nat) (hM : 0 < M) (hC : 0 < C) (r : Nat)
    (f : (Fin (r + 1) → Fin M) → (Fin (r + 1) → Fin C) → Bool) :
    bellmanVal M C hM (r + 1) f =
      Finset.univ.sup' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ fun m : Fin M =>
        (∑ c : Fin C, bellmanVal M C hM r (fun ms cs => f (Fin.cons m ms) (Fin.cons c cs))) /
          (C : ℚ) := by
  have hCpos : (0 : ℚ) < (C : ℚ) := by positivity
  have hCrpos : (0 : ℚ) < (C : ℚ) ^ r := by positivity
  have hEq : ∀ m : Fin M,
      ((∑ c : Fin C,
        bellmanCount M C hM r (fun ms cs => f (Fin.cons m ms) (Fin.cons c cs)) : Nat) : ℚ) /
          (C : ℚ) ^ (r + 1) =
      (∑ c : Fin C,
        bellmanVal M C hM r (fun ms cs => f (Fin.cons m ms) (Fin.cons c cs))) / (C : ℚ) := by
    intro m
    unfold bellmanVal
    rw [Nat.cast_sum, ← Finset.sum_div, div_div, pow_succ]
  apply le_antisymm
  · obtain ⟨m, _, hm⟩ := Finset.exists_mem_eq_sup' (⟨⟨0, hM⟩, Finset.mem_univ _⟩)
      (fun m : Fin M =>
        ∑ c : Fin C, bellmanCount M C hM r (fun ms cs => f (Fin.cons m ms) (Fin.cons c cs)))
    unfold bellmanVal
    rw [bellmanCount_succ, hm, hEq m]
    exact Finset.le_sup' (f := fun m : Fin M =>
      (∑ c : Fin C, bellmanVal M C hM r (fun ms cs => f (Fin.cons m ms) (Fin.cons c cs))) /
        (C : ℚ)) (Finset.mem_univ m)
  · apply Finset.sup'_le
    intro m _
    rw [← hEq m]
    unfold bellmanVal
    apply div_le_div_of_nonneg_right
    · exact_mod_cast Finset.le_sup' (f := fun m : Fin M =>
        ∑ c : Fin C, bellmanCount M C hM r (fun ms cs => f (Fin.cons m ms) (Fin.cons c cs)))
        (Finset.mem_univ m)
    · positivity

/-- Upper bound for `bellmanVal` at `r + 1` rounds: if every prover message `m` has uniform average
continuation value at most `q`, then `bellmanVal (r + 1) f ≤ q`. -/
theorem bellmanVal_succ_le (M C : Nat) (hM : 0 < M) (hC : 0 < C) (r : Nat)
    (f : (Fin (r + 1) → Fin M) → (Fin (r + 1) → Fin C) → Bool) (q : ℚ)
    (h : ∀ m : Fin M,
      (∑ c : Fin C, bellmanVal M C hM r (fun ms cs => f (Fin.cons m ms) (Fin.cons c cs))) /
        (C : ℚ) ≤ q) :
    bellmanVal M C hM (r + 1) f ≤ q := by
  rw [bellmanVal_succ M C hM hC r f]
  exact Finset.sup'_le _ _ (fun m _ => h m)

/-- Lower bound for `bellmanVal` at `r + 1` rounds: any specific prover message `m` witnesses a
lower bound on `bellmanVal (r + 1) f`. -/
theorem le_bellmanVal_succ_of_msg (M C : Nat) (hM : 0 < M) (hC : 0 < C) (r : Nat)
    (f : (Fin (r + 1) → Fin M) → (Fin (r + 1) → Fin C) → Bool) (m : Fin M) (q : ℚ)
    (h : q ≤ (∑ c : Fin C,
      bellmanVal M C hM r (fun ms cs => f (Fin.cons m ms) (Fin.cons c cs))) / (C : ℚ)) :
    q ≤ bellmanVal M C hM (r + 1) f := by
  rw [bellmanVal_succ M C hM hC r f]
  exact le_trans h (Finset.le_sup' (f := fun m : Fin M =>
    (∑ c : Fin C, bellmanVal M C hM r (fun ms cs => f (Fin.cons m ms) (Fin.cons c cs))) /
      (C : ℚ)) (Finset.mem_univ m))

/-- A constant-false predicate has `bellmanCount = 0`. -/
theorem bellmanCount_const_false (M C : Nat) (hM : 0 < M) :
    ∀ r : Nat, bellmanCount M C hM r (fun _ _ => false) = 0
  | 0 => by simp [bellmanCount_zero]
  | r + 1 => by
      rw [bellmanCount_succ]
      apply Nat.le_zero.mp
      apply Finset.sup'_le
      intro m _
      simp [bellmanCount_const_false M C hM r]

/-- A constant-true predicate has `bellmanCount = C ^ r`. -/
theorem bellmanCount_const_true (M C : Nat) (hM : 0 < M) :
    ∀ r : Nat, bellmanCount M C hM r (fun _ _ => true) = C ^ r
  | 0 => by simp [bellmanCount_zero]
  | r + 1 => by
      apply le_antisymm
      · exact bellmanCount_le M C hM (r + 1) (fun _ _ => true)
      · rw [bellmanCount_succ]
        refine le_trans ?_ (Finset.le_sup' (f := fun _ : Fin M =>
          ∑ _c : Fin C, bellmanCount M C hM r (fun _ _ => true)) (Finset.mem_univ ⟨0, hM⟩))
        simp [bellmanCount_const_true M C hM r, pow_succ']

/-- A constant-false predicate has `bellmanVal = 0`. -/
theorem bellmanVal_const_false (M C : Nat) (hM : 0 < M) (r : Nat) :
    bellmanVal M C hM r (fun _ _ => false) = 0 := by
  simp [bellmanVal, bellmanCount_const_false]

/-- A constant-true predicate has `bellmanVal = 1` whenever `0 < C`. -/
theorem bellmanVal_const_true (M C : Nat) (hM : 0 < M) (hC : 0 < C) (r : Nat) :
    bellmanVal M C hM r (fun _ _ => true) = 1 := by
  unfold bellmanVal
  rw [bellmanCount_const_true]
  have hpos : (C : ℚ) ^ r ≠ 0 := by positivity
  simp [hpos]

/-! ## Section 2: Public-Coin Interactive Verifiers and Bellman Optimality -/

/-- A concrete finite-round public-coin (Arthur–Merlin) interactive verifier on a fixed input.
In each of `rounds` rounds, the prover sends a message in `Fin msgCard` and the verifier replies
with a uniformly random public coin in `Fin coinCard`. After all rounds complete,
`decideTranscript` deterministically accepts or rejects the transcript. The fields `timeBound`
and `spaceBound` record the verifier's declared time and workspace budgets. -/
structure PublicCoinVerifier where
  -- Number of interactive prover–verifier rounds.
  rounds : Nat
  -- Cardinality of the prover's per-round message alphabet.
  msgCard : Nat
  -- Cardinality of the verifier's per-round public-coin alphabet.
  coinCard : Nat
  -- Non-emptiness of the prover message alphabet.
  msgCard_pos : 0 < msgCard
  -- Non-emptiness of the verifier coin alphabet.
  coinCard_pos : 0 < coinCard
  -- Declared verifier time bound.
  timeBound : Nat
  -- Declared verifier workspace bound (in bits).
  spaceBound : Nat
  -- Deterministic transcript acceptance predicate.
  decideTranscript : (Fin rounds → Fin msgCard) → (Fin rounds → Fin coinCard) → Bool

/-- An adaptive deterministic prover strategy for `r` rounds: at round `k`, the prover chooses its
message in `Fin M` as an arbitrary function of all previously revealed public coins `Fin k → Fin C`. -/
abbrev ProverStrategy (r M C : Nat) : Type :=
  (k : Fin r) → (Fin k → Fin C) → Fin M

/-- The sequence of prover messages produced by adaptive strategy `P` on verifier coin sequence
`coins`. -/
def strategyMsgs {r M C : Nat} (P : ProverStrategy r M C) (coins : Fin r → Fin C) :
    Fin r → Fin M :=
  fun k => P k (fun j => coins ⟨j.val, lt_trans j.isLt k.isLt⟩)

/-- Number of verifier coin sequences accepted when prover strategy `P` interacts with predicate
`f`. -/
def stratAccCount {r M C : Nat} (f : (Fin r → Fin M) → (Fin r → Fin C) → Bool)
    (P : ProverStrategy r M C) : Nat :=
  (Finset.univ.filter (fun coins : Fin r → Fin C => f (strategyMsgs P coins) coins = true)).card

/-- Number of verifier coin sequences accepted when prover strategy `P` interacts with verifier
`V`. -/
def accCount (V : PublicCoinVerifier) (P : ProverStrategy V.rounds V.msgCard V.coinCard) : Nat :=
  stratAccCount V.decideTranscript P

/-- Exact rational acceptance probability of adaptive prover strategy `P` against verifier `V`. -/
def accProb (V : PublicCoinVerifier) (P : ProverStrategy V.rounds V.msgCard V.coinCard) : ℚ :=
  (accCount V P : ℚ) / (V.coinCard : ℚ) ^ V.rounds

/-- Exact optimal prover acceptance probability for verifier `V`, defined via the Bellman
recurrence. -/
def optProverProb (V : PublicCoinVerifier) : ℚ :=
  bellmanVal V.msgCard V.coinCard V.msgCard_pos V.rounds V.decideTranscript

/-- Residual `r`-round prover strategy obtained from an `(r + 1)`-round strategy `P` after
observing first coin `c₀`. -/
def tailStrategy {r M C : Nat} (P : ProverStrategy (r + 1) M C) (c₀ : Fin C) :
    ProverStrategy r M C :=
  fun k prev =>
    P k.succ (Fin.cons c₀ prev)

/-- Construct an `(r + 1)`-round prover strategy from a first message `m₀` and a family of residual
`r`-round strategies indexed by the first coin `c₀`. -/
def consStrategy {r M C : Nat} (m₀ : Fin M) (sub : Fin C → ProverStrategy r M C) :
    ProverStrategy (r + 1) M C :=
  fun k =>
    match k with
    | ⟨0, _⟩ => fun _ => m₀
    | ⟨n + 1, h⟩ => fun prev =>
        sub (prev ⟨0, Nat.zero_lt_succ n⟩) ⟨n, Nat.lt_of_succ_lt_succ h⟩ (fun j => prev j.succ)

/-- On any coin sequence `Fin.cons c₀ cs`, `strategyMsgs P` outputs `P 0 Fin.elim0` followed by
`strategyMsgs (tailStrategy P c₀) cs`. -/
theorem strategyMsgs_cons {r M C : Nat} (P : ProverStrategy (r + 1) M C)
    (c₀ : Fin C) (cs : Fin r → Fin C) :
    strategyMsgs P (Fin.cons c₀ cs) =
      Fin.cons (P ⟨0, Nat.zero_lt_succ _⟩ Fin.elim0) (strategyMsgs (tailStrategy P c₀) cs) := by
  funext k
  refine Fin.cases ?_ ?_ k
  · simp only [strategyMsgs, Fin.cons_zero]
    congr 1
    funext j
    exact Fin.elim0 j
  · intro k'
    simp only [strategyMsgs, tailStrategy, Fin.cons_succ]
    congr 1
    funext j
    refine Fin.cases ?_ ?_ j
    · rfl
    · intro j'
      rfl

/-- `tailStrategy` is left-inverse to `consStrategy`. -/
theorem tailStrategy_consStrategy {r M C : Nat} (m₀ : Fin M)
    (sub : Fin C → ProverStrategy r M C) (c₀ : Fin C) :
    tailStrategy (consStrategy m₀ sub) c₀ = sub c₀ := by
  funext k prev
  rcases k with ⟨n, hn⟩
  rfl

/-- Decomposition of `stratAccCount` at `r + 1` rounds as the sum over first coins `c₀` of the
residual strategy's accepting-coin count. -/
theorem stratAccCount_succ {r M C : Nat}
    (f : (Fin (r + 1) → Fin M) → (Fin (r + 1) → Fin C) → Bool)
    (P : ProverStrategy (r + 1) M C) :
    stratAccCount f P =
      ∑ c₀ : Fin C,
        stratAccCount (fun ms cs => f (Fin.cons (P ⟨0, Nat.zero_lt_succ _⟩ Fin.elim0) ms)
          (Fin.cons c₀ cs)) (tailStrategy P c₀) := by
  unfold stratAccCount
  let e : (Fin (r + 1) → Fin C) ≃ Fin C × (Fin r → Fin C) :=
    { toFun := fun cs => (cs 0, fun j => cs j.succ)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun cs => by
        funext k
        exact Fin.cases rfl (fun _ => rfl) k
      right_inv := fun ⟨c₀, cs⟩ => by
        ext
        · rfl
        · rfl }
  have hcard :
      (Finset.univ.filter (fun coins : Fin (r + 1) → Fin C =>
        f (strategyMsgs P coins) coins = true)).card =
      (Finset.univ.filter (fun p : Fin C × (Fin r → Fin C) =>
        f (strategyMsgs P (Fin.cons p.1 p.2)) (Fin.cons p.1 p.2) = true)).card := by
    refine Finset.card_bij (fun coins _ => e coins) ?_ ?_ ?_
    · intro coins hcoins
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcoins ⊢
      have heq : Fin.cons (e coins).1 (e coins).2 = coins := e.left_inv coins
      rw [heq]
      exact hcoins
    · intro a₁ _ a₂ _ h
      exact e.injective h
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨e.symm p, ?_, e.right_inv p⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hp
  rw [hcard]
  have hprod :
      (Finset.univ.filter (fun p : Fin C × (Fin r → Fin C) =>
        f (strategyMsgs P (Fin.cons p.1 p.2)) (Fin.cons p.1 p.2) = true)).card =
      ∑ c₀ : Fin C,
        (Finset.univ.filter (fun cs : Fin r → Fin C =>
          f (strategyMsgs P (Fin.cons c₀ cs)) (Fin.cons c₀ cs) = true)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c₀ _ => ?_
    rw [← Finset.card_filter]
  rw [hprod]
  refine Finset.sum_congr rfl fun c₀ _ => ?_
  congr 1
  ext cs
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [strategyMsgs_cons]

/-- Every adaptive prover strategy accepts on at most `bellmanCount` coin sequences. -/
theorem stratAccCount_le_bellmanCount (M C : Nat) (hM : 0 < M) :
    ∀ (r : Nat) (f : (Fin r → Fin M) → (Fin r → Fin C) → Bool) (P : ProverStrategy r M C),
      stratAccCount f P ≤ bellmanCount M C hM r f
  | 0, f, P => by
      unfold stratAccCount
      rw [bellmanCount_zero]
      have huniq : ∀ cs : Fin 0 → Fin C, cs = Fin.elim0 := fun cs => funext fun i => Fin.elim0 i
      have hms : ∀ cs : Fin 0 → Fin C, strategyMsgs P cs = Fin.elim0 :=
        fun cs => funext fun i => Fin.elim0 i
      cases hf : f Fin.elim0 Fin.elim0
      · have hemp : Finset.univ.filter (fun coins : Fin 0 → Fin C =>
            f (strategyMsgs P coins) coins = true) = ∅ := by
          ext cs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rw [hms cs, huniq cs, hf]
          decide
        rw [hemp, Finset.card_empty]
        exact Nat.zero_le _
      · simp only [↓reduceIte]
        calc
          (Finset.univ.filter (fun coins : Fin 0 → Fin C =>
              f (strategyMsgs P coins) coins = true)).card
              ≤ (Finset.univ : Finset (Fin 0 → Fin C)).card := Finset.card_filter_le _ _
          _ = 1 := by simp
  | r + 1, f, P => by
      rw [stratAccCount_succ, bellmanCount_succ]
      refine le_trans ?_ (Finset.le_sup' (f := fun m : Fin M =>
        ∑ c : Fin C, bellmanCount M C hM r (fun ms cs => f (Fin.cons m ms) (Fin.cons c cs)))
        (Finset.mem_univ (P ⟨0, Nat.zero_lt_succ _⟩ Fin.elim0)))
      apply Finset.sum_le_sum
      intro c₀ _
      exact stratAccCount_le_bellmanCount M C hM r _ _

/-- Existence of an adaptive prover strategy achieving `bellmanCount` exactly. -/
theorem exists_optimal_stratAccCount (M C : Nat) (hM : 0 < M) :
    ∀ (r : Nat) (f : (Fin r → Fin M) → (Fin r → Fin C) → Bool),
      ∃ P : ProverStrategy r M C, stratAccCount f P = bellmanCount M C hM r f
  | 0, f => by
      let P0 : ProverStrategy 0 M C := fun k => Fin.elim0 k
      refine ⟨P0, ?_⟩
      unfold stratAccCount
      rw [bellmanCount_zero]
      have huniq : ∀ cs : Fin 0 → Fin C, cs = Fin.elim0 := fun cs => funext fun i => Fin.elim0 i
      have hms : ∀ cs : Fin 0 → Fin C, strategyMsgs P0 cs = Fin.elim0 :=
        fun cs => funext fun i => Fin.elim0 i
      cases hf : f Fin.elim0 Fin.elim0
      · have hemp : Finset.univ.filter (fun coins : Fin 0 → Fin C =>
            f (strategyMsgs P0 coins) coins = true) = ∅ := by
          ext cs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rw [hms cs, huniq cs, hf]
          decide
        rw [hemp, Finset.card_empty]
        simp
      · have hall : Finset.univ.filter (fun coins : Fin 0 → Fin C =>
            f (strategyMsgs P0 coins) coins = true) = Finset.univ := by
          ext cs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          rw [hms cs, huniq cs, hf]
        rw [hall]
        simp
  | r + 1, f => by
      obtain ⟨m₀, _, hm₀⟩ := Finset.exists_mem_eq_sup' (⟨⟨0, hM⟩, Finset.mem_univ _⟩)
        (fun m : Fin M =>
          ∑ c : Fin C, bellmanCount M C hM r (fun ms cs => f (Fin.cons m ms) (Fin.cons c cs)))
      have hsub : ∀ c : Fin C, ∃ P : ProverStrategy r M C,
          stratAccCount (fun ms cs => f (Fin.cons m₀ ms) (Fin.cons c cs)) P =
            bellmanCount M C hM r (fun ms cs => f (Fin.cons m₀ ms) (Fin.cons c cs)) :=
        fun c => exists_optimal_stratAccCount M C hM r _
      choose sub hsub_eq using hsub
      refine ⟨consStrategy m₀ sub, ?_⟩
      rw [stratAccCount_succ, bellmanCount_succ, hm₀]
      refine Finset.sum_congr rfl fun c₀ _ => ?_
      have h0 : consStrategy m₀ sub ⟨0, Nat.zero_lt_succ _⟩ Fin.elim0 = m₀ := rfl
      rw [h0, tailStrategy_consStrategy, hsub_eq c₀]

/-- **Bellman upper bound:** No adaptive prover strategy can exceed `optProverProb V`. -/
theorem accProb_le_optProverProb (V : PublicCoinVerifier)
    (P : ProverStrategy V.rounds V.msgCard V.coinCard) :
    accProb V P ≤ optProverProb V := by
  unfold accProb optProverProb bellmanVal accCount
  apply div_le_div_of_nonneg_right
  · exact_mod_cast stratAccCount_le_bellmanCount V.msgCard V.coinCard V.msgCard_pos
      V.rounds V.decideTranscript P
  · positivity

/-- **Bellman attainment:** There exists an adaptive prover strategy achieving `optProverProb V`. -/
theorem exists_optimal_prover (V : PublicCoinVerifier) :
    ∃ P : ProverStrategy V.rounds V.msgCard V.coinCard, accProb V P = optProverProb V := by
  obtain ⟨P, hP⟩ :=
    exists_optimal_stratAccCount V.msgCard V.coinCard V.msgCard_pos V.rounds V.decideTranscript
  exact ⟨P, by unfold accProb optProverProb bellmanVal accCount; rw [hP]⟩

/-- Acceptance probability bounds: `0 ≤ accProb V P ≤ 1`. -/
theorem accProb_bounds (V : PublicCoinVerifier)
    (P : ProverStrategy V.rounds V.msgCard V.coinCard) :
    0 ≤ accProb V P ∧ accProb V P ≤ 1 := by
  refine ⟨by unfold accProb; positivity, ?_⟩
  exact le_trans (accProb_le_optProverProb V P)
    (bellmanVal_le_one V.msgCard V.coinCard V.msgCard_pos V.coinCard_pos V.rounds V.decideTranscript)

/-- Optimal prover probability bounds: `0 ≤ optProverProb V ≤ 1`. -/
theorem optProverProb_bounds (V : PublicCoinVerifier) :
    0 ≤ optProverProb V ∧ optProverProb V ≤ 1 :=
  ⟨bellmanVal_nonneg _ _ _ _ _,
    bellmanVal_le_one _ _ _ V.coinCard_pos _ _⟩

/-- Perfect completeness (`optProverProb V = 1`) holds if and only if some prover strategy makes
the verifier accept on every coin sequence. -/
theorem optProverProb_eq_one_iff (V : PublicCoinVerifier) :
    optProverProb V = 1 ↔
      ∃ P : ProverStrategy V.rounds V.msgCard V.coinCard,
        ∀ coins, V.decideTranscript (strategyMsgs P coins) coins = true := by
  have hCpos : (0 : ℚ) < (V.coinCard : ℚ) ^ V.rounds := by
    have := V.coinCard_pos; positivity
  constructor
  · intro h1
    obtain ⟨P, hP⟩ := exists_optimal_prover V
    refine ⟨P, ?_⟩
    rw [h1] at hP
    unfold accProb accCount stratAccCount at hP
    rw [div_eq_one_iff_eq (ne_of_gt hCpos)] at hP
    have hcard :
        (Finset.univ.filter (fun coins : Fin V.rounds → Fin V.coinCard =>
          V.decideTranscript (strategyMsgs P coins) coins = true)).card =
        (Finset.univ : Finset (Fin V.rounds → Fin V.coinCard)).card := by
      have hNat :
          (Finset.univ.filter (fun coins : Fin V.rounds → Fin V.coinCard =>
            V.decideTranscript (strategyMsgs P coins) coins = true)).card =
          V.coinCard ^ V.rounds := by
        exact_mod_cast hP
      rw [hNat]
      simp
    have hEq := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq hcard.symm)
    intro coins
    have hmem : coins ∈ Finset.univ.filter (fun coins : Fin V.rounds → Fin V.coinCard =>
        V.decideTranscript (strategyMsgs P coins) coins = true) := by
      rw [hEq]; exact Finset.mem_univ coins
    exact (Finset.mem_filter.mp hmem).2
  · rintro ⟨P, hP⟩
    apply le_antisymm (optProverProb_bounds V).2
    refine le_trans ?_ (accProb_le_optProverProb V P)
    unfold accProb accCount stratAccCount
    have hall :
        Finset.univ.filter (fun coins : Fin V.rounds → Fin V.coinCard =>
          V.decideTranscript (strategyMsgs P coins) coins = true) = Finset.univ := by
      ext coins
      simp [hP coins]
    rw [hall]
    have hcard : (Finset.univ : Finset (Fin V.rounds → Fin V.coinCard)).card =
        V.coinCard ^ V.rounds := by simp
    rw [hcard, Nat.cast_pow, div_self (ne_of_gt hCpos)]

/-! ## Section 3: Sequential and Parallel Soundness Amplification -/

/-- Split an `(r₁ + r₂)`-tuple into its first `r₁` entries. -/
def prefixVec {α : Type} {r₁ r₂ : Nat} (v : Fin (r₁ + r₂) → α) : Fin r₁ → α :=
  fun i => v ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right r₁ r₂)⟩

/-- Split an `(r₁ + r₂)`-tuple into its last `r₂` entries. -/
def suffixVec {α : Type} {r₁ r₂ : Nat} (v : Fin (r₁ + r₂) → α) : Fin r₂ → α :=
  fun i => v ⟨r₁ + i.val, Nat.add_lt_add_left i.isLt r₁⟩

/-- Sequential conjunction predicate running `f₁` on the first `r₁` rounds and `f₂` on the last
`r₂` rounds. -/
def seqPred {M C r₁ r₂ : Nat}
    (f₁ : (Fin r₁ → Fin M) → (Fin r₁ → Fin C) → Bool)
    (f₂ : (Fin r₂ → Fin M) → (Fin r₂ → Fin C) → Bool) :
    (Fin (r₁ + r₂) → Fin M) → (Fin (r₁ + r₂) → Fin C) → Bool :=
  fun ms cs => f₁ (prefixVec ms) (prefixVec cs) && f₂ (suffixVec ms) (suffixVec cs)

/-- Helper lemma: `Finset.sup'` over `Nat` factors out a right-hand multiplicative constant. -/
theorem nat_sup'_mul_right {α : Type} (s : Finset α) (hs : s.Nonempty) (g : α → Nat) (k : Nat) :
    s.sup' hs (fun a => g a * k) = s.sup' hs g * k := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro a ha
    exact Nat.mul_le_mul_right k (Finset.le_sup' g ha)
  · obtain ⟨a, ha, hEq⟩ := Finset.exists_mem_eq_sup' hs g
    rw [hEq]
    exact Finset.le_sup' (f := fun a => g a * k) ha

/-- Exact multiplicativity of `bellmanCount` under sequential composition of two independent
public-coin protocols. -/
theorem bellmanCount_seqPred (M C : Nat) (hM : 0 < M) :
    ∀ (r₁ r₂ : Nat)
      (f₁ : (Fin r₁ → Fin M) → (Fin r₁ → Fin C) → Bool)
      (f₂ : (Fin r₂ → Fin M) → (Fin r₂ → Fin C) → Bool),
      bellmanCount M C hM (r₁ + r₂) (seqPred f₁ f₂) =
        bellmanCount M C hM r₁ f₁ * bellmanCount M C hM r₂ f₂
  | 0, r₂, f₁, f₂ => by
      have hcast :
          bellmanCount M C hM (0 + r₂) (seqPred f₁ f₂) =
          bellmanCount M C hM r₂ (fun ms cs => f₁ Fin.elim0 Fin.elim0 && f₂ ms cs) := by
        rw [← bellmanCount_cast hM (Nat.zero_add r₂).symm (seqPred f₁ f₂)]
        congr 1
        funext ms cs
        unfold seqPred prefixVec suffixVec
        congr 1
        · congr 1 <;> funext i <;> exact Fin.elim0 i
        · congr 1 <;> funext i <;> simp [Function.comp]
      rw [hcast, bellmanCount_zero]
      cases hf : f₁ Fin.elim0 Fin.elim0
      · simp [bellmanCount_const_false]
      · simp
  | r₁ + 1, r₂, f₁, f₂ => by
      have hcast :
          bellmanCount M C hM ((r₁ + 1) + r₂) (seqPred f₁ f₂) =
          bellmanCount M C hM ((r₁ + r₂) + 1)
            (fun ms cs => seqPred f₁ f₂ (ms ∘ Fin.cast (Nat.succ_add r₁ r₂))
              (cs ∘ Fin.cast (Nat.succ_add r₁ r₂))) :=
        (bellmanCount_cast hM (Nat.succ_add r₁ r₂).symm (seqPred f₁ f₂)).symm
      rw [hcast, bellmanCount_succ, bellmanCount_succ]
      rw [← nat_sup'_mul_right (Finset.univ : Finset (Fin M)) ⟨⟨0, hM⟩, Finset.mem_univ _⟩]
      congr 1
      funext m
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hstep :
          (fun ms cs =>
            seqPred f₁ f₂
              ((Fin.cons m ms) ∘ Fin.cast (Nat.succ_add r₁ r₂))
              ((Fin.cons c cs) ∘ Fin.cast (Nat.succ_add r₁ r₂))) =
          seqPred
            (fun ms cs => f₁ (Fin.cons m ms) (Fin.cons c cs)) f₂ := by
        funext ms cs
        unfold seqPred prefixVec suffixVec
        congr 1
        · congr 1
          · funext i; refine Fin.cases ?_ ?_ i <;> simp [Fin.cons]
          · funext i; refine Fin.cases ?_ ?_ i <;> simp [Fin.cons]
        · congr 1
          · funext i
            simp only [Function.comp_apply, Fin.cast_mk]
            have hidx : (⟨r₁ + 1 + i.val, by omega⟩ : Fin ((r₁ + r₂) + 1)) =
                (⟨r₁ + i.val, by omega⟩ : Fin (r₁ + r₂)).succ := by
              ext; simp only [Fin.val_succ]; omega
            rw [hidx, Fin.cons_succ]
          · funext i
            simp only [Function.comp_apply, Fin.cast_mk]
            have hidx : (⟨r₁ + 1 + i.val, by omega⟩ : Fin ((r₁ + r₂) + 1)) =
                (⟨r₁ + i.val, by omega⟩ : Fin (r₁ + r₂)).succ := by
              ext; simp only [Fin.val_succ]; omega
            rw [hidx, Fin.cons_succ]
      rw [hstep]
      exact bellmanCount_seqPred M C hM r₁ r₂ _ f₂

/-- `k`-fold sequential repetition predicate on `k * r` rounds. -/
def seqRepeatPred {M C r : Nat} (f : (Fin r → Fin M) → (Fin r → Fin C) → Bool) :
    (k : Nat) → (Fin (k * r) → Fin M) → (Fin (k * r) → Fin C) → Bool
  | 0 => fun _ _ => true
  | k + 1 => fun ms cs =>
      seqPred (seqRepeatPred f k) f
        (ms ∘ Fin.cast (Nat.succ_mul k r).symm)
        (cs ∘ Fin.cast (Nat.succ_mul k r).symm)

/-- `k`-fold sequential repetition of a public-coin verifier `V` (accepts iff all `k` sequential
executions accept). -/
def seqRepeat (V : PublicCoinVerifier) (k : Nat) : PublicCoinVerifier where
  rounds := k * V.rounds
  msgCard := V.msgCard
  coinCard := V.coinCard
  msgCard_pos := V.msgCard_pos
  coinCard_pos := V.coinCard_pos
  timeBound := k * V.timeBound
  spaceBound := V.spaceBound
  decideTranscript := seqRepeatPred V.decideTranscript k

/-- Exact multiplicativity of `bellmanCount` under `seqRepeatPred`. -/
theorem bellmanCount_seqRepeatPred (M C r : Nat) (hM : 0 < M)
    (f : (Fin r → Fin M) → (Fin r → Fin C) → Bool) :
    ∀ k : Nat, bellmanCount M C hM (k * r) (seqRepeatPred f k) = (bellmanCount M C hM r f) ^ k
  | 0 => by
      simp only [seqRepeatPred, pow_zero]
      rw [bellmanCount_const_true, Nat.zero_mul, pow_zero]
  | k + 1 => by
      unfold seqRepeatPred
      rw [bellmanCount_cast hM (Nat.succ_mul k r) (seqPred (seqRepeatPred f k) f)]
      rw [bellmanCount_seqPred, bellmanCount_seqRepeatPred M C r hM f k, pow_succ]

/-- **Exact sequential soundness amplification:** `k`-fold sequential repetition raises the optimal
prover acceptance probability to the `k`-th power against arbitrary adaptive provers, while keeping
verifier space constant (`(seqRepeat V k).spaceBound = V.spaceBound`). -/
theorem optProverProb_seqRepeat (V : PublicCoinVerifier) (k : Nat) :
    optProverProb (seqRepeat V k) = (optProverProb V) ^ k := by
  unfold optProverProb bellmanVal seqRepeat
  simp only
  rw [bellmanCount_seqRepeatPred, Nat.cast_pow, div_pow, ← pow_mul, Nat.mul_comm V.rounds k]

/-- Division bound helper: `a < b * c → a / c < b`. -/
theorem div_lt_of_lt_mul_right {a b c : Nat} (h : a < b * c) : a / c < b :=
  Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)

/-- Parallel conjunction predicate running `f₁` and `f₂` in lockstep for `r` rounds over product
alphabets `Fin (M₁ * M₂)` and `Fin (C₁ * C₂)`. -/
def parPred {M₁ M₂ C₁ C₂ r : Nat} (hM₂ : 0 < M₂) (hC₂ : 0 < C₂)
    (f₁ : (Fin r → Fin M₁) → (Fin r → Fin C₁) → Bool)
    (f₂ : (Fin r → Fin M₂) → (Fin r → Fin C₂) → Bool) :
    (Fin r → Fin (M₁ * M₂)) → (Fin r → Fin (C₁ * C₂)) → Bool :=
  fun ms cs =>
    f₁ (fun i => ⟨(ms i).val / M₂, div_lt_of_lt_mul_right (ms i).isLt⟩)
       (fun i => ⟨(cs i).val / C₂, div_lt_of_lt_mul_right (cs i).isLt⟩) &&
    f₂ (fun i => ⟨(ms i).val % M₂, Nat.mod_lt _ hM₂⟩)
       (fun i => ⟨(cs i).val % C₂, Nat.mod_lt _ hC₂⟩)

/-- Canonical bijection `Fin M₁ × Fin M₂ ≃ Fin (M₁ * M₂)` via Euclidean division. -/
def finProdEquiv (M₁ M₂ : Nat) (hM₂ : 0 < M₂) : Fin M₁ × Fin M₂ ≃ Fin (M₁ * M₂) where
  toFun p := ⟨p.1.val * M₂ + p.2.val, by
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    have h3 : (p.1.val + 1) * M₂ ≤ M₁ * M₂ := Nat.mul_le_mul_right M₂ h1
    linarith⟩
  invFun x := (⟨x.val / M₂, div_lt_of_lt_mul_right x.isLt⟩, ⟨x.val % M₂, Nat.mod_lt _ hM₂⟩)
  left_inv p := by
    ext
    · simp only
      rw [Nat.mul_comm p.1.val M₂, Nat.mul_add_div hM₂, Nat.div_eq_of_lt p.2.isLt, Nat.add_zero]
    · simp only
      rw [Nat.mul_comm p.1.val M₂, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv x := by
    ext
    simp only
    rw [Nat.mul_comm, Nat.div_add_mod]

/-- Exact multiplicativity of `bellmanCount` under lockstep parallel composition of two
single-prover public-coin protocols. -/
theorem bellmanCount_parPred (M₁ M₂ C₁ C₂ : Nat) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hC₂ : 0 < C₂) :
    ∀ (r : Nat)
      (f₁ : (Fin r → Fin M₁) → (Fin r → Fin C₁) → Bool)
      (f₂ : (Fin r → Fin M₂) → (Fin r → Fin C₂) → Bool),
      bellmanCount (M₁ * M₂) (C₁ * C₂) (Nat.mul_pos hM₁ hM₂) r (parPred hM₂ hC₂ f₁ f₂) =
        bellmanCount M₁ C₁ hM₁ r f₁ * bellmanCount M₂ C₂ hM₂ r f₂
  | 0, f₁, f₂ => by
      have hEq : parPred hM₂ hC₂ f₁ f₂ Fin.elim0 Fin.elim0 =
          (f₁ Fin.elim0 Fin.elim0 && f₂ Fin.elim0 Fin.elim0) := by
        unfold parPred
        have h1 : (fun i : Fin 0 => (⟨(Fin.elim0 i : Fin (M₁ * M₂)).val / M₂,
          div_lt_of_lt_mul_right (Fin.elim0 i : Fin (M₁ * M₂)).isLt⟩ : Fin M₁)) = Fin.elim0 :=
          funext fun i => Fin.elim0 i
        have h2 : (fun i : Fin 0 => (⟨(Fin.elim0 i : Fin (C₁ * C₂)).val / C₂,
          div_lt_of_lt_mul_right (Fin.elim0 i : Fin (C₁ * C₂)).isLt⟩ : Fin C₁)) = Fin.elim0 :=
          funext fun i => Fin.elim0 i
        have h3 : (fun i : Fin 0 => (⟨(Fin.elim0 i : Fin (M₁ * M₂)).val % M₂,
          Nat.mod_lt _ hM₂⟩ : Fin M₂)) = Fin.elim0 := funext fun i => Fin.elim0 i
        have h4 : (fun i : Fin 0 => (⟨(Fin.elim0 i : Fin (C₁ * C₂)).val % C₂,
          Nat.mod_lt _ hC₂⟩ : Fin C₂)) = Fin.elim0 := funext fun i => Fin.elim0 i
        rw [h1, h2, h3, h4]
      rw [bellmanCount_zero, bellmanCount_zero, bellmanCount_zero, hEq]
      cases f₁ Fin.elim0 Fin.elim0 <;> cases f₂ Fin.elim0 Fin.elim0 <;> simp
  | r + 1, f₁, f₂ => by
      rw [bellmanCount_succ, bellmanCount_succ, bellmanCount_succ]
      have hinner : ∀ m : Fin (M₁ * M₂),
          (∑ c : Fin (C₁ * C₂),
            bellmanCount (M₁ * M₂) (C₁ * C₂) (Nat.mul_pos hM₁ hM₂) r
              (fun ms cs => parPred hM₂ hC₂ f₁ f₂ (Fin.cons m ms) (Fin.cons c cs))) =
          (∑ c₁ : Fin C₁,
            bellmanCount M₁ C₁ hM₁ r
              (fun ms cs => f₁ (Fin.cons ⟨m.val / M₂, div_lt_of_lt_mul_right m.isLt⟩ ms)
                (Fin.cons c₁ cs))) *
          (∑ c₂ : Fin C₂,
            bellmanCount M₂ C₂ hM₂ r
              (fun ms cs => f₂ (Fin.cons ⟨m.val % M₂, Nat.mod_lt _ hM₂⟩ ms)
                (Fin.cons c₂ cs))) := by
        intro m
        rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
        rw [← Equiv.sum_comp (finProdEquiv C₁ C₂ hC₂)]
        refine Finset.sum_congr rfl fun p _ => ?_
        have hstep :
            (fun ms cs => parPred hM₂ hC₂ f₁ f₂ (Fin.cons m ms)
              (Fin.cons (finProdEquiv C₁ C₂ hC₂ p) cs)) =
            parPred hM₂ hC₂
              (fun ms cs => f₁ (Fin.cons ⟨m.val / M₂, div_lt_of_lt_mul_right m.isLt⟩ ms)
                (Fin.cons p.1 cs))
              (fun ms cs => f₂ (Fin.cons ⟨m.val % M₂, Nat.mod_lt _ hM₂⟩ ms)
                (Fin.cons p.2 cs)) := by
          funext ms cs
          unfold parPred
          have hp1 : (⟨(finProdEquiv C₁ C₂ hC₂ p).val / C₂,
              div_lt_of_lt_mul_right (finProdEquiv C₁ C₂ hC₂ p).isLt⟩ : Fin C₁) = p.1 := by
            simpa [finProdEquiv] using congrArg Prod.fst ((finProdEquiv C₁ C₂ hC₂).left_inv p)
          have hp2 : (⟨(finProdEquiv C₁ C₂ hC₂ p).val % C₂,
              Nat.mod_lt _ hC₂⟩ : Fin C₂) = p.2 := by
            simpa [finProdEquiv] using congrArg Prod.snd ((finProdEquiv C₁ C₂ hC₂).left_inv p)
          congr 1
          · congr 1
            · funext i; refine Fin.cases ?_ ?_ i <;> simp
            · funext i; refine Fin.cases ?_ ?_ i <;> simp [hp1]
          · congr 1
            · funext i; refine Fin.cases ?_ ?_ i <;> simp
            · funext i; refine Fin.cases ?_ ?_ i <;> simp [hp2]
        rw [hstep]
        exact bellmanCount_parPred M₁ M₂ C₁ C₂ hM₁ hM₂ hC₂ r _ _
      apply le_antisymm
      · apply Finset.sup'_le
        intro m _
        rw [hinner m]
        apply Nat.mul_le_mul
        · exact Finset.le_sup' (f := fun m₁ : Fin M₁ =>
            ∑ c₁ : Fin C₁, bellmanCount M₁ C₁ hM₁ r
              (fun ms cs => f₁ (Fin.cons m₁ ms) (Fin.cons c₁ cs))) (Finset.mem_univ _)
        · exact Finset.le_sup' (f := fun m₂ : Fin M₂ =>
            ∑ c₂ : Fin C₂, bellmanCount M₂ C₂ hM₂ r
              (fun ms cs => f₂ (Fin.cons m₂ ms) (Fin.cons c₂ cs))) (Finset.mem_univ _)
      · obtain ⟨m₁, _, hm₁⟩ := Finset.exists_mem_eq_sup' (⟨⟨0, hM₁⟩, Finset.mem_univ _⟩)
          (fun m₁ : Fin M₁ =>
            ∑ c₁ : Fin C₁, bellmanCount M₁ C₁ hM₁ r
              (fun ms cs => f₁ (Fin.cons m₁ ms) (Fin.cons c₁ cs)))
        obtain ⟨m₂, _, hm₂⟩ := Finset.exists_mem_eq_sup' (⟨⟨0, hM₂⟩, Finset.mem_univ _⟩)
          (fun m₂ : Fin M₂ =>
            ∑ c₂ : Fin C₂, bellmanCount M₂ C₂ hM₂ r
              (fun ms cs => f₂ (Fin.cons m₂ ms) (Fin.cons c₂ cs)))
        rw [hm₁, hm₂]
        let m := finProdEquiv M₁ M₂ hM₂ (m₁, m₂)
        have hm1 : (⟨m.val / M₂, div_lt_of_lt_mul_right m.isLt⟩ : Fin M₁) = m₁ := by
          simpa [m, finProdEquiv] using congrArg Prod.fst ((finProdEquiv M₁ M₂ hM₂).left_inv (m₁, m₂))
        have hm2 : (⟨m.val % M₂, Nat.mod_lt _ hM₂⟩ : Fin M₂) = m₂ := by
          simpa [m, finProdEquiv] using congrArg Prod.snd ((finProdEquiv M₁ M₂ hM₂).left_inv (m₁, m₂))
        have hle := Finset.le_sup' (f := fun m : Fin (M₁ * M₂) =>
          ∑ c : Fin (C₁ * C₂),
            bellmanCount (M₁ * M₂) (C₁ * C₂) (Nat.mul_pos hM₁ hM₂) r
              (fun ms cs => parPred hM₂ hC₂ f₁ f₂ (Fin.cons m ms) (Fin.cons c cs)))
          (Finset.mem_univ m)
        rw [hinner m, hm1, hm2] at hle
        exact hle

/-- `k`-fold parallel repetition predicate on `r` rounds over product alphabets `M ^ k` and
`C ^ k`. -/
def parRepeatPred {M C r : Nat} (hM : 0 < M) (hC : 0 < C)
    (f : (Fin r → Fin M) → (Fin r → Fin C) → Bool) :
    (k : Nat) → (Fin r → Fin (M ^ k)) → (Fin r → Fin (C ^ k)) → Bool
  | 0 => fun _ _ => true
  | k + 1 => fun ms cs =>
      parPred hM hC (parRepeatPred hM hC f k) f
        (fun i => (ms i).cast (pow_succ M k))
        (fun i => (cs i).cast (pow_succ C k))

/-- `k`-fold parallel repetition of a public-coin verifier `V` (preserves `V.rounds`). -/
def parRepeat (V : PublicCoinVerifier) (k : Nat) : PublicCoinVerifier where
  rounds := V.rounds
  msgCard := V.msgCard ^ k
  coinCard := V.coinCard ^ k
  msgCard_pos := Nat.pow_pos V.msgCard_pos
  coinCard_pos := Nat.pow_pos V.coinCard_pos
  timeBound := k * V.timeBound
  spaceBound := k * V.spaceBound
  decideTranscript := parRepeatPred V.msgCard_pos V.coinCard_pos V.decideTranscript k

/-- Exact multiplicativity of `bellmanCount` under `parRepeatPred`. -/
theorem bellmanCount_parRepeatPred (M C r : Nat) (hM : 0 < M) (hC : 0 < C)
    (f : (Fin r → Fin M) → (Fin r → Fin C) → Bool) :
    ∀ k : Nat,
      bellmanCount (M ^ k) (C ^ k) (Nat.pow_pos hM) r (parRepeatPred hM hC f k) =
        (bellmanCount M C hM r f) ^ k
  | 0 => by
      simp only [parRepeatPred, pow_zero]
      rw [bellmanCount_const_true]
      simp
  | k + 1 => by
      have hcast :
          bellmanCount (M ^ (k + 1)) (C ^ (k + 1)) (Nat.pow_pos hM) r (parRepeatPred hM hC f (k + 1)) =
          bellmanCount (M ^ k * M) (C ^ k * C) (Nat.mul_pos (Nat.pow_pos hM) hM) r
            (parPred hM hC (parRepeatPred hM hC f k) f) := rfl
      rw [hcast, bellmanCount_parPred (M ^ k) M (C ^ k) C (Nat.pow_pos hM) hM hC r,
        bellmanCount_parRepeatPred M C r hM hC f k, pow_succ]

/-- **Exact parallel soundness amplification:** `k`-fold parallel repetition of a single-prover
public-coin verifier preserves the round count and raises the optimal prover acceptance probability
to the `k`-th power. -/
theorem optProverProb_parRepeat (V : PublicCoinVerifier) (k : Nat) :
    optProverProb (parRepeat V k) = (optProverProb V) ^ k := by
  unfold optProverProb bellmanVal parRepeat
  simp only
  rw [bellmanCount_parRepeatPred, Nat.cast_pow, Nat.cast_pow, div_pow, ← pow_mul, ← pow_mul,
    Nat.mul_comm k V.rounds]

/-! ## Section 4: Public-Coin Interactive Proof Language Classes -/

/-- A length-indexed Boolean language over binary strings `Fin n → Bool`. -/
abbrev BoolLang : Type := (n : Nat) → (Fin n → Bool) → Prop

/-- A uniform family of public-coin interactive verifiers bounded in time `T`, space `S`, and
rounds `R`. -/
structure PublicCoinIPFamily (T S R : Nat → Nat) where
  -- Verifier instance for input length `n` and input `x`.
  verifier : (n : Nat) → (Fin n → Bool) → PublicCoinVerifier
  -- Time bound on every input.
  time_le : ∀ n x, (verifier n x).timeBound ≤ T n
  -- Space bound on every input.
  space_le : ∀ n x, (verifier n x).spaceBound ≤ S n
  -- Round bound on every input.
  rounds_le : ∀ n x, (verifier n x).rounds ≤ R n

/-- A verifier family `P` decides language `L` with completeness `c` and soundness `s`. -/
def PublicCoinIPFamily.Decides {T S R : Nat → Nat} (P : PublicCoinIPFamily T S R)
    (L : BoolLang) (c s : ℚ) : Prop :=
  (∀ n x, L n x → c ≤ optProverProb (P.verifier n x)) ∧
  (∀ n x, ¬ L n x → optProverProb (P.verifier n x) ≤ s)

/-- `L` admits a public-coin interactive proof with time `T`, space `S`, rounds `R`, completeness
`c`, and soundness `s`. -/
def InPublicCoinIP (L : BoolLang) (T S R : Nat → Nat) (c s : ℚ) : Prop :=
  ∃ P : PublicCoinIPFamily T S R, P.Decides L c s

/-- Standard public-coin `IP(T, S)` with round bound `R`, completeness `2/3`, and soundness `1/3`. -/
def InPublicCoinIP_Standard (L : BoolLang) (T S R : Nat → Nat) : Prop :=
  InPublicCoinIP L T S R (2 / 3) (1 / 3)

/-- Perfect-completeness public-coin `IP(T, S)` with completeness `1` and soundness `1/3`. -/
def InPublicCoinIP_Perfect (L : BoolLang) (T S R : Nat → Nat) : Prop :=
  InPublicCoinIP L T S R 1 (1 / 3)

/-- Monotonicity of `InPublicCoinIP` in resource bounds and completeness/soundness thresholds. -/
theorem inPublicCoinIP_mono {L : BoolLang} {T T' S S' R R' : Nat → Nat} {c c' s s' : ℚ}
    (hL : InPublicCoinIP L T S R c s)
    (hT : ∀ n, T n ≤ T' n) (hS : ∀ n, S n ≤ S' n) (hR : ∀ n, R n ≤ R' n)
    (hc : c' ≤ c) (hs : s ≤ s') :
    InPublicCoinIP L T' S' R' c' s' := by
  obtain ⟨P, hcomp, hsound⟩ := hL
  refine ⟨⟨P.verifier, fun n x => le_trans (P.time_le n x) (hT n),
    fun n x => le_trans (P.space_le n x) (hS n),
    fun n x => le_trans (P.rounds_le n x) (hR n)⟩, ?_, ?_⟩
  · intro n x hx
    exact le_trans hc (hcomp n x hx)
  · intro n x hx
    exact le_trans (hsound n x hx) hs

/-- Perfect completeness (`1`, `1/3`) implies standard completeness (`2/3`, `1/3`). -/
theorem inPublicCoinIP_perfect_to_standard {L : BoolLang} {T S R : Nat → Nat}
    (h : InPublicCoinIP_Perfect L T S R) : InPublicCoinIP_Standard L T S R :=
  inPublicCoinIP_mono h (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl) (by norm_num) le_rfl

/-- Sequential amplification of perfect-completeness public-coin `IP`: preserves workspace `S` and
completeness `1`, while reducing soundness from `s` to `s ^ k`. -/
theorem inPublicCoinIP_perfect_seqAmplify {L : BoolLang} {T S R : Nat → Nat} {s : ℚ}
    (hL : InPublicCoinIP L T S R 1 s) (k : Nat) :
    InPublicCoinIP L (fun n => k * T n) S (fun n => k * R n) 1 (s ^ k) := by
  obtain ⟨P, hcomp, hsound⟩ := hL
  refine ⟨⟨fun n x => seqRepeat (P.verifier n x) k, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro n x
    exact Nat.mul_le_mul_left k (P.time_le n x)
  · intro n x
    exact P.space_le n x
  · intro n x
    exact Nat.mul_le_mul_left k (P.rounds_le n x)
  · intro n x hx
    rw [optProverProb_seqRepeat]
    have h1 : optProverProb (P.verifier n x) = 1 :=
      le_antisymm (optProverProb_bounds _).2 (hcomp n x hx)
    rw [h1, one_pow]
  · intro n x hx
    rw [optProverProb_seqRepeat]
    exact pow_le_pow_left₀ (optProverProb_bounds _).1 (hsound n x hx) k

/-- Parallel amplification of perfect-completeness public-coin `IP`: preserves round count `R` and
completeness `1`, while reducing soundness from `s` to `s ^ k`. -/
theorem inPublicCoinIP_perfect_parAmplify {L : BoolLang} {T S R : Nat → Nat} {s : ℚ}
    (hL : InPublicCoinIP L T S R 1 s) (k : Nat) :
    InPublicCoinIP L (fun n => k * T n) (fun n => k * S n) R 1 (s ^ k) := by
  obtain ⟨P, hcomp, hsound⟩ := hL
  refine ⟨⟨fun n x => parRepeat (P.verifier n x) k, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro n x
    exact Nat.mul_le_mul_left k (P.time_le n x)
  · intro n x
    exact Nat.mul_le_mul_left k (P.space_le n x)
  · intro n x
    exact P.rounds_le n x
  · intro n x hx
    rw [optProverProb_parRepeat]
    have h1 : optProverProb (P.verifier n x) = 1 :=
      le_antisymm (optProverProb_bounds _).2 (hcomp n x hx)
    rw [h1, one_pow]
  · intro n x hx
    rw [optProverProb_parRepeat]
    exact pow_le_pow_left₀ (optProverProb_bounds _).1 (hsound n x hx) k

/-! ## Section 5: Alternating Time–Space Computation Models -/

/-- Quantifier mode of an alternating machine configuration / gate. -/
inductive AltMode where
  -- Existential (`∃` / `OR`) branching node.
  | existsMode
  -- Universal (`∀` / `AND`) branching node.
  | forallMode
  deriving DecidableEq, Repr

/-- A concrete bounded-time, bounded-space binary-branching alternating machine.
Configurations live in a finite type `Cfg` with explicit cardinality bound
`Fintype.card Cfg ≤ 2 ^ spaceBound` (witnessing `spaceBound`-bit configurations). At each step
`t` remaining (`t + 1 → t`), configuration `cfg` branches to `leftNext t cfg` and
`rightNext t cfg` under quantifier `mode t cfg`; at `t = 0`, acceptance is determined by
`leafVal cfg`. -/
structure AltTimeSpaceMachine where
  -- Finite configuration type.
  Cfg : Type
  -- Fintype instance on configurations.
  [cfgFintype : Fintype Cfg]
  -- Decidable equality on configurations.
  [cfgDecEq : DecidableEq Cfg]
  -- Alternating time bound (depth of alternation tree).
  timeBound : Nat
  -- Configuration space bound (in bits).
  spaceBound : Nat
  -- Explicit configuration-count bound `|Cfg| ≤ 2 ^ spaceBound`.
  card_le : Fintype.card Cfg ≤ 2 ^ spaceBound
  -- Existential or universal mode at `(remainingTime, cfg)`.
  mode : Nat → Cfg → AltMode
  -- Left child transition.
  leftNext : Nat → Cfg → Cfg
  -- Right child transition.
  rightNext : Nat → Cfg → Cfg
  -- Leaf acceptance predicate at remaining time `0`.
  leafVal : Cfg → Bool
  -- Initial configuration.
  startCfg : Cfg

attribute [instance] AltTimeSpaceMachine.cfgFintype AltTimeSpaceMachine.cfgDecEq

/-- Minimax evaluation of an `AltTimeSpaceMachine` from configuration `cfg` with `t` steps
remaining. -/
def AltTimeSpaceMachine.eval (M : AltTimeSpaceMachine) : Nat → M.Cfg → Bool
  | 0, cfg => M.leafVal cfg
  | t + 1, cfg =>
      match M.mode t cfg with
      | .existsMode => M.eval t (M.leftNext t cfg) || M.eval t (M.rightNext t cfg)
      | .forallMode => M.eval t (M.leftNext t cfg) && M.eval t (M.rightNext t cfg)

/-- Top-level acceptance of an `AltTimeSpaceMachine`. -/
def AltTimeSpaceMachine.accepts (M : AltTimeSpaceMachine) : Bool :=
  M.eval M.timeBound M.startCfg

/-- Minimax evaluation equation for an existential step. -/
theorem AltTimeSpaceMachine.eval_exists (M : AltTimeSpaceMachine) (t : Nat) (cfg : M.Cfg)
    (h : M.mode t cfg = .existsMode) :
    M.eval (t + 1) cfg = (M.eval t (M.leftNext t cfg) || M.eval t (M.rightNext t cfg)) := by
  simp [AltTimeSpaceMachine.eval, h]

/-- Minimax evaluation equation for a universal step. -/
theorem AltTimeSpaceMachine.eval_forall (M : AltTimeSpaceMachine) (t : Nat) (cfg : M.Cfg)
    (h : M.mode t cfg = .forallMode) :
    M.eval (t + 1) cfg = (M.eval t (M.leftNext t cfg) && M.eval t (M.rightNext t cfg)) := by
  simp [AltTimeSpaceMachine.eval, h]

/-- A layered alternating machine whose configurations are explicitly indexed by the
`m`-dimensional radix-`B` grid `Fin m → Fin B` (representing `B ^ m` configurations).
Specializing to `B = 2, m = S` yields the Boolean hypercube `{0, 1}^S`; specializing to
`m = 1, B = W` yields a univariate width-`W` circuit layer; specializing to
`B = max 2 T, m = ⌈S / log₂ B⌉` yields simultaneous `poly(T)` time and `O(S + log T)` space. -/
structure AltGridMachine (m B : Nat) where
  -- Alternating time bound (number of layers).
  timeBound : Nat
  -- Quantifier mode at `(layer, gridPoint)`.
  mode : Nat → (Fin m → Fin B) → AltMode
  -- Left child transition.
  leftNext : Nat → (Fin m → Fin B) → (Fin m → Fin B)
  -- Right child transition.
  rightNext : Nat → (Fin m → Fin B) → (Fin m → Fin B)
  -- Base-layer (`t = 0`) Boolean value.
  leafVal : (Fin m → Fin B) → Bool
  -- Initial configuration at layer `timeBound`.
  startCfg : Fin m → Fin B

/-- Minimax evaluation of an `AltGridMachine` at layer `t` and grid point `u`. -/
def AltGridMachine.eval {m B : Nat} (G : AltGridMachine m B) : Nat → (Fin m → Fin B) → Bool
  | 0, u => G.leafVal u
  | t + 1, u =>
      match G.mode t u with
      | .existsMode => G.eval t (G.leftNext t u) || G.eval t (G.rightNext t u)
      | .forallMode => G.eval t (G.leftNext t u) && G.eval t (G.rightNext t u)

/-- Top-level acceptance of an `AltGridMachine`. -/
def AltGridMachine.accepts {m B : Nat} (G : AltGridMachine m B) : Bool :=
  G.eval G.timeBound G.startCfg

/-- Convert any `AltGridMachine m B` into an `AltTimeSpaceMachine` whenever `B ^ m ≤ 2 ^ S`. -/
def AltGridMachine.toAltTimeSpace {m B S : Nat} (G : AltGridMachine m B)
    (hS : B ^ m ≤ 2 ^ S) : AltTimeSpaceMachine where
  Cfg := Fin m → Fin B
  timeBound := G.timeBound
  spaceBound := S
  card_le := by simpa [Fintype.card_pi, Fintype.card_fin] using hS
  mode := G.mode
  leftNext := G.leftNext
  rightNext := G.rightNext
  leafVal := G.leafVal
  startCfg := G.startCfg

/-- Exact semantic preservation of `AltGridMachine.toAltTimeSpace`. -/
theorem AltGridMachine.toAltTimeSpace_eval {m B S : Nat} (G : AltGridMachine m B)
    (hS : B ^ m ≤ 2 ^ S) :
    ∀ t u, (G.toAltTimeSpace hS).eval t u = G.eval t u
  | 0, _ => rfl
  | t + 1, u => by
      have ihL := AltGridMachine.toAltTimeSpace_eval G hS t (G.leftNext t u)
      have ihR := AltGridMachine.toAltTimeSpace_eval G hS t (G.rightNext t u)
      cases hmode : G.mode t u
      · rw [AltTimeSpaceMachine.eval_exists _ _ _ hmode]
        simp only [AltGridMachine.eval, hmode]
        exact congrArg₂ (· || ·) ihL ihR
      · rw [AltTimeSpaceMachine.eval_forall _ _ _ hmode]
        simp only [AltGridMachine.eval, hmode]
        exact congrArg₂ (· && ·) ihL ihR

/-- Exact acceptance preservation of `AltGridMachine.toAltTimeSpace`. -/
theorem AltGridMachine.toAltTimeSpace_accepts {m B S : Nat} (G : AltGridMachine m B)
    (hS : B ^ m ≤ 2 ^ S) :
    (G.toAltTimeSpace hS).accepts = G.accepts :=
  AltGridMachine.toAltTimeSpace_eval G hS G.timeBound G.startCfg

/-- Embed any `AltTimeSpaceMachine` with `Fintype.card M.Cfg ≤ B ^ m` into an `AltGridMachine m B`
preserving `timeBound` and exact minimax acceptance. -/
noncomputable def AltTimeSpaceMachine.toAltGridMachine (M : AltTimeSpaceMachine)
    {m B : Nat} (hB : 0 < B) (hCard : Fintype.card M.Cfg ≤ B ^ m) : AltGridMachine m B :=
  let eCfg : M.Cfg ≃ Fin (Fintype.card M.Cfg) := Fintype.equivFin M.Cfg
  let eGrid : (Fin m → Fin B) ≃ Fin (B ^ m) :=
    (Fintype.equivFin (Fin m → Fin B)).trans
      (finCongr (by simp [Fintype.card_pi, Fintype.card_fin]))
  let enc : M.Cfg → (Fin m → Fin B) := fun c =>
    eGrid.symm ⟨(eCfg c).val, lt_of_lt_of_le (eCfg c).isLt hCard⟩
  let dec : (Fin m → Fin B) → Option M.Cfg := fun u =>
    let idx := (eGrid u).val
    if h : idx < Fintype.card M.Cfg then some (eCfg.symm ⟨idx, h⟩) else none
  let dummy : Fin m → Fin B := fun _ => ⟨0, hB⟩
  { timeBound := M.timeBound
    mode := fun t u => match dec u with | some c => M.mode t c | none => .existsMode
    leftNext := fun t u => match dec u with | some c => enc (M.leftNext t c) | none => dummy
    rightNext := fun t u => match dec u with | some c => enc (M.rightNext t c) | none => dummy
    leafVal := fun u => match dec u with | some c => M.leafVal c | none => false
    startCfg := enc M.startCfg }

/-- Exact layer-by-layer semantic preservation of `AltTimeSpaceMachine.toAltGridMachine`. -/
theorem AltTimeSpaceMachine.toAltGridMachine_eval (M : AltTimeSpaceMachine)
    {m B : Nat} (hB : 0 < B) (hCard : Fintype.card M.Cfg ≤ B ^ m) :
    let eCfg := Fintype.equivFin M.Cfg
    let eGrid := (Fintype.equivFin (Fin m → Fin B)).trans
      (finCongr (by simp [Fintype.card_pi, Fintype.card_fin]))
    let enc : M.Cfg → (Fin m → Fin B) := fun c =>
      eGrid.symm ⟨(eCfg c).val, lt_of_lt_of_le (eCfg c).isLt hCard⟩
    ∀ t c, (M.toAltGridMachine hB hCard).eval t (enc c) = M.eval t c := by
  intro eCfg eGrid enc t
  have hdec : ∀ c : M.Cfg,
      (if h : (eGrid (enc c)).val < Fintype.card M.Cfg then
        some (eCfg.symm ⟨(eGrid (enc c)).val, h⟩) else none) = some c := by
    intro c
    have hval : (eGrid (enc c)).val = (eCfg c).val := by
      simp [enc]
    simp [hval, (eCfg c).isLt]
  have hleaf : ∀ c : M.Cfg, (M.toAltGridMachine hB hCard).leafVal (enc c) = M.leafVal c := by
    intro c; simp only [AltTimeSpaceMachine.toAltGridMachine]; rw [hdec c]
  have hmodeEq : ∀ t (c : M.Cfg), (M.toAltGridMachine hB hCard).mode t (enc c) = M.mode t c := by
    intro t c; simp only [AltTimeSpaceMachine.toAltGridMachine]; rw [hdec c]
  have hleftEq : ∀ t (c : M.Cfg),
      (M.toAltGridMachine hB hCard).leftNext t (enc c) = enc (M.leftNext t c) := by
    intro t c; simp only [AltTimeSpaceMachine.toAltGridMachine]; rw [hdec c]
  have hrightEq : ∀ t (c : M.Cfg),
      (M.toAltGridMachine hB hCard).rightNext t (enc c) = enc (M.rightNext t c) := by
    intro t c; simp only [AltTimeSpaceMachine.toAltGridMachine]; rw [hdec c]
  induction t with
  | zero =>
      intro c
      exact hleaf c
  | succ t ih =>
      intro c
      simp only [AltGridMachine.eval, AltTimeSpaceMachine.eval,
        hmodeEq t c, hleftEq t c, hrightEq t c]
      cases M.mode t c <;> simp [ih]

/-- Exact acceptance preservation of `AltTimeSpaceMachine.toAltGridMachine`. -/
theorem AltTimeSpaceMachine.toAltGridMachine_accepts (M : AltTimeSpaceMachine)
    {m B : Nat} (hB : 0 < B) (hCard : Fintype.card M.Cfg ≤ B ^ m) :
    (M.toAltGridMachine hB hCard).accepts = M.accepts :=
  AltTimeSpaceMachine.toAltGridMachine_eval M hB hCard M.timeBound M.startCfg

/-- Simultaneous alternating time–space complexity class `ATISP(T, S)`. -/
def InATISP (L : BoolLang) (T S : Nat → Nat) : Prop :=
  ∃ M : (n : Nat) → (Fin n → Bool) → AltTimeSpaceMachine,
    (∀ n x, (M n x).timeBound ≤ T n) ∧
    (∀ n x, (M n x).spaceBound ≤ S n) ∧
    (∀ n x, (M n x).accepts = true ↔ L n x)

/-- Alternating time complexity class `ATIME(T)`. -/
def InATIME (L : BoolLang) (T : Nat → Nat) : Prop :=
  ∃ S : Nat → Nat, InATISP L T S

/-- Alternating space complexity class `ASPACE(S)`. -/
def InASPACE (L : BoolLang) (S : Nat → Nat) : Prop :=
  ∃ T : Nat → Nat, InATISP L T S

/-- Monotonicity of `InATISP` in both time and space bounds. -/
theorem inATISP_mono {L : BoolLang} {T T' S S' : Nat → Nat}
    (hL : InATISP L T S) (hT : ∀ n, T n ≤ T' n) (hS : ∀ n, S n ≤ S' n) :
    InATISP L T' S' := by
  obtain ⟨M, hMt, hMs, hMa⟩ := hL
  exact ⟨M, fun n x => le_trans (hMt n x) (hT n),
    fun n x => le_trans (hMs n x) (hS n), hMa⟩

/-- Every language in `ATISP(T, S)` lies in `ATIME(T)` and `ASPACE(S)`. -/
theorem inATISP_to_atime_aspace {L : BoolLang} {T S : Nat → Nat} (hL : InATISP L T S) :
    InATIME L T ∧ InASPACE L S :=
  ⟨⟨S, hL⟩, ⟨T, hL⟩⟩

/-! ## Section 6: Classical Special Cases (`NP`, `coNP`, `AM`, `BPP`) -/

/-- Concrete `NP` language with witness bit-length `wLen`. -/
def InNP (L : BoolLang) (wLen : Nat → Nat) : Prop :=
  ∃ check : (n : Nat) → (Fin n → Bool) → (Fin (wLen n) → Bool) → Bool,
    ∀ n x, L n x ↔ ∃ w : Fin (wLen n) → Bool, check n x w = true

/-- Concrete `coNP` language with universal witness bit-length `wLen`. -/
def InCoNP (L : BoolLang) (wLen : Nat → Nat) : Prop :=
  ∃ check : (n : Nat) → (Fin n → Bool) → (Fin (wLen n) → Bool) → Bool,
    ∀ n x, L n x ↔ ∀ w : Fin (wLen n) → Bool, check n x w = true

/-- Concrete 1-round Arthur–Merlin (`AM`) language with Arthur coin bit-length `rLen` and Merlin
witness bit-length `wLen`. -/
def InAM (L : BoolLang) (rLen wLen : Nat → Nat) : Prop :=
  ∃ check : (n : Nat) → (Fin n → Bool) → (Fin (rLen n) → Bool) → (Fin (wLen n) → Bool) → Bool,
    (∀ n x, L n x →
      (2 / 3 : ℚ) ≤
        ((Finset.univ.filter (fun r : Fin (rLen n) → Bool =>
          ∃ w : Fin (wLen n) → Bool, check n x r w = true)).card : ℚ) /
          (2 : ℚ) ^ rLen n) ∧
    (∀ n x, ¬ L n x →
      ((Finset.univ.filter (fun r : Fin (rLen n) → Bool =>
        ∃ w : Fin (wLen n) → Bool, check n x r w = true)).card : ℚ) /
        (2 : ℚ) ^ rLen n ≤ (1 / 3 : ℚ))

/-- Concrete `BPP` language with verifier coin bit-length `rLen`. -/
def InBPP (L : BoolLang) (rLen : Nat → Nat) : Prop :=
  ∃ check : (n : Nat) → (Fin n → Bool) → (Fin (rLen n) → Bool) → Bool,
    (∀ n x, L n x →
      (2 / 3 : ℚ) ≤
        ((Finset.univ.filter (fun r : Fin (rLen n) → Bool =>
          check n x r = true)).card : ℚ) / (2 : ℚ) ^ rLen n) ∧
    (∀ n x, ¬ L n x →
      ((Finset.univ.filter (fun r : Fin (rLen n) → Bool =>
        check n x r = true)).card : ℚ) / (2 : ℚ) ^ rLen n ≤ (1 / 3 : ℚ))

/-- Trivial inclusion `NP ⊆ IP(T, S)` with 1 round, 1 dummy coin, completeness `1`, and soundness
`0` (hence `NP ⊆ IP(poly, log)` for any declared verifier time/space bounds `T`, `S`). -/
theorem np_subseteq_ip {L : BoolLang} {wLen : Nat → Nat} (T S : Nat → Nat)
    (hNP : InNP L wLen) :
    InPublicCoinIP L T S (fun _ => 1) 1 0 := by
  obtain ⟨check, hcheck⟩ := hNP
  let eW : (n : Nat) → Fin (2 ^ wLen n) ≃ (Fin (wLen n) → Bool) := fun n =>
    (finCongr (by simp [Fintype.card_pi])).trans (Fintype.equivFin (Fin (wLen n) → Bool)).symm
  let V : (n : Nat) → (Fin n → Bool) → PublicCoinVerifier := fun n x =>
    { rounds := 1
      msgCard := 2 ^ wLen n
      coinCard := 1
      msgCard_pos := Nat.two_pow_pos _
      coinCard_pos := Nat.one_pos
      timeBound := T n
      spaceBound := S n
      decideTranscript := fun ms _ => check n x (eW n (ms 0)) }
  refine ⟨⟨V, fun _ _ => le_rfl, fun _ _ => le_rfl, fun _ _ => le_rfl⟩, ?_, ?_⟩
  · intro n x hx
    obtain ⟨w, hw⟩ := (hcheck n x).mp hx
    unfold optProverProb bellmanVal
    simp only [V, pow_one, Nat.cast_one, div_one]
    have h1 : 1 ≤ bellmanCount (2 ^ wLen n) 1 (Nat.two_pow_pos _) 1 (V n x).decideTranscript := by
      rw [le_bellmanCount_succ_iff]
      refine ⟨(eW n).symm w, ?_⟩
      simp [V, bellmanCount_zero, hw]
    exact_mod_cast h1
  · intro n x hnx
    unfold optProverProb bellmanVal
    simp only [V, pow_one, Nat.cast_one, div_one]
    have h0 : bellmanCount (2 ^ wLen n) 1 (Nat.two_pow_pos _) 1 (V n x).decideTranscript ≤ 0 := by
      rw [bellmanCount_succ_le_iff]
      intro m
      have hfalse : check n x (eW n m) = false := by
        cases hc : check n x (eW n m)
        · rfl
        · exfalso; exact hnx ((hcheck n x).mpr ⟨eW n m, hc⟩)
      simp [V, bellmanCount_zero, hfalse]
    have heq : bellmanCount (2 ^ wLen n) 1 (Nat.two_pow_pos _) 1 (V n x).decideTranscript = 0 :=
      Nat.le_zero.mp h0
    change (bellmanCount (2 ^ wLen n) 1 (Nat.two_pow_pos _) 1 (V n x).decideTranscript : ℚ) ≤ 0
    rw [heq]
    norm_num

/-- Helper binary-branching alternating machine over `k` bits of a single quantifier mode `md`. -/
def quantifierBitMachine (k : Nat) (md : AltMode) (leaf : (Fin k → Bool) → Bool) :
    AltTimeSpaceMachine where
  Cfg := Fin (k + 1) × (Fin k → Bool)
  timeBound := k
  spaceBound := k + Nat.clog 2 (k + 1)
  card_le := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Fintype.card_bool,
      Finset.prod_const, Finset.card_univ]
    rw [pow_add, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.le_pow_clog Nat.one_lt_two (k + 1))
  mode := fun _ _ => md
  leftNext := fun _ p =>
    if h : p.1.val < k then
      (⟨p.1.val + 1, Nat.succ_lt_succ h⟩, Function.update p.2 ⟨p.1.val, h⟩ false)
    else p
  rightNext := fun _ p =>
    if h : p.1.val < k then
      (⟨p.1.val + 1, Nat.succ_lt_succ h⟩, Function.update p.2 ⟨p.1.val, h⟩ true)
    else p
  leafVal := fun p => leaf p.2
  startCfg := (⟨0, Nat.zero_lt_succ k⟩, fun _ => false)

/-- Exact evaluation of an existential `quantifierBitMachine`: accepts from depth `d` with
`k - d` steps left iff there exists an extension of the prefix `w` on indices `≥ d` satisfying
`leaf`. -/
theorem quantifierBitMachine_exists_eval (k : Nat) (leaf : (Fin k → Bool) → Bool) :
    ∀ (rem : Nat) (hrem : rem ≤ k) (w : Fin k → Bool),
      (quantifierBitMachine k .existsMode leaf).eval rem (⟨k - rem, by omega⟩, w) = true ↔
        ∃ w' : Fin k → Bool,
          (∀ j : Fin k, j.val < k - rem → w' j = w j) ∧ leaf w' = true
  | 0, _, w => by
      simp only [AltTimeSpaceMachine.eval, quantifierBitMachine, Nat.sub_zero]
      constructor
      · intro h; exact ⟨w, fun _ _ => rfl, h⟩
      · rintro ⟨w', hpre, hleaf⟩
        have heq : w' = w := funext fun j => hpre j j.isLt
        rw [← heq]; exact hleaf
  | rem + 1, hrem, w => by
      have hlt : k - (rem + 1) < k := by omega
      have hstep : k - (rem + 1) + 1 = k - rem := by omega
      have hidx : (⟨k - (rem + 1) + 1, Nat.succ_lt_succ hlt⟩ : Fin (k + 1)) =
          ⟨k - rem, by omega⟩ := by ext; exact hstep
      have hrec :
          (quantifierBitMachine k .existsMode leaf).eval (rem + 1) (⟨k - (rem + 1), by omega⟩, w) =
          ((quantifierBitMachine k .existsMode leaf).eval rem
            (⟨k - rem, by omega⟩, Function.update w ⟨k - (rem + 1), hlt⟩ false) ||
           (quantifierBitMachine k .existsMode leaf).eval rem
            (⟨k - rem, by omega⟩, Function.update w ⟨k - (rem + 1), hlt⟩ true)) := by
        rw [← hidx]
        simp [AltTimeSpaceMachine.eval, quantifierBitMachine, hlt]
      rw [hrec, Bool.or_eq_true]
      rw [quantifierBitMachine_exists_eval k leaf rem (by omega),
          quantifierBitMachine_exists_eval k leaf rem (by omega)]
      constructor
      · rintro (⟨w', hpre, hleaf⟩ | ⟨w', hpre, hleaf⟩)
        · refine ⟨w', fun j hj => ?_, hleaf⟩
          have hj' : j.val < k - rem := by omega
          have hne : j ≠ ⟨k - (rem + 1), hlt⟩ := by
            intro h; have h' := congrArg Fin.val h; dsimp at h'; omega
          simpa [Function.update, hne] using hpre j hj'
        · refine ⟨w', fun j hj => ?_, hleaf⟩
          have hj' : j.val < k - rem := by omega
          have hne : j ≠ ⟨k - (rem + 1), hlt⟩ := by
            intro h; have h' := congrArg Fin.val h; dsimp at h'; omega
          simpa [Function.update, hne] using hpre j hj'
      · rintro ⟨w', hpre, hleaf⟩
        cases hb : w' ⟨k - (rem + 1), hlt⟩
        · left
          refine ⟨w', fun j hj => ?_, hleaf⟩
          by_cases hjeq : j = ⟨k - (rem + 1), hlt⟩
          · subst hjeq; simp [Function.update, hb]
          · have hjlt : j.val < k - (rem + 1) := by
              have hval : j.val ≠ k - (rem + 1) := fun heq => hjeq (Fin.ext heq)
              omega
            simpa [Function.update, hjeq] using hpre j hjlt
        · right
          refine ⟨w', fun j hj => ?_, hleaf⟩
          by_cases hjeq : j = ⟨k - (rem + 1), hlt⟩
          · subst hjeq; simp [Function.update, hb]
          · have hjlt : j.val < k - (rem + 1) := by
              have hval : j.val ≠ k - (rem + 1) := fun heq => hjeq (Fin.ext heq)
              omega
            simpa [Function.update, hjeq] using hpre j hjlt

/-- Exact evaluation of a universal `quantifierBitMachine`. -/
theorem quantifierBitMachine_forall_eval (k : Nat) (leaf : (Fin k → Bool) → Bool) :
    ∀ (rem : Nat) (hrem : rem ≤ k) (w : Fin k → Bool),
      (quantifierBitMachine k .forallMode leaf).eval rem (⟨k - rem, by omega⟩, w) = true ↔
        ∀ w' : Fin k → Bool,
          (∀ j : Fin k, j.val < k - rem → w' j = w j) → leaf w' = true
  | 0, _, w => by
      simp only [AltTimeSpaceMachine.eval, quantifierBitMachine, Nat.sub_zero]
      constructor
      · intro h w' hpre
        have heq : w' = w := funext fun j => hpre j j.isLt
        rw [heq]; exact h
      · intro h; exact h w (fun _ _ => rfl)
  | rem + 1, hrem, w => by
      have hlt : k - (rem + 1) < k := by omega
      have hstep : k - (rem + 1) + 1 = k - rem := by omega
      have hidx : (⟨k - (rem + 1) + 1, Nat.succ_lt_succ hlt⟩ : Fin (k + 1)) =
          ⟨k - rem, by omega⟩ := by ext; exact hstep
      have hrec :
          (quantifierBitMachine k .forallMode leaf).eval (rem + 1) (⟨k - (rem + 1), by omega⟩, w) =
          ((quantifierBitMachine k .forallMode leaf).eval rem
            (⟨k - rem, by omega⟩, Function.update w ⟨k - (rem + 1), hlt⟩ false) &&
           (quantifierBitMachine k .forallMode leaf).eval rem
            (⟨k - rem, by omega⟩, Function.update w ⟨k - (rem + 1), hlt⟩ true)) := by
        rw [← hidx]
        simp [AltTimeSpaceMachine.eval, quantifierBitMachine, hlt]
      rw [hrec, Bool.and_eq_true]
      rw [quantifierBitMachine_forall_eval k leaf rem (by omega),
          quantifierBitMachine_forall_eval k leaf rem (by omega)]
      constructor
      · rintro ⟨hL, hR⟩ w' hpre
        cases hb : w' ⟨k - (rem + 1), hlt⟩
        · refine hL w' fun j hj => ?_
          by_cases hjeq : j = ⟨k - (rem + 1), hlt⟩
          · subst hjeq; simp [Function.update, hb]
          · have hjlt : j.val < k - (rem + 1) := by
              have hval : j.val ≠ k - (rem + 1) := fun heq => hjeq (Fin.ext heq)
              omega
            simpa [Function.update, hjeq] using hpre j hjlt
        · refine hR w' fun j hj => ?_
          by_cases hjeq : j = ⟨k - (rem + 1), hlt⟩
          · subst hjeq; simp [Function.update, hb]
          · have hjlt : j.val < k - (rem + 1) := by
              have hval : j.val ≠ k - (rem + 1) := fun heq => hjeq (Fin.ext heq)
              omega
            simpa [Function.update, hjeq] using hpre j hjlt
      · intro h
        refine ⟨fun w' hpre => h w' (fun j hj => ?_), fun w' hpre => h w' (fun j hj => ?_)⟩
        · have hj' : j.val < k - rem := by omega
          have hne : j ≠ ⟨k - (rem + 1), hlt⟩ := by
            intro heq; have h' := congrArg Fin.val heq; dsimp at h'; omega
          simpa [Function.update, hne] using hpre j hj'
        · have hj' : j.val < k - rem := by omega
          have hne : j ≠ ⟨k - (rem + 1), hlt⟩ := by
            intro heq; have h' := congrArg Fin.val heq; dsimp at h'; omega
          simpa [Function.update, hne] using hpre j hj'

/-- Every `NP` language embeds into `ATISP(wLen, wLen + ⌈log₂(wLen + 1)⌉)` via pure existential
alternation. -/
theorem np_subseteq_atisp {L : BoolLang} {wLen : Nat → Nat} (hNP : InNP L wLen) :
    InATISP L wLen (fun n => wLen n + Nat.clog 2 (wLen n + 1)) := by
  obtain ⟨check, hcheck⟩ := hNP
  refine ⟨fun n x => quantifierBitMachine (wLen n) .existsMode (check n x),
    fun _ _ => le_rfl, fun _ _ => le_rfl, fun n x => ?_⟩
  change (quantifierBitMachine (wLen n) .existsMode (check n x)).eval (wLen n)
      (⟨0, Nat.zero_lt_succ _⟩, fun _ => false) = true ↔ L n x
  have h0 : (⟨wLen n - wLen n, by omega⟩ : Fin (wLen n + 1)) = ⟨0, Nat.zero_lt_succ _⟩ := by
    ext; simp
  have hev := quantifierBitMachine_exists_eval (wLen n) (check n x) (wLen n) le_rfl (fun _ => false)
  rw [h0] at hev
  rw [hev, hcheck n x]
  constructor
  · rintro ⟨w, _, hw⟩; exact ⟨w, hw⟩
  · rintro ⟨w, hw⟩; exact ⟨w, fun j hj => by omega, hw⟩

/-- Every `coNP` language embeds into `ATISP(wLen, wLen + ⌈log₂(wLen + 1)⌉)` via pure universal
alternation. -/
theorem conp_subseteq_atisp {L : BoolLang} {wLen : Nat → Nat} (hCoNP : InCoNP L wLen) :
    InATISP L wLen (fun n => wLen n + Nat.clog 2 (wLen n + 1)) := by
  obtain ⟨check, hcheck⟩ := hCoNP
  refine ⟨fun n x => quantifierBitMachine (wLen n) .forallMode (check n x),
    fun _ _ => le_rfl, fun _ _ => le_rfl, fun n x => ?_⟩
  change (quantifierBitMachine (wLen n) .forallMode (check n x)).eval (wLen n)
      (⟨0, Nat.zero_lt_succ _⟩, fun _ => false) = true ↔ L n x
  have h0 : (⟨wLen n - wLen n, by omega⟩ : Fin (wLen n + 1)) = ⟨0, Nat.zero_lt_succ _⟩ := by
    ext; simp
  have hev := quantifierBitMachine_forall_eval (wLen n) (check n x) (wLen n) le_rfl (fun _ => false)
  rw [h0] at hev
  rw [hev, hcheck n x]
  constructor
  · intro h w; exact h w (fun j hj => by omega)
  · intro h w _; exact h w

/-- Exact embedding of Arthur–Merlin (`AM`) into 2-round standard public-coin `IP` (round 0
reveals Arthur's coin after a dummy message; round 1 receives Merlin's witness). -/
theorem am_subseteq_ip {L : BoolLang} {rLen wLen : Nat → Nat} (T S : Nat → Nat)
    (hAM : InAM L rLen wLen) :
    InPublicCoinIP_Standard L T S (fun _ => 2) := by
  obtain ⟨check, hcomp, hsound⟩ := hAM
  let eR : (n : Nat) → Fin (2 ^ rLen n) ≃ (Fin (rLen n) → Bool) := fun n =>
    (finCongr (by simp [Fintype.card_pi])).trans (Fintype.equivFin (Fin (rLen n) → Bool)).symm
  let eW : (n : Nat) → Fin (2 ^ wLen n) ≃ (Fin (wLen n) → Bool) := fun n =>
    (finCongr (by simp [Fintype.card_pi])).trans (Fintype.equivFin (Fin (wLen n) → Bool)).symm
  let V : (n : Nat) → (Fin n → Bool) → PublicCoinVerifier := fun n x =>
    { rounds := 2
      msgCard := 2 ^ wLen n
      coinCard := 2 ^ rLen n
      msgCard_pos := Nat.two_pow_pos _
      coinCard_pos := Nat.two_pow_pos _
      timeBound := T n
      spaceBound := S n
      decideTranscript := fun ms cs => check n x (eR n (cs 0)) (eW n (ms 1)) }
  have hprob : ∀ n x,
      optProverProb (V n x) =
        ((Finset.univ.filter (fun r : Fin (rLen n) → Bool =>
          ∃ w : Fin (wLen n) → Bool, check n x r w = true)).card : ℚ) /
          (2 : ℚ) ^ rLen n := by
    intro n x
    unfold optProverProb bellmanVal
    simp only [V]
    have hcount :
        bellmanCount (2 ^ wLen n) (2 ^ rLen n) (Nat.two_pow_pos _) 2 (V n x).decideTranscript =
        (Finset.univ.filter (fun r : Fin (rLen n) → Bool =>
          ∃ w : Fin (wLen n) → Bool, check n x r w = true)).card * 2 ^ rLen n := by
      rw [bellmanCount_succ]
      have hconst : ∀ m₀ : Fin (2 ^ wLen n),
          (∑ c₀ : Fin (2 ^ rLen n),
            bellmanCount (2 ^ wLen n) (2 ^ rLen n) (Nat.two_pow_pos _) 1
              (fun ms cs => (V n x).decideTranscript (Fin.cons m₀ ms) (Fin.cons c₀ cs))) =
          (Finset.univ.filter (fun r : Fin (rLen n) → Bool =>
            ∃ w : Fin (wLen n) → Bool, check n x r w = true)).card * 2 ^ rLen n := by
        intro m₀
        have hterm : ∀ c₀ : Fin (2 ^ rLen n),
            bellmanCount (2 ^ wLen n) (2 ^ rLen n) (Nat.two_pow_pos _) 1
              (fun ms cs => (V n x).decideTranscript (Fin.cons m₀ ms) (Fin.cons c₀ cs)) =
            if ∃ w : Fin (wLen n) → Bool, check n x (eR n c₀) w = true then 2 ^ rLen n else 0 := by
          intro c₀
          rw [bellmanCount_succ]
          by_cases hex : ∃ w : Fin (wLen n) → Bool, check n x (eR n c₀) w = true
          · simp only [hex, ↓reduceIte]
            obtain ⟨w, hw⟩ := hex
            apply le_antisymm
            · apply Finset.sup'_le; intro m₁ _
              calc
                ∑ c₁ : Fin (2 ^ rLen n), bellmanCount _ _ _ 0 _
                    ≤ ∑ _c₁ : Fin (2 ^ rLen n), 1 := by
                      apply Finset.sum_le_sum; intro c₁ _
                      simp only [bellmanCount_zero]; split_ifs <;> omega
                _ = 2 ^ rLen n := by simp
            · refine le_trans ?_ (Finset.le_sup' (f := fun m₁ : Fin (2 ^ wLen n) =>
                ∑ c₁ : Fin (2 ^ rLen n), bellmanCount (2 ^ wLen n) (2 ^ rLen n) (Nat.two_pow_pos _) 0
                  (fun ms cs => (V n x).decideTranscript (Fin.cons m₀ (Fin.cons m₁ ms))
                    (Fin.cons c₀ (Fin.cons c₁ cs)))) (Finset.mem_univ ((eW n).symm w)))
              have hval : ∀ c₁ : Fin (2 ^ rLen n),
                  bellmanCount (2 ^ wLen n) (2 ^ rLen n) (Nat.two_pow_pos _) 0
                    (fun ms cs => (V n x).decideTranscript (Fin.cons m₀ (Fin.cons ((eW n).symm w) ms))
                      (Fin.cons c₀ (Fin.cons c₁ cs))) = 1 := by
                intro c₁
                simp [V, bellmanCount_zero, hw]
              simp [hval]
          · simp only [hex, ↓reduceIte]
            apply Nat.le_zero.mp
            apply Finset.sup'_le; intro m₁ _
            have hzero : ∀ c₁ : Fin (2 ^ rLen n),
                bellmanCount (2 ^ wLen n) (2 ^ rLen n) (Nat.two_pow_pos _) 0
                  (fun ms cs => (V n x).decideTranscript (Fin.cons m₀ (Fin.cons m₁ ms))
                    (Fin.cons c₀ (Fin.cons c₁ cs))) = 0 := by
              intro c₁
              have hf : check n x (eR n c₀) (eW n m₁) = false := by
                cases hc : check n x (eR n c₀) (eW n m₁)
                · rfl
                · exfalso; exact hex ⟨eW n m₁, hc⟩
              simp [V, bellmanCount_zero, hf]
            simp [hzero]
        simp_rw [hterm]
        rw [Equiv.sum_comp (eR n) (fun r =>
          if ∃ w : Fin (wLen n) → Bool, check n x r w = true then 2 ^ rLen n else 0)]
        simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
      simp_rw [hconst]
      apply le_antisymm
      · exact Finset.sup'_le _ _ (fun _ _ => le_rfl)
      · exact Finset.le_sup' (f := fun _ : Fin (2 ^ wLen n) =>
          (Finset.univ.filter (fun r : Fin (rLen n) → Bool =>
            ∃ w : Fin (wLen n) → Bool, check n x r w = true)).card * 2 ^ rLen n)
          (Finset.mem_univ (⟨0, Nat.two_pow_pos _⟩ : Fin (2 ^ wLen n)))
    rw [hcount, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_two]
    have hpos : (2 : ℚ) ^ rLen n ≠ 0 := by positivity
    rw [mul_div_mul_right _ _ hpos]
  refine ⟨⟨V, fun _ _ => le_rfl, fun _ _ => le_rfl, fun _ _ => le_rfl⟩, ?_, ?_⟩
  · intro n x hx; rw [hprob n x]; exact hcomp n x hx
  · intro n x hx; rw [hprob n x]; exact hsound n x hx

/-- `BPP` embeds as the silent-prover (`msgCard = 1`), 1-round special case of standard public-coin
`IP`. -/
theorem bpp_subseteq_ip {L : BoolLang} {rLen : Nat → Nat} (T S : Nat → Nat)
    (hBPP : InBPP L rLen) :
    InPublicCoinIP_Standard L T S (fun _ => 1) := by
  obtain ⟨check, hcomp, hsound⟩ := hBPP
  let eR : (n : Nat) → Fin (2 ^ rLen n) ≃ (Fin (rLen n) → Bool) := fun n =>
    (finCongr (by simp [Fintype.card_pi])).trans (Fintype.equivFin (Fin (rLen n) → Bool)).symm
  let V : (n : Nat) → (Fin n → Bool) → PublicCoinVerifier := fun n x =>
    { rounds := 1
      msgCard := 1
      coinCard := 2 ^ rLen n
      msgCard_pos := Nat.one_pos
      coinCard_pos := Nat.two_pow_pos _
      timeBound := T n
      spaceBound := S n
      decideTranscript := fun _ cs => check n x (eR n (cs 0)) }
  have hprob : ∀ n x,
      optProverProb (V n x) =
        ((Finset.univ.filter (fun r : Fin (rLen n) → Bool => check n x r = true)).card : ℚ) /
          (2 : ℚ) ^ rLen n := by
    intro n x
    unfold optProverProb bellmanVal
    simp only [V, pow_one, Nat.cast_pow, Nat.cast_ofNat]
    congr 1
    have hcount :
        bellmanCount 1 (2 ^ rLen n) Nat.one_pos 1 (V n x).decideTranscript =
        (Finset.univ.filter (fun r : Fin (rLen n) → Bool => check n x r = true)).card := by
      rw [bellmanCount_succ]
      have huniq : ∀ m : Fin 1,
          (∑ c : Fin (2 ^ rLen n),
            bellmanCount 1 (2 ^ rLen n) Nat.one_pos 0
              (fun ms cs => (V n x).decideTranscript (Fin.cons m ms) (Fin.cons c cs))) =
          (Finset.univ.filter (fun r : Fin (rLen n) → Bool => check n x r = true)).card := by
        intro m
        simp only [V, bellmanCount_zero, Fin.cons_zero]
        rw [Equiv.sum_comp (eR n) (fun r => if check n x r = true then 1 else 0)]
        simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul,
          mul_one]
      simp_rw [huniq]
      apply le_antisymm
      · exact Finset.sup'_le _ _ (fun _ _ => le_rfl)
      · exact Finset.le_sup' (f := fun _ : Fin 1 =>
          (Finset.univ.filter (fun r : Fin (rLen n) → Bool => check n x r = true)).card)
          (Finset.mem_univ (⟨0, Nat.one_pos⟩ : Fin 1))
    exact_mod_cast hcount
  refine ⟨⟨V, fun _ _ => le_rfl, fun _ _ => le_rfl, fun _ _ => le_rfl⟩, ?_, ?_⟩
  · intro n x hx; rw [hprob n x]; exact hcomp n x hx
  · intro n x hx; rw [hprob n x]; exact hsound n x hx

end PNP.FL93PublicCoinInteractiveCore
