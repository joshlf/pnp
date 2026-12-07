/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.GKKRWHypercontractivityKKLCore
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Log

/-!
# Boolean Hidden Matching and its `O(log n)`-Qubit One-Way Quantum Protocol

This module formalizes the communication problem and the quantum upper bound from Gavinsky,
Kempe, Kerenidis, Raz, and de Wolf, *Exponential Separation for One-Way Quantum Communication
Complexity, with Applications to Cryptography*, SIAM J. Comput. 38(5):1695–1708 (2008),
`doi:10.1137/070706550` (STOC 2007, pp. 516–525).

## Contents

1. **Boolean Hidden Matching (`BHM`).** Alice holds `x ∈ {0,1}^n`; Bob holds a `k`-edge
   matching `M = {(u_1, v_1), …, (u_k, v_k)}` on `[n]` (all `2k` endpoints distinct) and a string
   `w ∈ {0,1}^k`. Under the promise `M x = w ⊕ b^k` for a bit `b`, Bob must output `b`
   (`BHMPromise`). For `k ≥ 1` the answer is unique (`bhmPromise_answer_unique`).
2. **One-way communication models.** Deterministic and public-coin randomized one-way
   protocols with `c`-bit messages (`OneWayDetProtocol`, `OneWayRandProtocol`), and one-way
   quantum protocols (`OneWayQuantumProtocol`): Alice sends a unit vector in `ℂ^D`, Bob applies a
   rank-one POVM `{|e_o⟩⟨e_o|}` with `∑_o |e_o⟩⟨e_o| = I` and outputs `true` with probability
   `decide y o`. Outcome probabilities always sum to `1` (`outcomeProb_sum_eq_one`).
3. **The quantum protocol.** Alice sends `|ψ_x⟩ = n^{-1/2} ∑_i (-1)^{x_i} |i⟩` on
   `⌈log₂ n⌉` qubits; Bob measures in the basis `(|u_j⟩ ± |v_j⟩)/√2` together with `|i⟩` for
   unmatched `i`. The edge outcome `(j, ±)` occurs with probability
   `(1 ± (-1)^{x_{u_j} ⊕ x_{v_j}})/n` (`bhmProb_plus`, `bhmProb_minus`), so Bob learns
   `x_{u_j} ⊕ x_{v_j}` exactly whenever an edge outcome occurs. The protocol succeeds with
   probability exactly `1/2 + k/n` (`bhm_one_copy_success`), with zero error for perfect
   matchings `n = 2k` (`bhm_perfect_matching_zero_error`).
4. **Amplification.** With `t` copies of `|ψ_x⟩` (`t ⌈log₂ n⌉` qubits) Bob errs with probability
   exactly `(1 - 2k/n)^t / 2` (`bhm_amplified_success`). For `n = 64k` and `t = 13` copies the
   error is at most `1/3` (`gkkrw_quantum_one_way_ub`).
-/

set_option autoImplicit false

namespace PNP.GKKRWHiddenMatchingQuantumCore

open Finset ComplexConjugate
open PNP.GKKRWHypercontractivityKKLCore (sgn sgn_false sgn_true sgn_mul_self)

/-! ## Section 1: The Boolean Hidden Matching problem -/

/-- A `k`-edge matching on `[n]`: edge `j` joins `u j` and `v j`, and all `2k` endpoints are
distinct. -/
structure Matching (n k : ℕ) where
  -- First endpoints of the edges.
  u : Fin k → Fin n
  -- Second endpoints of the edges.
  v : Fin k → Fin n
  -- All `2k` endpoints are distinct.
  inj : Function.Injective (Sum.elim u v)

/-- The endpoint map `Fin k ⊕ Fin k → Fin n` of a matching. -/
def Matching.endpoint {n k : ℕ} (M : Matching n k) : Fin k ⊕ Fin k → Fin n := Sum.elim M.u M.v

/-- The two endpoints of an edge are distinct. -/
theorem Matching.u_ne_v {n k : ℕ} (M : Matching n k) (j : Fin k) : M.u j ≠ M.v j := by
  intro h
  have := M.inj (a₁ := Sum.inl j) (a₂ := Sum.inr j) h
  cases this

/-- The parity vector `M x ∈ {0,1}^k` with entries `x_{u_j} ⊕ x_{v_j}`. -/
def Matching.parity {n k : ℕ} (M : Matching n k) (x : Fin n → Bool) : Fin k → Bool :=
  fun j => xor (x (M.u j)) (x (M.v j))

/-- A vertex is covered by the matching. -/
def Matching.Covered {n k : ℕ} (M : Matching n k) (i : Fin n) : Prop := ∃ e, M.endpoint e = i

/-- Coverage is decidable. -/
instance {n k : ℕ} (M : Matching n k) (i : Fin n) : Decidable (M.Covered i) := by
  unfold Matching.Covered
  infer_instance

/-- Bob's input in `BHM`: a matching together with a string `w ∈ {0,1}^k`. -/
structure BHMInput (n k : ℕ) where
  -- The matching.
  M : Matching n k
  -- The string `w`.
  w : Fin k → Bool

/-- The `BHM` promise with answer `b`: `x_{u_j} ⊕ x_{v_j} = w_j ⊕ b` for every edge `j`. -/
def BHMPromise {n k : ℕ} (x : Fin n → Bool) (y : BHMInput n k) (b : Bool) : Prop :=
  ∀ j, y.M.parity x j = xor (y.w j) b

/-- For `k ≥ 1`, the `BHM` answer is unique. -/
theorem bhmPromise_answer_unique {n k : ℕ} (hk : 0 < k) (x : Fin n → Bool) (y : BHMInput n k)
    (b b' : Bool) (h : BHMPromise x y b) (h' : BHMPromise x y b') : b = b' := by
  have e := (h ⟨0, hk⟩).symm.trans (h' ⟨0, hk⟩)
  cases b <;> cases b' <;> cases y.w ⟨0, hk⟩ <;> simp_all

/-- Every pair `(x, M)` and bit `b` determines a promise instance with answer `b`. -/
theorem bhmPromise_of_parity {n k : ℕ} (x : Fin n → Bool) (M : Matching n k) (b : Bool) :
    BHMPromise x ⟨M, fun j => xor (M.parity x j) b⟩ b := by
  intro j
  simp

/-! ## Section 2: Classical one-way protocols -/

/-- A deterministic one-way protocol with `c`-bit messages. -/
structure OneWayDetProtocol (X Y : Type) (c : ℕ) where
  -- Alice's message.
  alice : X → Fin (2 ^ c)
  -- Bob's output given the message and his input.
  bob : Fin (2 ^ c) → Y → Bool

/-- A public-coin randomized one-way protocol with `c`-bit messages: a probability distribution
`μ` over finitely many seeds, each seed selecting a deterministic protocol. -/
structure OneWayRandProtocol (X Y : Type) (c : ℕ) where
  -- Number of public random seeds.
  seeds : ℕ
  -- Probability of each seed.
  μ : Fin seeds → ℝ
  -- Probabilities are nonnegative.
  μ_nonneg : ∀ r, 0 ≤ μ r
  -- Probabilities sum to `1`.
  μ_sum : ∑ r, μ r = 1
  -- Alice's message under each seed.
  alice : Fin seeds → X → Fin (2 ^ c)
  -- Bob's output under each seed.
  bob : Fin seeds → Fin (2 ^ c) → Y → Bool

/-- The probability that a randomized protocol outputs `b` on inputs `(x, y)`. -/
def OneWayRandProtocol.successProb {X Y : Type} {c : ℕ} (P : OneWayRandProtocol X Y c) (x : X)
    (y : Y) (b : Bool) : ℝ :=
  ∑ r, P.μ r * if P.bob r (P.alice r x) y = b then 1 else 0

/-- A randomized protocol solves a promise problem with error `ε` if on every promise instance
`(x, y)` with answer `b` it outputs `b` with probability at least `1 - ε`. -/
def OneWayRandProtocol.SolvesWithError {X Y : Type} {c : ℕ} (P : OneWayRandProtocol X Y c)
    (promise : X → Y → Bool → Prop) (ε : ℝ) : Prop :=
  ∀ x y b, promise x y b → 1 - ε ≤ P.successProb x y b

/-- A deterministic protocol, viewed as a randomized protocol with a single seed. -/
def OneWayDetProtocol.toRand {X Y : Type} {c : ℕ} (P : OneWayDetProtocol X Y c) :
    OneWayRandProtocol X Y c where
  seeds := 1
  μ := fun _ => 1
  μ_nonneg := fun _ => zero_le_one
  μ_sum := by simp
  alice := fun _ => P.alice
  bob := fun _ => P.bob

/-- The single-seed success probability of a deterministic protocol is the indicator of
correctness. -/
theorem OneWayDetProtocol.toRand_successProb {X Y : Type} {c : ℕ} (P : OneWayDetProtocol X Y c)
    (x : X) (y : Y) (b : Bool) :
    P.toRand.successProb x y b = if P.bob (P.alice x) y = b then 1 else 0 := by
  show (∑ _r : Fin 1, (1 : ℝ) * (if P.bob (P.alice x) y = b then 1 else 0)) = _
  simp

/-- The success probability of a randomized protocol lies in `[0, 1]`. -/
theorem OneWayRandProtocol.successProb_le_one {X Y : Type} {c : ℕ} (P : OneWayRandProtocol X Y c)
    (x : X) (y : Y) (b : Bool) : P.successProb x y b ≤ 1 := by
  unfold OneWayRandProtocol.successProb
  calc ∑ r, P.μ r * (if P.bob r (P.alice r x) y = b then (1 : ℝ) else 0) ≤ ∑ r, P.μ r := by
        refine Finset.sum_le_sum (fun r _ => ?_)
        split_ifs
        · simp
        · simp [P.μ_nonneg r]
    _ = 1 := P.μ_sum

/-- The `c`-bit public-coin one-way randomized complexity predicate: some `c`-bit protocol
solves the promise problem with error `ε`. -/
def HasRandOneWayCost {X Y : Type} (promise : X → Y → Bool → Prop) (c : ℕ) (ε : ℝ) : Prop :=
  ∃ P : OneWayRandProtocol X Y c, P.SolvesWithError promise ε

/-! ## Section 3: One-way quantum protocols -/

/-- A one-way quantum protocol. Alice sends a unit vector `state x ∈ ℂ^D`; Bob, holding `y`,
applies the rank-one POVM `{|meas y o⟩⟨meas y o|}_o` (which resolves the identity), observes an
outcome `o`, and outputs `true` with probability `decide y o`. -/
structure OneWayQuantumProtocol (X Y : Type) where
  -- Computational basis of Alice's message space.
  D : Type
  -- The message space is finite-dimensional.
  [instFintypeD : Fintype D]
  -- Basis labels have decidable equality.
  [instDecEqD : DecidableEq D]
  -- Outcome labels of Bob's measurement.
  O : Type
  -- Finitely many outcomes.
  [instFintypeO : Fintype O]
  -- Alice's message state.
  state : X → D → ℂ
  -- Alice's states are unit vectors.
  state_norm : ∀ x, ∑ i, Complex.normSq (state x i) = 1
  -- Bob's POVM vectors.
  meas : Y → O → D → ℂ
  -- Bob's POVM resolves the identity: `∑_o |e_o⟩⟨e_o| = I`.
  meas_resolution : ∀ y i i', ∑ o, meas y o i * conj (meas y o i') = if i = i' then 1 else 0
  -- Probability that Bob outputs `true` on outcome `o`.
  decide : Y → O → ℝ
  -- Output probabilities are nonnegative.
  decide_nonneg : ∀ y o, 0 ≤ decide y o
  -- Output probabilities are at most `1`.
  decide_le_one : ∀ y o, decide y o ≤ 1

attribute [instance] OneWayQuantumProtocol.instFintypeD OneWayQuantumProtocol.instDecEqD
  OneWayQuantumProtocol.instFintypeO

namespace OneWayQuantumProtocol

variable {X Y : Type} (P : OneWayQuantumProtocol X Y)

/-- The amplitude `⟨e_o | ψ_x⟩` of outcome `o`. -/
def amplitude (x : X) (y : Y) (o : P.O) : ℂ := ∑ i, conj (P.meas y o i) * P.state x i

/-- The probability `|⟨e_o | ψ_x⟩|^2` of outcome `o`. -/
def outcomeProb (x : X) (y : Y) (o : P.O) : ℝ := Complex.normSq (P.amplitude x y o)

/-- The probability that Bob outputs `b`. -/
def successProb (x : X) (y : Y) (b : Bool) : ℝ :=
  ∑ o, P.outcomeProb x y o * (if b then P.decide y o else 1 - P.decide y o)

/-- The number of qubits sent: `⌈log₂ |D|⌉`. -/
def qubits : ℕ := Nat.clog 2 (Fintype.card P.D)

/-- A quantum protocol solves a promise problem with error `ε`. -/
def SolvesWithError (promise : X → Y → Bool → Prop) (ε : ℝ) : Prop :=
  ∀ x y b, promise x y b → 1 - ε ≤ P.successProb x y b

/-- **Born rule normalization.** Outcome probabilities of a resolution-of-identity measurement
on a unit vector sum to `1`. -/
theorem outcomeProb_sum_eq_one (x : X) (y : Y) : ∑ o, P.outcomeProb x y o = 1 := by
  have key : ((∑ o, P.outcomeProb x y o : ℝ) : ℂ) = 1 := by
    have h1 : ∀ o, ((P.outcomeProb x y o : ℝ) : ℂ) =
        ∑ i, ∑ i', P.state x i * conj (P.state x i') * (conj (P.meas y o i) * P.meas y o i') := by
      intro o
      unfold outcomeProb amplitude
      rw [← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun i' _ => ?_))
      simp only [map_mul, Complex.conj_conj]
      ring
    push_cast
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ i, ∑ o, ∑ i', P.state x i * conj (P.state x i') *
        (conj (P.meas y o i) * P.meas y o i') = P.state x i * conj (P.state x i) := by
      intro i
      rw [Finset.sum_comm]
      have h3 : ∀ i', ∑ o, P.state x i * conj (P.state x i') *
          (conj (P.meas y o i) * P.meas y o i') =
          P.state x i * conj (P.state x i') * (if i = i' then 1 else 0) := by
        intro i'
        rw [← Finset.mul_sum]
        congr 1
        have := congrArg conj (P.meas_resolution y i i')
        rw [map_sum] at this
        simp only [map_mul, Complex.conj_conj] at this
        have hc : conj (if i = i' then (1 : ℂ) else 0) = if i = i' then 1 else 0 := by
          split_ifs <;> simp
        rw [hc] at this
        exact this
      simp_rw [h3]
      simp
    simp_rw [h2, Complex.mul_conj]
    exact_mod_cast P.state_norm x
  exact_mod_cast key

/-- Outcome probabilities are nonnegative. -/
theorem outcomeProb_nonneg (x : X) (y : Y) (o : P.O) : 0 ≤ P.outcomeProb x y o :=
  Complex.normSq_nonneg _

/-- Success probabilities lie in `[0, 1]`. -/
theorem successProb_le_one (x : X) (y : Y) (b : Bool) : P.successProb x y b ≤ 1 := by
  unfold successProb
  calc ∑ o, P.outcomeProb x y o * (if b then P.decide y o else 1 - P.decide y o)
      ≤ ∑ o, P.outcomeProb x y o := by
        refine Finset.sum_le_sum (fun o _ => ?_)
        have h0 := P.outcomeProb_nonneg x y o
        have hd0 := P.decide_nonneg y o
        have hd1 := P.decide_le_one y o
        split_ifs
        · nlinarith
        · nlinarith
    _ = 1 := P.outcomeProb_sum_eq_one x y

end OneWayQuantumProtocol

/-! ## Section 4: Protocols with real amplitudes -/

/-- Data for a one-way quantum protocol all of whose amplitudes are real. -/
structure RealQData (X Y : Type) where
  -- Computational basis of Alice's message space.
  D : Type
  -- The message space is finite-dimensional.
  [instFintypeD : Fintype D]
  -- Basis labels have decidable equality.
  [instDecEqD : DecidableEq D]
  -- Outcome labels.
  O : Type
  -- Finitely many outcomes.
  [instFintypeO : Fintype O]
  -- Alice's real message state.
  state : X → D → ℝ
  -- Alice's states are unit vectors.
  state_norm : ∀ x, ∑ i, state x i ^ 2 = 1
  -- Bob's real POVM vectors.
  meas : Y → O → D → ℝ
  -- Bob's POVM resolves the identity.
  meas_resolution : ∀ y i i', ∑ o, meas y o i * meas y o i' = if i = i' then 1 else 0
  -- Probability that Bob outputs `true` on outcome `o`.
  decide : Y → O → ℝ
  -- Output probabilities are nonnegative.
  decide_nonneg : ∀ y o, 0 ≤ decide y o
  -- Output probabilities are at most `1`.
  decide_le_one : ∀ y o, decide y o ≤ 1

attribute [instance] RealQData.instFintypeD RealQData.instDecEqD RealQData.instFintypeO

/-- The complex one-way quantum protocol determined by real data. -/
noncomputable def RealQData.toQuantum {X Y : Type} (Q : RealQData X Y) :
    OneWayQuantumProtocol X Y where
  D := Q.D
  O := Q.O
  state := fun x i => (Q.state x i : ℂ)
  state_norm := by
    intro x
    have h := Q.state_norm x
    simp only [Complex.normSq_ofReal]
    rw [← h]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    ring
  meas := fun y o i => (Q.meas y o i : ℂ)
  meas_resolution := by
    intro y i i'
    simp only [Complex.conj_ofReal]
    have h := Q.meas_resolution y i i'
    have : ((∑ o, Q.meas y o i * Q.meas y o i' : ℝ) : ℂ) = ((if i = i' then 1 else 0 : ℝ) : ℂ) := by
      rw [h]
    push_cast at this
    rw [this]
    split_ifs <;> simp
  decide := Q.decide
  decide_nonneg := Q.decide_nonneg
  decide_le_one := Q.decide_le_one

/-- Outcome probabilities of a real protocol are squared real inner products. -/
theorem RealQData.toQuantum_outcomeProb {X Y : Type} (Q : RealQData X Y) (x : X) (y : Y)
    (o : Q.O) : Q.toQuantum.outcomeProb x y o = (∑ i, Q.meas y o i * Q.state x i) ^ 2 := by
  unfold OneWayQuantumProtocol.outcomeProb OneWayQuantumProtocol.amplitude
  change Complex.normSq (∑ i, conj ((Q.meas y o i : ℂ)) * (Q.state x i : ℂ)) = _
  simp only [Complex.conj_ofReal]
  have : (∑ i, (Q.meas y o i : ℂ) * (Q.state x i : ℂ)) = ((∑ i, Q.meas y o i * Q.state x i : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [this, Complex.normSq_ofReal]
  ring

/-- Success probabilities of a real protocol in terms of real inner products. -/
theorem RealQData.toQuantum_successProb {X Y : Type} (Q : RealQData X Y) (x : X) (y : Y)
    (b : Bool) : Q.toQuantum.successProb x y b =
      ∑ o, (∑ i, Q.meas y o i * Q.state x i) ^ 2 * (if b then Q.decide y o else 1 - Q.decide y o) := by
  unfold OneWayQuantumProtocol.successProb
  refine Finset.sum_congr rfl (fun o _ => ?_)
  exact congrArg₂ (· * ·) (Q.toQuantum_outcomeProb x y o) rfl

/-- The qubit count of a real protocol. -/
theorem RealQData.toQuantum_qubits {X Y : Type} (Q : RealQData X Y) :
    Q.toQuantum.qubits = Nat.clog 2 (Fintype.card Q.D) := rfl

/-! ## Section 5: The hidden-matching measurement -/

/-- The number of endpoints of `M` equal to `i` (as a real number). -/
def hitCount {n k : ℕ} (M : Matching n k) (i : Fin n) : ℝ :=
  ∑ e : Fin k ⊕ Fin k, if M.endpoint e = i then 1 else 0

/-- Each vertex is hit at most once: `hitCount M i = [i covered]`. -/
theorem hitCount_eq {n k : ℕ} (M : Matching n k) (i : Fin n) :
    hitCount M i = if M.Covered i then 1 else 0 := by
  unfold hitCount
  split_ifs with h
  · obtain ⟨e0, he0⟩ := h
    have : ∀ e, (M.endpoint e = i) ↔ (e = e0) := by
      intro e
      constructor
      · intro he
        exact M.inj (he.trans he0.symm)
      · rintro rfl
        exact he0
    simp_rw [this]
    simp
  · refine Finset.sum_eq_zero (fun e _ => ?_)
    have : ¬ M.endpoint e = i := fun he => h ⟨e, he⟩
    simp only [this, ↓reduceIte]

/-- The endpoints are counted with total multiplicity `2k`. -/
theorem sum_hitCount {n k : ℕ} (M : Matching n k) : ∑ i, hitCount M i = 2 * k := by
  unfold hitCount
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  ring

/-- The number of uncovered vertices is `n - 2k`. -/
theorem sum_uncovered {n k : ℕ} (M : Matching n k) :
    ∑ i, (if M.Covered i then (0 : ℝ) else 1) = (n : ℝ) - 2 * k := by
  have h : ∀ i, (if M.Covered i then (0 : ℝ) else 1) = 1 - hitCount M i := by
    intro i
    rw [hitCount_eq]
    split_ifs <;> ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib, sum_hitCount]
  simp

/-- Outcomes of Bob's measurement: an edge `j` with a sign (`false` for `+`, `true` for `-`),
or an uncovered vertex. -/
abbrev BHMOutcome (n k : ℕ) := (Fin k × Bool) ⊕ Fin n

/-- Alice's state `|ψ_x⟩ = n^{-1/2} ∑_i (-1)^{x_i} |i⟩`. -/
noncomputable def bhmState (n : ℕ) (x : Fin n → Bool) (i : Fin n) : ℝ := sgn (x i) / Real.sqrt n

/-- Bob's measurement vectors: `(|u_j⟩ + (-1)^s |v_j⟩)/√2` for edge outcomes and `|i⟩` for
uncovered vertices (the zero vector for covered ones). -/
noncomputable def bhmMeas {n k : ℕ} (M : Matching n k) : BHMOutcome n k → Fin n → ℝ
  | Sum.inl (j, s) => fun i =>
      ((if i = M.u j then 1 else 0) + sgn s * (if i = M.v j then 1 else 0)) / Real.sqrt 2
  | Sum.inr i0 => fun i => if i = i0 ∧ ¬ M.Covered i0 then 1 else 0

/-- Bob's decision rule: on edge outcome `(j, s)` output `s ⊕ w_j`; on a vertex outcome output
a uniformly random bit. -/
noncomputable def bhmDecide {n k : ℕ} (y : BHMInput n k) : BHMOutcome n k → ℝ
  | Sum.inl (j, s) => if xor s (y.w j) then 1 else 0
  | Sum.inr _ => 1 / 2

/-- Alice's state is a unit vector when `n ≥ 1`. -/
theorem bhmState_norm {n : ℕ} (hn : 0 < n) (x : Fin n → Bool) :
    ∑ i, bhmState n x i ^ 2 = 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : ∀ i, bhmState n x i ^ 2 = 1 / n := by
    intro i
    unfold bhmState
    rw [div_pow, Real.sq_sqrt hn'.le]
    congr 1
    cases x i <;> norm_num
  simp_rw [h]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Summing the two sign outcomes of an edge measurement. -/
theorem sum_sign_meas {n k : ℕ} (M : Matching n k) (j : Fin k) (i i' : Fin n) :
    ∑ s : Bool, bhmMeas M (Sum.inl (j, s)) i * bhmMeas M (Sum.inl (j, s)) i' =
      (if i = M.u j then 1 else 0) * (if i' = M.u j then 1 else 0) +
      (if i = M.v j then 1 else 0) * (if i' = M.v j then 1 else 0) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2' : Real.sqrt 2 ≠ 0 := by positivity
  simp only [bhmMeas, Fintype.sum_bool, sgn_true, sgn_false]
  field_simp
  rw [h2]
  ring

/-- The hidden-matching measurement resolves the identity. -/
theorem bhmMeas_resolution {n k : ℕ} (M : Matching n k) (i i' : Fin n) :
    ∑ o, bhmMeas M o i * bhmMeas M o i' = if i = i' then 1 else 0 := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp_rw [sum_sign_meas]
  by_cases hii : i = i'
  · subst hii
    have hA : ∑ j : Fin k, ((if i = M.u j then (1 : ℝ) else 0) * (if i = M.u j then 1 else 0) +
        (if i = M.v j then 1 else 0) * (if i = M.v j then 1 else 0)) = hitCount M i := by
      unfold hitCount
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [Matching.endpoint, Sum.elim_inl, Sum.elim_inr, @eq_comm _ (M.u j) i,
        @eq_comm _ (M.v j) i]
      split_ifs <;> norm_num
    have hB : ∑ i0 : Fin n, bhmMeas M (Sum.inr i0) i * bhmMeas M (Sum.inr i0) i =
        if M.Covered i then 0 else 1 := by
      simp only [bhmMeas]
      rw [Finset.sum_eq_single i]
      · split_ifs <;> simp_all
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    rw [hA, hB, hitCount_eq]
    simp only [↓reduceIte]
    split_ifs <;> norm_num
  · simp only [hii, ↓reduceIte]
    have hA : ∀ j : Fin k, ((if i = M.u j then (1 : ℝ) else 0) * (if i' = M.u j then 1 else 0) +
        (if i = M.v j then 1 else 0) * (if i' = M.v j then 1 else 0)) = 0 := by
      intro j
      split_ifs <;> simp_all
    have hB : ∀ i0 : Fin n, bhmMeas M (Sum.inr i0) i * bhmMeas M (Sum.inr i0) i' = 0 := by
      intro i0
      simp only [bhmMeas]
      split_ifs <;> simp_all
    rw [Finset.sum_eq_zero (fun j _ => hA j), Finset.sum_eq_zero (fun i0 _ => hB i0), add_zero]

/-- Bob's decision probabilities lie in `[0, 1]`. -/
theorem bhmDecide_mem {n k : ℕ} (y : BHMInput n k) (o : BHMOutcome n k) :
    0 ≤ bhmDecide y o ∧ bhmDecide y o ≤ 1 := by
  rcases o with ⟨j, s⟩ | i0
  · simp only [bhmDecide]
    split_ifs <;> norm_num
  · simp only [bhmDecide]
    norm_num

/-- The single-copy hidden-matching protocol on `n ≥ 1` vertices, as real data. -/
noncomputable def bhmRealData (n k : ℕ) (hn : 0 < n) : RealQData (Fin n → Bool) (BHMInput n k) where
  D := Fin n
  O := BHMOutcome n k
  state := bhmState n
  state_norm := bhmState_norm hn
  meas := fun y => bhmMeas y.M
  meas_resolution := fun y => bhmMeas_resolution y.M
  decide := bhmDecide
  decide_nonneg := fun y o => (bhmDecide_mem y o).1
  decide_le_one := fun y o => (bhmDecide_mem y o).2

/-- The single-copy hidden-matching one-way quantum protocol. -/
noncomputable def bhmProtocol (n k : ℕ) (hn : 0 < n) :
    OneWayQuantumProtocol (Fin n → Bool) (BHMInput n k) :=
  (bhmRealData n k hn).toQuantum

/-! ## Section 6: Outcome probabilities and the single-copy success probability -/

/-- The single-copy outcome probability `|⟨e_o | ψ_x⟩|^2`. -/
noncomputable def bhmProb {n k : ℕ} (x : Fin n → Bool) (M : Matching n k) (o : BHMOutcome n k) : ℝ :=
  (∑ i, bhmMeas M o i * bhmState n x i) ^ 2

/-- The squared two-term sign sum detects the parity: `(±1 ± (-1)^s (±1))^2 ∈ {0, 4}`. -/
theorem sgn_add_sq (a b s : Bool) :
    (sgn a + sgn s * sgn b) ^ 2 = if s = xor a b then 4 else 0 := by
  cases a <;> cases b <;> cases s <;> norm_num

/-- Probability of the edge outcome `(j, s)`: `2/n` if `s = x_{u_j} ⊕ x_{v_j}`, else `0`. -/
theorem bhmProb_inl {n k : ℕ} (hn : 0 < n) (x : Fin n → Bool) (M : Matching n k) (j : Fin k)
    (s : Bool) : bhmProb x M (Sum.inl (j, s)) = if s = M.parity x j then (2 : ℝ) / n else 0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have huv := M.u_ne_v j
  have hamp : ∑ i, bhmMeas M (Sum.inl (j, s)) i * bhmState n x i =
      (sgn (x (M.u j)) + sgn s * sgn (x (M.v j))) / (Real.sqrt 2 * Real.sqrt n) := by
    simp only [bhmMeas, bhmState]
    have e : ∀ i : Fin n, ((if i = M.u j then (1 : ℝ) else 0) + sgn s * (if i = M.v j then 1 else 0)) /
        Real.sqrt 2 * (sgn (x i) / Real.sqrt n) =
        ((if i = M.u j then sgn (x i) else 0) + sgn s * (if i = M.v j then sgn (x i) else 0)) /
        (Real.sqrt 2 * Real.sqrt n) := by
      intro i
      split_ifs <;> ring
    simp_rw [e]
    rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp [Finset.sum_ite_eq']
  unfold bhmProb
  rw [hamp, div_pow, sgn_add_sq, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hn'.le]
  unfold Matching.parity
  split_ifs <;> field_simp <;> norm_num

/-- Probability of the vertex outcome `i0`: `1/n` if `i0` is uncovered, else `0`. -/
theorem bhmProb_inr {n k : ℕ} (hn : 0 < n) (x : Fin n → Bool) (M : Matching n k) (i0 : Fin n) :
    bhmProb x M (Sum.inr i0) = if M.Covered i0 then 0 else (1 : ℝ) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold bhmProb
  simp only [bhmMeas]
  rw [Finset.sum_eq_single i0]
  · by_cases h : M.Covered i0
    · simp [h]
    · simp only [h, not_false_eq_true, and_self, ↓reduceIte, one_mul]
      unfold bhmState
      rw [div_pow, Real.sq_sqrt hn'.le]
      congr 1
      cases x i0 <;> norm_num
  · intro b _ hb
    simp [hb]
  · simp

/-- The plus outcome of an edge occurs with probability `(1 + (-1)^{x_{u_j} ⊕ x_{v_j}})/n`. -/
theorem bhmProb_plus {n k : ℕ} (hn : 0 < n) (x : Fin n → Bool) (M : Matching n k) (j : Fin k) :
    bhmProb x M (Sum.inl (j, false)) = (1 + sgn (M.parity x j)) / n := by
  rw [bhmProb_inl hn]
  cases M.parity x j <;> norm_num

/-- The minus outcome of an edge occurs with probability `(1 - (-1)^{x_{u_j} ⊕ x_{v_j}})/n`. -/
theorem bhmProb_minus {n k : ℕ} (hn : 0 < n) (x : Fin n → Bool) (M : Matching n k) (j : Fin k) :
    bhmProb x M (Sum.inl (j, true)) = (1 - sgn (M.parity x j)) / n := by
  rw [bhmProb_inl hn]
  cases M.parity x j <;> norm_num

/-- The correctness weight of outcome `o` for answer `b`. -/
noncomputable def bhmCorrect {n k : ℕ} (y : BHMInput n k) (b : Bool) (o : BHMOutcome n k) : ℝ :=
  if b then bhmDecide y o else 1 - bhmDecide y o

/-- On a promise instance, every edge outcome of positive probability yields the right answer. -/
theorem bhmCorrect_of_prob_ne_zero {n k : ℕ} (hn : 0 < n) (x : Fin n → Bool) (y : BHMInput n k)
    (b : Bool) (hprom : BHMPromise x y b) (j : Fin k) (s : Bool)
    (hp : bhmProb x y.M (Sum.inl (j, s)) ≠ 0) : bhmCorrect y b (Sum.inl (j, s)) = 1 := by
  rw [bhmProb_inl hn] at hp
  have hs : s = y.M.parity x j := by
    by_contra h
    exact hp (by simp only [h, ↓reduceIte])
  have hj := hprom j
  unfold bhmCorrect bhmDecide
  rw [hs, hj]
  cases b <;> cases hw : y.w j <;> simp [hw]

/-- Vertex outcomes yield the right answer with probability `1/2`. -/
theorem bhmCorrect_inr {n k : ℕ} (y : BHMInput n k) (b : Bool) (i0 : Fin n) :
    bhmCorrect y b (Sum.inr i0) = 1 / 2 := by
  unfold bhmCorrect bhmDecide
  cases b <;> norm_num

/-- Total probability of edge outcomes is `2k/n`. -/
theorem sum_bhmProb_inl {n k : ℕ} (hn : 0 < n) (x : Fin n → Bool) (M : Matching n k) :
    ∑ j : Fin k, ∑ s : Bool, bhmProb x M (Sum.inl (j, s)) = 2 * (k : ℝ) / n := by
  have h : ∀ j : Fin k, ∑ s : Bool, bhmProb x M (Sum.inl (j, s)) = (2 : ℝ) / n := by
    intro j
    simp only [bhmProb_inl hn, Fintype.sum_bool]
    cases M.parity x j <;> simp
  simp_rw [h]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Total probability of vertex outcomes is `(n - 2k)/n`. -/
theorem sum_bhmProb_inr {n k : ℕ} (hn : 0 < n) (x : Fin n → Bool) (M : Matching n k) :
    ∑ i0 : Fin n, bhmProb x M (Sum.inr i0) = ((n : ℝ) - 2 * k) / n := by
  simp_rw [bhmProb_inr hn]
  rw [← sum_uncovered M, Finset.sum_div]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs <;> simp

/-- **Single-copy success probability.** On every promise instance, the hidden-matching
protocol outputs the right answer with probability exactly `1/2 + k/n`. -/
theorem bhm_one_copy_success {n k : ℕ} (hn : 0 < n) (x : Fin n → Bool) (y : BHMInput n k)
    (b : Bool) (hprom : BHMPromise x y b) :
    (bhmProtocol n k hn).successProb x y b = 1 / 2 + (k : ℝ) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold bhmProtocol
  rw [RealQData.toQuantum_successProb]
  change ∑ o, bhmProb x y.M o * bhmCorrect y b o = _
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hA : ∀ j : Fin k, ∑ s : Bool, bhmProb x y.M (Sum.inl (j, s)) * bhmCorrect y b (Sum.inl (j, s)) =
      ∑ s : Bool, bhmProb x y.M (Sum.inl (j, s)) := by
    intro j
    refine Finset.sum_congr rfl (fun s _ => ?_)
    by_cases hp : bhmProb x y.M (Sum.inl (j, s)) = 0
    · rw [hp, zero_mul]
    · rw [bhmCorrect_of_prob_ne_zero hn x y b hprom j s hp, mul_one]
  have hB : ∀ i0 : Fin n, bhmProb x y.M (Sum.inr i0) * bhmCorrect y b (Sum.inr i0) =
      bhmProb x y.M (Sum.inr i0) / 2 := by
    intro i0
    rw [bhmCorrect_inr]
    ring
  simp_rw [hA, hB]
  rw [sum_bhmProb_inl hn, ← Finset.sum_div, sum_bhmProb_inr hn]
  field_simp
  ring

/-- **Zero-error protocol for perfect matchings.** If `n = 2k`, the hidden-matching protocol
always outputs the right answer. -/
theorem bhm_perfect_matching_zero_error {k : ℕ} (hk : 0 < k) (x : Fin (2 * k) → Bool)
    (y : BHMInput (2 * k) k) (b : Bool) (hprom : BHMPromise x y b) :
    (bhmProtocol (2 * k) k (by omega)).successProb x y b = 1 := by
  rw [bhm_one_copy_success _ x y b hprom]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  push_cast
  field_simp
  ring

/-- The single-copy protocol sends `⌈log₂ n⌉` qubits. -/
theorem bhmProtocol_qubits (n k : ℕ) (hn : 0 < n) :
    (bhmProtocol n k hn).qubits = Nat.clog 2 n := by
  unfold bhmProtocol
  rw [RealQData.toQuantum_qubits]
  change Nat.clog 2 (Fintype.card (Fin n)) = _
  rw [Fintype.card_fin]

/-- For `n = 2^r`, the single-copy protocol sends exactly `r` qubits. -/
theorem bhmProtocol_qubits_pow (r k : ℕ) :
    (bhmProtocol (2 ^ r) k (by positivity)).qubits = r := by
  rw [bhmProtocol_qubits, Nat.clog_pow 2 r (by norm_num)]

/-! ## Section 7: Amplification by parallel repetition -/

/-- Alice's `t`-fold product state `|ψ_x⟩^{⊗t}`. -/
noncomputable def ampState (n t : ℕ) (x : Fin n → Bool) (i : Fin t → Fin n) : ℝ :=
  ∏ r, bhmState n x (i r)

/-- Bob's product measurement vectors. -/
noncomputable def ampMeas {n k t : ℕ} (M : Matching n k) (o : Fin t → BHMOutcome n k)
    (i : Fin t → Fin n) : ℝ :=
  ∏ r, bhmMeas M (o r) (i r)

/-- Bob's amplified decision: answer according to some edge outcome if one occurs, otherwise a
uniformly random bit. -/
noncomputable def ampDecide {n k t : ℕ} (y : BHMInput n k) (o : Fin t → BHMOutcome n k) : ℝ :=
  if h : ∃ r, (o r).isLeft = true then bhmDecide y (o (Classical.choose h)) else 1 / 2

/-- The amplified decision when some copy yields an edge outcome. -/
theorem ampDecide_pos {n k t : ℕ} (y : BHMInput n k) (o : Fin t → BHMOutcome n k)
    (h : ∃ r, (o r).isLeft = true) : ampDecide y o = bhmDecide y (o (Classical.choose h)) := by
  unfold ampDecide
  split
  · rfl
  · contradiction

/-- The amplified decision when every copy yields a vertex outcome. -/
theorem ampDecide_neg {n k t : ℕ} (y : BHMInput n k) (o : Fin t → BHMOutcome n k)
    (h : ¬ ∃ r, (o r).isLeft = true) : ampDecide y o = 1 / 2 := by
  unfold ampDecide
  split
  · contradiction
  · rfl

/-- The product state is a unit vector. -/
theorem ampState_norm {n : ℕ} (hn : 0 < n) (t : ℕ) (x : Fin n → Bool) :
    ∑ i, ampState n t x i ^ 2 = 1 := by
  have h : ∑ i : Fin t → Fin n, ampState n t x i ^ 2 = ∏ _r : Fin t, ∑ j, bhmState n x j ^ 2 := by
    rw [Fintype.prod_sum (fun (_ : Fin t) (j : Fin n) => bhmState n x j ^ 2)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    unfold ampState
    rw [Finset.prod_pow]
  rw [h, bhmState_norm hn]
  simp

/-- The product measurement resolves the identity. -/
theorem ampMeas_resolution {n k t : ℕ} (M : Matching n k) (i i' : Fin t → Fin n) :
    ∑ o, ampMeas M o i * ampMeas M o i' = if i = i' then 1 else 0 := by
  have h : ∑ o : Fin t → BHMOutcome n k, ampMeas M o i * ampMeas M o i' =
      ∏ r, ∑ o1, bhmMeas M o1 (i r) * bhmMeas M o1 (i' r) := by
    rw [Fintype.prod_sum (fun (r : Fin t) (o1 : BHMOutcome n k) =>
      bhmMeas M o1 (i r) * bhmMeas M o1 (i' r))]
    refine Finset.sum_congr rfl (fun o _ => ?_)
    unfold ampMeas
    rw [Finset.prod_mul_distrib]
  rw [h]
  simp_rw [bhmMeas_resolution]
  by_cases hii : i = i'
  · subst hii
    simp
  · simp only [hii, ↓reduceIte]
    obtain ⟨r, hr⟩ : ∃ r, i r ≠ i' r := by
      by_contra hcon
      push Not at hcon
      exact hii (funext hcon)
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

/-- Amplified decision probabilities lie in `[0, 1]`. -/
theorem ampDecide_mem {n k t : ℕ} (y : BHMInput n k) (o : Fin t → BHMOutcome n k) :
    0 ≤ ampDecide y o ∧ ampDecide y o ≤ 1 := by
  unfold ampDecide
  split_ifs
  · exact bhmDecide_mem y _
  · constructor <;> norm_num

/-- The `t`-copy hidden-matching protocol, as real data. -/
noncomputable def ampRealData (n k t : ℕ) (hn : 0 < n) :
    RealQData (Fin n → Bool) (BHMInput n k) where
  D := Fin t → Fin n
  O := Fin t → BHMOutcome n k
  state := ampState n t
  state_norm := ampState_norm hn t
  meas := fun y => ampMeas y.M
  meas_resolution := fun y => ampMeas_resolution y.M
  decide := ampDecide
  decide_nonneg := fun y o => (ampDecide_mem y o).1
  decide_le_one := fun y o => (ampDecide_mem y o).2

/-- The `t`-copy hidden-matching one-way quantum protocol. -/
noncomputable def ampProtocol (n k t : ℕ) (hn : 0 < n) :
    OneWayQuantumProtocol (Fin n → Bool) (BHMInput n k) :=
  (ampRealData n k t hn).toQuantum

/-- Product outcome probabilities factor over the copies. -/
theorem amp_inner {n k t : ℕ} (x : Fin n → Bool) (M : Matching n k) (o : Fin t → BHMOutcome n k) :
    (∑ i, ampMeas M o i * ampState n t x i) ^ 2 = ∏ r, bhmProb x M (o r) := by
  have h : ∑ i : Fin t → Fin n, ampMeas M o i * ampState n t x i =
      ∏ r, ∑ j, bhmMeas M (o r) j * bhmState n x j := by
    rw [Fintype.prod_sum (fun (r : Fin t) (j : Fin n) => bhmMeas M (o r) j * bhmState n x j)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    unfold ampMeas ampState
    rw [Finset.prod_mul_distrib]
  rw [h, ← Finset.prod_pow]
  rfl

/-- The amplified correctness weight. -/
noncomputable def ampCorrect {n k t : ℕ} (y : BHMInput n k) (b : Bool) (o : Fin t → BHMOutcome n k) :
    ℝ := if b then ampDecide y o else 1 - ampDecide y o

/-- Single-copy probabilities restricted to vertex outcomes. -/
noncomputable def bhmProbVertex {n k : ℕ} (x : Fin n → Bool) (M : Matching n k)
    (o : BHMOutcome n k) : ℝ :=
  if (o.isLeft = true) then 0 else bhmProb x M o

/-- The pointwise identity behind the amplified success probability:
`P(o) · correct(o) = P(o) - (1/2) ∏_r P_vertex(o_r)`. -/
theorem amp_pointwise {n k t : ℕ} (hn : 0 < n) (x : Fin n → Bool) (y : BHMInput n k) (b : Bool)
    (hprom : BHMPromise x y b) (o : Fin t → BHMOutcome n k) :
    (∏ r, bhmProb x y.M (o r)) * ampCorrect y b o =
      ∏ r, bhmProb x y.M (o r) - (1 / 2) * ∏ r, bhmProbVertex x y.M (o r) := by
  by_cases h : ∃ r, (o r).isLeft = true
  · set r0 := Classical.choose h with hr0
    have hr0spec : (o r0).isLeft = true := Classical.choose_spec h
    have hvert : ∏ r, bhmProbVertex x y.M (o r) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r0) (by simp [bhmProbVertex, hr0spec])
    rw [hvert, mul_zero, sub_zero]
    obtain ⟨⟨j, s⟩, hjs⟩ : ∃ p, o r0 = Sum.inl p := by
      cases hc : o r0 with
      | inl p => exact ⟨p, rfl⟩
      | inr q => rw [hc] at hr0spec; simp at hr0spec
    by_cases hp : bhmProb x y.M (o r0) = 0
    · have : ∏ r, bhmProb x y.M (o r) = 0 := Finset.prod_eq_zero (Finset.mem_univ r0) hp
      rw [this, zero_mul]
    · have hcorr : ampCorrect y b o = 1 := by
        unfold ampCorrect
        rw [ampDecide_pos y o h, ← hr0, hjs]
        rw [hjs] at hp
        have := bhmCorrect_of_prob_ne_zero hn x y b hprom j s hp
        unfold bhmCorrect at this
        exact this
      rw [hcorr, mul_one]
  · push Not at h
    have hcorr : ampCorrect y b o = 1 / 2 := by
      unfold ampCorrect
      rw [ampDecide_neg y o (by push Not; exact h)]
      cases b <;> norm_num
    have hvert : ∏ r, bhmProbVertex x y.M (o r) = ∏ r, bhmProb x y.M (o r) := by
      refine Finset.prod_congr rfl (fun r _ => ?_)
      simp [bhmProbVertex, h r]
    rw [hcorr, hvert]
    ring

/-- Total single-copy probability is `1`. -/
theorem sum_bhmProb {n k : ℕ} (hn : 0 < n) (x : Fin n → Bool) (M : Matching n k) :
    ∑ o, bhmProb x M o = 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, sum_bhmProb_inl hn, sum_bhmProb_inr hn]
  field_simp
  ring

/-- Total single-copy probability of vertex outcomes is `1 - 2k/n`. -/
theorem sum_bhmProbVertex {n k : ℕ} (hn : 0 < n) (x : Fin n → Bool) (M : Matching n k) :
    ∑ o, bhmProbVertex x M o = 1 - 2 * (k : ℝ) / n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Fintype.sum_sum_type]
  simp only [bhmProbVertex, Sum.isLeft_inl, Sum.isLeft_inr, ↓reduceIte, Bool.false_eq_true]
  rw [Finset.sum_const_zero, zero_add, sum_bhmProb_inr hn]
  field_simp

/-- **Amplified success probability.** With `t` copies, the hidden-matching protocol outputs
the right answer with probability exactly `1 - (1 - 2k/n)^t / 2`. -/
theorem bhm_amplified_success {n k : ℕ} (hn : 0 < n) (t : ℕ) (x : Fin n → Bool)
    (y : BHMInput n k) (b : Bool) (hprom : BHMPromise x y b) :
    (ampProtocol n k t hn).successProb x y b = 1 - (1 - 2 * (k : ℝ) / n) ^ t / 2 := by
  unfold ampProtocol
  rw [RealQData.toQuantum_successProb]
  change ∑ o, (∑ i, ampMeas y.M o i * ampState n t x i) ^ 2 * ampCorrect y b o = _
  simp_rw [amp_inner, amp_pointwise hn x y b hprom]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun (_ : Fin t) (o1 : BHMOutcome n k) => bhmProb x y.M o1),
    ← Fintype.prod_sum (fun (_ : Fin t) (o1 : BHMOutcome n k) => bhmProbVertex x y.M o1)]
  rw [sum_bhmProb hn, sum_bhmProbVertex hn]
  simp
  ring

/-- The `t`-copy protocol sends at most `t ⌈log₂ n⌉` qubits. -/
theorem ampProtocol_qubits_le (n k t : ℕ) (hn : 0 < n) :
    (ampProtocol n k t hn).qubits ≤ t * Nat.clog 2 n := by
  unfold ampProtocol
  rw [RealQData.toQuantum_qubits]
  change Nat.clog 2 (Fintype.card (Fin t → Fin n)) ≤ _
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  apply Nat.clog_le_of_le_pow
  calc n ^ t ≤ (2 ^ Nat.clog 2 n) ^ t := Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) n) t
    _ = 2 ^ (t * Nat.clog 2 n) := by rw [← pow_mul, mul_comm]

/-- The numerical fact `(31/32)^13 ≤ 2/3`. -/
theorem thirtyone_thirtysecond_pow_le : ((31 : ℝ) / 32) ^ 13 ≤ 2 / 3 := by norm_num

/-- **GKKRW `O(log n)`-qubit one-way quantum upper bound.** For `n = 64k` with `k ≥ 1`, the
`13`-copy hidden-matching protocol solves `BHM` with error at most `1/3` using at most
`13 ⌈log₂ n⌉` qubits. -/
theorem gkkrw_quantum_one_way_ub (k : ℕ) (hk : 0 < k) :
    ∃ P : OneWayQuantumProtocol (Fin (64 * k) → Bool) (BHMInput (64 * k) k),
      P.SolvesWithError BHMPromise (1 / 3) ∧ P.qubits ≤ 13 * Nat.clog 2 (64 * k) := by
  refine ⟨ampProtocol (64 * k) k 13 (by omega), ?_, ampProtocol_qubits_le _ _ _ _⟩
  intro x y b hprom
  rw [bhm_amplified_success _ 13 x y b hprom]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have e : (1 : ℝ) - 2 * k / ((64 * k : ℕ) : ℝ) = 31 / 32 := by
    push_cast
    field_simp
    ring
  rw [e]
  have := thirtyone_thirtysecond_pow_le
  linarith

end PNP.GKKRWHiddenMatchingQuantumCore
